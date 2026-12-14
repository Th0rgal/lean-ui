import LeanUI.Defs
/-!
# FenwickHeightSpec — Variable-Height Prefix-Sum & Intra-Item Subpixel Scroll Location

## Human Spec Card (`formal-specs` Summit Standard)
- **Pinned target**: `Th0rgal/lean-ui` (base `6ebce915ce2d`, covering `Widgets/VirtualList.lean`
  and variable-height thread scrolling in `RelayDesktop`).
- **Intent**:
  1. Scroll bounds in variable-height timelines and editors must equal the exact sum of measured
     item heights (never a fixed average estimate such as `count * 84`), so the very first and very
     last pixels of tall multi-paragraph/photo items remain reachable.
  2. Locating any scroll offset `y` must return both `(itemIdx, intraOffset)` such that
     `prefixSum itemIdx + intraOffset = min y totalHeight` and `intraOffset < heights[itemIdx]`,
     allowing single items taller than the viewport to scroll smoothly line-by-line instead of
     skipping whole items.
- **Reachable positive trace**: With heights `[40, 320, 50]` (`total = 410`) and `y = 190`,
  `locateItemOffset` returns `(1, 150)` (`40 + 150 = 190`, `150 < 320`).
- **Proved**:
  `prefixHeight_zero`, `prefixHeight_full_eq_sum`, `locateItemOffset_reconstructs_clamped_y`,
  `locateItemOffset_intra_lt_height`.
- **Mutant-refuted**:
  - `mutant_fixed84_underestimates_tall_thread` (Bug L4a: `RelayDesktop` `threadCount * 84` cuts off
    the top `468 px` of a 3-message photo/code conversation).
  - `mutant_whole_item_skip_loses_intra_offset` (Bug L4b: `RelayDesktop` `Ui.lean:1480` drops
    sub-item offset to `0`, jumping by `320 px` across a tall message).
- **TCB / Outside scope**: Pure Lean (`0` FFI TCB).
-/

namespace LeanUI.Spec.FenwickHeightSpec

/-- Prefix sum of the first `k` item heights. -/
def prefixHeight : List Nat → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | h :: hs, k + 1 => h + prefixHeight hs k

/-- Total height of all items in `heights`. -/
def totalHeight (heights : List Nat) : Nat :=
  heights.foldr (· + ·) 0

/-- Locate `(itemIdx, intraItemOffset)` for a vertical scroll position `y` across non-empty
    positive item `heights`, clamping at the end of the last item when `y ≥ totalHeight`. -/
def locateItemOffset : List Nat → Nat → Nat × Nat
  | [], _ => (0, 0)
  | [h], y => (0, min y h)
  | h :: rest, y =>
    if y < h then (0, y)
    else
      let (idx, intra) := locateItemOffset rest (y - h)
      (idx + 1, intra)

/-! ## Core Correctness Theorems -/

/-- Zero-length prefix always has height `0`. -/
theorem prefixHeight_zero (heights : List Nat) :
    prefixHeight heights 0 = 0 := by
  cases heights <;> rfl

/-- Full prefix over `heights.length` equals `totalHeight heights`. -/
theorem prefixHeight_full_eq_sum (heights : List Nat) :
    prefixHeight heights heights.length = totalHeight heights := by
  induction heights with
  | nil => rfl
  | cons h hs ih =>
    simp [prefixHeight, totalHeight, ih]

/-- Exact reconstruction law: for any non-empty `heights` and scroll position `y`,
    `prefixHeight heights idx + intra = min y (totalHeight heights)`. -/
theorem locateItemOffset_reconstructs_clamped_y (heights : List Nat) (hne : heights ≠ []) :
    ∀ y,
      let (idx, intra) := locateItemOffset heights y
      prefixHeight heights idx + intra = min y (totalHeight heights) := by
  induction heights with
  | nil => exact False.elim (hne rfl)
  | cons h rest ih =>
    intro y
    cases rest with
    | nil =>
      simp [locateItemOffset, prefixHeight, totalHeight]
    | cons h2 tl =>
      simp only [locateItemOffset]
      by_cases hlt : y < h
      · simp only [hlt, ↓reduceIte, prefixHeight, Nat.zero_add]
        have htot : h ≤ totalHeight (h :: h2 :: tl) := by
          simp [totalHeight]
        omega
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (by simp) (y - h)
        rcases hloc : locateItemOffset (h2 :: tl) (y - h) with ⟨idx, intra⟩
        rw [hloc] at hrec
        dsimp at hrec ⊢
        simp only [prefixHeight]
        have htot : totalHeight (h :: h2 :: tl) = h + totalHeight (h2 :: tl) := rfl
        omega

/-- Strict sub-item bound: whenever `y < totalHeight heights` and every item has positive height,
    `locateItemOffset` lands strictly inside item `idx` (`intra < heights[idx]`). -/
theorem locateItemOffset_intra_lt_height (heights : List Nat) :
    ∀ y, y < totalHeight heights →
      let (idx, intra) := locateItemOffset heights y
      ∃ h, heights[idx]? = some h ∧ intra < h := by
  induction heights with
  | nil =>
    intro y hy
    simp [totalHeight] at hy
  | cons h rest ih =>
    intro y hy
    cases rest with
    | nil =>
      have hy' : y < h := by simpa [totalHeight] using hy
      simp only [locateItemOffset]
      refine ⟨h, rfl, ?_⟩
      omega
    | cons h2 tl =>
      simp only [locateItemOffset]
      by_cases hlt : y < h
      · simp only [hlt, ↓reduceIte]
        exact ⟨h, rfl, hlt⟩
      · simp only [hlt, ↓reduceIte]
        have htot : totalHeight (h :: h2 :: tl) = h + totalHeight (h2 :: tl) := rfl
        have hsub : y - h < totalHeight (h2 :: tl) := by omega
        have hrec := ih (y - h) hsub
        rcases hloc : locateItemOffset (h2 :: tl) (y - h) with ⟨idx, intra⟩
        rw [hloc] at hrec
        simpa using hrec

/-! ## Two-Sided Mutant Refutations (Live Bugs L4a & L4b) -/

/-- Bug L4a Mutant (`RelayDesktop/Main.lean:825`): estimates `maxScroll` using `count * 84`. -/
def mutantFixed84ScrollLimit (heights : List Nat) (viewportH : Nat) : Nat :=
  heights.length * 84 - viewportH

/-- Bug L4a Refutation: on a 3-message thread with two `360 px` photo/code bubbles (`[80, 360, 280]`,
    `total = 720`, `viewport = 200`), `RelayDesktop`'s `count * 84` caps `maxScroll` at `52 px`
    instead of `520 px` — leaving `468 px` of the thread unreachable! -/
theorem mutant_fixed84_underestimates_tall_thread :
    let hs := [80, 360, 280]
    mutantFixed84ScrollLimit hs 200 = 52 ∧
      (totalHeight hs - 200) = 520 := by
  decide

/-- Bug L4b Mutant (`RelayDesktop/Ui.lean:1480`): skips whole bubbles where `skipped + h ≤ y`
    without returning any sub-bubble `intraOffset` (`intra := 0`). -/
def mutantWholeBubbleSkip : List Nat → Nat → Nat × Nat
  | [], _ => (0, 0)
  | h :: rest, y =>
    if h ≤ y then
      let (idx, _) := mutantWholeBubbleSkip rest (y - h)
      (idx + 1, 0)
    else (0, 0)

/-- Bug L4b Refutation: scrolling to `y = 190` inside `[40, 320, 50]` loses `150 px` of sub-bubble
    scroll under `mutantWholeBubbleSkip` (`prefix + intra = 40 ≠ 190`), freezing a tall message,
    whereas `locateItemOffset` reconstructs `40 + 150 = 190` exactly. -/
theorem mutant_whole_item_skip_loses_intra_offset :
    let hs := [40, 320, 50]
    (let (i, r) := mutantWholeBubbleSkip hs 190; prefixHeight hs i + r) = 40 ∧
      (let (i, r) := locateItemOffset hs 190; prefixHeight hs i + r) = 190 := by
  decide

end LeanUI.Spec.FenwickHeightSpec
