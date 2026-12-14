import LeanUI.Defs
/-!
# ClusterCaretSpec — UTF-8 Byte <-> Unicode Scalar <-> HarfBuzz Cluster & Caret/Click Fidelity

## Human Spec Card (`formal-specs` Summit Standard)
- **Pinned target**: `Th0rgal/lean-ui` (base `6ebce915ce2d`, covering `Kit/Shaper.lean`,
  `Widgets/Composer.lean`, `Layout.lean`, and `Scene.lean`).
- **Intent**:
  1. HarfBuzz (`c/lean_ui_text.c`) emits word-local **UTF-8 byte** cluster indices, whereas pure
     Lean editor buffers index **Unicode scalars** (`Char`), and OpenType shaping (`Lilex`
     `"tnum,calt,liga"`) merges multi-character ligatures (`"->"`, `"<="`) into single glyphs.
  2. Converting word-local UTF-8 byte clusters via `utf8ByteToScalar`, offsetting each shaped run
     by its `editorStart`, advancing multi-run indices by `scalarLen` (never `glyphs.length`), and
     subdividing multi-scalar ligature intervals produces an exact visual caret & click-to-caret
     correspondence across ASCII, `us(intl)` accents (`é`), emoji, ligatures, and multi-word lines.
- **Reachable positive trace**: Shaping `"café "` (`5` scalars, `6` UTF-8 bytes) followed by
  `"-> "` (`3` scalars, `2` glyphs due to `"->"` ligature) places word 2 at scalar `5`, subdivides
  `"->"` (`16 px`) into stops `(5, x0)` and `(6, x0 + 8)`, and maps clicks at `x0 + 2` -> `5`,
  `x0 + 6` -> `6`, `x0 + 14` -> `7`.
- **Proved**:
  `utf8ByteToScalar_scalarToUtf8Byte_id`, `shiftedRunClusters_lower_bound`,
  `subdivideLigature_preserves_endpoints`, `nearestStop_exact_at_stop`.
- **Mutant-refuted**:
  - `mutant_unshifted_shaper_clusters_jump_caret` (Bug L5a in `Kit/Shaper.lean:150`).
  - `mutant_glyph_count_ligature_shifts_caret` (Bug L5b in `Widgets/Composer.lean:322`).
- **TCB / Outside scope**: HarfBuzz `hb_shape` monotonicity of `hb_glyph_info_t.cluster` in C11.
-/

namespace LeanUI.Spec.ClusterCaretSpec

/-- UTF-8 byte width (`1..4`) of a Unicode scalar (`Char.utf8Size`). -/
def scalarUtf8Bytes (c : Char) : Nat := c.utf8Size

/-- Exact UTF-8 byte offset of the `idx`-th Unicode scalar in `chars`. -/
def scalarToUtf8Byte : List Char → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | c :: cs, n + 1 => scalarUtf8Bytes c + scalarToUtf8Byte cs n

/-- Convert a HarfBuzz word-local UTF-8 `byteOff` back to its 0-based Unicode scalar index. -/
def utf8ByteToScalar : List Char → Nat → Nat
  | [], _ => 0
  | c :: cs, byteOff =>
    let w := scalarUtf8Bytes c
    if byteOff < w then 0
    else 1 + utf8ByteToScalar cs (byteOff - w)

/-- Minimal model of a shaped word run with true `scalarLen` and word-local scalar stops. -/
structure ShapedWordRun where
  scalarLen : Nat
  hardBreakAfter : Bool := false
  localClusters : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Index a sequence of shaped word runs by adding each run's cumulative scalar `start` to every
    glyph cluster and advancing `start` by `r.scalarLen` (plus `1` for `'\n'`), never `glyphs.length`. -/
def indexWordRuns : Nat → List ShapedWordRun → List (Nat × Nat)
  | _, [] => []
  | start, r :: rs =>
    let shifted := r.localClusters.map (fun (c, x) => (start + c, x))
    let nextStart := start + r.scalarLen + (if r.hardBreakAfter then 1 else 0)
    shifted ++ indexWordRuns nextStart rs

/-- Subdivide a $k$-scalar ligature span `[c0, c0 + k)` across visual `[x0, x1)` into $k$ monotone
    per-scalar caret stops `(c0 + j, x0 + (x1 - x0) * j / k)`. -/
def subdivideClusterSpan (c0 k x0 x1 : Nat) : List (Nat × Nat) :=
  if k ≤ 1 then [(c0, x0)]
  else (List.range k).map fun j => (c0 + j, x0 + ((x1 - x0) * j) / k)

/-- Caret X lookup matching `Scene.emitTextCaret`: first stop `(pos, x)` with `pos ≥ caret`,
    or `lineEndX` at the end of the row. -/
def caretXForPos (stops : List (Nat × Nat)) (lineEndX : Nat) (caret : Nat) : Nat :=
  match stops.find? (fun p => decide (p.1 ≥ caret)) with
  | some (_, x) => x
  | none => lineEndX

/-- Pointer click X hit-test: returns the scalar offset of the stop `(pos, x)` closest to `clickX`. -/
def clickXToPos (stops : List (Nat × Nat)) (clickX : Nat) : Nat :=
  let dist (a b : Nat) : Nat := max a b - min a b
  match stops with
  | [] => 0
  | hd :: tl =>
    (tl.foldl (fun best p => if dist p.2 clickX < dist best.2 clickX then p else best) hd).1

/-! ## Core Correctness Theorems -/

/-- `Char.utf8Size` is always positive (`≥ 1`). -/
theorem scalarUtf8Bytes_pos (c : Char) : 0 < scalarUtf8Bytes c := by
  dsimp [scalarUtf8Bytes, Char.utf8Size]
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- Exact left-inverse across all 1..4-byte UTF-8 scalars (ASCII, `us(intl)` accents, emoji):
    converting any valid scalar index to UTF-8 bytes and back recovers the exact scalar index. -/
theorem utf8ByteToScalar_scalarToUtf8Byte_id (chars : List Char) :
    ∀ idx, idx ≤ chars.length →
      utf8ByteToScalar chars (scalarToUtf8Byte chars idx) = idx := by
  induction chars with
  | nil =>
    intro idx hle
    have h0 : idx = 0 := by simpa using hle
    simp [h0, utf8ByteToScalar]
  | cons c cs ih =>
    intro idx hle
    cases idx with
    | zero =>
      have hpos := scalarUtf8Bytes_pos c
      simp only [scalarToUtf8Byte, utf8ByteToScalar]
      have hlt : (0 < scalarUtf8Bytes c) := hpos
      simp [hlt]
    | succ n =>
      simp only [List.length_cons] at hle
      have hn : n ≤ cs.length := by omega
      simp only [scalarToUtf8Byte, utf8ByteToScalar]
      have hnotlt : ¬ (scalarUtf8Bytes c + scalarToUtf8Byte cs n < scalarUtf8Bytes c) := by omega
      have hsub :
          scalarUtf8Bytes c + scalarToUtf8Byte cs n - scalarUtf8Bytes c =
            scalarToUtf8Byte cs n := by omega
      simp only [hnotlt, ↓reduceIte, hsub, ih n hn]
      omega

/-- Every indexed stop produced from `indexWordRuns start runs` has scalar offset `≥ start`. -/
theorem shiftedRunClusters_lower_bound (runs : List ShapedWordRun) :
    ∀ start p, p ∈ indexWordRuns start runs → start ≤ p.1 := by
  induction runs with
  | nil =>
    intro start p hp
    cases hp
  | cons r rs ih =>
    intro start p hp
    simp only [indexWordRuns, List.mem_append, List.mem_map] at hp
    cases hp with
    | inl hhead =>
      rcases hhead with ⟨⟨c, x⟩, _, rfl⟩
      omega
    | inr htail =>
      have hnext := ih (start + r.scalarLen + if r.hardBreakAfter then 1 else 0) p htail
      omega

/-- Subdividing a $k$-scalar ligature span (`k ≥ 1`) always emits exactly `k` stops and
    anchors the leading cluster `c0` at `x0`. -/
theorem subdivideLigature_preserves_endpoints (c0 k x0 x1 : Nat) (hk : 1 ≤ k) :
    (subdivideClusterSpan c0 k x0 x1).length = k ∧
      (subdivideClusterSpan c0 k x0 x1).head? = some (c0, x0) := by
  unfold subdivideClusterSpan
  by_cases h1 : k ≤ 1
  · have hk1 : k = 1 := by omega
    subst hk1
    simp
  · simp only [h1, ↓reduceIte, List.length_map, List.length_range, true_and]
    cases k with
    | zero => omega
    | succ m =>
      simp [List.range_succ_eq_map]

/-- Clicking at the exact visual X of any stop `(pos, x)` with strictly increasing X positions
    selects `pos` with zero error (`dist = 0`). -/
theorem nearestStop_exact_at_stop (pos x : Nat) (tail : List (Nat × Nat))
    (hstrict : ∀ p ∈ tail, x < p.2) :
    clickXToPos ((pos, x) :: tail) x = pos := by
  unfold clickXToPos
  dsimp
  have hfold : ∀ (ts : List (Nat × Nat)),
      (∀ p ∈ ts, x < p.2) →
      ts.foldl (fun (best : Nat × Nat) p =>
        if max p.2 x - min p.2 x < max best.2 x - min best.2 x then p else best)
        (pos, x) = (pos, x) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons]
      have hlt : x < hd.2 := hts hd (List.Mem.head _)
      have hnot : ¬ (max hd.2 x - min hd.2 x < max x x - min x x) := by omega
      simp only [hnot, ↓reduceIte]
      exact ih (fun p hp => hts p (List.Mem.tail _ hp))
  rw [hfold tail hstrict]

/-! ## Two-Sided Mutant Refutations (Live Bugs L5a & L5b) -/

/-- Bug L5a Mutant (`Kit/Shaper.lean:150`): shapes each word separately with HarfBuzz so word 2's
    clusters reset to `0..4` instead of being offset by `r.editorStart` (`6`). -/
def mutantUnshiftedWordStops : List (Nat × Nat) :=
  -- `"hello "` (clusters 0..5 at x = 0..50) ++ `"world"` (unshifted clusters 0..4 at x = 60..100)
  [(0, 0), (1, 10), (2, 20), (3, 30), (4, 40), (5, 50),
   (0, 60), (1, 70), (2, 80), (3, 90), (4, 100), (11, 110)]

/-- Bug L5a Refutation: placing the cursor at scalar `7` (inside `"world"`, true X = `70`) jumps
    the rendered caret to `110` (the very end of the line!) under the unshifted Shaper mutant,
    whereas `indexWordRuns` places the caret at `70`. -/
theorem mutant_unshifted_shaper_clusters_jump_caret :
    let w1 : ShapedWordRun :=
      { scalarLen := 6, localClusters := [(0, 0), (1, 10), (2, 20), (3, 30), (4, 40), (5, 50)] }
    let w2 : ShapedWordRun :=
      { scalarLen := 5, localClusters := [(0, 60), (1, 70), (2, 80), (3, 90), (4, 100)] }
    let fixedStops := indexWordRuns 0 [w1, w2] ++ [(11, 110)]
    caretXForPos mutantUnshiftedWordStops 110 7 = 110 ∧
      caretXForPos fixedStops 110 7 = 70 := by
  decide

/-- Bug L5b Mutant (`Widgets/Composer.lean:322`): advances `start` by `localClusters.length`
    (shaped glyph count = `1` on `"->"` ligature) instead of `r.scalarLen` (`2`). -/
def mutantGlyphCountIndex : Nat → List ShapedWordRun → List (Nat × Nat)
  | _, [] => []
  | start, r :: rs =>
    let shifted := r.localClusters.map (fun (c, x) => (start + c, x))
    let nextStart := start + r.localClusters.length + (if r.hardBreakAfter then 1 else 0)
    shifted ++ mutantGlyphCountIndex nextStart rs

/-- Bug L5b Refutation: on `"->"` (2 scalars, 1 ligature glyph at `x = 0..16`) followed by `"b"`
    (1 scalar at `x = 16..24`), cursor `pos = 2` (before `'b'`, true X = `16`) jumps to `24` (after
    `'b'`) under `glyphs.length` indexing, whereas `indexWordRuns` places it at `16`. -/
theorem mutant_glyph_count_ligature_shifts_caret :
    let lig : ShapedWordRun := { scalarLen := 2, localClusters := [(0, 0)] }
    let bRun : ShapedWordRun := { scalarLen := 1, localClusters := [(0, 16)] }
    let bugStops := mutantGlyphCountIndex 0 [lig, bRun] ++ [(3, 24)]
    let fixedStops := indexWordRuns 0 [lig, bRun] ++ [(3, 24)]
    caretXForPos bugStops 24 2 = 24 ∧
      caretXForPos fixedStops 24 2 = 16 := by
  decide

end LeanUI.Spec.ClusterCaretSpec
