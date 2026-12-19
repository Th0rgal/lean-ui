import LeanUI.VulkanPipeline

namespace LeanUI.RetainedTests
open LeanUI.Vk

private def fresh : IO VkOffscreenReadback := do
  match ← createOffscreenReadback with
  | .error msg => throw (IO.userError msg)
  | .ok ctx => pure ctx

def run : IO Unit := do
  for scale in [120,192] do
    let px (n : Nat) := n * scale / 120
    let w := px 200
    let h := px 120
    let r : Rect := ⟨px 20, px 15, px 30, px 35⟩
    let q (c : Color) : Prim := .quad r c 4 0 0
    let a := q 0xFFA030FF
    let b := q 0x3060FF80
    let shadow := Prim.shadow ⟨px 125, px 60, px 30, px 25⟩ 0x00000080 6 10
    let close := Prim.shadow r 0x00000080 5 8
    let clip := Prim.clipPushRounded r (4,4,4,4)
    let mask := Prim.mask 0 ⟨0,0,8,8⟩ r 0xFFFFFFFF
    let im := Prim.image 0 ⟨0,0,0,0⟩ r 0 1
    let cases : Array Scene := #[#[shadow,a,b], #[shadow,b,a], #[shadow,a], #[shadow,b],
      #[shadow], #[shadow,close], #[shadow,a,close], #[shadow,b,close], #[shadow,clip,a,.clipPop],
      #[shadow,clip,b,.clipPop], #[a,.backdropBlur 3], #[b,.backdropBlur 3], #[.layerPush 128,b,.layerPop],
      #[mask], #[mask,b], #[mask,a], #[im], #[im,b], #[a,b], #[b], #[]]
    let full ← IO.mkRef (← fresh)
    let test ← try IO.mkRef (← fresh) catch e =>
      destroyOffscreenReadback (← full.get)
      throw e
    try
      for i in [:cases.size] do
        let scene := cases[i]?.getD #[]
        let bits := ByteArray.mk (Array.replicate 256 (if i < 14 then 255 else 64))
        let atlas : Text.GlyphAtlasCache := { pages := #[{atlas := {width := 8,height := 8}, rgba := bits}]
                                              generation := if i < 15 then 1 else 2
                                              gpuDirtyRects := if i == 14 then #[(0, ⟨0,0,8,8⟩)] else #[] }
        let imgs : ImageStore := if i == 16 || i == 17 then
          #[{width := 8, height := 8, generation := i, rgba := ByteArray.mk (Array.replicate 256 (if i == 16 then 23 else 255))}] else #[]
        let clear := if i < 19 then 0x556677FF else 0
        let (next, res) ← renderOffscreenInstanced (← full.get) w h clear atlas scene false imgs
        full.set next
        let .ok expected := res | throw (IO.userError "reference failed")
        let (nextT, out) ← renderOffscreenInstanced (← test.get) w h clear atlas scene false imgs true
        test.set nextT
        let .ok actual := out | throw (IO.userError "retained failed")
        unless actual == expected && actual.size == w*h*4 do throw (IO.userError s!"mismatch {scale} {i}")
      -- Reject a short resized upload without consuming the caller's context.
      let .error _ ← renderOffscreenPresent (← test.get) (w+8) (h+8) ByteArray.empty
        | throw (IO.userError "short CPU upload was accepted")
      -- Switching to CPU pixels invalidates the previously retained scene.
      let noise := ByteArray.mk (Array.replicate (w*h*4) 127)
      let .ok (overwritten, _) ← renderOffscreenPresent (← test.get) w h noise
        | throw (IO.userError "external write failed")
      test.set overwritten
      unless overwritten.pipe.previous.isNone do throw (IO.userError "stale retained scene")
      for (rw, rh) in [(w,h), (w+8,h+8), (w,h)] do
        let (refNext, refPixels) ← renderOffscreenInstanced (← full.get) rw rh 0 { generation := 2 } #[a]
        full.set refNext
        let (testNext, testPixels) ← renderOffscreenInstanced (← test.get) rw rh 0 { generation := 2 } #[a] (reuse := true)
        test.set testNext
        let .ok expected := refPixels | throw (IO.userError "resize reference failed")
        let .ok actual := testPixels | throw (IO.userError "resize candidate failed")
        unless actual == expected do throw (IO.userError s!"target mismatch {rw} {rh}")
    finally
      destroyOffscreenReadback (← test.get)
      destroyOffscreenReadback (← full.get)
    IO.println s!"scale120={scale} work_units={cases.size + 3} error_count=0"

end LeanUI.RetainedTests
