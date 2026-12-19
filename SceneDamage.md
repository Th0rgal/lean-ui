# Human Spec Card for retained pixels

The proof uses the geometry definitions from lfglabs-dev/lean-ui at `41a11eb8546a02a1927a494a317f23b23d3c9e6a`.
The contract in `lean/LeanUI/Spec/SceneDamageSpec.lean` uses `Prim.bounds`,
`Prim.intersects` and `Rect.contains` from `lean/LeanUI/Defs.lean`.

* **Proved** by `LeanUI.Spec.SceneDamage.replay_eq_full`. At any sample, clear
  and replay intersecting draws inside damage and keep the last complete
  target outside. The result equals painting the new ordered list from clear
  when damage covers both replaced spans. The shared prefix and suffix may
  overlap the edits. Shading may depend on the accumulated pixel.
* **Positive trace** in `reorder_repaint`. Swapping two overlapping opaque
  draws changes the visible sample from 2 to 1. Removing both exposes clear.
* **Mutant-refuted** by `missed_reorder_mutant` and `stale_target_mutant`.
  Equal bounds and equal multisets do not justify skipping the swap.
  An older buffer also fails on unchanged pixels outside damage.
* **Unchecked** is the link from Vulkan recording to this model. Callers must
  establish coverage, exact target history, a fixed clear color, and stable
  pixel-local shading with conservative bounds. This includes clip resolution,
  atlas and image contents, shadow support, numeric packing and rasterization.
  The theorem assumes the old pixels are correct. It does not certify a
  damage detector, synchronization, shaders, drivers or presentation.
* **Outside scope** are structural commands as effects, group composition
  and backdrop blur. The modeled list consists of resolved local draws.
