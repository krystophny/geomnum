/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Global extension of a function that is smooth near a compact set

If `f` is `C^n` with finite `n` at every point of a compact set `K` in a finite-dimensional
space, there is a `C^n` function on the whole space that agrees with `f` near `K`
(`exists_contDiff_eq_near`). A theorem proved for globally smooth functions, with bounds on
`K` only, thus holds for functions that are smooth only near `K`.

Proof: `f` is `C^n` on an open `O ⊇ K`. Take a compact `L ⊂ O` with `K ⊂ int L` and a smooth
`χ` with `χ = 1` near `K` and `χ = 0` outside `L`. The product `χ f` is `C^n` on `O` and zero
on the open set `Lᶜ`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Geomnum

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_contDiff_eq_near {f : E → G} {K : Set E} (hK : IsCompact K) {n : ℕ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ g : E → G, ContDiff ℝ n g ∧ ∀ᶠ x in 𝓝ˢ K, g x = f x := by
  set O : Set E := {x | ContDiffAt ℝ n f x}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx =>
    ContDiffAt.eventually hx (by simp)
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hf
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤)
    hK.isClosed hKL
  have hχ : ContDiff ℝ n χ := (contMDiff_iff_contDiff.1 χ.contMDiff).of_le (by exact_mod_cast le_top)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ L
    · exact hχ.contDiffAt.smul (hLO hx)
    · have : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [hχ0 y hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [hχ1] with x hx
    rw [hx, one_smul]

end Geomnum
