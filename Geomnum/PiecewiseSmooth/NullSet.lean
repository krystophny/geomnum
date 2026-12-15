/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Orbits through a set of codimension two form a null set

Let `Φ(t, y)` be a differentiable flow on a finite-dimensional space `E` and `V = p + S` an
affine subspace of codimension at least two, such as an edge or vertex of a mesh times the
remaining phase-space directions, or the points of a face where a field is tangential to
it. The points `Φ(t, y)` with `y ∈ V` and `t ∈ ℝ`, that is all points whose orbit meets
`V`, form a set of Haar measure zero (`flowOut_null`).

Proof: pick `ν ∉ S` and a functional `ℓ` with `ℓ = 0` on `S` and `ℓ ν = 1`. The map
`Ψ(w) = Φ(ℓ w, p + w - (ℓ w) ν)` is differentiable and sends the proper subspace
`S ⊔ ℝν`, a null set, onto the flow-out of `V`.
-/

open MeasureTheory Module

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Flow-out of a codimension-two affine subspace is null.** -/
theorem flowOut_null {Φ : ℝ × E → E} (hΦ : Differentiable ℝ Φ) (p : E) (S : Submodule ℝ E)
    (hS : finrank ℝ S + 2 ≤ finrank ℝ E) :
    μ {z | ∃ t : ℝ, ∃ s ∈ S, z = Φ (t, p + s)} = 0 := by
  have hlt : S < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have : finrank ℝ S = finrank ℝ E := by rw [h, finrank_top]
    omega
  obtain ⟨ν, -, hν⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨f, hfν, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hν inferInstance
  set g : E →ₗ[ℝ] ℝ := (f ν)⁻¹ • f
  have hgν : g ν = 1 := by simp [g, hfν]
  have hgS : ∀ s ∈ S, g s = 0 := fun s hs => by
    have : f s ∈ S.map f := Submodule.mem_map_of_mem hs
    rw [hfS, Submodule.mem_bot] at this
    simp [g, this]
  set ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
  set T : Submodule ℝ E := S ⊔ Submodule.span ℝ {ν}
  have hT : T ≠ ⊤ := by
    intro h
    have h1 : finrank ℝ T ≤ finrank ℝ S + finrank ℝ (Submodule.span ℝ {ν}) :=
      Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span ℝ {ν})
    have h2 : finrank ℝ (Submodule.span ℝ {ν}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({ν} : Set E)
    have : finrank ℝ T = finrank ℝ E := by rw [h, finrank_top]
    omega
  set Ψ : E → E := fun w => Φ (ℓ w, p + w - ℓ w • ν)
  have hΨ : Differentiable ℝ Ψ := by
    have hin : Differentiable ℝ (fun w : E => (ℓ w, p + w - ℓ w • ν)) :=
      (ℓ.differentiable).prodMk (by
        have := (differentiable_const p).add (differentiable_id.sub (ℓ.differentiable.smul_const ν))
        convert this using 1
        funext w
        simp [add_sub_assoc])
    exact hΦ.comp hin
  have hnull : μ (T : Set E) = 0 := Measure.addHaar_submodule μ T hT
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hΨ.differentiableOn hnull)
  rintro z ⟨t, s, hs, rfl⟩
  refine ⟨s + t • ν, Submodule.add_mem _ (Submodule.mem_sup_left hs)
    (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self ν))), ?_⟩
  have hℓ : ℓ (s + t • ν) = t := by
    simp [ℓ, hgS s hs, hgν]
  simp only [Ψ, hℓ]
  congr 2
  abel

/-- The orbits through countably many affine subspaces of codimension at least two, for
countably many differentiable flows, form a null set. -/
theorem flowOut_null_iUnion {κ : Type*} [Countable κ] {Φ : κ → ℝ × E → E}
    (hΦ : ∀ k, Differentiable ℝ (Φ k)) (p : κ → E) (S : κ → Submodule ℝ E)
    (hS : ∀ k, finrank ℝ (S k) + 2 ≤ finrank ℝ E) :
    μ (⋃ k, {z | ∃ t : ℝ, ∃ s ∈ S k, z = Φ k (t, p k + s)}) = 0 :=
  measure_iUnion_null fun k => flowOut_null μ (hΦ k) (p k) (S k) (hS k)

end Geomnum
