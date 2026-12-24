/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Time-reversible vector fields

Hairer, Lubich and Wanner, *Geometric Numerical Integration*, Section V.1. A vector field `f`
is reversible under a linear map `ρ` if `f (ρ x) = -ρ (f x)`.

* `reverse_solution`: `t ↦ ρ (z (-t))` solves `ẏ = f(y)` when `z` does.
* `eqOn_of_locallyLipschitz`: uniqueness for a field that is locally Lipschitz on a set.
* `reverse_eqOn`: the orbit from `ρ (z 0)` is `t ↦ ρ (z (-t))`. So a flow obeys
  `φ_t ∘ ρ = ρ ∘ φ_{-t}`, and an orbit through a fixed point of `ρ` is symmetric.
* `integral_odd_symmetric_orbit`: the time average of an odd observable over a symmetric orbit
  vanishes.
* `setIntegral_odd_eq_zero`: the average of an odd observable over an invariant set vanishes for
  every measure that `ρ` preserves.
-/

open Set MeasureTheory
open scoped NNReal

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f (ρ x) = -ρ (f x)` on `U`. -/
def ReversibleOn (ρ : E →L[ℝ] E) (f : E → E) (U : Set E) : Prop :=
  ∀ x ∈ U, f (ρ x) = -ρ (f x)

theorem reverse_solution {ρ : E →L[ℝ] E} {f : E → E} {U : Set E} (hf : ReversibleOn ρ f U)
    {z : ℝ → E} {t : ℝ} (hU : z (-t) ∈ U) (hz : HasDerivAt z (f (z (-t))) (-t)) :
    HasDerivAt (fun s => ρ (z (-s))) (f (ρ (z (-t)))) t := by
  have h := HasDerivAt.scomp t hz (hasDerivAt_neg t)
  have h' := ρ.hasFDerivAt.comp_hasDerivAt t h
  refine HasDerivAt.congr_deriv h' ?_
  rw [hf _ hU, neg_smul, one_smul, map_neg]

/-- Two solutions that stay in a set where `f` is locally Lipschitz and agree at one time agree on
the whole interval. -/
theorem eqOn_of_locallyLipschitz {f : E → E} {U : Set E} (hf : LocallyLipschitzOn U f)
    {y z : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t ∧ y t ∈ U)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (f (z t)) t ∧ z t ∈ U) (h0 : y t₀ = z t₀) :
    EqOn y z (Ioo a b) := by
  intro t ht
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min ht.1 ht₀.1)
  obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt ht.2 ht₀.2)
  have hsub : Icc c d ⊆ Ioo a b := fun s hs => ⟨hc1.trans_le hs.1, hs.2.trans_lt hd2⟩
  have cy : ContinuousOn y (Icc c d) := fun s hs =>
    (hy s (hsub hs)).1.continuousAt.continuousWithinAt
  have cz : ContinuousOn z (Icc c d) := fun s hs =>
    (hz s (hsub hs)).1.continuousAt.continuousWithinAt
  set S : Set E := y '' Icc c d ∪ z '' Icc c d with hS
  have hSc : IsCompact S := (isCompact_Icc.image_of_continuousOn cy).union
    (isCompact_Icc.image_of_continuousOn cz)
  have hSU : S ⊆ U := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [(hy s (hsub hs)).2, (hz s (hsub hs)).2]
  obtain ⟨K, hK⟩ := (hf.mono hSU).exists_lipschitzOnWith_of_compact hSc
  have hsub' : Ioo c d ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => S) (fun _ _ => hK)
    ⟨(hc2.trans_le (min_le_right _ _)), (le_max_right _ _).trans_lt hd1⟩
    (fun s hs => ⟨(hy s (hsub' hs)).1, Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩)
    (fun s hs => ⟨(hz s (hsub' hs)).1, Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩) h0
    ⟨(hc2.trans_le (min_le_left _ _)), (le_max_left _ _).trans_lt hd1⟩

/-- The solution `w` from `ρ (z 0)` is `t ↦ ρ (z (-t))`. For a flow, `φ_t ∘ ρ = ρ ∘ φ_{-t}`. -/
theorem reverse_eqOn {ρ : E →L[ℝ] E} {f : E → E} {U : Set E} (hf : ReversibleOn ρ f U)
    (hL : LocallyLipschitzOn U f) (hρ : MapsTo ρ U U) {z w : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hz : ∀ t ∈ Ioo (-T) T, HasDerivAt z (f (z t)) t ∧ z t ∈ U)
    (hw : ∀ t ∈ Ioo (-T) T, HasDerivAt w (f (w t)) t ∧ w t ∈ U) (h0 : w 0 = ρ (z 0)) :
    EqOn w (fun t => ρ (z (-t))) (Ioo (-T) T) := by
  have hneg : ∀ t ∈ Ioo (-T) T, -t ∈ Ioo (-T) T := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact eqOn_of_locallyLipschitz hL (t₀ := 0) ⟨by linarith, hT⟩ hw
    (fun t ht => ⟨reverse_solution hf (hz _ (hneg t ht)).2 (hz _ (hneg t ht)).1,
      hρ (hz _ (hneg t ht)).2⟩) (by simpa using h0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The time integral of an odd observable over a symmetric orbit vanishes. -/
theorem integral_odd_symmetric_orbit {ρ : E → E} {z : ℝ → E} {g : E → ℝ} {T : ℝ}
    (hz : ∀ t ∈ uIcc (-T) T, z (-t) = ρ (z t)) (hg : ∀ x, g (ρ x) = -g x) :
    ∫ t in (-T)..T, g (z t) = 0 := by
  have h1 : ∫ t in (-T)..T, g (z (-t)) = ∫ t in (-T)..T, g (z t) := by
    simpa using intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => g (z t))
  have h2 : ∫ t in (-T)..T, g (z (-t)) = -∫ t in (-T)..T, g (z t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht => by
      show g (z (-t)) = -g (z t)
      rw [hz t ht, hg]
  linarith

/-- The integral of an odd observable over a `ρ`-invariant set vanishes for every measure that the
involution `ρ` preserves. -/
theorem setIntegral_odd_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X ≃ᵐ X}
    (hρ : MeasurePreserving ρ μ μ) {S : Set X} (hS : ρ ⁻¹' S = S) {g : X → ℝ}
    (hg : ∀ x, g (ρ x) = -g x) : ∫ x in S, g x ∂μ = 0 := by
  have h := hρ.setIntegral_preimage_emb ρ.measurableEmbedding g S
  rw [hS] at h
  simp only [hg, integral_neg] at h
  linarith

end Geomnum
