/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.Birkhoff
import Geomnum.Dynamics.UniqueErgodicity
import Geomnum.Flows.Reversible

/-!
# Odd observables of reversible maps

A map `T` is reversible under an involution `ρ` if `T ∘ ρ ∘ T = ρ`, that is
`ρ T ρ = T⁻¹`. An observable `f` is odd if `f ∘ ρ = -f`.

* `Reversible.comp`: `ρ ∘ T` is a second involution that reverses `T`.
* `Reversible.sum_mirror`: for a bijection `T`, the sum of an odd `f` over `n` forward steps
  from `ρ z` is minus the sum over `n` backward steps from `z`.
* `integral_odd_eq_zero`: an odd function has zero mean for a `ρ`-invariant measure.
* `UniquelyErgodicOn.tendsto_average_odd`: on a compact uniquely ergodic set that `ρ` maps
  into itself, the averages of an odd continuous function tend to zero uniformly.
* `ae_tendsto_average_odd`: on an ergodic set `C` of finite measure with
  `ρ⁻¹(C) = C`, the averages of an odd integrable function tend to zero almost everywhere.
-/

open MeasureTheory Filter Topology TopologicalSpace

namespace Geomnum

/-- `T` is reversible under `ρ`: `T ∘ ρ ∘ T = ρ`. -/
def Reversible {X : Type*} (T ρ : X → X) : Prop := ∀ z, T (ρ (T z)) = ρ z

section Algebra

variable {X : Type*} {T ρ : X → X}

/-- `ρ ∘ T` is an involution. -/
lemma Reversible.involutive_comp (h : Reversible T ρ) (hρ : Function.Involutive ρ) :
    Function.Involutive (ρ ∘ T) := fun z => by
  simp only [Function.comp_apply]
  rw [h z, hρ z]

/-- `ρ ∘ T` reverses `T` as well. -/
lemma Reversible.comp (h : Reversible T ρ) : Reversible T (ρ ∘ T) := fun z => by
  simp only [Function.comp_apply]
  exact h (T z)

/-- A reversible map is bijective. -/
lemma Reversible.bijective (h : Reversible T ρ) (hρ : Function.Involutive ρ) :
    Function.Bijective T := by
  refine Function.bijective_iff_has_inverse.2 ⟨ρ ∘ T ∘ ρ, fun z => ?_, fun z => ?_⟩
  · simp only [Function.comp_apply]; rw [h z, hρ z]
  · simp only [Function.comp_apply]
    have := h (ρ z)
    rwa [hρ z] at this

/-- `T^n ∘ ρ ∘ T^n = ρ`. -/
lemma Reversible.iterate (h : Reversible T ρ) (n : ℕ) : Reversible T^[n] ρ := by
  induction n with
  | zero => intro z; rfl
  | succ n ih =>
    intro z
    rw [Function.iterate_succ_apply' T n z, Function.iterate_succ_apply T n, h, ih z]

/-- **Mirror identity.** The sum of an odd function over the orbit piece that starts at
`ρ (T^n z)` is minus the sum over the piece `T z, …, T^n z`. -/
theorem Reversible.birkhoffSum_mirror (h : Reversible T ρ) {f : X → ℝ}
    (hf : ∀ z, f (ρ z) = -f z) (n : ℕ) (z : X) :
    birkhoffSum T f n (ρ (T^[n] z)) = -birkhoffSum T f n (T z) := by
  have hk : ∀ k < n, f (T^[k] (ρ (T^[n] z))) = -f (T^[n - 1 - k] (T z)) := by
    intro k hk
    have e : T^[n] z = T^[k] (T^[n - k] z) := by
      rw [← Function.iterate_add_apply]; congr 2; omega
    have e' : T^[n - k] z = T^[n - 1 - k] (T z) := by
      rw [← Function.iterate_succ_apply]; congr 2; omega
    rw [e, h.iterate k, hf, e']
  simp only [birkhoffSum]
  rw [← Finset.sum_range_reflect (fun k => f (T^[k] (T z))), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk' => hk k (Finset.mem_range.1 hk')

/-- The mirror identity for a bijection: the forward sum from `ρ z` is minus the backward sum
from `z`. -/
theorem Reversible.sum_mirror {T : X ≃ X} (h : Reversible T ρ) {f : X → ℝ}
    (hf : ∀ z, f (ρ z) = -f z) (n : ℕ) (z : X) :
    birkhoffSum T f n (ρ z) = -birkhoffSum T.symm f n z := by
  have hit : ∀ k, (⇑T)^[k] (ρ z) = ρ ((⇑T.symm)^[k] z) := by
    intro k
    have := h.iterate k ((⇑T.symm)^[k] z)
    have e : (⇑T)^[k] ((⇑T.symm)^[k] z) = z :=
      Function.LeftInverse.iterate (fun y => T.apply_symm_apply y) k z
    rwa [e] at this
  simp only [birkhoffSum, hit, hf, Finset.sum_neg_distrib]

end Algebra

section Measure

variable {X : Type*} [MeasurableSpace X] {T ρ : X → X} {μ : Measure X}

/-- A measurable involution as an equivalence. -/
def involutionEquiv (hρ : Function.Involutive ρ) (hm : Measurable ρ) : X ≃ᵐ X where
  toEquiv := hρ.toPerm ρ
  measurable_toFun := hm
  measurable_invFun := hm

/-- An odd function has zero integral for a measure preserved by the involution. -/
theorem integral_odd_eq_zero (hρ : Function.Involutive ρ) (hm : MeasurePreserving ρ μ μ)
    {f : X → ℝ} (hf : ∀ z, f (ρ z) = -f z) : ∫ z, f z ∂μ = 0 := by
  simpa using setIntegral_odd_eq_zero (ρ := involutionEquiv hρ hm.measurable) (S := Set.univ)
    hm Set.preimage_univ hf

/-- The image under `ρ` of a `T`-invariant measure is `T`-invariant. -/
theorem Reversible.measurePreserving_map (h : Reversible T ρ) (hρ : Measurable ρ)
    (hT : MeasurePreserving T μ μ) : MeasurePreserving T (μ.map ρ) (μ.map ρ) := by
  refine ⟨hT.measurable, ?_⟩
  rw [Measure.map_map hT.measurable hρ]
  conv_lhs => rw [← hT.map_eq]
  rw [Measure.map_map (hT.measurable.comp hρ) hT.measurable]
  congr 1
  funext z
  exact h z

/-- The unique invariant probability measure on a set that `ρ` maps into itself is
`ρ`-invariant. -/
theorem UniquelyErgodicOn.measurePreserving_rho {K : Set X} (hK : UniquelyErgodicOn T K μ)
    (h : Reversible T ρ) (hρ : Measurable ρ) (hKm : MeasurableSet K) (hρK : Set.MapsTo ρ K K) :
    MeasurePreserving ρ μ μ := by
  have := hK.isProbabilityMeasure
  refine ⟨hρ, hK.unique _ ((Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 this) ?_
    (h.measurePreserving_map hρ hK.measurePreserving)⟩
  rw [Measure.map_apply hρ hKm.compl]
  exact measure_mono_null (by intro z hz hzK; exact hz (hρK hzK)) hK.measure_compl

/-- **Vanishing averages, uniquely ergodic case.** On a compact invariant set `K` that carries
a single invariant probability measure and that `ρ` maps into itself, the averages of an odd
continuous function tend to zero uniformly. -/
theorem UniquelyErgodicOn.tendsto_average_odd [TopologicalSpace X] [MetrizableSpace X]
    [BorelSpace X] {K : Set X} (hK : UniquelyErgodicOn T K μ) (hKc : IsCompact K)
    (hT : ContinuousOn T K) (hTK : Set.MapsTo T K K) (h : Reversible T ρ)
    (hρ : Function.Involutive ρ) (hρm : Measurable ρ) (hρK : Set.MapsTo ρ K K) {f : X → ℝ}
    (hf : ∀ z, f (ρ z) = -f z) (hfc : ContinuousOn f K) :
    TendstoUniformlyOn (fun n z => birkhoffAverage ℝ T f n z) (fun _ => 0) atTop K := by
  have h1 := hK.tendstoUniformlyOn_birkhoffAverage hKc hT hTK hfc
  rwa [integral_odd_eq_zero hρ (hK.measurePreserving_rho h hρm hKc.measurableSet hρK) hf] at h1

/-- **Vanishing averages, ergodic case.** Let `T` be ergodic for the restriction of `μ` to a set
`C` of finite measure with `ρ⁻¹(C) = C`. The averages of an odd integrable function tend to
zero almost everywhere on `C`. -/
theorem ae_tendsto_average_odd (hρ : Function.Involutive ρ) (hm : MeasurePreserving ρ μ μ)
    {C : Set X} (hCfin : μ C ≠ ⊤) (hCρ : ρ ⁻¹' C = C)
    (hT : Ergodic T (μ.restrict C)) {f : X → ℝ} (hf : ∀ z, f (ρ z) = -f z)
    (hfi : IntegrableOn f C μ) :
    ∀ᵐ z ∂μ.restrict C, Tendsto (fun n => birkhoffAverage ℝ T f n z) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using hCfin.lt_top⟩
  have h1 := hT.tendsto_birkhoffAverage hfi
  rwa [setIntegral_odd_eq_zero (ρ := involutionEquiv hρ hm.measurable) hm hCρ hf,
    mul_zero] at h1

end Measure

end Geomnum
