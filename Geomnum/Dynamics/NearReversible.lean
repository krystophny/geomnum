/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.Cohomological
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averages of nearly odd observables

An observable `f` that is odd under an involution `ρ` has zero mean for every `ρ`-invariant
measure. If oddness and invariance hold up to small defects, so does the zero mean.

* `abs_integral_le_of_near_odd`: `|f ∘ ρ + f| ≤ ε` and `|∫ f ∘ ρ - ∫ f| ≤ η` for a probability
  measure give `|∫ f| ≤ (ε + η)/2`.
* `abs_torusMean_le_of_near_odd`: `|g(a - y) + g(y)| ≤ ε` on the torus gives `|⟨g⟩| ≤ ε/2`.
* `abs_sum_le_of_near_quasiperiodic`: if a sequence `u_j` stays within `η` of `g(y + j ω)` with
  `ω` Diophantine and `g` as before, then `|∑_{j<N} u_j| ≤ N (η + ε/2) + 2 M K / γ`.
-/

open MeasureTheory

namespace Geomnum

/-- The mean of a nearly odd function for a nearly invariant probability measure. -/
theorem abs_integral_le_of_near_odd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ρ : X → X} {f : X → ℝ} {ε η : ℝ} (hf : Integrable f μ)
    (hfρ : Integrable (fun z => f (ρ z)) μ) (hodd : ∀ᵐ z ∂μ, |f (ρ z) + f z| ≤ ε)
    (hinv : |∫ z, f (ρ z) ∂μ - ∫ z, f z ∂μ| ≤ η) : |∫ z, f z ∂μ| ≤ (ε + η) / 2 := by
  have h1 : |∫ z, (f (ρ z) + f z) ∂μ| ≤ ε := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => f (ρ z) + f z) hodd
  rw [integral_add hfρ hf] at h1
  have g1 := abs_le.1 h1; have g2 := abs_le.1 hinv
  exact abs_le.2 ⟨by linarith [g1.1, g2.2], by linarith [g1.2, g2.1]⟩

variable {ι : Type*} [Fintype ι] {ω : UnitAddTorus ι} {γ ν : ℝ}

/-- The mean of a function on the torus that is nearly odd under a point reflection. -/
theorem abs_torusMean_le_of_near_odd {g : UnitAddTorus ι → ℝ} {ε : ℝ} (hg : Continuous g)
    (a : UnitAddTorus ι) (hodd : ∀ y, |g (a - y) + g y| ≤ ε) : |torusMean g| ≤ ε / 2 := by
  have hint : ∀ {k : UnitAddTorus ι → ℝ}, Continuous k → Integrable k
      (Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := fun hk =>
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant := inferInstance
  have h := abs_integral_le_of_near_odd (ρ := fun y => a - y) (η := 0) (hint hg)
    (hint (hg.comp (continuous_const.sub continuous_id))) (Filter.Eventually.of_forall hodd)
    (by rw [integral_sub_left_eq_self g _ a, sub_self, abs_zero])
  rwa [add_zero] at h

variable [DecidableEq ι]

/-- Sums along a sequence that shadows a quasi-periodic one. -/
theorem abs_sum_le_of_near_quasiperiodic (hω : Diophantine ω γ ν) {n : ℕ}
    (hn : ν + Fintype.card ι < n) {g : UnitAddTorus ι → ℝ} (hgc : Continuous g)
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M)
    {ε η : ℝ} (a : UnitAddTorus ι) (hodd : ∀ y, |g (a - y) + g y| ≤ ε) {u : ℕ → ℝ} {N : ℕ}
    {y : UnitAddTorus ι} (hu : ∀ j < N, |u j - g ((· + ω)^[j] y)| ≤ η) :
    |∑ j ∈ Finset.range N, u j| ≤ N * (η + ε / 2) + 2 * (M / γ * cohomologicalConst ι n ν) := by
  have h1 := abs_le.1 (hω.abs_birkhoffSum_sub_le hn hg hM N y)
  have h2 : |∑ j ∈ Finset.range N, u j - birkhoffSum (· + ω) g N y| ≤ N * η := by
    rw [birkhoffSum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ η fun j hj => hu j (Finset.mem_range.1 hj)).trans ?_
    simp
  have h3 := abs_le.1 (abs_torusMean_le_of_near_odd hgc a hodd)
  have h2 := abs_le.1 h2
  have hN := Nat.cast_nonneg (α := ℝ) N
  have h4 := mul_le_mul_of_nonneg_left h3.1 hN
  have h5 := mul_le_mul_of_nonneg_left h3.2 hN
  exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

end Geomnum
