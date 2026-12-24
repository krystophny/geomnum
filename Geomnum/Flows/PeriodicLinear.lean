/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic solutions of a scalar linear ODE

Let `f` and `g` be continuous complex functions of period `T`, `F(t) = ∫₀ᵗ f` and

  `p' + f p = g`.

With the integrating factor `e^F`, every solution is
`p(t) = e^{-F(t)} (p(0) + ∫₀ᵗ e^F g)` (`solution_eq`), and `p` has period `T` if and only if
`(e^{F(T)} - 1) p(0) = ∫₀ᵀ e^F g` (`periodic_iff`). Hence

* `exists_unique_periodic`: if `e^{F(T)} ≠ 1`, there is exactly one periodic solution.
* `exists_periodic_iff`: if `e^{F(T)} = 1`, a periodic solution exists if and only if
  `∫₀ᵀ e^F g = 0`. Then `periodic_add_kernel` gives all of them, `p + c e^{-F}`.
-/

open MeasureTheory intervalIntegral Complex Set

namespace Geomnum

/-- The primitive `∫₀ᵗ f`. -/
noncomputable def prim (f : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, f s

theorem hasDerivAt_prim {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) : HasDerivAt (prim f) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem continuous_prim {f : ℝ → ℂ} (hf : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_prim hf t).continuousAt

@[simp] theorem prim_zero (f : ℝ → ℂ) : prim f 0 = 0 := by simp [prim]

theorem prim_add_period {f : ℝ → ℂ} {T : ℝ} (hf : Continuous f) (hp : Function.Periodic f T)
    (t : ℝ) : prim f (t + T) = prim f t + prim f T := by
  have h1 := integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable 0 t)
    (hf.intervalIntegrable t (t + T))
  have h2 := hp.intervalIntegral_add_eq t 0
  rw [zero_add] at h2
  rw [prim, ← h1, h2]; rfl

/-- The solution of `p' + f p = g` with `p(0) = p₀`. -/
noncomputable def linSol (f g : ℝ → ℂ) (p₀ : ℂ) (t : ℝ) : ℂ :=
  exp (-prim f t) * (p₀ + prim (fun s => exp (prim f s) * g s) t)

variable {f g : ℝ → ℂ} {T : ℝ}

theorem hasDerivAt_linSol (hf : Continuous f) (hg : Continuous g) (p₀ : ℂ) (t : ℝ) :
    HasDerivAt (linSol f g p₀) (g t - f t * linSol f g p₀ t) t := by
  have h1 : HasDerivAt (fun t => exp (-prim f t)) (exp (-prim f t) * -f t) t :=
    (hasDerivAt_prim hf t).neg.cexp
  have h2 : HasDerivAt (fun t => p₀ + prim (fun s => exp (prim f s) * g s) t)
      (exp (prim f t) * g t) t :=
    (hasDerivAt_prim ((continuous_exp.comp (continuous_prim hf)).mul hg) t).const_add p₀
  refine (h1.mul h2).congr_deriv ?_
  have h3 : exp (-prim f t) * exp (prim f t) = 1 := by rw [← exp_add]; simp
  simp only [linSol]
  linear_combination g t * h3

/-- Every solution is given by the integrating factor. -/
theorem solution_eq (hf : Continuous f) (hg : Continuous g) {p : ℝ → ℂ}
    (hp : ∀ t, HasDerivAt p (g t - f t * p t) t) : p = linSol f g (p 0) := by
  -- the difference times `e^F` is constant
  have h1 : ∀ t, HasDerivAt (fun t => exp (prim f t) * (p t - linSol f g (p 0) t)) 0 t := by
    intro t
    refine (((hasDerivAt_prim hf t).cexp).mul
      ((hp t).sub (hasDerivAt_linSol hf hg (p 0) t))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  funext t
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [prim_zero, exp_zero, one_mul, linSol, neg_zero, add_zero, sub_self, mul_eq_zero,
    exp_ne_zero, false_or] at h2
  exact sub_eq_zero.1 h2

/-- The condition for a periodic solution. -/
theorem periodic_iff (hf : Continuous f) (hg : Continuous g) (hfT : Function.Periodic f T)
    (hgT : Function.Periodic g T) (p₀ : ℂ) : Function.Periodic (linSol f g p₀) T ↔
      (exp (prim f T) - 1) * p₀ = prim (fun s => exp (prim f s) * g s) T := by
  have hval : linSol f g p₀ T = p₀ ↔
      (exp (prim f T) - 1) * p₀ = prim (fun s => exp (prim f s) * g s) T := by
    rw [linSol, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)]
    constructor <;> intro h <;> linear_combination -h
  rw [← hval]
  constructor
  · intro h
    have := h 0
    rw [zero_add] at this
    rw [this]; simp [linSol]
  · intro h t
    -- the shifted solution solves the same equation with the same start value
    have h1 : ∀ t, HasDerivAt (fun t => linSol f g p₀ (t + T))
        (g t - f t * linSol f g p₀ (t + T)) t := fun t => by
      have h2 := (hasDerivAt_linSol hf hg p₀ (t + T)).comp_add_const t T
      rwa [hfT, hgT] at h2
    have h2 := solution_eq hf hg h1
    simp only [zero_add] at h2
    rw [h] at h2
    exact congrFun h2 t

/-- **Non-resonant case.** -/
theorem exists_unique_periodic (hf : Continuous f) (hg : Continuous g)
    (hfT : Function.Periodic f T) (hgT : Function.Periodic g T) (hne : exp (prim f T) ≠ 1) :
    ∃! p : ℝ → ℂ, Function.Periodic p T ∧ ∀ t, HasDerivAt p (g t - f t * p t) t := by
  have h0 : exp (prim f T) - 1 ≠ 0 := sub_ne_zero.2 hne
  refine ⟨linSol f g (prim (fun s => exp (prim f s) * g s) T / (exp (prim f T) - 1)),
    ⟨(periodic_iff hf hg hfT hgT _).2 (mul_div_cancel₀ _ h0), hasDerivAt_linSol hf hg _⟩, ?_⟩
  rintro p ⟨h1, h2⟩
  have h3 := solution_eq hf hg h2
  rw [h3] at h1
  have h4 := (periodic_iff hf hg hfT hgT _).1 h1
  rw [h3, ← h4, mul_div_cancel_left₀ _ h0]

/-- **Resonant case.** -/
theorem exists_periodic_iff (hf : Continuous f) (hg : Continuous g)
    (hfT : Function.Periodic f T) (hgT : Function.Periodic g T) (hres : exp (prim f T) = 1) :
    (∃ p : ℝ → ℂ, Function.Periodic p T ∧ ∀ t, HasDerivAt p (g t - f t * p t) t) ↔
      ∫ s in (0 : ℝ)..T, exp (prim f s) * g s = 0 := by
  constructor
  · rintro ⟨p, h1, h2⟩
    rw [solution_eq hf hg h2, periodic_iff hf hg hfT hgT, hres, sub_self, zero_mul] at h1
    exact h1.symm
  · intro h
    refine ⟨linSol f g 0, (periodic_iff hf hg hfT hgT 0).2 ?_, hasDerivAt_linSol hf hg 0⟩
    rw [mul_zero]; exact h.symm

/-- In the resonant case, two periodic solutions differ by a multiple of `e^{-F}`, and every
such multiple may be added. -/
theorem periodic_add_kernel (hf : Continuous f) (hg : Continuous g)
    (hfT : Function.Periodic f T) (hres : exp (prim f T) = 1)
    {p : ℝ → ℂ} (h1 : Function.Periodic p T) (h2 : ∀ t, HasDerivAt p (g t - f t * p t) t)
    (q : ℝ → ℂ) : (Function.Periodic q T ∧ ∀ t, HasDerivAt q (g t - f t * q t) t) ↔
      ∃ c : ℂ, q = fun t => p t + c * exp (-prim f t) := by
  constructor
  · rintro ⟨-, h4⟩
    refine ⟨q 0 - p 0, funext fun t => ?_⟩
    rw [congrFun (solution_eq hf hg h4) t, congrFun (solution_eq hf hg h2) t]
    simp only [linSol]
    ring
  · rintro ⟨c, rfl⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · show p (t + T) + c * exp (-prim f (t + T)) = _
      rw [h1, prim_add_period hf hfT, neg_add, exp_add, exp_neg (prim f T), hres]
      simp
    · have h3 : HasDerivAt (fun t => exp (-prim f t)) (exp (-prim f t) * -f t) t :=
        (hasDerivAt_prim hf t).neg.cexp
      refine (HasDerivAt.add (h2 t) (h3.const_mul c)).congr_deriv ?_
      ring

end Geomnum
