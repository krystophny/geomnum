/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Difference quotient of a holomorphic function

`quotient g (m, t) = ∫₀¹ g'(m + s t) ds` satisfies `g (m + t) - g m = t quotient g (m, t)`, also for `t = 0`,
and is `n` times differentiable in both variables for every `n`.
-/

open Set Metric intervalIntegral

namespace Geomnum

/-- `∫₀¹ s^c h(m + s t) ds`. -/
noncomputable def lineMoment (c : ℕ) (h : ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  ∫ s : ℝ in (0 : ℝ)..1, (s : ℂ) ^ c * h (x.1 + s * x.2)

/-- `(g (m + t) - g m)/t`, and `g' m` for `t = 0`. -/
noncomputable def quotient (g : ℂ → ℂ) (x : ℂ × ℂ) : ℂ := lineMoment 0 (deriv g) x

variable {g h : ℂ → ℂ} {m₀ : ℂ} {r : ℝ}

theorem segment_mem {x : ℂ × ℂ} (hx : x ∈ ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    x.1 + s * x.2 ∈ ball m₀ r := by
  rw [uIcc_of_le zero_le_one] at hs
  have h1 := mem_ball_iff_norm.1 hx.1
  have h2 := mem_ball_zero_iff.1 hx.2
  have h3 : ‖(s : ℂ) * x.2‖ ≤ ‖x.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  rw [mem_ball_iff_norm, show x.1 + s * x.2 - m₀ = (x.1 - m₀) + s * x.2 by ring]
  linarith [norm_add_le (x.1 - m₀) (s * x.2)]

theorem hasFDerivAt_lineMoment (hh : DifferentiableOn ℂ h (ball m₀ r)) (c : ℕ) {x : ℂ × ℂ}
    (hx : x ∈ ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) :
    HasFDerivAt (lineMoment c h) (lineMoment c (deriv h) x • ContinuousLinearMap.fst ℂ ℂ ℂ +
      lineMoment (c + 1) (deriv h) x • ContinuousLinearMap.snd ℂ ℂ ℂ) x := by
  have hU : IsOpen (ball m₀ (r / 2) ×ˢ ball (0 : ℂ) (r / 2)) := isOpen_ball.prod isOpen_ball
  have hd : DifferentiableOn ℂ (deriv h) (ball m₀ r) := hh.deriv isOpen_ball
  have arg : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => p.1.1 + p.2 * p.1.2) univ := by fun_prop
  have maps : MapsTo (fun p : (ℂ × ℂ) × ℝ => p.1.1 + p.2 * p.1.2)
      ((ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) ×ˢ uIcc (0 : ℝ) 1) (ball m₀ r) := fun p hp =>
    segment_mem hp.1 hp.2
  have dF : ∀ y ∈ ball m₀ (r / 2) ×ˢ ball (0 : ℂ) (r / 2), ∀ s ∈ uIcc (0 : ℝ) 1,
      HasFDerivAt (fun y : ℂ × ℂ => (s : ℂ) ^ c * h (y.1 + s * y.2))
        (((s : ℂ) ^ c * deriv h (y.1 + s * y.2)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          ((s : ℂ) ^ (c + 1) * deriv h (y.1 + s * y.2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) y := fun y hy s hs => by
    have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds (segment_mem hy hs))).hasDerivAt
    have h2 : HasFDerivAt (fun y : ℂ × ℂ => y.1 + s * y.2)
        (ContinuousLinearMap.fst ℂ ℂ ℂ + (s : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) y :=
      hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul (s : ℂ))
    refine ((h1.comp_hasFDerivAt y h2).const_mul ((s : ℂ) ^ c)).congr_fderiv ?_
    ext <;> simp
    ring
  have cont : ∀ k, ContinuousOn (fun p : (ℂ × ℂ) × ℝ => (p.2 : ℂ) ^ k * deriv h (p.1.1 + p.2 * p.1.2))
      ((ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) ×ˢ uIcc (0 : ℝ) 1) := fun k =>
    (by fun_prop : Continuous fun p : (ℂ × ℂ) × ℝ => (p.2 : ℂ) ^ k).continuousOn.mul
      (hd.continuousOn.comp (arg.mono (subset_univ _)) maps)
  have int : ∀ k, IntervalIntegrable (fun s : ℝ => (s : ℂ) ^ k * deriv h (x.1 + s * x.2)) MeasureTheory.volume 0 1 :=
    fun k => ((cont k).comp (by fun_prop : ContinuousOn (fun s : ℝ => (x, s)) (uIcc 0 1))
      fun s hs => ⟨hx, hs⟩).intervalIntegrable
  have c0 : ContinuousOn (Function.uncurry fun (y : ℂ × ℂ) (s : ℝ) => (s : ℂ) ^ c * h (y.1 + s * y.2))
      ((ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) ×ˢ uIcc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun p : (ℂ × ℂ) × ℝ => (p.2 : ℂ) ^ c).continuousOn.mul
      (hh.continuousOn.comp (arg.mono (subset_univ _)) maps)
  have key := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (μ := MeasureTheory.volume)
    (f := fun (y : ℂ × ℂ) (s : ℝ) => (s : ℂ) ^ c * h (y.1 + s * y.2)) (x₀ := x) (hU.mem_nhds hx) (a := 0) (b := 1)
    c0
    (fun s hs y hy => (dF y hy s hs).differentiableAt.differentiableWithinAt)
    (ContinuousOn.congr (((cont c).smul continuousOn_const).add ((cont (c + 1)).smul continuousOn_const))
      fun p hp => (dF p.1 hp.1 p.2 hp.2).fderiv)
  refine key.congr_fderiv ?_
  rw [integral_congr fun s hs => (dF x hx s hs).fderiv,
    integral_add ⟨(int c).1.smul_const _, (int c).2.smul_const _⟩
      ⟨(int (c + 1)).1.smul_const _, (int (c + 1)).2.smul_const _⟩,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rfl

theorem contDiffOn_lineMoment (n c : ℕ) (hh : DifferentiableOn ℂ h (ball m₀ r)) :
    ContDiffOn ℂ n (lineMoment c h) (ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) := by
  have hU : IsOpen (ball m₀ (r / 2) ×ˢ ball (0 : ℂ) (r / 2)) := isOpen_ball.prod isOpen_ball
  induction n generalizing c h with
  | zero =>
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_lineMoment hh c hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd := hh.deriv isOpen_ball
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_lineMoment hh c hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((ih c hd).smul contDiffOn_const).add ((ih (c + 1) hd).smul contDiffOn_const)).congr
      fun x hx => (hasFDerivAt_lineMoment hh c hx).fderiv

theorem contDiffOn_quotient (n : ℕ) (hg : DifferentiableOn ℂ g (ball m₀ r)) :
    ContDiffOn ℂ n (quotient g) (ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) :=
  contDiffOn_lineMoment n 0 (hg.deriv isOpen_ball)

theorem mul_quotient (hg : DifferentiableOn ℂ g (ball m₀ r)) {x : ℂ × ℂ}
    (hx : x ∈ ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) : x.2 * quotient g x = g (x.1 + x.2) - g x.1 := by
  have hd := hg.deriv isOpen_ball
  have d : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (x.1 + s * x.2)) (x.2 * deriv g (x.1 + s * x.2)) s :=
    fun s hs => by
      have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds (segment_mem hx hs))).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => x.1 + s * x.2) x.2 s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x.2).const_add x.1
      exact h1.scomp s h2
  have c : ContinuousOn (fun s : ℝ => x.2 * deriv g (x.1 + s * x.2)) (uIcc 0 1) :=
    continuousOn_const.mul (hd.continuousOn.comp (by fun_prop) fun s hs => segment_mem hx hs)
  have := integral_eq_sub_of_hasDerivAt d c.intervalIntegrable
  rw [integral_const_mul] at this
  simpa [quotient, lineMoment] using this

theorem quotient_zero (m : ℂ) : quotient g (m, 0) = deriv g m := by simp [quotient, lineMoment]

theorem quotient_star (hg : ∀ z ∈ ball m₀ r, deriv g (star z) = star (deriv g z)) {x : ℂ × ℂ}
    (hx : x ∈ ball m₀ (r / 2) ×ˢ ball 0 (r / 2)) : quotient g (star x) = star (quotient g x) := by
  rw [quotient, quotient, lineMoment, lineMoment, Complex.star_def, ← intervalIntegral_conj]
  refine integral_congr fun s hs => ?_
  have := hg _ (segment_mem hx hs)
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at this
  simp [this]

end Geomnum
