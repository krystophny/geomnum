/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ImplicitMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Step resonances of the implicit midpoint rule

For `H = p²/(2M) + U(q)` with force `F = -U'` of period `λ` the implicit midpoint rule is

  `q' = q + h (p + p')/(2M)`,  `p' = p + h F((q + q')/2)`.                                  (1)

* `midpointStep_translate`: `(q, p) → (q', p')` is a step for `F` if and only if
  `(q, p - M s/h) → (q' - s, p' - M s/h)` is a step for `F(· + s/2)`.
* `stepResonance_copy`: for `s = 2 k λ` the force is the same. The phase portrait of the step,
  with `q` modulo `λ`, repeats in `p` with the period `2 M λ/h`.
* `stepResonance_orbit`: at `p_l = M l λ/h`, `l ∈ ℤ`, every `q_0` with `F(q_0 + l λ/2) = 0` gives the orbit
  `q_n = q_0 + n l λ`, `p_n = p_l`. With `λ = 2π/N` and velocity `ν = p_l/M` this is `N ν h = 2π l`.
* `phase_sum_bound`: `|∑_{j<n} e^{i(α + jβ)}| ≤ 1/|sin(β/2)|` unless `β ∈ 2πℤ`, where the sum has
  modulus `n` (`phase_sum_resonant`). A harmonic `N` sampled along `ν h` has `β = N ν h`.
-/

namespace Geomnum

/-- The field of `H = p²/(2M) + U(q)` with force `F`. -/
noncomputable def forcedField (M : ℝ) (F : ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2 / M, F y.1)

theorem forcedStep_iff {M h : ℝ} {F : ℝ → ℝ} {q p q' p' : ℝ} :
    IsMidpointStep (forcedField M F) h (q, p) (q', p') ↔
      q' = q + h * ((p + p') / 2 / M) ∧ p' = p + h * F ((q + q') / 2) := by
  have e1 : (1 / 2 : ℝ) * (q + q') = (q + q') / 2 := by ring
  have e2 : (1 / 2 : ℝ) * (p + p') = (p + p') / 2 := by ring
  simp [IsMidpointStep, forcedField, Prod.ext_iff, ← e1, ← e2]

/-- **Translation in momentum.** -/
theorem midpointStep_translate {M h : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (F : ℝ → ℝ) (s q p q' p' : ℝ) :
    IsMidpointStep (forcedField M F) h (q, p) (q', p') ↔
      IsMidpointStep (forcedField M fun x => F (x + s / 2)) h (q, p - M * s / h)
        (q' - s, p' - M * s / h) := by
  rw [forcedStep_iff, forcedStep_iff]
  have e : (q + (q' - s)) / 2 + s / 2 = (q + q') / 2 := by ring
  have e' : h * ((p - M * s / h + (p' - M * s / h)) / 2 / M) = h * ((p + p') / 2 / M) - s := by
    field_simp; ring
  rw [e, e']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Copies of the phase portrait.** -/
theorem stepResonance_copy {M h lam : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) {F : ℝ → ℝ}
    (hF : Function.Periodic F lam) (k : ℤ) (q p q' p' : ℝ) :
    IsMidpointStep (forcedField M F) h (q, p) (q', p') ↔
      IsMidpointStep (forcedField M F) h (q, p - M * (2 * k * lam) / h)
        (q' - 2 * k * lam, p' - M * (2 * k * lam) / h) := by
  rw [midpointStep_translate hM hh F (2 * k * lam)]
  have : (fun x => F (x + 2 * k * lam / 2)) = F := funext fun x => by
    rw [show x + 2 * (k : ℝ) * lam / 2 = x + k * lam by ring]
    exact hF.int_mul k x
  rw [this]

/-- **Resonant orbits.** -/
theorem stepResonance_orbit {M h lam : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) {F : ℝ → ℝ}
    (hF : Function.Periodic F lam) (l : ℤ) {q : ℝ} (hq : F (q + l * lam / 2) = 0) (n : ℕ) :
    IsMidpointStep (forcedField M F) h (q + n * (l * lam), M * (l * lam) / h)
      (q + (n + 1 : ℕ) * (l * lam), M * (l * lam) / h) := by
  rw [forcedStep_iff]
  have e : (q + n * (l * lam) + (q + (n + 1 : ℕ) * (l * lam))) / 2 =
      q + l * lam / 2 + ((n * l : ℤ) : ℝ) * lam := by push_cast; ring
  rw [e, hF.int_mul (n * l) _, hq]
  constructor
  · push_cast; field_simp; ring
  · ring

open Complex in
/-- **Sampled harmonics away from resonance.** -/
theorem phase_sum_bound (α β : ℝ) (hβ : Real.sin (β / 2) ≠ 0) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, exp ((α + j * β : ℝ) * I)‖ ≤ 1 / |Real.sin (β / 2)| := by
  have h1 : ‖exp ((β : ℝ) * I) - 1‖ = 2 * |Real.sin (β / 2)| := by
    rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two]
  have hs : 0 < |Real.sin (β / 2)| := abs_pos.2 hβ
  have hne : exp ((β : ℝ) * I) - 1 ≠ 0 := norm_pos_iff.1 (by rw [h1]; positivity)
  have e : ∑ j ∈ Finset.range n, exp ((α + j * β : ℝ) * I) =
      exp ((α : ℝ) * I) * ∑ j ∈ Finset.range n, exp ((β : ℝ) * I) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, geom_sum_eq (sub_ne_zero.1 hne), norm_div, h1,
    ← Complex.exp_nat_mul]
  have h2 : ‖exp ((n : ℂ) * ((β : ℝ) * I)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have : (n : ℂ) * ((β : ℝ) * I) = ((n * β : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith

open Complex in
/-- **Sampled harmonics at resonance.** -/
theorem phase_sum_resonant (α : ℝ) (l : ℤ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, exp ((α + j * (2 * Real.pi * l) : ℝ) * I)‖ = n := by
  have e : ∀ j ∈ Finset.range n, exp ((α + j * (2 * Real.pi * l) : ℝ) * I) = exp ((α : ℝ) * I) :=
    fun j _ => by
      have : ((α + j * (2 * Real.pi * l) : ℝ) : ℂ) * I = (α : ℝ) * I +
          ((j * l : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]

end Geomnum
