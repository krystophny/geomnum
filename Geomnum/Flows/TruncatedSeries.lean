/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Error of the truncated series for affine ODEs

The solution of `ż = a z + b`, `z(0) = z₀`, is `z(τ) = z₀ + ∑_{k ≥ 0} τ^{k+1}/(k+1)! aᵏ f₀`
with `f₀ = a z₀ + b`. Its truncation after `K` terms is `T_K(τ)` (`taylor`).

* `taylor_error`: `‖z(τ) - T_K(τ)‖ ≤ τ^{K+1}/K! ‖aᴷ‖ ‖f₀‖ e^{‖a‖τ}` for `τ ≥ 0`. The error
  `e = z - T_K` solves `ė = a e + τᴷ/K! aᴷ f₀` with `e(0) = 0`, and Grönwall's inequality
  bounds it.
* `norm_pow_even_le`, `norm_pow_odd_le`: if `a = a₀ + a₁` with `a₀² = 0`, then
  `c = a² = a₀a₁ + a₁a₀ + a₁²` has `‖c‖ ≤ ‖a₁‖(2‖a₀‖ + ‖a₁‖)`, so `‖a^{2m}‖ ≤ ‖c‖ᵐ` and
  `‖a^{2m+1}‖ ≤ (‖a₀‖ + ‖a₁‖)‖c‖ᵐ`. A nilpotent leading part makes every two orders of the
  series cost one factor `‖a₁‖`.
-/

open Set Filter Topology Real

namespace Geomnum

section Powers

variable {R : Type*} [NormedRing R] [NormOneClass R]

omit [NormOneClass R] in
theorem sq_of_nilpotent {a₀ a₁ : R} (h : a₀ * a₀ = 0) :
    (a₀ + a₁) ^ 2 = a₀ * a₁ + a₁ * a₀ + a₁ * a₁ := by
  rw [sq, add_mul, mul_add, mul_add, h, zero_add]
  abel

omit [NormOneClass R] in
theorem norm_sq_of_nilpotent_le {a₀ a₁ : R} (h : a₀ * a₀ = 0) :
    ‖(a₀ + a₁) ^ 2‖ ≤ ‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖) := by
  rw [sq_of_nilpotent h]
  calc ‖a₀ * a₁ + a₁ * a₀ + a₁ * a₁‖
      ≤ ‖a₀‖ * ‖a₁‖ + ‖a₁‖ * ‖a₀‖ + ‖a₁‖ * ‖a₁‖ :=
        (norm_add₃_le).trans (add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          (norm_mul_le _ _))
    _ = ‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖) := by ring

/-- `‖(a₀ + a₁)^{2m}‖ ≤ (‖a₁‖(2‖a₀‖ + ‖a₁‖))ᵐ` when `a₀² = 0`. -/
theorem norm_pow_even_le {a₀ a₁ : R} (h : a₀ * a₀ = 0) (m : ℕ) :
    ‖(a₀ + a₁) ^ (2 * m)‖ ≤ (‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖)) ^ m := by
  rw [pow_mul]
  exact (norm_pow_le _ m).trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sq_of_nilpotent_le h) m)

/-- `‖(a₀ + a₁)^{2m+1}‖ ≤ (‖a₀‖ + ‖a₁‖)(‖a₁‖(2‖a₀‖ + ‖a₁‖))ᵐ` when `a₀² = 0`. -/
theorem norm_pow_odd_le {a₀ a₁ : R} (h : a₀ * a₀ = 0) (m : ℕ) :
    ‖(a₀ + a₁) ^ (2 * m + 1)‖ ≤ (‖a₀‖ + ‖a₁‖) * (‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖)) ^ m := by
  rw [pow_succ']
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_add_le _ _) (norm_pow_even_le h m)
    (norm_nonneg _) (by positivity))

end Powers

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `T_K(τ) = z₀ + ∑_{k<K} τ^{k+1}/(k+1)! aᵏ f₀`. -/
noncomputable def taylor (a : E →L[ℝ] E) (f₀ z₀ : E) (K : ℕ) (τ : ℝ) : E :=
  z₀ + ∑ k ∈ Finset.range K, (τ ^ (k + 1) / (k + 1).factorial) • (a ^ k) f₀

theorem hasDerivAt_taylor (a : E →L[ℝ] E) (f₀ z₀ : E) (K : ℕ) (τ : ℝ) :
    HasDerivAt (taylor a f₀ z₀ K)
      (∑ k ∈ Finset.range K, (τ ^ k / k.factorial) • (a ^ k) f₀) τ := by
  unfold taylor
  refine HasDerivAt.const_add z₀ (HasDerivAt.fun_sum fun k _ => ?_)
  have h := ((hasDerivAt_pow (k + 1) τ).div_const ((k + 1).factorial : ℝ)).smul_const
    ((a ^ k) f₀)
  convert h using 2
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- `a T_K + b = ∑_{k ≤ K} τᵏ/k! aᵏ f₀` for `f₀ = a z₀ + b`. -/
theorem apply_taylor_add (a : E →L[ℝ] E) (b z₀ : E) (K : ℕ) (τ : ℝ) :
    a (taylor a (a z₀ + b) z₀ K τ) + b =
      ∑ k ∈ Finset.range (K + 1), (τ ^ k / k.factorial) • (a ^ k) (a z₀ + b) := by
  have h1 : ∀ f₀ : E, a (taylor a f₀ z₀ K τ) =
      a z₀ + ∑ k ∈ Finset.range K, (τ ^ (k + 1) / (k + 1).factorial) • (a ^ (k + 1)) f₀ := by
    intro f₀
    simp only [taylor, map_add, map_sum, map_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (a ^ (k + 1)) f₀ = a ((a ^ k) f₀) by rw [pow_succ' a k]; rfl]
  rw [h1, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self]
  abel

theorem gronwallBound_zero_le {L ε x : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (_hx : 0 ≤ x) :
    gronwallBound 0 L ε x ≤ ε * x * exp (L * x) := by
  rcases hL.eq_or_lt with rfl | hL
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hL.ne']
    simp only [zero_mul, zero_add]
    have key : exp (L * x) - 1 ≤ L * x * exp (L * x) := by
      have := add_one_le_exp (-(L * x))
      have hpos := exp_pos (L * x)
      rw [exp_neg] at this
      have h2 : (1 - L * x) * exp (L * x) ≤ 1 := by
        calc (1 - L * x) * exp (L * x) = (-(L * x) + 1) * exp (L * x) := by ring
          _ ≤ (exp (L * x))⁻¹ * exp (L * x) := mul_le_mul_of_nonneg_right this hpos.le
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      nlinarith
    calc ε / L * (exp (L * x) - 1) ≤ ε / L * (L * x * exp (L * x)) :=
          mul_le_mul_of_nonneg_left key (div_nonneg hε hL.le)
      _ = ε * x * exp (L * x) := by field_simp

/-- **Truncation error.** For `τ ≥ 0`,
`‖z(τ) - T_K(τ)‖ ≤ τ^{K+1}/K! ‖aᴷ‖ ‖a z₀ + b‖ e^{‖a‖τ}`. -/
theorem taylor_error (a : E →L[ℝ] E) (b z₀ : E) (K : ℕ) {z : ℝ → E}
    (hz : ∀ τ, HasDerivAt z (a (z τ) + b) τ) (h0 : z 0 = z₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖z τ - taylor a (a z₀ + b) z₀ K τ‖ ≤
      τ ^ (K + 1) / K.factorial * ‖a ^ K‖ * ‖a z₀ + b‖ * exp (‖a‖ * τ) := by
  set f₀ := a z₀ + b
  set e : ℝ → E := fun s => z s - taylor a f₀ z₀ K s
  set r : ℝ → E := fun s => (s ^ K / K.factorial) • (a ^ K) f₀
  have he : ∀ s, HasDerivAt e (a (e s) + r s) s := fun s => by
    have h := (hz s).sub (hasDerivAt_taylor a f₀ z₀ K s)
    convert h using 1
    have hT := apply_taylor_add a b z₀ K s
    simp only [e, r, map_sub]
    rw [Finset.sum_range_succ] at hT
    have : a (taylor a f₀ z₀ K s) = ∑ k ∈ Finset.range K, (s ^ k / k.factorial) • (a ^ k) f₀ +
        (s ^ K / K.factorial) • (a ^ K) f₀ - b := by rw [← hT]; abel
    rw [this]
    abel
  set ε := τ ^ K / K.factorial * ‖a ^ K‖ * ‖f₀‖
  have hε : 0 ≤ ε := by positivity
  have hbound : ∀ s ∈ Ico 0 τ, ‖a (e s) + r s‖ ≤ ‖a‖ * ‖e s‖ + ε := fun s hs => by
    refine (norm_add_le _ _).trans (add_le_add (a.le_opNorm _) ?_)
    simp only [r, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := hs.1; positivity)]
    calc s ^ K / K.factorial * ‖(a ^ K) f₀‖ ≤ s ^ K / K.factorial * (‖a ^ K‖ * ‖f₀‖) :=
          mul_le_mul_of_nonneg_left ((a ^ K).le_opNorm _) (by have := hs.1; positivity)
      _ ≤ τ ^ K / K.factorial * (‖a ^ K‖ * ‖f₀‖) := by
          gcongr
          · exact hs.1
          · exact hs.2.le
      _ = ε := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := τ)
    (δ := 0) (K := ‖a‖) (ε := ε)
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s _ => (he s).hasDerivWithinAt) (by simp [e, h0, taylor]) hbound τ ⟨hτ, le_rfl⟩
  rw [sub_zero] at hg
  calc ‖e τ‖ ≤ gronwallBound 0 ‖a‖ ε τ := hg
    _ ≤ ε * τ * exp (‖a‖ * τ) := gronwallBound_zero_le (norm_nonneg _) hε hτ
    _ = _ := by simp only [ε, f₀]; ring

/-- **Truncation error with a nilpotent leading part, even order `K = 2m`.** For
`a = a₀ + a₁` with `a₀² = 0`,
`‖z(τ) - T_{2m}(τ)‖ ≤ τ^{2m+1}/(2m)! (‖a₁‖(2‖a₀‖ + ‖a₁‖))ᵐ ‖a z₀ + b‖ e^{‖a‖τ}`. -/
theorem taylor_error_even [Nontrivial E] {a₀ a₁ : E →L[ℝ] E} (h : a₀ * a₀ = 0) (b z₀ : E)
    (m : ℕ) {z : ℝ → E} (hz : ∀ τ, HasDerivAt z ((a₀ + a₁) (z τ) + b) τ) (h0 : z 0 = z₀)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖z τ - taylor (a₀ + a₁) ((a₀ + a₁) z₀ + b) z₀ (2 * m) τ‖ ≤
      τ ^ (2 * m + 1) / (2 * m).factorial * (‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖)) ^ m *
        ‖(a₀ + a₁) z₀ + b‖ * exp (‖a₀ + a₁‖ * τ) := by
  refine (taylor_error (a₀ + a₁) b z₀ (2 * m) hz h0 hτ).trans ?_
  gcongr
  exact norm_pow_even_le h m

/-- **Odd order `K = 2m + 1`.** -/
theorem taylor_error_odd [Nontrivial E] {a₀ a₁ : E →L[ℝ] E} (h : a₀ * a₀ = 0) (b z₀ : E)
    (m : ℕ) {z : ℝ → E} (hz : ∀ τ, HasDerivAt z ((a₀ + a₁) (z τ) + b) τ) (h0 : z 0 = z₀)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖z τ - taylor (a₀ + a₁) ((a₀ + a₁) z₀ + b) z₀ (2 * m + 1) τ‖ ≤
      τ ^ (2 * m + 2) / (2 * m + 1).factorial * ((‖a₀‖ + ‖a₁‖) *
        (‖a₁‖ * (2 * ‖a₀‖ + ‖a₁‖)) ^ m) * ‖(a₀ + a₁) z₀ + b‖ * exp (‖a₀ + a₁‖ * τ) := by
  refine (taylor_error (a₀ + a₁) b z₀ (2 * m + 1) hz h0 hτ).trans ?_
  gcongr
  exact norm_pow_odd_le h m

end Taylor

end Geomnum
