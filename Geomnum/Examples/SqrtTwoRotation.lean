/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.Cohomological
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Irrational

/-!
# The rotation of the circle by `√2` is Diophantine

For `k ≠ 0` and the integer `m` nearest to `k√2`,
`|k√2 - m| = |2k² - m²| / |k√2 + m| ≥ 1/(4|k|)`, because `2k² ≠ m²`. With
`|e^{2πi t} - 1| ≥ 4 |t - m|` this gives `|e^{2πi k√2} - 1| ≥ 1/|k|`, the condition with
`γ = 1` and `ν = 1` (`diophantine_sqrt_two`). Every `C³` function on the circle therefore has
bounded sums along this rotation (`exists_bound_sqrt_two`).
-/

namespace Geomnum

/-- `|e^{2πi t} - 1| ≥ 4 |t - m|` for the integer `m` nearest to `t`. -/
lemma four_mul_abs_sub_round_le (t : ℝ) :
    4 * |t - round t| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ := by
  set s := t - round t with hs
  have hs2 : |s| ≤ 1 / 2 := abs_sub_round t
  have e1 : Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp (Complex.I * (2 * Real.pi * s : ℝ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨round t, ?_⟩
    rw [hs]; push_cast; ring
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * s / 2 = Real.pi * s by ring]
  have h1 : 2 / Real.pi * |Real.pi * s| ≤ |Real.sin (Real.pi * s)| := by
    refine Real.mul_abs_le_abs_sin ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have h2 : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by
    field_simp
  linarith

lemma one_div_le_abs_mul_sqrt_two_sub (k m : ℤ) (hk : k ≠ 0) (hm : |k * √2 - m| ≤ 1 / 2) :
    1 / (4 * |(k : ℝ)|) ≤ |k * √2 - m| := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h3 : √2 < 3 / 2 := by nlinarith
  have hne : (2 * k ^ 2 - m ^ 2 : ℤ) ≠ 0 := by
    intro h
    have hq : ((m : ℝ) / k) ^ 2 = 2 := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have : (2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) = 0 := by exact_mod_cast h
      field_simp
      linarith
    have hirr : Irrational √2 := by norm_num
    have : √2 = |(m : ℝ) / k| := by rw [← hq, Real.sqrt_sq_eq_abs]
    exact hirr ⟨|(m : ℚ) / k|, by rw [this]; push_cast; rfl⟩
  have h1 : (1 : ℝ) ≤ |k * √2 - m| * |k * √2 + m| := by
    rw [← abs_mul]
    have : ((k : ℝ) * √2 - m) * (k * √2 + m) = ((2 * k ^ 2 - m ^ 2 : ℤ) : ℝ) := by
      push_cast; nlinarith
    rw [this]
    exact_mod_cast Int.one_le_abs hne
  have h4 : |k * √2 + m| ≤ 4 * |(k : ℝ)| := by
    have e : k * √2 + m = 2 * (k * √2) - (k * √2 - m) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_pos h0]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))

/-- The rotation by `√2` is Diophantine with `γ = 1`, `ν = 1`. -/
theorem diophantine_sqrt_two : Diophantine (toTorus fun _ : Fin 1 => √2) 1 1 := by
  refine ⟨one_pos, fun k hk => ?_⟩
  have hk0 : k 0 ≠ 0 := fun h => hk (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  have hn : ‖k‖ = |(k 0 : ℝ)| := by
    rw [Pi.norm_def]; simp [Int.norm_eq_abs]
  have hk1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have h1 := one_div_le_abs_mul_sqrt_two_sub (k 0) (round ((k 0 : ℝ) * √2)) hk0 (abs_sub_round _)
  have h2 := four_mul_abs_sub_round_le ((k 0 : ℝ) * √2)
  rw [mFourier_toTorus, Fin.sum_univ_one, hn, Real.rpow_neg_one, one_mul]
  refine le_trans ?_ (h2.trans (le_of_eq ?_))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
    field_simp
  · push_cast; rfl

/-- Sums of a `C³` function along the rotation by `√2` stay within a fixed distance of `N`
times its mean. -/
theorem exists_bound_sqrt_two {g : UnitAddTorus (Fin 1) → ℝ}
    (hg : ContDiff ℝ 3 fun x : Fin 1 → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 (fun x : Fin 1 → ℝ => g (toTorus x)) x‖ ≤ M) :
    ∃ C, ∀ (N : ℕ) y,
      |birkhoffSum (· + toTorus fun _ : Fin 1 => √2) g N y - N * torusMean g| ≤ C :=
  ⟨_, fun N y => diophantine_sqrt_two.abs_birkhoffSum_sub_le (n := 3)
    (by norm_num [Fintype.card_fin]) (by exact_mod_cast hg) hM N y⟩

end Geomnum
