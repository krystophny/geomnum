/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.StripCohomology
import Mathlib.NumberTheory.ZetaValues

/-!
# Measure of the resonant steps

For a period `T`, `γ T ≤ 4` and `ν ≥ 2` let `h` be resonant if `|e^{2πikh/T} - 1| < h γ |k|^{-ν}` for some
`k ≠ 0`. The resonant steps in `(0, s)` have measure at most `2 γ s²` (`volume_resonant_le`), so their
fraction tends to zero with `s`. A resonant `h` lies within `s γ T/(4 k^{ν+1})` of a point `l T/k` with
`1 ≤ l ≤ 2 k s/T`.
-/

open Set MeasureTheory

namespace Geomnum

/-- `|e^{2πikx} - 1| ≥ 4 |k x - round (k x)|`. -/
theorem four_mul_dist_round_le (k : ℤ) (x : ℝ) :
    4 * |(k : ℝ) * x - round ((k : ℝ) * x)| ≤ ‖harmonic k x - 1‖ := by
  obtain ⟨d, hd⟩ : ∃ d, d = (k : ℝ) * x - round ((k : ℝ) * x) := ⟨_, rfl⟩
  have h1 : harmonic k x = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) := by
    have : 2 * Real.pi * Complex.I * k * x =
        Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) + (round ((k : ℝ) * x) : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [hd]; push_cast; ring
    rw [harmonic, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← hd, h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 : |d| ≤ 1 / 2 := hd ▸ abs_sub_round _
  have hπ := Real.pi_pos
  have e : 2 * Real.pi * d / 2 = Real.pi * d := by ring
  have h3 : |Real.pi * d| ≤ Real.pi / 2 := by rw [abs_mul, abs_of_pos hπ]; nlinarith
  have h4 := Real.mul_abs_le_abs_sin h3
  rw [abs_mul, abs_of_pos hπ] at h4
  have h5 : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by field_simp
  rw [e]; linarith

/-- The steps in `(0, s)` that violate the Diophantine condition. -/
def resonantSteps (T γ s : ℝ) (ν : ℕ) : Set ℝ :=
  {h | h ∈ Ioo 0 s ∧ ∃ k : ℤ, k ≠ 0 ∧ ‖harmonic k (h / T : ℝ) - 1‖ < h * γ / |(k : ℝ)| ^ ν}

theorem resonantSteps_subset {T γ s : ℝ} {ν : ℕ} (hT : 0 < T) (hγ : 0 < γ) (hγT : γ * T ≤ 4) :
    resonantSteps T γ s ν ⊆ ⋃ n : ℕ, ⋃ l ∈ Finset.Icc 1 ⌊2 * (n + 1 : ℝ) * s / T⌋₊,
      Metric.ball ((l : ℝ) * T / (n + 1)) (s * γ * T / (4 * (n + 1 : ℝ) ^ (ν + 1))) := by
  rintro h ⟨⟨h0, hs⟩, k, hk, hlt⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round ((k : ℝ) * (h / T)) := ⟨_, rfl⟩
  have h1 := (four_mul_dist_round_le k (h / T)).trans_lt hlt
  have h2 := abs_sub_round ((k : ℝ) * (h / T))
  rw [← hm] at h1 h2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |(k : ℝ)| := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast Int.one_le_abs hk
  have ha0 : 0 < a := by linarith
  rw [← ha] at h1
  have hap : 1 ≤ a ^ ν := one_le_pow₀ ha1
  -- the sign of `k` drops out
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |(m : ℝ)| := ⟨_, rfl⟩
  have key : |a * (h / T) - b| ≤ |(k : ℝ) * (h / T) - m| := by
    have : a * (h / T) = |(k : ℝ) * (h / T)| := by
      rw [abs_mul, abs_of_pos (show 0 < h / T by positivity), ha]
    rw [this, hb]; exact abs_abs_sub_abs_le _ _
  have hx : 0 < a * (h / T) := by positivity
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, abs_zero] at hb
    rw [hb, sub_zero, abs_of_pos hx] at key
    have h3 : h * γ / a ^ ν ≤ h * γ := div_le_self (by positivity) hap
    have h4 : 4 * (h / T) ≤ 4 * (a * (h / T)) := by
      have : h / T ≤ a * (h / T) := le_mul_of_one_le_left (by positivity) ha1
      linarith
    have h5 : 4 * (h / T) < h * γ := by linarith
    have h6 : h * γ ≤ 4 * (h / T) := by
      rw [mul_div_assoc', le_div_iff₀ hT]; nlinarith
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a = n + 1 := by
    refine ⟨k.natAbs - 1, ?_⟩
    have h3 : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk
    have h4 : ((k.natAbs : ℕ) : ℝ) = a := by rw [ha, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_sub h3, h4]; simp
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℝ) = b := ⟨m.natAbs, by rw [hb, Nat.cast_natAbs, Int.cast_abs]⟩
  have hl1 : (1 : ℝ) ≤ l := by rw [hl, hb]; exact_mod_cast Int.one_le_abs hm0
  rw [← hl] at key
  simp only [mem_iUnion]
  refine ⟨n, l, Finset.mem_Icc.2 ⟨by exact_mod_cast hl1, Nat.le_floor ?_⟩, ?_⟩
  · have h3 := (abs_le.1 (key.trans h2)).1
    have h4 : (l : ℝ) ≤ 2 * (a * (h / T)) := by linarith
    refine h4.trans ?_
    rw [← hn]
    calc _ = 2 * a * h / T := by ring
      _ ≤ _ := by gcongr
  · rw [Metric.mem_ball, Real.dist_eq, ← hn]
    have e : h - l * T / a = T / a * (a * (h / T) - l) := by field_simp
    rw [e, abs_mul, abs_of_pos (show 0 < T / a by positivity)]
    calc _ < T / a * (h * γ / a ^ ν / 4) := by gcongr; linarith
      _ = h * γ * T / (4 * a ^ (ν + 1)) := by rw [pow_succ]; field_simp
      _ ≤ _ := by gcongr

/-- **Resonant steps are rare.** -/
theorem volume_resonant_le {T γ s : ℝ} {ν : ℕ} (hν : 2 ≤ ν) (hT : 0 < T) (hγ : 0 < γ)
    (hγT : γ * T ≤ 4) (hs : 0 < s) :
    volume (resonantSteps T γ s ν) ≤ ENNReal.ofReal (2 * γ * s ^ 2) := by
  have hsum : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa using this
  have hπ : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have row : ∀ n : ℕ, volume (⋃ l ∈ Finset.Icc 1 ⌊2 * (n + 1 : ℝ) * s / T⌋₊,
      Metric.ball ((l : ℝ) * T / (n + 1)) (s * γ * T / (4 * (n + 1 : ℝ) ^ (ν + 1)))) ≤
      ENNReal.ofReal (γ * s ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := fun n => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [Real.volume_ball, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (⌊2 * (n + 1 : ℝ) * s / T⌋₊ : ℝ) ≤ 2 * (n + 1 : ℝ) * s / T := Nat.floor_le (by positivity)
    have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ ν := pow_le_pow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) hν
    calc _ ≤ 2 * (n + 1 : ℝ) * s / T * (2 * (s * γ * T / (4 * (n + 1 : ℝ) ^ (ν + 1)))) := by gcongr
      _ = γ * s ^ 2 * (1 / ((n : ℝ) + 1) ^ ν) := by rw [pow_succ]; field_simp; norm_num
      _ ≤ _ := by gcongr
  refine (measure_mono (resonantSteps_subset hT hγ hγT)).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum row).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.summable.mul_left _), tsum_mul_left,
    hsum.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ γ * s ^ 2 * 2 := by gcongr
    _ = _ := by ring

end Geomnum
