/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Products of rotations and area-preserving strains of the plane

The plane is `ℂ`. A step rotates by the angle `θ` and strains with the coefficient `r`,

  `z ↦ e^{iθ} (√(1 + |r|²) z + r z̄)`.

Every real `2 × 2` matrix of determinant one has this form.

* `strain_polar`: a step multiplies `z` by `ρ e^{i(θ+δ)}` with `|δ| ≤ arctan |r|` and
  `|log ρ| ≤ arsinh |r|`.
* `norm_le_of_rotation_gap`: `N`-periodic angles and strains. If the total angle of a period stays
  in `[jπ + μ, (j+1)π - μ]` for every choice of the angles `|δ_n| ≤ arctan |r_n|`, all orbits are
  bounded for all times.
* `unstable_of_resonance`: constant angle with `N θ ∈ π ℤ`. If the strains satisfy `|r_n| ≤ ρ`,
  `N ρ ≤ 1` and `4 (N ρ)² < |∑ r_n e^{-2inθ}|`, some orbit grows exponentially.
* `norm_le_of_partial_sums`: arbitrary angles and strains with small partial sums of
  `r_n e^{-2i(θ_0 + ... + θ_{n-1})}` give a bound over a finite number of steps.
* `norm_sum_exp_le`: `|∑_{j<n} e^{ixj}| ≤ 1/|sin(x/2)|`.
* `norm_sum_exp_le_of_monotone`: `|∑_{j<n} e^{iψ_j}| ≤ 3/(2 sin(a/2))` for increasing increments
  `ψ_{j+1} - ψ_j ∈ [a, π]` (Kusmin–Landau).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Geomnum.StrainedRotation

/-- Rotation by `θ` after the strain with coefficient `r`. -/
noncomputable def step (θ : ℝ) (r z : ℂ) : ℂ :=
  exp (θ * I) * ((√(1 + ‖r‖ ^ 2) : ℝ) * z + r * conj z)

/-- A real linear map of the plane. -/
def act (A : ℂ × ℂ) (z : ℂ) : ℂ := A.1 * z + A.2 * conj z

/-- Composition of real linear maps. -/
def mul (A B : ℂ × ℂ) : ℂ × ℂ := (A.1 * B.1 + A.2 * conj B.2, A.1 * B.2 + A.2 * conj B.1)

/-- Determinant. -/
noncomputable def det (A : ℂ × ℂ) : ℝ := normSq A.1 - normSq A.2

lemma act_mul (A B : ℂ × ℂ) (z : ℂ) : act (mul A B) z = act A (act B z) := by
  simp only [act, mul, map_add, map_mul, conj_conj]; ring

lemma det_mul (A B : ℂ × ℂ) : det (mul A B) = det A * det B := by
  simp only [det, mul, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring

/-- The area form of `z` and its image is invariant. -/
lemma im_act (A : ℂ × ℂ) (z w : ℂ) : (conj (act A z) * act A w).im = det A * (conj z * w).im := by
  simp only [act, det, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]; ring

/-- Coefficients of `step`. -/
noncomputable def coef (θ : ℝ) (r : ℂ) : ℂ × ℂ :=
  (exp (θ * I) * (√(1 + ‖r‖ ^ 2) : ℝ), exp (θ * I) * r)

lemma step_eq (θ : ℝ) (r z : ℂ) : step θ r z = act (coef θ r) z := by
  simp only [step, act, coef]; ring

lemma normSq_exp (θ : ℝ) : normSq (exp (θ * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

lemma det_coef (θ : ℝ) (r : ℂ) : det (coef θ r) = 1 := by
  rw [det, coef, normSq_mul, normSq_mul, normSq_exp, normSq_ofReal,
    Real.mul_self_sqrt (by positivity), normSq_eq_norm_sq]
  ring

/-! ### Polar form of a step -/

lemma sqrt_add_norm (r : ℂ) : √(1 + ‖r‖ ^ 2) + ‖r‖ = Real.exp (Real.arsinh ‖r‖) := by
  rw [Real.exp_arsinh]; ring

lemma sqrt_sub_norm (r : ℂ) : √(1 + ‖r‖ ^ 2) - ‖r‖ = Real.exp (-Real.arsinh ‖r‖) := by
  rw [Real.exp_neg, ← sqrt_add_norm]
  refine eq_inv_of_mul_eq_one_left ?_
  have := Real.mul_self_sqrt (by positivity : 0 ≤ 1 + ‖r‖ ^ 2)
  linear_combination this

/-- **Polar form.** -/
theorem strain_polar (θ : ℝ) (r : ℂ) {z : ℂ} (hz : z ≠ 0) : ∃ ρ δ : ℝ,
    Real.exp (-Real.arsinh ‖r‖) ≤ ρ ∧ ρ ≤ Real.exp (Real.arsinh ‖r‖) ∧
      |δ| ≤ Real.arctan ‖r‖ ∧ step θ r z = ρ * exp ((θ + δ : ℝ) * I) * z := by
  set p := √(1 + ‖r‖ ^ 2)
  have hp : p * p = 1 + ‖r‖ ^ 2 := Real.mul_self_sqrt (by positivity)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  set w := r * (conj z / z)
  have hw : ‖w‖ = ‖r‖ := by
    rw [norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hz), mul_one]
  have hr : ‖r‖ < p := by nlinarith [norm_nonneg r]
  have hw2 : w.re * w.re + w.im * w.im = ‖r‖ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hw]
  have hre : 0 < p + w.re := by
    have := (abs_le.1 ((abs_re_le_norm w).trans hw.le)).1; linarith
  obtain ⟨q, hqd⟩ : ∃ q, q * (p + w.re) = w.im := ⟨_, div_mul_cancel₀ _ hre.ne'⟩
  have hq : |q| ≤ ‖r‖ := by
    refine le_of_mul_le_mul_right ?_ hre
    rw [← abs_of_pos hre, ← abs_mul, hqd, abs_of_pos hre]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (‖r‖ ^ 2 + p * w.re)]
  have hs : 0 < √(1 + q ^ 2) := by positivity
  have e1 : ((p + w.re) * √(1 + q ^ 2) : ℝ) * exp ((Real.arctan q : ℝ) * I) = p + w := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im]
      field_simp; ring
    · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im]
      have h : (p + w.re) * √(1 + q ^ 2) * (q / √(1 + q ^ 2)) = (p + w.re) * q := by
        field_simp
      linear_combination h + hqd
  have e2 : (p + w.re) * √(1 + q ^ 2) = ‖(p : ℂ) + w‖ := by
    rw [← e1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  refine ⟨(p + w.re) * √(1 + q ^ 2), Real.arctan q, ?_, ?_, ?_, ?_⟩
  · rw [← sqrt_sub_norm, e2]
    show p - ‖r‖ ≤ _
    rw [← hw]
    have := norm_sub_norm_le (p : ℂ) (-w)
    rwa [norm_neg, sub_neg_eq_add, norm_real, Real.norm_eq_abs, abs_of_nonneg hp0] at this
  · rw [← sqrt_add_norm, e2]
    show _ ≤ p + ‖r‖
    rw [← hw]
    have := norm_add_le (p : ℂ) w
    rwa [norm_real, Real.norm_eq_abs, abs_of_nonneg hp0] at this
  · refine abs_le.2 ⟨?_, Real.arctan_mono (abs_le.1 hq).2⟩
    rw [← Real.arctan_neg]
    exact Real.arctan_mono (abs_le.1 hq).1
  · rw [show ((θ + Real.arctan q : ℝ) : ℂ) * I = θ * I + (Real.arctan q : ℝ) * I by
      push_cast; ring, exp_add, step]
    have e3 : (p : ℂ) * z + r * conj z = (p + w) * z := by
      simp only [w]; field_simp
    rw [e3, ← e1]; ring

/-- Polar form of `n` steps. -/
lemma orbit_polar {θ : ℕ → ℝ} {r z : ℕ → ℂ} (hz : ∀ n, z (n + 1) = step (θ n) (r n) (z n))
    (h0 : z 0 ≠ 0) (n : ℕ) : ∃ ρ δ : ℝ,
    Real.exp (-∑ j ∈ range n, Real.arsinh ‖r j‖) ≤ ρ ∧
      ρ ≤ Real.exp (∑ j ∈ range n, Real.arsinh ‖r j‖) ∧
      |δ| ≤ ∑ j ∈ range n, Real.arctan ‖r j‖ ∧
      z n = ρ * exp ((∑ j ∈ range n, θ j + δ : ℝ) * I) * z 0 := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ρ, δ, h1, h2, h3, h4⟩ := ih
    have hρ : 0 < ρ := (Real.exp_pos _).trans_le h1
    have hn : z n ≠ 0 := by
      rw [h4]
      exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (exp_ne_zero _)) h0
    obtain ⟨ρ', δ', k1, k2, k3, k4⟩ := strain_polar (θ n) (r n) hn
    refine ⟨ρ' * ρ, δ + δ', ?_, ?_, ?_, ?_⟩
    · rw [sum_range_succ, neg_add, Real.exp_add, mul_comm]
      exact mul_le_mul k1 h1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans k1)
    · rw [sum_range_succ, Real.exp_add, mul_comm ρ']
      exact mul_le_mul h2 k2 ((Real.exp_pos _).le.trans k1) (Real.exp_pos _).le
    · rw [sum_range_succ]; exact (abs_add_le _ _).trans (add_le_add h3 k3)
    · rw [hz n, k4, h4, sum_range_succ,
        show ((∑ j ∈ range n, θ j + θ n + (δ + δ') : ℝ) : ℂ) * I
          = ((θ n + δ' : ℝ) : ℂ) * I + ((∑ j ∈ range n, θ j + δ : ℝ) : ℂ) * I by push_cast; ring,
        exp_add]
      push_cast; ring

/-- Growth over `n` steps. -/
lemma norm_orbit_le {θ : ℕ → ℝ} {r z : ℕ → ℂ} (hz : ∀ n, z (n + 1) = step (θ n) (r n) (z n))
    (n : ℕ) : ‖z n‖ ≤ Real.exp (∑ j ∈ range n, Real.arsinh ‖r j‖) * ‖z 0‖ := by
  by_cases h0 : z 0 = 0
  · have : ∀ n, z n = 0 := fun n => by
      induction n with
      | zero => exact h0
      | succ n ih => rw [hz n, ih, step]; simp
    rw [this, h0, norm_zero, mul_zero]
  · obtain ⟨ρ, δ, h1, h2, -, h4⟩ := orbit_polar hz h0 n
    have hρ : 0 < ρ := (Real.exp_pos _).trans_le h1
    rw [h4, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
    gcongr

lemma sin_le_abs_sin {j : ℤ} {μ x : ℝ} (hμ : 0 ≤ μ) (h1 : j * Real.pi + μ ≤ x)
    (h2 : x ≤ (j + 1) * Real.pi - μ) : Real.sin μ ≤ |Real.sin x| := by
  have e : |Real.sin x| = |Real.sin (x - j * Real.pi)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [e]
  refine le_trans ?_ (le_abs_self _)
  set y := x - j * Real.pi
  have hy1 : μ ≤ y := by simp only [y]; linarith
  have hy2 : y ≤ Real.pi - μ := by simp only [y]; linarith
  rcases le_total y (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hy1
  · rw [← Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

/-- **Stability for all times.** The angles and strains have the period `N`. If the interval of
possible total angles of a period has the distance `μ` from all multiples of `π`, every orbit is
bounded. -/
theorem norm_le_of_rotation_gap {θ : ℕ → ℝ} {r z : ℕ → ℂ} {N : ℕ} (hN : 0 < N) {j : ℤ} {μ : ℝ}
    (hz : ∀ n, z (n + 1) = step (θ n) (r n) (z n)) (hθ : ∀ n, θ (n + N) = θ n)
    (hr : ∀ n, r (n + N) = r n) (hμ : 0 < μ)
    (h1 : j * Real.pi + μ ≤ ∑ n ∈ range N, θ n - ∑ n ∈ range N, Real.arctan ‖r n‖)
    (h2 : ∑ n ∈ range N, θ n + ∑ n ∈ range N, Real.arctan ‖r n‖ ≤ (j + 1) * Real.pi - μ) (n : ℕ) :
    ‖z n‖ ≤ Real.exp (2 * ∑ n ∈ range N, Real.arsinh ‖r n‖) / √(Real.sin μ) * ‖z 0‖ := by
  set S := ∑ n ∈ range N, Real.arsinh ‖r n‖
  have hθk : ∀ k n, θ (n + k * N) = θ n := fun k n => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hθ, ih]
  have hrk : ∀ k n, r (n + k * N) = r n := fun k n => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hr, ih]
  have hzk : ∀ k n, z (n + 1 + k * N) = step (θ n) (r n) (z (n + k * N)) := fun k n => by
    rw [show n + 1 + k * N = n + k * N + 1 by ring, hz, hθk, hrk]
  have hS : ∀ m ≤ N, ∑ n ∈ range m, Real.arsinh ‖r n‖ ≤ S := fun m hm =>
    sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ _ =>
      Real.arsinh_nonneg_iff.2 (norm_nonneg _)
  have hsum : 0 ≤ ∑ n ∈ range N, Real.arctan ‖r n‖ :=
    sum_nonneg fun i _ => Real.arctan_nonneg.2 (norm_nonneg _)
  have hμπ : μ ≤ Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ (by linarith [Real.pi_pos])
  -- invariance of the area form over periods
  have hB : ∀ m : ℕ, ∃ A : ℂ × ℂ, det A = 1 ∧ ∀ k, z (m + k * N) = act A (z (0 + k * N)) := by
    intro m
    induction m with
    | zero => exact ⟨(1, 0), by simp [det], fun k => by simp [act]⟩
    | succ m ih =>
      obtain ⟨A, hA, h⟩ := ih
      exact ⟨mul (coef (θ m) (r m)) A, by rw [det_mul, det_coef, hA, one_mul],
        fun k => by rw [hzk, h, step_eq, act_mul]⟩
  obtain ⟨B, hB1, hB2⟩ := hB N
  have hB3 : ∀ k, z ((k + 1) * N) = act B (z (k * N)) := fun k => by
    rw [show (k + 1) * N = N + k * N by ring, hB2, zero_add]
  have inv : ∀ k, (conj (z (k * N)) * z ((k + 1) * N)).im = (conj (z 0) * z N).im := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, hB3 (k + 1), hB3 k, im_act, hB1, one_mul]
  have per : ∀ k, z (k * N) ≠ 0 → Real.exp (-S) * Real.sin μ * ‖z (k * N)‖ ^ 2
      ≤ |(conj (z (k * N)) * z ((k + 1) * N)).im| := fun k hk => by
    obtain ⟨ρ, δ, k1, -, k3, k4⟩ := orbit_polar (z := fun n => z (n + k * N)) (θ := θ) (r := r)
      (fun n => hzk k n) (by simpa using hk) N
    have k5 : z ((k + 1) * N) = ρ * exp ((∑ j ∈ range N, θ j + δ : ℝ) * I) * z (k * N) := by
      rw [show (k + 1) * N = N + k * N by ring]; simpa using k4
    have hρ : 0 < ρ := (Real.exp_pos _).trans_le k1
    have e : (conj (z (k * N)) * z ((k + 1) * N)).im
        = ρ * Real.sin (∑ j ∈ range N, θ j + δ) * ‖z (k * N)‖ ^ 2 := by
      have e1 : conj (z (k * N)) * z ((k + 1) * N)
          = ((ρ * ‖z (k * N)‖ ^ 2 : ℝ) : ℂ) * exp ((∑ j ∈ range N, θ j + δ : ℝ) * I) := by
        have := Complex.conj_mul' (z (k * N))
        rw [k5]
        generalize ∑ j ∈ range N, θ j + δ = ψ
        push_cast; linear_combination ρ * exp (ψ * I) * this
      rw [e1, im_ofReal_mul, exp_ofReal_mul_I_im]
      ring
    have hd := abs_le.1 k3
    have hs := sin_le_abs_sin (j := j) (x := ∑ j ∈ range N, θ j + δ) hμ.le (by linarith)
      (by linarith)
    rw [e, abs_mul, abs_mul, abs_of_pos hρ, abs_of_nonneg (sq_nonneg ‖z (k * N)‖)]
    gcongr
  have full : ∀ k, ‖z (k * N)‖ ≤ Real.exp S / √(Real.sin μ) * ‖z 0‖ := fun k => by
    by_cases hk : z (k * N) = 0
    · rw [hk, norm_zero]; positivity
    have k1 := per k hk
    rw [inv k] at k1
    have k2 : |(conj (z 0) * z N).im| ≤ Real.exp S * ‖z 0‖ ^ 2 := by
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_conj]
      have := norm_orbit_le hz N
      calc _ ≤ ‖z 0‖ * (Real.exp S * ‖z 0‖) := by gcongr
        _ = _ := by ring
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, div_pow, Real.sq_sqrt hsin.le, div_mul_eq_mul_div, le_div_iff₀ hsin]
    have k3 := mul_le_mul_of_nonneg_left (k1.trans k2) (Real.exp_pos S).le
    have k4 : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖z (k * N)‖ ^ 2 * Real.sin μ
        = Real.exp S * (Real.exp (-S) * Real.sin μ * ‖z (k * N)‖ ^ 2) := by
          linear_combination (-(Real.sin μ * ‖z (k * N)‖ ^ 2)) * k4
      _ ≤ _ := k3
      _ = _ := by ring
  have hdiv : z n = z (n % N + n / N * N) := by rw [mul_comm, Nat.mod_add_div]
  have k1 := norm_orbit_le (z := fun m => z (m + n / N * N)) (fun m => hzk _ m) (n % N)
  simp only [zero_add] at k1
  rw [hdiv]
  calc _ ≤ Real.exp S * (Real.exp S / √(Real.sin μ) * ‖z 0‖) := by
        refine k1.trans (mul_le_mul (Real.exp_le_exp.2 (hS _ (Nat.mod_lt n hN).le)) (full _)
          (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-! ### Sums of phases -/

/-- Geometric sum of phases. -/
theorem norm_sum_exp_le {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) (n : ℕ) :
    ‖∑ j ∈ range n, exp ((x * j : ℝ) * I)‖ ≤ 1 / |Real.sin (x / 2)| := by
  have hn : ∀ y : ℝ, ‖exp ((y : ℝ) * I) - 1‖ = 2 * |Real.sin (y / 2)| := fun y => by
    have := Complex.norm_exp_I_mul_ofReal_sub_one y
    rwa [mul_comm, norm_mul, Real.norm_two, Real.norm_eq_abs] at this
  have h1 : exp ((x : ℝ) * I) - 1 ≠ 0 := by
    rw [← norm_pos_iff, hn]; positivity
  have h2 : (∑ j ∈ range n, exp ((x * j : ℝ) * I)) * (exp ((x : ℝ) * I) - 1)
      = exp ((x * n : ℝ) * I) - 1 := by
    have e : ∀ j : ℕ, exp ((x * j : ℝ) * I) = exp ((x : ℝ) * I) ^ j := fun j => by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [e]
    exact geom_sum_mul _ _
  have h3 := congrArg norm h2
  rw [norm_mul, hn, hn] at h3
  have h4 : 0 < |Real.sin (x / 2)| := abs_pos.2 hx
  rw [le_div_iff₀ h4]
  have h5 := Real.abs_sin_le_one (x * n / 2)
  linarith

/-- `1/(e^{ix} - 1)` for `x = 2y`. -/
private noncomputable def recip (y : ℝ) : ℂ := -(1 / 2) - I / 2 * (Real.cos y / Real.sin y : ℝ)

private lemma recip_mul {y : ℝ} (hy : 0 < Real.sin y) :
    recip y * (exp ((2 * y : ℝ) * I) - 1) = 1 := by
  have h1 : exp ((2 * y : ℝ) * I) - 1 = 2 * Real.sin y * (-Real.sin y + I * Real.cos y) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq y
    have h2 : ((Real.sin y : ℝ) : ℂ) ^ 2 + ((Real.cos y : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast this
    push_cast
    push_cast at h2
    linear_combination 2 * h2
  have hs : ((Real.sin y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have h2 : ((Real.sin y : ℝ) : ℂ) ^ 2 + ((Real.cos y : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq y
  rw [h1, recip, ofReal_div]
  generalize ((Real.sin y : ℝ) : ℂ) = s at *
  generalize ((Real.cos y : ℝ) : ℂ) = c at *
  field_simp
  linear_combination h2 - c ^ 2 * I_sq

private lemma norm_recip {y : ℝ} (hy : 0 < Real.sin y) : ‖recip y‖ = 1 / (2 * Real.sin y) := by
  have h1 := congrArg norm (recip_mul hy)
  have h2 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * y)
  rw [mul_div_cancel_left₀ y two_ne_zero, norm_mul, Real.norm_two, Real.norm_eq_abs,
    abs_of_pos hy, mul_comm I] at h2
  rw [norm_mul, h2, norm_one] at h1
  exact eq_one_div_of_mul_eq_one_left h1

/-- **Kusmin–Landau inequality.** Sum of phases with increasing increments in `[a, π]`. -/
theorem norm_sum_exp_le_of_monotone {ψ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (h1 : ∀ j < n, a ≤ ψ (j + 1) - ψ j) (h2 : ∀ j < n, ψ (j + 1) - ψ j ≤ Real.pi)
    (h3 : ∀ j, j + 1 < n → ψ (j + 1) - ψ j ≤ ψ (j + 2) - ψ (j + 1)) :
    ‖∑ j ∈ range n, exp (ψ j * I)‖ ≤ 3 / (2 * Real.sin (a / 2)) := by
  set d : ℕ → ℝ := fun j => (ψ (j + 1) - ψ j) / 2 with hd
  have hs : ∀ j < n, 0 < Real.sin (a / 2) ∧ Real.sin (a / 2) ≤ Real.sin (d j) ∧
      0 ≤ Real.cos (d j) := fun j hj => by
    have k1 := h1 j hj
    have k2 := h2 j hj
    have hp := Real.pi_pos
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_, ?_⟩
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by simp only [hd]; linarith)
        (by simp only [hd]; linarith)
    · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by simp only [hd]; linarith)
        (by simp only [hd]; linarith)
  have hstep : ∀ j < n, exp (ψ j * I) = recip (d j) * (exp (ψ (j + 1) * I) - exp (ψ j * I)) :=
    fun j hj => by
    obtain ⟨p1, p2, -⟩ := hs j hj
    have e := recip_mul (p1.trans_le p2)
    have e1 : exp (ψ (j + 1) * I) = exp ((2 * d j : ℝ) * I) * exp (ψ j * I) := by
      rw [← exp_add]; congr 1; simp only [hd]; push_cast; ring
    rw [e1]; linear_combination -exp (ψ j * I) * e
  have key : ∀ m, m + 1 ≤ n →
      ‖∑ j ∈ range (m + 1), exp (ψ j * I) - recip (d m) * exp (ψ (m + 1) * I)‖
        ≤ ‖recip (d 0)‖ + 1 / 2 * (Real.cos (d 0) / Real.sin (d 0)
          - Real.cos (d m) / Real.sin (d m)) := fun m => by
    induction m with
    | zero =>
      intro hm
      have e := hstep 0 (by omega)
      have e1 : ∑ j ∈ range (0 + 1), exp (ψ j * I) - recip (d 0) * exp (ψ (0 + 1) * I)
          = -(recip (d 0) * exp (ψ 0 * I)) := by
        rw [sum_range_one]; linear_combination e
      rw [e1, norm_neg, norm_mul, norm_exp_ofReal_mul_I]; simp
    | succ m ih =>
      intro hm
      have k := ih (by omega)
      have e := hstep (m + 1) (by omega)
      have e1 : ∑ j ∈ range (m + 1 + 1), exp (ψ j * I)
            - recip (d (m + 1)) * exp (ψ (m + 1 + 1) * I)
          = (∑ j ∈ range (m + 1), exp (ψ j * I) - recip (d m) * exp (ψ (m + 1) * I))
            + (recip (d m) - recip (d (m + 1))) * exp (ψ (m + 1) * I) := by
        rw [sum_range_succ]; linear_combination e
      obtain ⟨p1, p2, -⟩ := hs m (by omega)
      obtain ⟨q1, q2, -⟩ := hs (m + 1) (by omega)
      have hm1 : 0 < Real.sin (d m) := p1.trans_le p2
      have hm2 : 0 < Real.sin (d (m + 1)) := q1.trans_le q2
      have e2 : ‖recip (d m) - recip (d (m + 1))‖ = 1 / 2 * (Real.cos (d m) / Real.sin (d m)
          - Real.cos (d (m + 1)) / Real.sin (d (m + 1))) := by
        have e3 : recip (d m) - recip (d (m + 1)) = ((1 / 2 * (Real.cos (d m) / Real.sin (d m)
            - Real.cos (d (m + 1)) / Real.sin (d (m + 1))) : ℝ) : ℂ) * -I := by
          simp only [recip]; push_cast; ring
        rw [e3, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg]
        have : 0 ≤ Real.sin (d (m + 1) - d m) := by
          have k3 := h3 m hm
          have k4 := h1 m (by omega)
          have k5 := h2 (m + 1) (by omega)
          refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> simp only [hd] <;>
            linarith [Real.pi_pos]
        rw [div_sub_div _ _ hm1.ne' hm2.ne', show Real.cos (d m) * Real.sin (d (m + 1))
          - Real.sin (d m) * Real.cos (d (m + 1)) = Real.sin (d (m + 1) - d m) by
            rw [Real.sin_sub]; ring]
        positivity
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, e2]
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p1, p2, p3⟩ := hs 0 (by omega)
  obtain ⟨-, q2, q3⟩ := hs m (by omega)
  have k := key m le_rfl
  have k1 := norm_add_le (∑ j ∈ range (m + 1), exp (ψ j * I) - recip (d m) * exp (ψ (m + 1) * I))
    (recip (d m) * exp (ψ (m + 1) * I))
  rw [sub_add_cancel, norm_mul, norm_exp_ofReal_mul_I, mul_one] at k1
  rw [norm_recip (p1.trans_le p2)] at k
  rw [norm_recip (p1.trans_le q2)] at k1
  set σ := Real.sin (a / 2)
  have b1 : 1 / (2 * Real.sin (d 0)) ≤ 1 / (2 * σ) := by gcongr
  have b2 : 1 / (2 * Real.sin (d m)) ≤ 1 / (2 * σ) := by gcongr
  have b3 : Real.cos (d 0) / Real.sin (d 0) ≤ 1 / σ := by
    gcongr; exact Real.cos_le_one _
  have b4 : 0 ≤ Real.cos (d m) / Real.sin (d m) := div_nonneg q3 (p1.le.trans q2)
  have b5 : 3 / (2 * σ) = 1 / (2 * σ) + 1 / (2 * σ) + 1 / 2 * (1 / σ) := by
    field_simp; norm_num
  linarith

/-- The sum over a full period of a harmonic vanishes unless the harmonic is constant. -/
theorem sum_exp_period {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ j ∈ range N, exp (2 * Real.pi * k * j / N * I) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp := Complex.isPrimitiveRoot_exp N hN.ne'
  set w := exp (2 * Real.pi * I / N) ^ k with hw
  have e : ∀ j : ℕ, exp (2 * Real.pi * k * j / N * I) = w ^ j := fun j => by
    rw [hw, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [e]
  split_ifs with h
  · have : w = 1 := (hp.zpow_eq_one_iff_dvd k).2 h
    simp [this]
  · have h1 : w ≠ 1 := fun h' => h ((hp.zpow_eq_one_iff_dvd k).1 h')
    have h2 : w ^ N = 1 := by
      rw [hw, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    have h3 := geom_sum_mul w N
    rw [h2, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h1)

/-! ### Finite times -/

lemma sqrt_sub_one_le (r : ℂ) {ρ : ℝ} (h : ‖r‖ ≤ ρ) :
    0 ≤ √(1 + ‖r‖ ^ 2) - 1 ∧ √(1 + ‖r‖ ^ 2) - 1 ≤ ρ ^ 2 / 2 := by
  have h0 := norm_nonneg r
  have h2 : ‖r‖ ^ 2 ≤ ρ ^ 2 := by gcongr
  constructor
  · rw [sub_nonneg]; exact Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖r‖])
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (ρ ^ 2)]

/-- The orbit in the rotating frame. -/
lemma rotating_step {θ : ℕ → ℝ} {r z : ℕ → ℂ} (hz : ∀ n, z (n + 1) = step (θ n) (r n) (z n))
    (n : ℕ) : exp (-(∑ j ∈ range (n + 1), θ j : ℝ) * I) * z (n + 1)
      = (√(1 + ‖r n‖ ^ 2) : ℝ) * (exp (-(∑ j ∈ range n, θ j : ℝ) * I) * z n)
        + r n * exp (-(2 * ∑ j ∈ range n, θ j : ℝ) * I)
          * conj (exp (-(∑ j ∈ range n, θ j : ℝ) * I) * z n) := by
  set Φ := ∑ j ∈ range n, θ j
  have e1 : exp (-((Φ + θ n : ℝ) : ℂ) * I) * exp (θ n * I) = exp (-(Φ : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e2 : exp (-((2 * Φ : ℝ) : ℂ) * I) * conj (exp (-(Φ : ℂ) * I)) = exp (-(Φ : ℂ) * I) := by
    rw [← exp_conj, ← exp_add]; congr 1
    simp only [map_mul, map_neg, conj_ofReal, conj_I]; push_cast; ring
  rw [sum_range_succ, hz n, step, map_mul]
  linear_combination ((√(1 + ‖r n‖ ^ 2) : ℝ) * z n + r n * conj (z n)) * e1
    - r n * conj (z n) * e2

/-- **Bound over a finite number of steps.** `Γ < 1` bounds the partial sums of the strain in the
rotating frame up to `N`. -/
theorem norm_le_of_partial_sums {θ : ℕ → ℝ} {r z : ℕ → ℂ} {ρ Γ : ℝ} {N : ℕ}
    (hz : ∀ n, z (n + 1) = step (θ n) (r n) (z n)) (hr : ∀ n < N, ‖r n‖ ≤ ρ) (hρ : 0 ≤ ρ)
    (hΓ : Γ < 1) (hG : ∀ n ≤ N,
      ‖∑ k ∈ range n, r k * exp (-(2 * ∑ j ∈ range k, θ j : ℝ) * I)‖ ≤ Γ) :
    ‖z N‖ ≤ Real.exp (N * ((ρ ^ 2 / 2 + Γ * (ρ + ρ ^ 2 / 2)) / (1 - Γ))) / (1 - Γ) * ‖z 0‖ := by
  set c : ℕ → ℂ := fun n => exp (-(∑ j ∈ range n, θ j : ℝ) * I) * z n with hc
  set g : ℕ → ℂ := fun k => r k * exp (-(2 * ∑ j ∈ range k, θ j : ℝ) * I) with hg
  set G : ℕ → ℂ := fun n => ∑ k ∈ range n, g k with hGd
  set κ := ρ ^ 2 / 2 + Γ * (ρ + ρ ^ 2 / 2)
  have hΓ0 : 0 ≤ Γ := (norm_nonneg _).trans (hG 0 (Nat.zero_le _))
  have h1Γ : 0 < 1 - Γ := by linarith
  have hκ : 0 ≤ κ := by positivity
  have hexp : ∀ x : ℝ, ‖exp (-(x : ℂ) * I)‖ = 1 := fun x => by
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have hcn : ∀ n, ‖c n‖ = ‖z n‖ := fun n => by rw [hc]; simp only [norm_mul, hexp, one_mul]
  have hcs : ∀ n, c (n + 1) = (√(1 + ‖r n‖ ^ 2) : ℝ) * c n + g n * conj (c n) := fun n =>
    rotating_step hz n
  have hgn : ∀ n, ‖g n‖ = ‖r n‖ := fun n => by rw [hg]; simp only [norm_mul, hexp, mul_one]
  set u : ℕ → ℂ := fun n => c n - G n * conj (c n) with hu
  have hcu : ∀ n ≤ N, (1 - Γ) * ‖c n‖ ≤ ‖u n‖ := fun n hn => by
    have h1 := norm_sub_norm_le (c n) (G n * conj (c n))
    rw [norm_mul (G n), norm_conj] at h1
    have h2 : ‖G n‖ * ‖c n‖ ≤ Γ * ‖c n‖ := mul_le_mul_of_nonneg_right (hG n hn) (norm_nonneg _)
    simp only [hu]; linarith
  have hstep : ∀ n < N, ‖u (n + 1)‖ ≤ (1 + κ / (1 - Γ)) * ‖u n‖ := fun n hn => by
    obtain ⟨p0, p1⟩ := sqrt_sub_one_le (r n) (hr n hn)
    set p := √(1 + ‖r n‖ ^ 2)
    have e1 : c (n + 1) - c n = ((p - 1 : ℝ) : ℂ) * c n + g n * conj (c n) := by
      rw [hcs]; push_cast; ring
    have e2 : u (n + 1) = u n + (((p - 1 : ℝ) : ℂ) * c n
        - G (n + 1) * conj (c (n + 1) - c n)) := by
      have : G (n + 1) = G n + g n := sum_range_succ _ _
      simp only [hu, map_sub, this]
      linear_combination e1
    have hcn0 := norm_nonneg (c n)
    have b1 : ‖((p - 1 : ℝ) : ℂ) * c n‖ ≤ ρ ^ 2 / 2 * ‖c n‖ := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg p0]; gcongr
    have b2 : ‖c (n + 1) - c n‖ ≤ (ρ + ρ ^ 2 / 2) * ‖c n‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (g n), norm_conj, hgn]
      have := mul_le_mul_of_nonneg_right (hr n hn) hcn0
      linarith
    have b3 : ‖G (n + 1) * conj (c (n + 1) - c n)‖ ≤ Γ * ((ρ + ρ ^ 2 / 2) * ‖c n‖) := by
      rw [norm_mul, norm_conj]
      exact mul_le_mul (hG _ hn) b2 (norm_nonneg _) hΓ0
    have b4 : ‖u (n + 1)‖ ≤ ‖u n‖ + κ * ‖c n‖ := by
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
      simp only [κ]; linarith
    have b5 : κ * ‖c n‖ ≤ κ / (1 - Γ) * ‖u n‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1Γ, mul_assoc, mul_comm ‖c n‖]
      exact mul_le_mul_of_nonneg_left (hcu n hn.le) hκ
    linarith
  have hall : ∀ n ≤ N, ‖u n‖ ≤ Real.exp (n * (κ / (1 - Γ))) * ‖z 0‖ := fun n => by
    induction n with
    | zero => intro _; simp [hu, hGd, hcn]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 : 1 + κ / (1 - Γ) ≤ Real.exp (κ / (1 - Γ)) := by
        linarith [Real.add_one_le_exp (κ / (1 - Γ))]
      calc _ ≤ (1 + κ / (1 - Γ)) * ‖u n‖ := hstep n hn
        _ ≤ Real.exp (κ / (1 - Γ)) * (Real.exp (n * (κ / (1 - Γ))) * ‖z 0‖) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ h1Γ, ← hcn N, mul_comm]
  exact (hcu N le_rfl).trans (hall N le_rfl)

/-! ### Resonance -/

/-- A real linear map with determinant one and `|Re P| > 1` has a real eigenvalue outside the unit
interval. -/
lemma exists_eigenvector {P Q : ℂ} (hd : det (P, Q) = 1) (h : 1 < |P.re|) :
    ∃ (l : ℝ) (z : ℂ), 1 < |l| ∧ z ≠ 0 ∧ act (P, Q) z = l * z := by
  have hd' : P.re * P.re + P.im * P.im - (Q.re * Q.re + Q.im * Q.im) = 1 := by
    simpa only [det, normSq_apply] using hd
  have hr2 : 1 < P.re ^ 2 := by rw [← sq_abs]; nlinarith
  obtain ⟨l, hl, hl2⟩ : ∃ l : ℝ, 1 < |l| ∧ l * l - 2 * P.re * l + 1 = 0 := by
    have hs := Real.mul_self_sqrt (by linarith : 0 ≤ P.re ^ 2 - 1)
    have hs0 := Real.sqrt_nonneg (P.re ^ 2 - 1)
    rcases abs_cases P.re with ⟨e, _⟩ | ⟨e, _⟩
    · refine ⟨P.re + √(P.re ^ 2 - 1), ?_, by linear_combination hs⟩
      rw [abs_of_pos (by linarith)]; linarith
    · refine ⟨P.re - √(P.re ^ 2 - 1), ?_, by linear_combination hs⟩
      rw [abs_of_neg (by linarith)]; linarith
  have key : (P - l) * conj (P - l) = Q * conj Q := by
    apply Complex.ext
    · simp only [mul_re, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im]
      linear_combination hd' + hl2
    · simp only [mul_im, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im]; ring
  by_cases h0 : Q = conj (P - l)
  · refine ⟨l, I * (Q + conj (P - l)), hl, ?_, ?_⟩
    · rw [← h0, ← two_mul]
      refine mul_ne_zero I_ne_zero (mul_ne_zero two_ne_zero fun hQ => ?_)
      have h1 : P - l = 0 := by rw [← conj_conj (P - l), ← h0, hQ, map_zero]
      have h2 : P.re = l := by simpa using congrArg re (sub_eq_zero.1 h1)
      rw [h2] at hl2
      have : l ^ 2 = 1 := by linarith
      rw [h2, this] at hr2
      exact lt_irrefl _ hr2
    · simp only [act, map_mul, map_add, conj_I, conj_conj]
      linear_combination I * key
  · refine ⟨l, Q - conj (P - l), hl, sub_ne_zero.2 h0, ?_⟩
    simp only [act, map_sub, conj_conj]
    simp only [map_sub] at key
    linear_combination -key

/-- **Exponential growth at resonance.** Constant angle with `N θ ∈ π ℤ`. -/
theorem unstable_of_resonance {θ ρ : ℝ} {r : ℕ → ℂ} {N : ℕ} {j : ℤ}
    (hr : ∀ n, r (n + N) = r n) (hj : N * θ = j * Real.pi) (hρ : ∀ n, ‖r n‖ ≤ ρ)
    (hN : N * ρ ≤ 1)
    (hG : 4 * (N * ρ) ^ 2 < ‖∑ n ∈ range N, r n * exp (-(2 * (n * θ) : ℝ) * I)‖) :
    ∃ (l : ℝ) (z : ℕ → ℂ), 1 < l ∧ z 0 ≠ 0 ∧ (∀ n, z (n + 1) = step θ (r n) (z n)) ∧
      ∀ k : ℕ, ‖z (k * N)‖ = l ^ k * ‖z 0‖ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  set g : ℕ → ℂ := fun n => r n * exp (-(2 * (n * θ) : ℝ) * I) with hg
  have hgn : ∀ n, ‖g n‖ ≤ ρ := fun n => by
    rw [hg]; simp only [norm_mul]
    rw [← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]; exact hρ n
  set p : ℕ → ℝ := fun n => √(1 + ‖r n‖ ^ 2)
  let A : ℕ → ℂ × ℂ := fun n => Nat.rec (1, 0) (fun m a => mul ((p m : ℂ), g m) a) n
  have hA : ∀ n, A (n + 1) = mul ((p n : ℂ), g n) (A n) := fun n => rfl
  have hdet : ∀ n, det (A n) = 1 := fun n => by
    induction n with
    | zero => simp [A, det]
    | succ n ih =>
      have h1 : ‖g n‖ = ‖r n‖ := by
        rw [hg]; simp only [norm_mul]; rw [← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
      rw [hA, det_mul, ih, mul_one, det, normSq_ofReal, Real.mul_self_sqrt (by positivity),
        normSq_eq_norm_sq, h1]
      ring
  have hPQ : ∀ n ≤ N, ‖(A n).1 - 1‖ ≤ 2 * (n * ρ) ^ 2 ∧
      ‖(A n).2 - ∑ k ∈ range n, g k‖ ≤ 2 * (n * ρ) ^ 2 := fun n => by
    induction n with
    | zero => intro _; simp [A]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨p0, p1⟩ := sqrt_sub_one_le (r n) (hρ n)
      have hp : ‖((p n : ℂ))‖ = 1 + (p n - 1) := by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      have hp1 : ‖((p n : ℂ) - 1)‖ ≤ ρ ^ 2 / 2 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg p0]; exact p1
      have hG1 : ‖∑ k ∈ range n, g k‖ ≤ n * ρ := by
        refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hgn k).trans ?_)
        rw [sum_const, card_range, nsmul_eq_mul]
      set x := (n : ℝ) * ρ
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        have : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
        exact (mul_le_mul_of_nonneg_right this hρ0).trans hN
      have hx2 : x ^ 2 ≤ x := by nlinarith
      have hQ : ‖(A n).2‖ ≤ 3 * x := by
        have := norm_add_le ((A n).2 - ∑ k ∈ range n, g k) (∑ k ∈ range n, g k)
        rw [sub_add_cancel] at this; linarith
      have hpp : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * x ^ 2 → ‖((p n : ℂ))‖ * y ≤ 2 * x ^ 2 + ρ ^ 2 :=
        fun y hy0 hy => by
        rw [hp, add_mul, one_mul]
        have : (p n - 1) * y ≤ ρ ^ 2 / 2 * 2 := mul_le_mul p1 (by linarith) hy0 (by positivity)
        linarith
      have e0 : ((n + 1 : ℕ) : ℝ) * ρ = x + ρ := by push_cast; ring
      have hexp : 2 * (x + ρ) ^ 2 = 2 * x ^ 2 + 4 * (ρ * x) + 2 * ρ ^ 2 := by ring
      rw [hA, e0, hexp]
      constructor
      · have e : (mul ((p n : ℂ), g n) (A n)).1 - 1
            = p n * ((A n).1 - 1) + ((p n : ℂ) - 1) + g n * conj (A n).2 := by
          simp only [mul]; ring
        rw [e]
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_mul, norm_conj]
        have h3 := hpp _ (norm_nonneg _) h1
        have h4 : ‖g n‖ * ‖(A n).2‖ ≤ ρ * (3 * x) := mul_le_mul (hgn n) hQ (norm_nonneg _) hρ0
        have h5 : 0 ≤ ρ * x := by positivity
        linarith [sq_nonneg ρ]
      · have e : (mul ((p n : ℂ), g n) (A n)).2 - ∑ k ∈ range (n + 1), g k
            = p n * ((A n).2 - ∑ k ∈ range n, g k) + ((p n : ℂ) - 1) * ∑ k ∈ range n, g k
              + g n * conj ((A n).1 - 1) := by
          rw [sum_range_succ]; simp only [mul, map_sub, map_one]; ring
        rw [e]
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_conj]
        have h3 := hpp _ (norm_nonneg _) h2
        have h4 : ‖g n‖ * ‖(A n).1 - 1‖ ≤ ρ * (2 * x) :=
          mul_le_mul (hgn n) (h1.trans (by linarith)) (norm_nonneg _) hρ0
        have h5 : ‖((p n : ℂ) - 1)‖ * ‖∑ k ∈ range n, g k‖ ≤ ρ ^ 2 / 2 * 1 :=
          mul_le_mul hp1 (hG1.trans hx1) (norm_nonneg _) (by positivity)
        have h6 : 0 ≤ ρ * x := by positivity
        linarith [sq_nonneg ρ]
  obtain ⟨b1, b2⟩ := hPQ N le_rfl
  have hre : 1 < |(A N).1.re| := by
    have h1 : |(A N).1.im| ≤ 2 * (N * ρ) ^ 2 := by
      have := (abs_im_le_norm ((A N).1 - 1)).trans b1
      simpa using this
    have h2 : 2 * (N * ρ) ^ 2 < ‖(A N).2‖ := by
      have h3 := norm_sub_norm_le (∑ k ∈ range N, g k) (A N).2
      rw [norm_sub_rev] at h3
      linarith
    have h3 : (A N).1.re ^ 2 + (A N).1.im ^ 2 - ‖(A N).2‖ ^ 2 = 1 := by
      have := hdet N
      rw [det, normSq_apply, normSq_eq_norm_sq] at this
      linarith
    have h4 : (A N).1.im ^ 2 < ‖(A N).2‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (h1.trans_lt h2) (abs_nonneg _) two_ne_zero
    have h5 : 1 < |(A N).1.re| ^ 2 := by rw [sq_abs]; linarith
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg (A N).1.re]
  obtain ⟨l, w, hl, hw, he⟩ := exists_eigenvector (P := (A N).1) (Q := (A N).2) (hdet N) hre
  let z : ℕ → ℂ := fun n => Nat.rec w (fun m a => step θ (r m) a) n
  have hz : ∀ n, z (n + 1) = step θ (r n) (z n) := fun n => rfl
  have hrk : ∀ k n, r (n + k * N) = r n := fun k n => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hr, ih]
  -- one period in the rotating frame
  have hframe : ∀ k n : ℕ, exp (-((n * θ : ℝ) : ℂ) * I) * z (n + k * N) = act (A n) (z (k * N)) := by
    intro k n
    induction n with
    | zero => simp [A, act]
    | succ n ih =>
      have h1 := rotating_step (θ := fun _ => θ) (r := r) (z := fun n => z (n + k * N))
        (fun n => by
          show z (n + 1 + k * N) = _
          rw [show n + 1 + k * N = n + k * N + 1 by ring, hz, hrk]) n
      simp only [sum_const, card_range, nsmul_eq_mul] at h1
      rw [hA, act_mul, ← ih, h1]
      rfl
  have hsign : ‖exp (-((N * θ : ℝ) : ℂ) * I)‖ = 1 := by
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have hsq : exp (-((N * θ : ℝ) : ℂ) * I) = ((-1 : ℝ) ^ j : ℝ) := by
    rw [hj, show -((j * Real.pi : ℝ) : ℂ) * I = -(j * (Real.pi * I)) by push_cast; ring, exp_neg,
      Complex.exp_int_mul, exp_pi_mul_I]
    push_cast
    rw [← inv_zpow]; norm_num
  have hper : ∀ k, ∃ s : ℝ, |s| = |l| ^ k ∧ z (k * N) = s * w := fun k => by
    induction k with
    | zero => exact ⟨1, by simp, by simp [z]⟩
    | succ k ih =>
      obtain ⟨s, hs, hk⟩ := ih
      have h1 := hframe k N
      rw [hk, hsq] at h1
      have h2 : act (A N) (s * w) = s * (l * w) := by
        have : act (A N) (s * w) = s * act (A N) w := by
          simp only [act, map_mul, conj_ofReal]; ring
        rw [this]; congr 1
      have h3 : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
        rw [← mul_zpow]; norm_num
      refine ⟨(-1 : ℝ) ^ j * (s * l), ?_, ?_⟩
      · rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_mul, hs, pow_succ]
      · rw [show (k + 1) * N = N + k * N by ring]
        rw [h2] at h1
        have h3' : (((-1 : ℝ) ^ j : ℝ) : ℂ) * (((-1 : ℝ) ^ j : ℝ) : ℂ) = 1 := by
          rw [← ofReal_mul, h3, ofReal_one]
        rw [ofReal_mul, ofReal_mul]
        linear_combination (((-1 : ℝ) ^ j : ℝ) : ℂ) * h1 - z (N + k * N) * h3'
  refine ⟨|l|, z, hl, hw, hz, fun k => ?_⟩
  obtain ⟨s, hs, hk⟩ := hper k
  rw [hk, norm_mul, norm_real, Real.norm_eq_abs, hs]; rfl

end Geomnum.StrainedRotation
