/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.QuinticSpline
import Mathlib.Algebra.Field.GeomSum

/-!
# Error of a periodic spline table from a comparison with twice the nodes

`f(t) = ∑ f_m e^{i 2π m t/n}` with `|m| < n/2` is tabulated by a periodic quintic spline `a` through its values at the `n`
nodes `t = j` and by another one, `b`, through the `2n` nodes `t = j/2`. All slopes are taken at the `2n` points
`t = j + 1/4` and `t = j + 3/4`, the middles of the cells of `b`. `T²`, `D²`, `G²` and `X²` are the sums over these points of
the squared error of the slope of `a`, of the squared difference of the slopes of `a` and `b`, and of the squares of the
slope of `b` and of `f'`.

* `comparison_bounds`: `(99/100) T ≤ D ≤ (101/100) T`.
* `error_le_of_comparison`: `D ≤ δ G` implies `T ≤ (34/33) δ X`.
* `invisible_harmonic`: for the harmonic `m = 2n` both splines are constant and `D = 0`, while the error is 100 %.
  The bound on `|m|` cannot be dropped.
-/

open Real Set Finset

namespace Geomnum

/-- Orthogonality of harmonics with `|m| < n/2` on `n` points. -/
lemma sum_norm_sq_modes {n : ℕ} (hn : 0 < n) {F : Finset ℤ} (hF : ∀ m ∈ F, 2 * |m| < n) (g : ℤ → ℂ) :
    ∑ j ∈ range n, ‖∑ m ∈ F, g m * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ))‖ ^ 2 =
      n * ∑ m ∈ F, ‖g m‖ ^ 2 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have orth : ∀ m ∈ F, ∀ l ∈ F, ∑ j ∈ range n, Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (2 * π * l / n * (j : ℤ) : ℝ))) = if m = l then (n : ℂ) else 0 := by
    intro m hm l hl
    have e : ∀ j ∈ range n, Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (2 * π * l / n * (j : ℤ) : ℝ))) =
        Complex.exp (2 * π * Complex.I * ((m - l : ℤ) : ℂ) / n) ^ j := fun j _ => by
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
      refine congrArg Complex.exp ?_
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; field_simp; ring
    rw [Finset.sum_congr rfl e]
    split_ifs with h
    · simp [h]
    · have ne : Complex.exp (2 * π * Complex.I * ((m - l : ℤ) : ℂ) / n) ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
        have p : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        have : ((m - l : ℤ) : ℂ) = ((k * n : ℤ) : ℂ) := by
          field_simp at hk
          push_cast at hk ⊢
          linear_combination hk
        have hk' : m - l = k * n := by exact_mod_cast this
        have b1 := hF m hm
        have b2 := hF l hl
        have ab : |m - l| < n := by
          have := abs_sub m l
          omega
        rcases eq_or_ne k 0 with rfl | k0
        · apply h; linarith
        · rw [hk', abs_mul, Nat.abs_cast] at ab
          nlinarith [Int.one_le_abs k0]
      rw [geom_sum_eq ne, ← Complex.exp_nat_mul]
      have : (n : ℂ) * (2 * π * Complex.I * ((m - l : ℤ) : ℂ) / n) = ((m - l : ℤ) : ℂ) * (2 * π * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp
  have : ((∑ j ∈ range n, ‖∑ m ∈ F, g m * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((n * ∑ m ∈ F, ‖g m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm]
    calc _ = ∑ l ∈ F, g m * (starRingEnd ℂ) (g l) * (if m = l then (n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← orth m hm l hl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]; exact mul_mul_mul_comm _ _ _ _
      _ = _ := by simp [hm]; ring
  exact_mod_cast this

/-- The tabulated function in units of the distance of the coarse nodes. -/
noncomputable def modeSum (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ F, f m * Complex.exp (Complex.I * (2 * π * m / n * t : ℝ))

/-- Its derivative. -/
noncomputable def modeSlope (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ F, f m * (Complex.I * (2 * π * m / n : ℝ) * Complex.exp (Complex.I * (2 * π * m / n * t : ℝ)))

theorem hasDerivAt_modeSum (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (modeSum F f n) (modeSlope F f n t) t := by
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h : HasDerivAt (fun t : ℝ => Complex.I * ((2 * π * m / n * t : ℝ) : ℂ)) (Complex.I * (2 * π * m / n : ℝ)) t := by
    have := ((hasDerivAt_id t).const_mul (2 * π * m / n)).ofReal_comp.const_mul Complex.I
    simpa using this
  exact (h.cexp.const_mul (f m)).congr_deriv (by ring)

/-- Sum of `|u|²` over the points `j + 1/4` and `j + 3/4`, `j < n`. -/
noncomputable def pointSum (n : ℕ) (u₁ u₃ : ℕ → ℂ) : ℝ := ∑ j ∈ range n, (‖u₁ j‖ ^ 2 + ‖u₃ j‖ ^ 2)

lemma pointSum_modes {n : ℕ} (hn : 0 < n) {F : Finset ℤ} (hF : ∀ m ∈ F, 2 * |m| < n) {u₁ u₃ : ℕ → ℂ} (g₁ g₃ : ℤ → ℂ)
    (h₁ : ∀ j, u₁ j = ∑ m ∈ F, g₁ m * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)))
    (h₃ : ∀ j, u₃ j = ∑ m ∈ F, g₃ m * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ))) :
    pointSum n u₁ u₃ = n * ∑ m ∈ F, (‖g₁ m‖ ^ 2 + ‖g₃ m‖ ^ 2) := by
  simp only [pointSum, h₁, h₃]
  rw [Finset.sum_add_distrib, sum_norm_sq_modes hn hF, sum_norm_sq_modes hn hF, Finset.sum_add_distrib, mul_add]

section Comparison

variable {n : ℕ} {F : Finset ℤ} {f : ℤ → ℂ} {a b : ℤ → Fin 6 → ℂ}

/-- The two splines of the comparison. The nodes of `b` have the distance 1/2. -/
structure SplinePair (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) (a b : ℤ → Fin 6 → ℂ) : Prop where
  pos : 0 < n
  modes : ∀ m ∈ F, 2 * |m| < n
  coarse : QuinticSpline a n
  fine : QuinticSpline b (2 * n)
  coarse_nodes : ∀ j : ℤ, a j 0 = modeSum F f n j
  fine_nodes : ∀ j : ℤ, b j 0 = modeSum F f n (j / 2)

/-- `T²`: squared error of the slope of the coarse table. -/
noncomputable def tableError (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) (a : ℤ → Fin 6 → ℂ) : ℝ :=
  pointSum n (fun j => cellSlope (a j) (1 / 4) - modeSlope F f n (j + 1 / 4))
    (fun j => cellSlope (a j) (3 / 4) - modeSlope F f n (j + 3 / 4))

/-- `D²`: squared difference of the slopes of both tables. -/
noncomputable def tableDifference (n : ℕ) (a b : ℤ → Fin 6 → ℂ) : ℝ :=
  pointSum n (fun j => cellSlope (a j) (1 / 4) - 2 * cellSlope (b (2 * j)) (1 / 2))
    (fun j => cellSlope (a j) (3 / 4) - 2 * cellSlope (b (2 * j + 1)) (1 / 2))

/-- `G²`: squared slope of the fine table. -/
noncomputable def fineSlopeSq (n : ℕ) (b : ℤ → Fin 6 → ℂ) : ℝ :=
  pointSum n (fun j => 2 * cellSlope (b (2 * j)) (1 / 2)) (fun j => 2 * cellSlope (b (2 * j + 1)) (1 / 2))

/-- `X²`: squared exact slope. -/
noncomputable def exactSlopeSq (F : Finset ℤ) (f : ℤ → ℂ) (n : ℕ) : ℝ :=
  pointSum n (fun j => modeSlope F f n (j + 1 / 4)) (fun j => modeSlope F f n (j + 3 / 4))

lemma cellSlope_sum (F : Finset ℤ) (A : ℤ → Fin 6 → ℂ) (g : ℤ → ℂ) (t : ℝ) :
    cellSlope (fun k => ∑ m ∈ F, g m * A m k) t = ∑ m ∈ F, g m * cellSlope (A m) t := by
  simp only [cellSlope, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma cellSlope_harmonic (x : ℝ) (j : ℤ) (t : ℝ) :
    cellSlope (harmonicSpline x j) t = Complex.exp (Complex.I * (x * j : ℝ)) * cellSlope (harmonicCell x) t := by
  simp only [cellSlope, harmonicSpline]; ring

/-- Slope of the harmonic `e^{i x t}`. -/
noncomputable def exactMode (x t : ℝ) : ℂ := Complex.I * x * Complex.exp (Complex.I * (x * t : ℝ))

/-- Slope of its spline with the nodes `j/2`, at `t ∈ {1/4, 3/4}`. -/
noncomputable def fineMode (x t : ℝ) : ℂ :=
  2 * cellSlope (harmonicCell (x / 2)) (1 / 2) * Complex.exp (Complex.I * (x * (t - 1 / 4) : ℝ))

lemma mode_bounds {x : ℝ} (hx : |x| ≤ π) {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) :
    ‖fineMode x t - exactMode x t‖ ≤ 1 / 100 * ‖cellSlope (harmonicCell x) t - exactMode x t‖ ∧
      ‖fineMode x t - exactMode x t‖ ≤ 1 / 50 * ‖exactMode x t‖ := by
  have unit : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℝ))‖ = 1 := fun y => by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have e : fineMode x t - exactMode x t = (2 * cellSlope (harmonicCell (x / 2)) (1 / 2) -
      Complex.I * x * Complex.exp (Complex.I * (x / 4 : ℝ))) * Complex.exp (Complex.I * (x * (t - 1 / 4) : ℝ)) := by
    have : Complex.exp (Complex.I * (x * t : ℝ)) =
        Complex.exp (Complex.I * (x / 4 : ℝ)) * Complex.exp (Complex.I * (x * (t - 1 / 4) : ℝ)) := by
      rw [← Complex.exp_add]; refine congrArg Complex.exp ?_; push_cast; ring
    rw [fineMode, exactMode, this]; ring
  obtain ⟨r1, r2⟩ := fine_le_coarse hx
  obtain ⟨c1, c3⟩ := coarse_error_ge x
  rw [e, norm_mul, unit, mul_one, fine_error_eq]
  have nx : ‖exactMode x t‖ = |x| := by
    rw [exactMode, norm_mul, unit, norm_mul, Complex.norm_I, Complex.norm_real]; simp
  constructor
  · rcases ht with rfl | rfl
    · rw [exactMode, show x * (1 / 4) = x / 4 by ring]; linarith
    · rw [exactMode, show x * (3 / 4) = 3 * x / 4 by ring]; linarith
  · rw [nx]; linarith

namespace SplinePair

lemma coarse_slope (h : SplinePair F f n a b) (j : ℕ) (t : ℝ) : cellSlope (a j) t =
    ∑ m ∈ F, f m * cellSlope (harmonicCell (2 * π * m / n)) t *
      Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) := by
  have : a j = fun k => ∑ m ∈ F, f m * harmonicSpline (2 * π * m / n) j k :=
    funext fun k => h.coarse.eq_harmonic h.pos F f h.coarse_nodes j k
  rw [this, cellSlope_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [cellSlope_harmonic]; ring

lemma fine_slope (h : SplinePair F f n a b) (i : ℤ) (j : ℕ) {t : ℝ} (hi : (i : ℝ) / 2 = j + (t - 1 / 4)) :
    2 * cellSlope (b i) (1 / 2) =
    ∑ m ∈ F, f m * fineMode (2 * π * m / n) t * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have : b i = fun k => ∑ m ∈ F, f m * harmonicSpline (2 * π * m / (2 * n : ℕ)) i k :=
    funext fun k => h.fine.eq_harmonic (by linarith [h.pos]) F f (fun j => by
      rw [h.fine_nodes, modeSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 4; push_cast; field_simp) i k
  rw [this, cellSlope_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hx : 2 * π * m / (2 * n : ℕ) = 2 * π * m / n / 2 := by push_cast; field_simp
  rw [cellSlope_harmonic, hx, fineMode]
  have : Complex.exp (Complex.I * (2 * π * m / n / 2 * i : ℝ)) =
      Complex.exp (Complex.I * (2 * π * m / n * (t - 1 / 4) : ℝ)) *
        Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) := by
    rw [← Complex.exp_add]
    refine congrArg Complex.exp ?_
    rw [show 2 * π * m / n / 2 * (i : ℝ) = 2 * π * m / n * (j + (t - 1 / 4)) by rw [← hi]; ring]
    push_cast; ring
  rw [this]; ring

omit a b in
lemma exact_slope (F : Finset ℤ) (f : ℤ → ℂ) (n j : ℕ) (t : ℝ) : modeSlope F f n (j + t) =
    ∑ m ∈ F, f m * exactMode (2 * π * m / n) t * Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have : Complex.exp (Complex.I * (2 * π * m / n * (j + t) : ℝ)) = Complex.exp (Complex.I * (2 * π * m / n * t : ℝ)) *
      Complex.exp (Complex.I * (2 * π * m / n * (j : ℤ) : ℝ)) := by
    rw [← Complex.exp_add]; refine congrArg Complex.exp ?_; push_cast; ring
  rw [this, exactMode]; ring

lemma phase_le (h : SplinePair F f n a b) {m : ℤ} (hm : m ∈ F) : |2 * π * m / n| ≤ π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have : (2 : ℝ) * |(m : ℝ)| < n := by exact_mod_cast h.modes m hm
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hn, div_le_iff₀ hn]
  nlinarith [pi_pos]

/-- The four sums by harmonics. -/
lemma sums (h : SplinePair F f n a b) :
    (tableError F f n a = n * ∑ m ∈ F, (‖f m * (cellSlope (harmonicCell (2 * π * m / n)) (1 / 4) -
        exactMode (2 * π * m / n) (1 / 4))‖ ^ 2 + ‖f m * (cellSlope (harmonicCell (2 * π * m / n)) (3 / 4) -
        exactMode (2 * π * m / n) (3 / 4))‖ ^ 2)) ∧
    (tableDifference n a b = n * ∑ m ∈ F, (‖f m * (cellSlope (harmonicCell (2 * π * m / n)) (1 / 4) -
        fineMode (2 * π * m / n) (1 / 4))‖ ^ 2 + ‖f m * (cellSlope (harmonicCell (2 * π * m / n)) (3 / 4) -
        fineMode (2 * π * m / n) (3 / 4))‖ ^ 2)) ∧
    (fineSlopeSq n b = n * ∑ m ∈ F, (‖f m * fineMode (2 * π * m / n) (1 / 4)‖ ^ 2 +
        ‖f m * fineMode (2 * π * m / n) (3 / 4)‖ ^ 2)) ∧
    (exactSlopeSq F f n = n * ∑ m ∈ F, (‖f m * exactMode (2 * π * m / n) (1 / 4)‖ ^ 2 +
        ‖f m * exactMode (2 * π * m / n) (3 / 4)‖ ^ 2)) := by
  have g1 : ∀ j : ℕ, 2 * cellSlope (b (2 * j)) (1 / 2) = _ := fun j =>
    h.fine_slope (2 * j) j (t := 1 / 4) (by push_cast; ring)
  have g3 : ∀ j : ℕ, 2 * cellSlope (b (2 * j + 1)) (1 / 2) = _ := fun j =>
    h.fine_slope (2 * j + 1) j (t := 3 / 4) (by push_cast; ring)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine pointSum_modes h.pos h.modes _ _ (fun j => ?_) (fun j => ?_)
  · rw [h.coarse_slope, exact_slope, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [h.coarse_slope, exact_slope, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [h.coarse_slope, g1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [h.coarse_slope, g3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [g1]
  · rw [g3]
  · rw [exact_slope]
  · rw [exact_slope]

omit a b in
lemma sum_scale {g₁ g₃ k₁ k₃ : ℤ → ℂ} {c : ℝ} (h₁ : ∀ m ∈ F, ‖g₁ m‖ ≤ c * ‖k₁ m‖)
    (h₃ : ∀ m ∈ F, ‖g₃ m‖ ≤ c * ‖k₃ m‖) :
    (n : ℝ) * ∑ m ∈ F, (‖f m * g₁ m‖ ^ 2 + ‖f m * g₃ m‖ ^ 2) ≤
      c ^ 2 * (n * ∑ m ∈ F, (‖f m * k₁ m‖ ^ 2 + ‖f m * k₃ m‖ ^ 2)) := by
  rw [mul_left_comm, Finset.mul_sum _ _ (c ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (Nat.cast_nonneg _)
  have p : ∀ z k : ℂ, ‖z‖ ≤ c * ‖k‖ → ‖f m * z‖ ^ 2 ≤ c ^ 2 * ‖f m * k‖ ^ 2 := fun z k hz => by
    rw [norm_mul, norm_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ ‖f m‖ * (c * ‖k‖) := by gcongr
      _ = _ := by ring
  rw [mul_add]
  exact add_le_add (p _ _ (h₁ m hm)) (p _ _ (h₃ m hm))

/-- **The comparison measures the error of the coarse table**: `(99/100) T ≤ D ≤ (101/100) T`. -/
theorem comparison_bounds (h : SplinePair F f n a b) :
    99 / 100 * √(tableError F f n a) ≤ √(tableDifference n a b) ∧
      √(tableDifference n a b) ≤ 101 / 100 * √(tableError F f n a) := by
  obtain ⟨hT, hD, -, -⟩ := h.sums
  have key : ∀ t : ℝ, (t = 1 / 4 ∨ t = 3 / 4) → ∀ m ∈ F,
      ‖cellSlope (harmonicCell (2 * π * m / n)) t - exactMode (2 * π * m / n) t‖ ≤
        100 / 99 * ‖cellSlope (harmonicCell (2 * π * m / n)) t - fineMode (2 * π * m / n) t‖ ∧
      ‖cellSlope (harmonicCell (2 * π * m / n)) t - fineMode (2 * π * m / n) t‖ ≤
        101 / 100 * ‖cellSlope (harmonicCell (2 * π * m / n)) t - exactMode (2 * π * m / n) t‖ := fun t ht m hm => by
    obtain ⟨r, -⟩ := mode_bounds (h.phase_le hm) ht
    set c := cellSlope (harmonicCell (2 * π * m / n)) t
    have t1 := norm_sub_le_norm_sub_add_norm_sub c (fineMode (2 * π * m / n) t) (exactMode (2 * π * m / n) t)
    have t2 := norm_sub_le_norm_sub_add_norm_sub c (exactMode (2 * π * m / n) t) (fineMode (2 * π * m / n) t)
    rw [norm_sub_rev (exactMode _ _)] at t2
    constructor <;> linarith
  have up := sum_scale (n := n) (f := f) (fun m hm => (key _ (Or.inl rfl) m hm).2)
    fun m hm => (key _ (Or.inr rfl) m hm).2
  have lo := sum_scale (n := n) (f := f) (fun m hm => (key _ (Or.inl rfl) m hm).1)
    fun m hm => (key _ (Or.inr rfl) m hm).1
  rw [← hT, ← hD] at up lo
  constructor
  · have := sqrt_le_sqrt lo
    rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)] at this
    linarith
  · have := sqrt_le_sqrt up
    rwa [sqrt_mul (by positivity), sqrt_sq (by norm_num)] at this

/-- **Accepted table.** If the slopes differ by at most the fraction `δ` of the slope of the fine table, the error of the
coarse table is at most `(34/33) δ` of the exact slope. -/
theorem error_le_of_comparison (h : SplinePair F f n a b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : √(tableDifference n a b) ≤ δ * √(fineSlopeSq n b)) :
    √(tableError F f n a) ≤ 34 / 33 * δ * √(exactSlopeSq F f n) := by
  obtain ⟨-, -, hG, hX⟩ := h.sums
  have key : ∀ t : ℝ, (t = 1 / 4 ∨ t = 3 / 4) → ∀ m ∈ F,
      ‖fineMode (2 * π * m / n) t‖ ≤ 51 / 50 * ‖exactMode (2 * π * m / n) t‖ := fun t ht m hm => by
    obtain ⟨-, r⟩ := mode_bounds (h.phase_le hm) ht
    linarith [norm_sub_norm_le (fineMode (2 * π * m / n) t) (exactMode (2 * π * m / n) t)]
  have up := sum_scale (n := n) (f := f) (key _ (Or.inl rfl)) (key _ (Or.inr rfl))
  rw [← hG, ← hX] at up
  have g := sqrt_le_sqrt up
  rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)] at g
  have := mul_le_mul_of_nonneg_left g hδ
  linarith [h.comparison_bounds.1]

end SplinePair

/-- **Invisible harmonic.** Both splines through `e^{i 2π (2n) t/n}` are the constant 1, so that the comparison shows
nothing, while the slope of the function is not 0 anywhere. -/
theorem invisible_harmonic (hn : 0 < n) (ha : QuinticSpline a n) (hb : QuinticSpline b (2 * n))
    (h0 : ∀ j : ℤ, a j 0 = modeSum {(2 * n : ℤ)} 1 n j) (h1 : ∀ j : ℤ, b j 0 = modeSum {(2 * n : ℤ)} 1 n (j / 2)) :
    tableDifference n a b = 0 ∧ ∀ j t, cellSlope (a j) t = 0 ∧ ‖modeSlope {(2 * n : ℤ)} 1 n t‖ = 4 * π := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have const : ∀ N : ℕ, QuinticSpline (fun _ k => if k = 0 then 1 else 0) N := fun N => by
    constructor <;> intros <;> simp
  have node : ∀ (t : ℝ) (k : ℤ), 2 * t = k → modeSum {(2 * n : ℤ)} 1 n t = 1 := fun t k hk => by
    simp only [modeSum, Finset.sum_singleton, Pi.one_apply, one_mul]
    rw [← Complex.exp_int_mul_two_pi_mul_I k]
    refine congrArg Complex.exp ?_
    rw [show 2 * π * ((2 * n : ℤ) : ℝ) / n * t = 2 * π * k by rw [← hk]; push_cast; field_simp]
    push_cast; ring
  have ea := ha.eq_of_nodes (const n) hn fun j => by simp [h0, node j (2 * j) (by push_cast; ring)]
  have eb := hb.eq_of_nodes (const (2 * n)) (by omega) fun j => by simp [h1, node (j / 2) j (by ring)]
  refine ⟨by simp [tableDifference, pointSum, ea, eb, cellSlope], fun j t => ⟨by simp [ea, cellSlope], ?_⟩⟩
  simp only [modeSlope, Finset.sum_singleton, Pi.one_apply, one_mul]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    show 2 * π * ((2 * n : ℤ) : ℝ) / n = 4 * π by push_cast; field_simp; ring, norm_eq_abs,
    abs_of_pos (by positivity)]
  ring

end Comparison

end Geomnum
