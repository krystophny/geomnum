/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic quintic splines through a harmonic

Nodes have distance 1. A spline has the coefficients `a j k`, `k ≤ 5`, on the cell `[j, j + 1]`, where its value is
`∑ a j k t^k`. The value and four derivatives are continuous at the nodes (`QuinticSpline`).

* `QuinticSpline.eq_of_nodes`: the values at the nodes determine a periodic spline.
* `QuinticSpline.eq_harmonic`: the spline through `e^{i x j}`, `x = 2π m/n`, in closed form.
* `slope_node`: its slope at the nodes is `i λ(x) e^{i x j}` instead of `i x e^{i x j}`, with
  `λ = 10 c s (c² + 2)/(2 c⁴ + 11 c² + 2)`, `c = cos (x/2)`, `s = sin (x/2)`.
* `nodeError_monotoneOn`, `nodeError_half`, `nodeError_pi`: the relative error `1 - λ(x)/x` increases on `(0, π]` from 0 to
  1, and twice the nodes reduce it at least by the factor 64.
* `fine_le_coarse`: at the middle of the cells of a spline with twice the nodes its error of the slope is at most
  1/100 of the error of the coarse spline, for `|x| ≤ π`.
-/

open Real Set Finset

namespace Geomnum

/-! ### Splines -/

/-- Coefficients of a quintic spline with the period `n`: value and derivatives of order 1 to 4, divided by `k!`,
are continuous at the nodes. -/
structure QuinticSpline (a : ℤ → Fin 6 → ℂ) (n : ℕ) : Prop where
  period : ∀ j k, a (j + n) k = a j k
  c0 : ∀ j, a j 0 + a j 1 + a j 2 + a j 3 + a j 4 + a j 5 = a (j + 1) 0
  c1 : ∀ j, a j 1 + 2 * a j 2 + 3 * a j 3 + 4 * a j 4 + 5 * a j 5 = a (j + 1) 1
  c2 : ∀ j, a j 2 + 3 * a j 3 + 6 * a j 4 + 10 * a j 5 = a (j + 1) 2
  c3 : ∀ j, a j 3 + 4 * a j 4 + 10 * a j 5 = a (j + 1) 3
  c4 : ∀ j, a j 4 + 5 * a j 5 = a (j + 1) 4

/-- Value at `t` in a cell. -/
def cellValue (a : Fin 6 → ℂ) (t : ℝ) : ℂ :=
  a 0 + a 1 * t + a 2 * t ^ 2 + a 3 * t ^ 3 + a 4 * t ^ 4 + a 5 * t ^ 5

/-- Slope at `t` in a cell. -/
def cellSlope (a : Fin 6 → ℂ) (t : ℝ) : ℂ :=
  a 1 + 2 * a 2 * t + 3 * a 3 * t ^ 2 + 4 * a 4 * t ^ 3 + 5 * a 5 * t ^ 4

theorem hasDerivAt_cellValue (a : Fin 6 → ℂ) (t : ℝ) : HasDerivAt (cellValue a) (cellSlope a t) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  refine ((((((hasDerivAt_const t (a 0)).add (h.const_mul (a 1))).add ((h.pow 2).const_mul (a 2))).add
    ((h.pow 3).const_mul (a 3))).add ((h.pow 4).const_mul (a 4))).add ((h.pow 5).const_mul (a 5))).congr_deriv ?_
  simp only [cellSlope]; push_cast; ring

/-- A periodic sequence attains its largest norm. -/
lemma exists_max_of_periodic {d : ℤ → ℂ} {n : ℕ} (hn : 0 < n) (h : ∀ j, d (j + n) = d j) :
    ∃ j₀, ∀ j, ‖d j‖ ≤ ‖d j₀‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range n) (fun k : ℕ => ‖d k‖) ⟨0, by simpa using hn⟩
  refine ⟨k, fun j => ?_⟩
  have per : Function.Periodic d (n : ℤ) := h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have e : d j = d (j % n) := by
    have := per.int_mul (j / n) (j % n)
    rwa [Int.cast_id, show j % n + j / n * n = j by rw [mul_comm]; exact Int.emod_add_mul_ediv j n] at this
  have p := Int.emod_nonneg j hn'.ne'
  have l := Int.emod_lt_of_pos j hn'
  have := hk (j % n).toNat (Finset.mem_range.2 (by omega))
  rwa [Int.toNat_of_nonneg p, ← e] at this

/-- `d(j-2) + 26 d(j-1) + 66 d(j) + 26 d(j+1) + d(j+2) = 0` has only the periodic solution 0. -/
lemma eq_zero_of_band {d : ℤ → ℂ} {n : ℕ} (hn : 0 < n) (h : ∀ j, d (j + n) = d j)
    (band : ∀ j, d j + 26 * d (j + 1) + 66 * d (j + 1 + 1) + 26 * d (j + 1 + 1 + 1) + d (j + 1 + 1 + 1 + 1) = 0)
    (j : ℤ) : d j = 0 := by
  obtain ⟨k, hk⟩ := exists_max_of_periodic hn h
  have b := band (k - 1 - 1)
  simp only [sub_add_cancel] at b
  have e : (66 : ℂ) * d k = -(d (k - 1 - 1) + 26 * d (k - 1) + 26 * d (k + 1) + d (k + 1 + 1)) := by
    linear_combination b
  have n1 := congrArg norm e
  rw [norm_neg, norm_mul] at n1
  have t1 := norm_add_le (d (k - 1 - 1) + 26 * d (k - 1) + 26 * d (k + 1)) (d (k + 1 + 1))
  have t2 := norm_add_le (d (k - 1 - 1) + 26 * d (k - 1)) (26 * d (k + 1))
  have t3 := norm_add_le (d (k - 1 - 1)) (26 * d (k - 1))
  rw [norm_mul] at t2 t3
  norm_num at n1 t2 t3
  have z : ‖d k‖ ≤ 0 := by linarith [hk (k - 1 - 1), hk (k - 1), hk (k + 1), hk (k + 1 + 1)]
  exact norm_le_zero_iff.1 ((hk j).trans z)

namespace QuinticSpline

variable {a b : ℤ → Fin 6 → ℂ} {n : ℕ}

lemma sub (ha : QuinticSpline a n) (hb : QuinticSpline b n) : QuinticSpline (fun j k => a j k - b j k) n where
  period j k := by simp only [ha.period, hb.period]
  c0 j := by linear_combination ha.c0 j - hb.c0 j
  c1 j := by linear_combination ha.c1 j - hb.c1 j
  c2 j := by linear_combination ha.c2 j - hb.c2 j
  c3 j := by linear_combination ha.c3 j - hb.c3 j
  c4 j := by linear_combination ha.c4 j - hb.c4 j

lemma sum {ι : Type*} (s : Finset ι) {A : ι → ℤ → Fin 6 → ℂ} (f : ι → ℂ) (h : ∀ m ∈ s, QuinticSpline (A m) n) :
    QuinticSpline (fun j k => ∑ m ∈ s, f m * A m j k) n where
  period j k := Finset.sum_congr rfl fun m hm => by rw [(h m hm).period]
  c0 j := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by linear_combination f m * (h m hm).c0 j
  c1 j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by linear_combination f m * (h m hm).c1 j
  c2 j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by linear_combination f m * (h m hm).c2 j
  c3 j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by linear_combination f m * (h m hm).c3 j
  c4 j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by linear_combination f m * (h m hm).c4 j

/-- A periodic spline that vanishes at the nodes is 0. -/
theorem eq_zero (h : QuinticSpline a n) (hn : 0 < n) (h0 : ∀ j, a j 0 = 0) (j : ℤ) (k : Fin 6) : a j k = 0 := by
  have h1 : ∀ j, a j 1 = 0 := eq_zero_of_band hn (fun j => h.period j 1) fun j => by
    linear_combination 5 * h.c0 j - 4 * h.c1 j + 3 * h.c2 j - 2 * h.c3 j + h.c4 j
      + 55 * h.c0 (j + 1) - 33 * h.c1 (j + 1) + 14 * h.c2 (j + 1) - 6 * h.c4 (j + 1)
      + 55 * h.c0 (j + 1 + 1) - 22 * h.c1 (j + 1 + 1) + 3 * h.c2 (j + 1 + 1) + 2 * h.c3 (j + 1 + 1) + h.c4 (j + 1 + 1)
      + 5 * h.c0 (j + 1 + 1 + 1) - h.c1 (j + 1 + 1 + 1)
      + 5 * (h0 (j + 1 + 1 + 1 + 1) + 10 * h0 (j + 1 + 1 + 1) - 10 * h0 (j + 1) - h0 j)
  have h2 : ∀ j, a j 2 = 0 := eq_zero_of_band hn (fun j => h.period j 2) fun j => by
    linear_combination -10 * h.c0 j + 10 * h.c1 j - 9 * h.c2 j + 7 * h.c3 j - 4 * h.c4 j
      - 30 * h.c0 (j + 1) + 40 * h.c1 (j + 1) - 33 * h.c2 (j + 1) + 16 * h.c3 (j + 1)
      + 30 * h.c0 (j + 1 + 1) + 10 * h.c1 (j + 1 + 1) - 17 * h.c2 (j + 1 + 1) + 7 * h.c3 (j + 1 + 1)
      + 4 * h.c4 (j + 1 + 1) + 10 * h.c0 (j + 1 + 1 + 1) - h.c2 (j + 1 + 1 + 1)
      + 10 * (h0 (j + 1 + 1 + 1 + 1) + 2 * h0 (j + 1 + 1 + 1) - 6 * h0 (j + 1 + 1) + 2 * h0 (j + 1) + h0 j)
  have e0 := h.c0 j
  have e1 := h.c1 j
  have e2 := h.c2 j
  rw [h0, h0, h1, h2] at e0
  rw [h1, h1, h2] at e1
  rw [h2, h2] at e2
  fin_cases k
  · exact h0 j
  · exact h1 j
  · exact h2 j
  · change a j 3 = 0; linear_combination 10 * e0 - 4 * e1 + e2
  · change a j 4 = 0; linear_combination -15 * e0 + 7 * e1 - 2 * e2
  · change a j 5 = 0; linear_combination 6 * e0 - 3 * e1 + e2

/-- **Uniqueness.** The values at the nodes determine a periodic quintic spline. -/
theorem eq_of_nodes (ha : QuinticSpline a n) (hb : QuinticSpline b n) (hn : 0 < n) (h : ∀ j, a j 0 = b j 0) : a = b := by
  funext j k
  exact sub_eq_zero.1 ((ha.sub hb).eq_zero hn (fun j => sub_eq_zero.2 (h j)) j k)

end QuinticSpline

/-! ### The spline through a harmonic -/

/-- `2 c⁴ + 11 c² + 2`. -/
def splineDen (c : ℝ) : ℝ := 2 * c ^ 4 + 11 * c ^ 2 + 2

lemma splineDen_pos (c : ℝ) : 0 < splineDen c := by unfold splineDen; positivity

/-- Coefficients about the middle of the cell, times `splineDen c`. -/
noncomputable def midCoeff (C S : ℂ) : Fin 6 → ℂ :=
  ![C * (C ^ 4 + 58 * C ^ 2 + 61) / 8, Complex.I * 5 * S * (C ^ 4 + 18 * C ^ 2 + 5) / 4,
    -5 * C * S ^ 2 * (C ^ 2 + 5), -10 * Complex.I * S ^ 3 * (1 + C ^ 2), 10 * C * S ^ 4, 4 * Complex.I * S ^ 5]

/-- Coefficients about the left node from those about the middle. -/
noncomputable def shiftCoeff (b : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![b 0 - b 1 / 2 + b 2 / 4 - b 3 / 8 + b 4 / 16 - b 5 / 32,
    b 1 - b 2 + 3 * b 3 / 4 - b 4 / 2 + 5 * b 5 / 16,
    b 2 - 3 * b 3 / 2 + 3 * b 4 / 2 - 5 * b 5 / 4,
    b 3 - 2 * b 4 + 5 * b 5 / 2,
    b 4 - 5 * b 5 / 2,
    b 5]

/-- Cell 0 of the spline through `e^{i x j}`. -/
noncomputable def harmonicCell (x : ℝ) (k : Fin 6) : ℂ :=
  Complex.exp (Complex.I * (x / 2 : ℝ)) * ((splineDen (cos (x / 2)))⁻¹ : ℝ) *
    shiftCoeff (midCoeff (cos (x / 2) : ℝ) (sin (x / 2) : ℝ)) k

/-- The spline through `e^{i x j}`. -/
noncomputable def harmonicSpline (x : ℝ) (j : ℤ) (k : Fin 6) : ℂ :=
  Complex.exp (Complex.I * (x * j : ℝ)) * harmonicCell x k

lemma exp_I_mul (y : ℝ) : Complex.exp (Complex.I * y) = (cos y : ℝ) + Complex.I * (sin y : ℝ) := by
  rw [mul_comm, Complex.exp_mul_I]; push_cast; ring

lemma cos_sin_complex (y : ℝ) : ((sin y : ℝ) : ℂ) ^ 2 + ((cos y : ℝ) : ℂ) ^ 2 - 1 = 0 := by
  exact_mod_cast sub_eq_zero.2 (sin_sq_add_cos_sq y)

lemma harmonicCell_zero (x : ℝ) : harmonicCell x 0 = 1 := by
  have hi : Complex.I ^ 2 + 1 = 0 := by simp
  have hs := cos_sin_complex (x / 2)
  have hD : ((splineDen (cos (x / 2)))⁻¹ : ℝ) * ((splineDen (cos (x / 2)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (splineDen_pos _).ne', Complex.ofReal_one]
  rw [harmonicCell, exp_I_mul]
  simp only [splineDen] at hD ⊢
  push_cast at hD ⊢
  simp only [shiftCoeff, midCoeff, Matrix.cons_val]
  push_cast at hs
  set C := Complex.cos (x / 2)
  set S := Complex.sin (x / 2)
  set E := (2 * C ^ 4 + 11 * C ^ 2 + 2)⁻¹
  set i := Complex.I
  linear_combination (E) * (-5*C^4*S^2/8 + 5*C^2*S^4/4 - 45*C^2*S^2/4 - S^6/8 + 5*S^4/4 - 25*S^2/8) * hi + (E) *
    (C^4/8 - C^3*S*i/2 - 3*C^2*S^2/4 + 43*C^2/8 + C*S^3*i/2 - 9*C*S*i/2 + S^4/8 - 9*S^2/8 + 2) * hs + hD

lemma harmonicCell_join (x : ℝ) :
    let a := harmonicCell x
    let z := Complex.exp (Complex.I * x)
    a 0 + a 1 + a 2 + a 3 + a 4 + a 5 = z * a 0 ∧ a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 + 5 * a 5 = z * a 1 ∧
    a 2 + 3 * a 3 + 6 * a 4 + 10 * a 5 = z * a 2 ∧ a 3 + 4 * a 4 + 10 * a 5 = z * a 3 ∧ a 4 + 5 * a 5 = z * a 4 := by
  have hi : Complex.I ^ 2 + 1 = 0 := by simp
  have hs := cos_sin_complex (x / 2)
  have hz : Complex.exp (Complex.I * x) = Complex.exp (Complex.I * (x / 2 : ℝ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hz, harmonicCell]
  generalize ((splineDen (cos (x / 2)))⁻¹ : ℝ) = E'
  rw [exp_I_mul]
  generalize ((cos (x / 2) : ℝ) : ℂ) = C at *
  generalize ((sin (x / 2) : ℝ) : ℂ) = S at *
  generalize (E' : ℂ) = E
  simp only [shiftCoeff, midCoeff, Matrix.cons_val]
  generalize Complex.I = i at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ((C + i * S) * E) * (9*C^5*S^2/8 + 5*C^4*S^3*i/8 - 5*C^3*S^4/4 + 61*C^3*S^2/4 -
      5*C^2*S^5*i/4 + 45*C^2*S^3*i/4 - 3*C*S^6/8 + 15*C*S^4/4 - 11*C*S^2/8 + S^7*i/8 - 5*S^5*i/4 + 25*S^3*i/8) *
      hi + ((C + i * S) * E) * (-C^5/8 + 3*C^4*S*i/8 + C^3*S^2/4 - 29*C^3/4 + C^2*S^3*i/4 - 9*C^2*S*i/4 +
      3*C*S^4/8 - 11*C*S^2/4 - 61*C/8 - S^5*i/8 + 5*S^3*i/4 - 25*S*i/8) * hs
  · linear_combination ((C + i * S) * E) * (-5*C^5*S^2/2 - 5*C^4*S^3*i/4 + 10*C^3*S^4 - 45*C^3*S^2 +
      15*C^2*S^5*i/2 - 45*C^2*S^3*i/2 + 5*C*S^6/2 - 10*C*S^4 - 25*C*S^2/2 - 5*S^7*i/4 + 15*S^5*i/2 - 25*S^3*i/4)
      * hi + ((C + i * S) * E) * (-5*C^4*S*i/4 - 5*C^3*S^2/2 - 45*C^2*S*i/2 - 5*C*S^4/2 + 25*C*S^2/2 + 5*S^5*i/4
      - 5*S^3*i - 25*S*i/4) * hs
  · linear_combination ((C + i * S) * E) * (-25*C^3*S^4 - 15*C^2*S^5*i - 5*C*S^6 - 5*C*S^4 + 5*S^7*i - 15*S^5*i)
      * hi + ((C + i * S) * E) * (5*C^3*S^2 - 5*C^2*S^3*i + 5*C*S^4 + 25*C*S^2 - 5*S^5*i + 15*S^3*i) * hs
  · linear_combination ((C + i * S) * E) * (20*C^3*S^4 + 10*C^2*S^5*i + 20*C*S^4 - 10*S^7*i + 10*S^5*i) * hi +
      ((C + i * S) * E) * (10*C^2*S^3*i + 10*S^5*i + 10*S^3*i) * hs
  · linear_combination ((C + i * S) * E) * (10*C*S^6 + 10*S^7*i) * hi + ((C + i * S) * E) * (-10*C*S^4 -
      10*S^5*i) * hs

/-- `harmonicSpline (2π m/n)` is a spline with the period `n`. -/
theorem harmonicSpline_isSpline {n : ℕ} (hn : 0 < n) (m : ℤ) :
    QuinticSpline (harmonicSpline (2 * π * m / n)) n := by
  set x := 2 * π * m / n with hx
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have next : ∀ j : ℤ, Complex.exp (Complex.I * (x * (j + 1 : ℤ) : ℝ)) =
      Complex.exp (Complex.I * (x * j : ℝ)) * Complex.exp (Complex.I * x) := fun j => by
    rw [← Complex.exp_add]; refine congrArg Complex.exp ?_; push_cast; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ := harmonicCell_join x
  refine ⟨fun j k => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    simp only [harmonicSpline]
  · have : Complex.exp (Complex.I * (x * (j + n : ℤ) : ℝ)) = Complex.exp (Complex.I * (x * j : ℝ)) := by
      have e : Complex.I * ((x * (j + n : ℤ) : ℝ) : ℂ) = Complex.I * (x * j : ℝ) + m * (2 * π * Complex.I) := by
        have : x * (j + n : ℤ) = x * j + 2 * π * m := by rw [hx]; push_cast; field_simp
        rw [this]; push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]
  all_goals rw [next]
  · linear_combination Complex.exp (Complex.I * (x * j : ℝ)) * h0
  · linear_combination Complex.exp (Complex.I * (x * j : ℝ)) * h1
  · linear_combination Complex.exp (Complex.I * (x * j : ℝ)) * h2
  · linear_combination Complex.exp (Complex.I * (x * j : ℝ)) * h3
  · linear_combination Complex.exp (Complex.I * (x * j : ℝ)) * h4

@[simp] lemma harmonicSpline_zero (x : ℝ) (j : ℤ) : harmonicSpline x j 0 = Complex.exp (Complex.I * (x * j : ℝ)) := by
  rw [harmonicSpline, harmonicCell_zero, mul_one]

/-- **Closed form.** The spline with the period `n` through a sum of harmonics `f_m e^{i x j}`, `x = 2π m/n`. -/
theorem QuinticSpline.eq_harmonic {a : ℤ → Fin 6 → ℂ} {n : ℕ} (h : QuinticSpline a n) (hn : 0 < n) (F : Finset ℤ)
    (f : ℤ → ℂ) (h0 : ∀ j : ℤ, a j 0 = ∑ m ∈ F, f m * Complex.exp (Complex.I * (2 * π * m / n * j : ℝ))) (j : ℤ)
    (k : Fin 6) : a j k = ∑ m ∈ F, f m * harmonicSpline (2 * π * m / n) j k := by
  have := h.eq_of_nodes (QuinticSpline.sum F f fun m _ => harmonicSpline_isSpline hn m) hn fun j => by
    simp only [h0, harmonicSpline_zero]
  exact congrFun (congrFun this j) k

/-! ### Slope errors -/

/-- `10 c (c² + 2)/(2 c⁴ + 11 c² + 2)`. -/
noncomputable def nodeFun (c : ℝ) : ℝ := 10 * c * (c ^ 2 + 2) / splineDen c

/-- `5 (c⁴ + 18 c² + 5)/(4 (2 c⁴ + 11 c² + 2))`. -/
noncomputable def midFun (c : ℝ) : ℝ := 5 * (c ^ 4 + 18 * c ^ 2 + 5) / (4 * splineDen c)

/-- `10 C² (2 C² - 1) (5 C⁴ - 5 C² + 6)/(2 c⁴ + 11 c² + 2)` with `c = 2 C² - 1`. -/
noncomputable def quarterFun (C : ℝ) : ℝ :=
  10 * C ^ 2 * (2 * C ^ 2 - 1) * (5 * C ^ 4 - 5 * C ^ 2 + 6) / splineDen (2 * C ^ 2 - 1)

/-- **Slope at a node**: `i λ(x)` instead of `i x`. -/
theorem slope_node (x : ℝ) :
    cellSlope (harmonicCell x) 0 = Complex.I * (sin (x / 2) * nodeFun (cos (x / 2)) : ℝ) := by
  have hi : Complex.I ^ 2 + 1 = 0 := by simp
  have hs := cos_sin_complex (x / 2)
  simp only [cellSlope, harmonicCell, nodeFun, div_eq_mul_inv _ (splineDen _)]
  generalize (splineDen (cos (x / 2)))⁻¹ = E
  rw [exp_I_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero]
  generalize ((cos (x / 2) : ℝ) : ℂ) = C at *
  generalize ((sin (x / 2) : ℝ) : ℂ) = S at *
  generalize (E : ℂ) = E
  simp only [shiftCoeff, midCoeff, Matrix.cons_val]
  generalize Complex.I = i at *
  linear_combination (E) * (5*C^4*S^2/4 - 15*C^2*S^4/2 + 45*C^2*S^2/2 + 5*S^6/4 - 15*S^4/2 + 25*S^2/4) * hi +
    (E) * (5*C^3*S*i/4 + 15*C^2*S^2/4 - 15*C*S^3*i/4 + 55*C*S*i/4 - 5*S^4/4 + 25*S^2/4) * hs

/-- Slope in the middle of a cell. -/
theorem slope_mid (x : ℝ) : cellSlope (harmonicCell x) (1 / 2) =
    Complex.exp (Complex.I * (x / 2 : ℝ)) * (Complex.I * (sin (x / 2) * midFun (cos (x / 2)) : ℝ)) := by
  simp only [cellSlope, harmonicCell, midFun, mul_comm 4 (splineDen _), ← div_div, div_eq_mul_inv _ (splineDen _)]
  generalize (splineDen (cos (x / 2)))⁻¹ = E
  push_cast
  simp only [shiftCoeff, midCoeff, Matrix.cons_val]
  ring

/-- Slope at 1/4 and 3/4 of a cell, with a real `A`. -/
theorem slope_quarter (x : ℝ) : ∃ A : ℝ,
    cellSlope (harmonicCell x) (1 / 4) = Complex.exp (Complex.I * (x / 2 : ℝ)) *
      (Complex.I * A + (sin (x / 4) ^ 2 * quarterFun (cos (x / 4)) : ℝ)) ∧
    cellSlope (harmonicCell x) (3 / 4) = Complex.exp (Complex.I * (x / 2 : ℝ)) *
      (Complex.I * A - (sin (x / 4) ^ 2 * quarterFun (cos (x / 4)) : ℝ)) := by
  refine ⟨5 * sin (x / 2) * (41 * cos (x / 2) ^ 4 + 286 * cos (x / 2) ^ 2 + 57) / 64 *
    (splineDen (cos (x / 2)))⁻¹, ?_⟩
  have hc : cos (x / 2) = 2 * cos (x / 4) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have h2 : sin (x / 2) = 2 * sin (x / 4) * cos (x / 4) := by rw [← sin_two_mul]; congr 1; ring
  have hs := cos_sin_complex (x / 2)
  have eB : sin (x / 4) ^ 2 * quarterFun (cos (x / 4)) =
      5 * cos (x / 2) * sin (x / 2) ^ 2 * (5 * cos (x / 2) ^ 2 + 19) / 8 * (splineDen (cos (x / 2)))⁻¹ := by
    rw [quarterFun, hc, h2, div_eq_mul_inv]; ring
  rw [eB]
  simp only [cellSlope, harmonicCell]
  generalize (splineDen (cos (x / 2)))⁻¹ = E
  generalize Complex.exp (Complex.I * (x / 2 : ℝ)) = w
  push_cast at hs ⊢
  simp only [shiftCoeff, midCoeff, Matrix.cons_val]
  generalize Complex.cos (x / 2) = C at *
  generalize Complex.sin (x / 2) = S at *
  generalize Complex.I = i at *
  constructor
  · linear_combination (w * E) * (-125*C^2*S*i/64 - 5*C*S^2/8 + 5*S^3*i/64 - 115*S*i/64) * hs
  · linear_combination (w * E) * (-125*C^2*S*i/64 + 5*C*S^2/8 + 5*S^3*i/64 - 115*S*i/64) * hs

/-- Error of `4 y` against `sin y · quarterFun (cos y)`. -/
noncomputable def coarseDefect (y : ℝ) : ℝ := 4 * y - sin y * quarterFun (cos y)

/-- Error of `2 y` against `sin y · midFun (cos y)`. -/
noncomputable def fineDefect (y : ℝ) : ℝ := sin y * midFun (cos y) - 2 * y

lemma abs_le_norm_add_mul_I (a b : ℝ) : |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  simpa using Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)

/-- The error of the coarse slope at 1/4 and 3/4 of a cell is at least `|sin (x/4) (x - ...)|`. -/
theorem coarse_error_ge (x : ℝ) :
    |sin (x / 4) * coarseDefect (x / 4)| ≤
        ‖cellSlope (harmonicCell x) (1 / 4) - Complex.I * x * Complex.exp (Complex.I * (x / 4 : ℝ))‖ ∧
      |sin (x / 4) * coarseDefect (x / 4)| ≤
        ‖cellSlope (harmonicCell x) (3 / 4) - Complex.I * x * Complex.exp (Complex.I * (3 * x / 4 : ℝ))‖ := by
  obtain ⟨A, h1, h3⟩ := slope_quarter x
  have hi : Complex.I ^ 2 + 1 = 0 := by simp
  have unit : ∀ z : ℂ, ‖Complex.exp (Complex.I * (x / 2 : ℝ)) * z‖ = ‖z‖ := fun z => by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e1 : Complex.exp (Complex.I * (x / 4 : ℝ)) =
      Complex.exp (Complex.I * (x / 2 : ℝ)) * ((cos (x / 4) : ℝ) - Complex.I * (sin (x / 4) : ℝ)) := by
    have : ((cos (x / 4) : ℝ) : ℂ) - Complex.I * (sin (x / 4) : ℝ) = Complex.exp (Complex.I * (-(x / 4) : ℝ)) := by
      rw [exp_I_mul, cos_neg, sin_neg]; push_cast; ring
    rw [this, ← Complex.exp_add]; refine congrArg Complex.exp ?_; push_cast; ring
  have e3 : Complex.exp (Complex.I * (3 * x / 4 : ℝ)) =
      Complex.exp (Complex.I * (x / 2 : ℝ)) * ((cos (x / 4) : ℝ) + Complex.I * (sin (x / 4) : ℝ)) := by
    rw [← exp_I_mul, ← Complex.exp_add]; refine congrArg Complex.exp ?_; push_cast; ring
  set B := sin (x / 4) ^ 2 * quarterFun (cos (x / 4)) with hB
  have hd : sin (x / 4) * coarseDefect (x / 4) = x * sin (x / 4) - B := by rw [coarseDefect, hB]; ring
  rw [h1, h3, e1, e3, hd]
  constructor
  · have : Complex.exp (Complex.I * (x / 2 : ℝ)) * (Complex.I * A + B) - Complex.I * x *
        (Complex.exp (Complex.I * (x / 2 : ℝ)) * ((cos (x / 4) : ℝ) - Complex.I * (sin (x / 4) : ℝ))) =
        Complex.exp (Complex.I * (x / 2 : ℝ)) *
          (((B - x * sin (x / 4) : ℝ) : ℂ) + ((A - x * cos (x / 4) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      linear_combination Complex.exp (Complex.I * (x / 2)) * (x * Complex.sin (x / 4)) * hi
    rw [this, unit]
    rw [abs_sub_comm]
    exact abs_le_norm_add_mul_I _ _
  · have : Complex.exp (Complex.I * (x / 2 : ℝ)) * (Complex.I * A - B) - Complex.I * x *
        (Complex.exp (Complex.I * (x / 2 : ℝ)) * ((cos (x / 4) : ℝ) + Complex.I * (sin (x / 4) : ℝ))) =
        Complex.exp (Complex.I * (x / 2 : ℝ)) *
          (((x * sin (x / 4) - B : ℝ) : ℂ) + ((A - x * cos (x / 4) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      linear_combination -Complex.exp (Complex.I * (x / 2)) * (x * Complex.sin (x / 4)) * hi
    rw [this, unit]
    exact abs_le_norm_add_mul_I _ _

/-- The error of the slope in the middle of a cell of half the width, exactly. -/
theorem fine_error_eq (x : ℝ) :
    ‖2 * cellSlope (harmonicCell (x / 2)) (1 / 2) - Complex.I * x * Complex.exp (Complex.I * (x / 4 : ℝ))‖ =
      2 * |fineDefect (x / 4)| := by
  rw [slope_mid, show x / 2 / 2 = x / 4 by ring]
  have : 2 * (Complex.exp (Complex.I * (x / 4 : ℝ)) * (Complex.I * (sin (x / 4) * midFun (cos (x / 4)) : ℝ))) -
      Complex.I * x * Complex.exp (Complex.I * (x / 4 : ℝ)) =
      Complex.exp (Complex.I * (x / 4 : ℝ)) * Complex.I * ((2 * fineDefect (x / 4) : ℝ) : ℂ) := by
    rw [fineDefect]; push_cast; ring
  rw [this, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real, norm_eq_abs, abs_mul, abs_two]

/-! ### Real estimates -/

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (h : ∀ y ∈ Icc 0 b, 0 ≤ f' y) {y : ℝ} (hy : y ∈ Icc 0 b) : 0 ≤ f y := by
  have m : MonotoneOn f (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [(hf z).deriv]; exact h z (interior_subset hz)
  rw [← h0]
  exact m ⟨le_rfl, hy.1.trans hy.2⟩ hy hy.1

lemma hasDerivAt_sin_mul {q q' : ℝ → ℝ} (hq : ∀ c, HasDerivAt q (q' c) c) (y : ℝ) :
    HasDerivAt (fun y => sin y * q (cos y)) (cos y * q (cos y) - (1 - cos y ^ 2) * q' (cos y)) y := by
  refine ((hasDerivAt_sin y).mul ((hq (cos y)).comp y (hasDerivAt_cos y))).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [← sin_sq]; ring

lemma hasDerivAt_den (c : ℝ) : HasDerivAt splineDen (8 * c ^ 3 + 22 * c) c := by
  refine ((((hasDerivAt_pow 4 c).const_mul 2).add ((hasDerivAt_pow 2 c).const_mul 11)).add_const 2).congr_deriv ?_
  push_cast; ring

/-- Derivative of `2 y - sin y · nodeFun (cos y)`, a function of `c = cos y`. -/
noncomputable def nodeRate (c : ℝ) : ℝ := 8 * (1 - c ^ 2) ^ 3 * (6 - c ^ 2) / splineDen c ^ 2

/-- `x - λ(x)` with `y = x/2`. -/
noncomputable def nodeDefect (y : ℝ) : ℝ := 2 * y - sin y * nodeFun (cos y)

lemma hasDerivAt_nodeDefect (y : ℝ) : HasDerivAt nodeDefect (nodeRate (cos y)) y := by
  have hq : ∀ c, HasDerivAt nodeFun
      (((30 * c ^ 2 + 20) * splineDen c - 10 * c * (c ^ 2 + 2) * (8 * c ^ 3 + 22 * c)) / splineDen c ^ 2) c :=
    fun c => by
      have n : HasDerivAt (fun c : ℝ => 10 * c * (c ^ 2 + 2)) (30 * c ^ 2 + 20) c :=
        (((hasDerivAt_id c).const_mul 10).mul ((hasDerivAt_pow 2 c).add_const 2)).congr_deriv (by simp; ring)
      exact n.div (hasDerivAt_den c) (splineDen_pos c).ne'
  refine (((hasDerivAt_id y).const_mul 2).sub (hasDerivAt_sin_mul hq y)).congr_deriv ?_
  have h := (splineDen_pos (cos y)).ne'
  rw [nodeRate, nodeFun]
  field_simp
  unfold splineDen
  ring

/-- `4 - d/dy (sin y · quarterFun (cos y)) = (1 - C)² R(C)/D²`. -/
noncomputable def coarseRate (C : ℝ) : ℝ :=
  (1 - C) ^ 2 * (-2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11 + 17648 * C ^ 10
    - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4 + 1650 * C ^ 3
    + 4050 * C ^ 2 - 450)) / splineDen (2 * C ^ 2 - 1) ^ 2

lemma hasDerivAt_coarseDefect (y : ℝ) : HasDerivAt coarseDefect (coarseRate (cos y)) y := by
  have hq : ∀ C, HasDerivAt quarterFun
      (((800 * C ^ 7 - 900 * C ^ 5 + 680 * C ^ 3 - 120 * C) * splineDen (2 * C ^ 2 - 1) -
        10 * C ^ 2 * (2 * C ^ 2 - 1) * (5 * C ^ 4 - 5 * C ^ 2 + 6) *
          ((8 * (2 * C ^ 2 - 1) ^ 3 + 22 * (2 * C ^ 2 - 1)) * (4 * C))) / splineDen (2 * C ^ 2 - 1) ^ 2) C := fun C => by
    have p2 := hasDerivAt_pow 2 C
    have p4 := hasDerivAt_pow 4 C
    have i : HasDerivAt (fun C : ℝ => 2 * C ^ 2 - 1) (4 * C) C :=
      ((p2.const_mul 2).sub_const 1).congr_deriv (by simp; ring)
    have n : HasDerivAt (fun C : ℝ => 10 * C ^ 2 * (2 * C ^ 2 - 1) * (5 * C ^ 4 - 5 * C ^ 2 + 6))
        (800 * C ^ 7 - 900 * C ^ 5 + 680 * C ^ 3 - 120 * C) C :=
      (((p2.const_mul 10).mul i).mul (((p4.const_mul 5).sub (p2.const_mul 5)).add_const 6)).congr_deriv
        (by simp; ring)
    exact n.div ((hasDerivAt_den _).comp C i) (splineDen_pos _).ne'
  refine (((hasDerivAt_id y).const_mul 4).sub (hasDerivAt_sin_mul hq y)).congr_deriv ?_
  have h := (splineDen_pos (2 * cos y ^ 2 - 1)).ne'
  rw [coarseRate, quarterFun]
  obtain ⟨E, hE⟩ : ∃ E, E = splineDen (2 * cos y ^ 2 - 1) := ⟨_, rfl⟩
  rw [← hE] at h ⊢
  field_simp
  rw [hE]
  unfold splineDen
  ring

/-- `d/dy (sin y · midFun (cos y)) - 2 = (1 - c)³ Q(c)/(4 D²)`. -/
noncomputable def fineRate (c : ℝ) : ℝ :=
  (1 - c) ^ 3 * (-(10 * c ^ 6 - 2 * c ^ 5 - 51 * c ^ 4 - 489 * c ^ 3 - 176 * c ^ 2 - 144 * c + 32)) /
    (4 * splineDen c ^ 2)

lemma hasDerivAt_fineDefect (y : ℝ) : HasDerivAt fineDefect (fineRate (cos y)) y := by
  have hq : ∀ c, HasDerivAt midFun
      (((20 * c ^ 3 + 180 * c) * (4 * splineDen c) - 5 * (c ^ 4 + 18 * c ^ 2 + 5) * (4 * (8 * c ^ 3 + 22 * c))) /
        (4 * splineDen c) ^ 2) c := fun c => by
    have n : HasDerivAt (fun c : ℝ => 5 * (c ^ 4 + 18 * c ^ 2 + 5)) (20 * c ^ 3 + 180 * c) c :=
      ((((hasDerivAt_pow 4 c).add ((hasDerivAt_pow 2 c).const_mul 18)).add_const 5).const_mul 5).congr_deriv
        (by simp; ring)
    exact n.div ((hasDerivAt_den c).const_mul 4) (by linarith [splineDen_pos c])
  refine ((hasDerivAt_sin_mul hq y).sub ((hasDerivAt_id y).const_mul 2)).congr_deriv ?_
  have h := (splineDen_pos (cos y)).ne'
  rw [fineRate, midFun]
  field_simp
  unfold splineDen
  ring

section Certificates

/-! Polynomials on `[7/10, 1]`, written with positive coefficients in `T = 10 (1 - C)/3` and `U = 1 - T`. -/

variable {C : ℝ}

lemma node_poly (h0 : 7 / 10 ≤ C) (h1 : C ≤ 1) :
    (6 - C ^ 2) * splineDen (2 * C ^ 2 - 1) ^ 2 ≤ C ^ 6 * (6 - (2 * C ^ 2 - 1) ^ 2) * splineDen C ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 * (1 - C) / 3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 - T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have U0 : 0 ≤ U := by linarith
  have e : C ^ 6 * (6 - (2 * C ^ 2 - 1) ^ 2) * splineDen C ^ 2 - (6 - C ^ 2) * splineDen (2 * C ^ 2 - 1) ^ 2 =
      2430*T^1*U^17 + (64719/2)*T^2*U^16 + (5068737/25)*T^3*U^15 + (158715207/200)*T^4*U^14
      + (54312748803/25000)*T^5*U^13 + (2206479515931/500000)*T^6*U^12 + (8605682523153/1250000)*T^7*U^11
      + (842214364166061/100000000)*T^8*U^10 + (817556186230803/100000000)*T^9*U^9
      + (63298217500403301/10000000000)*T^10*U^8 + (24412279516010811/6250000000)*T^11*U^7
      + (29813882707175553/15625000000)*T^12*U^6 + (113697849962326077/156250000000)*T^13*U^5
      + (132185531128109913/625000000000)*T^14*U^4 + (87927973675091217/1953125000000)*T^15*U^3
      + (4095003302031445389/625000000000000)*T^16*U^2 + (1785913190541049869/3125000000000000)*T^17*U^1
      + (1348943978459143287/62500000000000000)*T^18*U^0 := by
    rw [hU, show C = 1 - 3 * T / 10 by linarith]; unfold splineDen; ring
  rw [← sub_nonneg, e]
  positivity

lemma fine_num_pos (h0 : 7 / 10 ≤ C) (h1 : C ≤ 1) :
    0 ≤ -(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 * (1 - C) / 3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 - T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have U0 : 0 ≤ U := by linarith
  have e : -(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32) =
      820*T^0*U^6 + (42849/10)*T^1*U^5 + (928821/100)*T^2*U^4 + (10689989/1000)*T^3*U^3 + (68889861/10000)*T^4*U^2
      + (117824307/50000)*T^5*U^1 + (1336687/4000)*T^6*U^0 := by
    rw [hU, show C = 1 - 3 * T / 10 by linarith]; ring
  rw [e]
  positivity

lemma coarse_num_pos (h0 : 7 / 10 ≤ C) (h1 : C ≤ 1) :
    0 ≤ -2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11 + 17648 * C ^ 10
    - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4 + 1650 * C ^ 3
    + 4050 * C ^ 2 - 450) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 * (1 - C) / 3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 - T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have U0 : 0 ≤ U := by linarith
  have e : -2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11 + 17648 * C ^ 10
    - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4 + 1650 * C ^ 3
    + 4050 * C ^ 2 - 450) =
      3750*T^0*U^15 + 58683*T^1*U^14 + (10246956/25)*T^2*U^13 + (85968003/50)*T^3*U^12 + (24418965129/5000)*T^4*U^11
      + (500006385057/50000)*T^5*U^10 + (3824568907479/250000)*T^6*U^9 + (44607416202099/2500000)*T^7*U^8
      + (200245081585527/12500000)*T^8*U^7 + (1385146914936411/125000000)*T^9*U^6
      + (3662783607111213/625000000)*T^10*U^5 + (14547566378441157/6250000000)*T^11*U^4
      + (10500396617641929/15625000000)*T^12*U^3 + (20800673466710043/156250000000)*T^13*U^2
      + (12635020952076513/781250000000)*T^14*U^1 + (1418612689595781/1562500000000)*T^15*U^0 := by
    rw [hU, show C = 1 - 3 * T / 10 by linarith]; ring
  rw [e]
  positivity

lemma fine_num_le (h0 : 7 / 10 ≤ C) (h1 : C ≤ 1) :
    25 * ((1 - C) ^ 3 * (-(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32))) ≤
      4 * splineDen C ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 * (1 - C) / 3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 - T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have U0 : 0 ≤ U := by linarith
  have e : 4 * splineDen C ^ 2 -
      25 * ((1 - C) ^ 3 * (-(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32))) =
      900*T^0*U^9 + 7020*T^1*U^8 + (121662/5)*T^2*U^7 + (2431917/50)*T^3*U^6 + (610329681/10000)*T^4*U^5
      + (4910849289/100000)*T^5*U^4 + (24766894881/1000000)*T^6*U^3 + (72251669169/10000000)*T^7*U^2
      + (49096308303/50000000)*T^8*U^1 + (2219426091/100000000)*T^9*U^0 := by
    rw [hU, show C = 1 - 3 * T / 10 by linarith]; unfold splineDen; ring
  rw [← sub_nonneg, e]
  positivity

lemma ratio_poly (h0 : 7 / 10 ≤ C) (h1 : C ≤ 1) :
    250 * -(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32) *
        splineDen (2 * C ^ 2 - 1) ^ 2 * (109 / 100 - C ^ 2) ≤
      3 * (1 + C) * (-2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11
        + 17648 * C ^ 10 - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4
        + 1650 * C ^ 3 + 4050 * C ^ 2 - 450)) * splineDen C ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = 10 * (1 - C) / 3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 - T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by linarith
  have U0 : 0 ≤ U := by linarith
  have e : 3 * (1 + C) * (-2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11
        + 17648 * C ^ 10 - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4
        + 1650 * C ^ 3 + 4050 * C ^ 2 - 450)) * splineDen C ^ 2 -
      250 * -(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32) *
        splineDen (2 * C ^ 2 - 1) ^ 2 * (109 / 100 - C ^ 2) =
      911250*T^0*U^24 + (55145475/4)*T^1*U^23 + (1103999247/8)*T^2*U^22 + (18082540143/16)*T^3*U^21
      + (28488594240351/4000)*T^4*U^20 + (671034742930863/20000)*T^5*U^19 + (119905240979338821/1000000)*T^6*U^18
      + (83347753026113541/250000)*T^7*U^17 + (18449712614478473253/25000000)*T^8*U^16
      + (662153508753591683133/500000000)*T^9*U^15 + (9762818496839684706087/5000000000)*T^10*U^14
      + (11939541103836099971739/5000000000)*T^11*U^13 + (609315430643830321430661/250000000000)*T^12*U^12
      + (650915355421084811235957/312500000000)*T^13*U^11 + (2330216489772486393703767/1562500000000)*T^14*U^10
      + (27894363032770582118667381/31250000000000)*T^15*U^9
      + (138853527545880665618238369/312500000000000)*T^16*U^8
      + (569850196745089621410506631/3125000000000000)*T^17*U^7
      + (1902549280149506464185816549/31250000000000000)*T^18*U^6
      + (2533122816453991141694134623/156250000000000000)*T^19*U^5
      + (5223215295063177083304968097/1562500000000000000)*T^20*U^4
      + (1991589146964473736462818679/3906250000000000000)*T^21*U^3
      + (2082090396402340846167055023/39062500000000000000)*T^22*U^2
      + (646025394786962366558548413/195312500000000000000)*T^23*U^1
      + (33366373415700261204182031/390625000000000000000)*T^24*U^0 := by
    rw [hU, show C = 1 - 3 * T / 10 by linarith]; unfold splineDen; ring
  rw [← sub_nonneg, e]
  positivity

end Certificates

lemma cos_mem {y : ℝ} (hy : y ∈ Icc 0 (π / 4)) : 7 / 10 ≤ cos y ∧ cos y ≤ 1 := by
  refine ⟨?_, cos_le_one y⟩
  have h := cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith [pi_pos]) hy.2
  rw [cos_pi_div_four] at h
  have : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  linarith

/-- `2 (sin y · midFun (cos y) - 2 y) ≤ (1/100) sin y (4 y - sin y · quarterFun (cos y))` on `[0, π/4]`. -/
lemma defect_le {y : ℝ} (hy : y ∈ Icc 0 (π / 4)) :
    0 ≤ fineDefect y ∧ 0 ≤ coarseDefect y ∧ 2 * fineDefect y ≤ 1 / 100 * (sin y * coarseDefect y) := by
  have rc : ∀ z ∈ Icc 0 (π / 4), 0 ≤ coarseRate (cos z) := fun z hz => by
    obtain ⟨a, b⟩ := cos_mem hz
    exact div_nonneg (mul_nonneg (sq_nonneg _) (coarse_num_pos a b)) (sq_nonneg _)
  have rf : ∀ z ∈ Icc 0 (π / 4), 0 ≤ fineRate (cos z) := fun z hz => by
    obtain ⟨a, b⟩ := cos_mem hz
    exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (fine_num_pos a b)) (by positivity)
  have cp : ∀ z ∈ Icc 0 (π / 4), 0 ≤ coarseDefect z := fun z hz =>
    nonneg_of_deriv_nonneg hasDerivAt_coarseDefect (by simp [coarseDefect]) rc hz
  refine ⟨nonneg_of_deriv_nonneg hasDerivAt_fineDefect (by simp [fineDefect]) rf hy, cp y hy, ?_⟩
  have hd : ∀ z, HasDerivAt (fun z => 1 / 100 * (sin z * coarseDefect z) - 2 * fineDefect z)
      (1 / 100 * (cos z * coarseDefect z + sin z * coarseRate (cos z)) - 2 * fineRate (cos z)) z := fun z =>
    (((hasDerivAt_sin z).mul (hasDerivAt_coarseDefect z)).const_mul _).sub ((hasDerivAt_fineDefect z).const_mul 2)
  have := nonneg_of_deriv_nonneg hd (by simp [fineDefect]) (fun z hz => ?_) hy
  · linarith
  obtain ⟨a, b⟩ := cos_mem hz
  have s0 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz.1 (by linarith [hz.2, pi_pos])
  have cd : 0 ≤ cos z * coarseDefect z := mul_nonneg (by linarith) (cp z hz)
  suffices h : 2 * fineRate (cos z) ≤ 1 / 100 * (sin z * coarseRate (cos z)) by linarith
  have ss := sin_sq z
  set C := cos z
  set s := sin z
  have P := ratio_poly a b
  have N := coarse_num_pos a b
  have d1 := splineDen_pos C
  have d2 := splineDen_pos (2 * C ^ 2 - 1)
  rw [fineRate, coarseRate]
  set R := -2 * (1600 * C ^ 15 + 1152 * C ^ 14 - 6496 * C ^ 13 - 5952 * C ^ 12 + 15832 * C ^ 11
        + 17648 * C ^ 10 - 19516 * C ^ 9 - 25448 * C ^ 8 + 15090 * C ^ 7 + 21420 * C ^ 6 - 8985 * C ^ 5 - 13470 * C ^ 4
        + 1650 * C ^ 3 + 4050 * C ^ 2 - 450)
  set Q := -(10 * C ^ 6 - 2 * C ^ 5 - 51 * C ^ 4 - 489 * C ^ 3 - 176 * C ^ 2 - 144 * C + 32)
  set D := splineDen C
  set E := splineDen (2 * C ^ 2 - 1)
  have k0 : 0 < 109 / 100 - C ^ 2 := by nlinarith
  -- `s (s² + a²) ≥ 2 a s²` with `a = 3/10`
  have hs : 3 / 5 * (1 - C ^ 2) / (109 / 100 - C ^ 2) ≤ s := by
    rw [div_le_iff₀ k0, ← ss]
    nlinarith [mul_nonneg s0 (sq_nonneg (s - 3 / 10))]
  have p : 0 ≤ 1 - C := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 109 / 100 - C ^ 2 := ⟨_, rfl⟩
  rw [← hk] at P k0 hs
  calc 2 * ((1 - C) ^ 3 * Q / (4 * D ^ 2))
      = (1 - C) ^ 3 * (250 * Q * E ^ 2 * k) / (500 * D ^ 2 * E ^ 2 * k) := by
        field_simp; ring
    _ ≤ (1 - C) ^ 3 * (3 * (1 + C) * R * D ^ 2) / (500 * D ^ 2 * E ^ 2 * k) := by gcongr
    _ = 1 / 100 * (3 / 5 * (1 - C ^ 2) / k * ((1 - C) ^ 2 * R / E ^ 2)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- `sin y · midFun (cos y) - 2 y ≤ y/25` on `[0, π/4]`. -/
lemma fineDefect_le {y : ℝ} (hy : y ∈ Icc 0 (π / 4)) : fineDefect y ≤ y / 25 := by
  have hd : ∀ z, HasDerivAt (fun z => z / 25 - fineDefect z) (1 / 25 - fineRate (cos z)) z := fun z =>
    ((hasDerivAt_id z).div_const 25).sub (hasDerivAt_fineDefect z)
  have := nonneg_of_deriv_nonneg hd (by simp [fineDefect]) (fun z hz => ?_) hy
  · linarith
  obtain ⟨a, b⟩ := cos_mem hz
  have := splineDen_pos (cos z)
  rw [sub_nonneg, fineRate, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [fine_num_le a b]

lemma fineDefect_neg (y : ℝ) : fineDefect (-y) = -fineDefect y := by
  simp only [fineDefect, sin_neg, cos_neg]; ring

lemma coarseDefect_neg (y : ℝ) : coarseDefect (-y) = -coarseDefect y := by
  simp only [coarseDefect, sin_neg, cos_neg]; ring

/-- **Twice the nodes.** Through `e^{i x j}`, `|x| ≤ π`, take the spline with the nodes `j` and the one with the nodes
`j/2`. At 1/4 and 3/4 of a cell the error of the slope of the finer spline is at most 1/100 of that of the coarser one,
and at most `|x|/50`. -/
theorem fine_le_coarse {x : ℝ} (hx : |x| ≤ π) :
    2 * |fineDefect (x / 4)| ≤ 1 / 100 * |sin (x / 4) * coarseDefect (x / 4)| ∧
      2 * |fineDefect (x / 4)| ≤ |x| / 50 := by
  wlog h : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [neg_div, fineDefect_neg, coarseDefect_neg, sin_neg, neg_mul_neg, abs_neg, abs_neg] at this
    exact this
  rw [abs_of_nonneg h] at hx ⊢
  have hy : x / 4 ∈ Icc 0 (π / 4) := ⟨by linarith, by linarith⟩
  obtain ⟨f0, c0, r⟩ := defect_le hy
  have s0 : 0 ≤ sin (x / 4) := sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2, pi_pos])
  rw [abs_of_nonneg f0, abs_of_nonneg (mul_nonneg s0 c0)]
  exact ⟨r, by linarith [fineDefect_le hy]⟩

/-! ### Error at the nodes -/

/-- Relative error `1 - λ(x)/x` of the slope at the nodes. -/
noncomputable def nodeError (x : ℝ) : ℝ := 1 - sin (x / 2) * nodeFun (cos (x / 2)) / x

lemma nodeError_eq {x : ℝ} (hx : x ≠ 0) : nodeError x = nodeDefect (x / 2) / x := by
  rw [nodeError, nodeDefect]; field_simp

/-- The error with one node per half wave is 1. -/
theorem nodeError_pi : nodeError π = 1 := by simp [nodeError, nodeFun]

lemma nodeRate_nonneg (y : ℝ) : 0 ≤ nodeRate (cos y) := by
  have h : cos y ^ 2 ≤ 1 := cos_sq_le_one y
  have h1 : 0 ≤ 1 - cos y ^ 2 := by linarith
  have h2 : 0 ≤ 6 - cos y ^ 2 := by linarith
  unfold nodeRate; positivity

lemma nodeDefect_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ nodeDefect y :=
  nonneg_of_deriv_nonneg hasDerivAt_nodeDefect (by simp [nodeDefect]) (fun z _ => nodeRate_nonneg z) ⟨hy, le_rfl⟩

theorem nodeError_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ nodeError x := by
  rw [nodeError_eq hx.ne']
  exact div_nonneg (nodeDefect_nonneg (by linarith)) hx.le

/-- **Monotone error.** The relative error of the slope at the nodes increases with `x = 2π m/n`. -/
theorem nodeError_monotoneOn : MonotoneOn nodeError (Ioc 0 π) := by
  have cv : ConvexOn ℝ (Icc 0 (π / 2)) nodeDefect := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun z _ => (hasDerivAt_nodeDefect z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_nodeDefect z).differentiableAt.differentiableWithinAt) fun y hy z hz hyz => ?_
    rw [(hasDerivAt_nodeDefect y).deriv, (hasDerivAt_nodeDefect z).deriv]
    have hy := interior_subset hy
    have hz := interior_subset hz
    have c0 : 0 ≤ cos z := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hz.1, pi_pos]) hz.2
    have cc : cos z ≤ cos y := cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith [hz.2, pi_pos]) hyz
    have c1 : cos y ^ 2 ≤ 1 := cos_sq_le_one y
    have c2 : cos z ^ 2 ≤ cos y ^ 2 := by gcongr
    have p1 : 0 ≤ 1 - cos y ^ 2 := by linarith
    have p2 : 0 ≤ 6 - cos z ^ 2 := by linarith
    have p3 : 0 ≤ 1 - cos z ^ 2 := by linarith
    have := splineDen_pos (cos z)
    have dd : splineDen (cos z) ≤ splineDen (cos y) := by unfold splineDen; gcongr
    have q1 : (1 - cos y ^ 2) ^ 3 ≤ (1 - cos z ^ 2) ^ 3 := pow_le_pow_left₀ p1 (by linarith) 3
    have q2 : splineDen (cos z) ^ 2 ≤ splineDen (cos y) ^ 2 := pow_le_pow_left₀ this.le dd 2
    have q3 : (1 - cos y ^ 2) ^ 3 * (6 - cos y ^ 2) ≤ (1 - cos z ^ 2) ^ 3 * (6 - cos z ^ 2) :=
      mul_le_mul q1 (by linarith) (by linarith) (pow_nonneg p3 3)
    refine div_le_div₀ ?_ ?_ (pow_pos this 2) q2
    · rw [mul_assoc]; exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg p3 3) p2)
    · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left q3 (by norm_num)
  intro x hx x' hx' hxx
  have h0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
  have := cv.secant_mono h0 (x := x / 2) (y := x' / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ (half_pos hx.1).ne' (half_pos hx'.1).ne' (by linarith)
  have z : nodeDefect 0 = 0 := by simp [nodeDefect]
  rw [z, sub_zero, sub_zero, sub_zero, sub_zero, div_div_eq_mul_div, div_div_eq_mul_div, mul_div_right_comm,
    mul_div_right_comm] at this
  rw [nodeError_eq hx.1.ne', nodeError_eq hx'.1.ne']
  linarith

/-- **Twice the nodes** reduce the error of the slope at the nodes at least by the factor 64. -/
theorem nodeError_half {x : ℝ} (h0 : 0 < x) (hx : x ≤ π) : nodeError (x / 2) ≤ nodeError x / 64 := by
  have hd : ∀ z, HasDerivAt (fun z => nodeDefect (2 * z) - 128 * nodeDefect z)
      (2 * nodeRate (cos (2 * z)) - 128 * nodeRate (cos z)) z := fun z => by
    have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
    exact (((hasDerivAt_nodeDefect (2 * z)).comp z h2).congr_deriv (mul_comm _ _)).sub
      ((hasDerivAt_nodeDefect z).const_mul 128)
  have key := nonneg_of_deriv_nonneg (b := π / 4) hd (by simp [nodeDefect]) (fun z hz => ?_)
    (y := x / 4) ⟨by linarith, by linarith⟩
  · rw [nodeError_eq h0.ne', nodeError_eq (by linarith), show x / 2 / 2 = x / 4 by ring, div_div,
      div_le_div_iff₀ (by linarith) (by linarith)]
    rw [show 2 * (x / 4) = x / 2 by ring] at key
    nlinarith
  obtain ⟨a, b⟩ := cos_mem hz
  have P := node_poly a b
  rw [cos_two_mul]
  set C := cos z
  have d1 := splineDen_pos C
  have d2 := splineDen_pos (2 * C ^ 2 - 1)
  have p : 0 ≤ 1 - C ^ 2 := by nlinarith
  rw [sub_nonneg, nodeRate, nodeRate]
  obtain ⟨E, hE⟩ : ∃ E, E = splineDen (2 * C ^ 2 - 1) := ⟨_, rfl⟩
  rw [← hE] at P d2 ⊢
  calc 128 * (8 * (1 - C ^ 2) ^ 3 * (6 - C ^ 2) / splineDen C ^ 2)
      = 1024 * (1 - C ^ 2) ^ 3 * ((6 - C ^ 2) * E ^ 2) /
          (splineDen C ^ 2 * E ^ 2) := by field_simp; ring
    _ ≤ 1024 * (1 - C ^ 2) ^ 3 * (C ^ 6 * (6 - (2 * C ^ 2 - 1) ^ 2) * splineDen C ^ 2) /
          (splineDen C ^ 2 * E ^ 2) := by gcongr
    _ = _ := by field_simp; ring

end Geomnum
