/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Geometric power bounds under perturbation

If `‖Aᵏ‖ ≤ M qᵏ` for all `k`, then `‖(A + E)ᵏ‖ ≤ M (q + M ‖E‖)ᵏ` (`norm_pow_add_le`). So a
linear iteration with matrix `A` that converges at the rate `q` still converges for `A + E` as
long as `q + M ‖E‖ < 1`.

The proof uses `(A + E)ᵏ = Aᵏ + ∑_{j<k} A^{k-1-j} E (A + E)ʲ` (`pow_add_eq_sum`).
-/

namespace Geomnum

theorem pow_add_eq_sum {R : Type*} [Ring R] (A E : R) (k : ℕ) :
    (A + E) ^ k = A ^ k + ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * E * (A + E) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ j ∈ Finset.range k, A ^ (k + 1 - 1 - j) * E * (A + E) ^ j =
        A * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * E * (A + E) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by have := Finset.mem_range.1 hj; omega, pow_succ']
      simp only [mul_assoc]
    rw [Finset.sum_range_succ, h1, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul, pow_succ',
      add_mul]
    nth_rewrite 1 [ih]
    rw [mul_add, ← pow_succ', add_assoc]

theorem norm_pow_add_le {R : Type*} [NormedRing R] {A : R} {M q : ℝ} (hq : 0 ≤ q)
    (hM : 0 ≤ M) (hA : ∀ k : ℕ, ‖A ^ k‖ ≤ M * q ^ k) (E : R) (k : ℕ) :
    ‖(A + E) ^ k‖ ≤ M * (q + M * ‖E‖) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    set r := q + M * ‖E‖ with hr
    have h1 : ∀ j ∈ Finset.range k, ‖A ^ (k - 1 - j) * E * (A + E) ^ j‖ ≤
        M * (M * ‖E‖ * (r ^ j * q ^ (k - 1 - j))) := fun j hj => by
      calc _ ≤ ‖A ^ (k - 1 - j)‖ * ‖E‖ * ‖(A + E) ^ j‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (M * q ^ (k - 1 - j)) * ‖E‖ * (M * r ^ j) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))
              (ih j (Finset.mem_range.1 hj)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 := Commute.geom_sum₂_mul (Commute.all r q) k
    rw [pow_add_eq_sum]
    calc _ ≤ ‖A ^ k‖ + ∑ j ∈ Finset.range k, ‖A ^ (k - 1 - j) * E * (A + E) ^ j‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ M * q ^ k + ∑ j ∈ Finset.range k, M * (M * ‖E‖ * (r ^ j * q ^ (k - 1 - j))) :=
          add_le_add (hA k) (Finset.sum_le_sum h1)
      _ = M * q ^ k + M * ((∑ j ∈ Finset.range k, r ^ j * q ^ (k - 1 - j)) * (r - q)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hr]; ring
      _ = M * r ^ k := by rw [h2]; ring

end Geomnum
