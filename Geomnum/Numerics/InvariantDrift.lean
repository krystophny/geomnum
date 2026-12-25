/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Outcome changes from the drift of an invariant

An exact orbit conserves `I` and is lost if `c ≤ I`. A scheme that changes `I` by at most `δ` per step
changes it by at most `n δ` in `n` steps. It can change the outcome only of starts with `|I - c| ≤ n δ`.
-/

namespace Geomnum

/-- A change of at most `δ` per step adds up to at most `n δ`. -/
theorem abs_invariant_drift_le {X : Type*} (I : X → ℝ) {z : ℕ → X} {δ : ℝ} {n : ℕ}
    (h : ∀ k < n, |I (z (k + 1)) - I (z k)| ≤ δ) : |I (z n) - I (z 0)| ≤ n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun k hk => h k (hk.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    have := abs_sub_le (I (z (n + 1))) (I (z n)) (I (z 0))
    push_cast; linarith

/-- A start with `|I - c| > n δ` keeps the outcome of the exact orbit in all of `n` steps. -/
theorem outcome_eq_of_drift {X : Type*} (I : X → ℝ) {z : ℕ → X} {δ c : ℝ} {n : ℕ} (hδ : 0 ≤ δ)
    (h : ∀ k < n, |I (z (k + 1)) - I (z k)| ≤ δ) (hc : n * δ < |I (z 0) - c|) {k : ℕ} (hk : k ≤ n) :
    c ≤ I (z k) ↔ c ≤ I (z 0) := by
  have h1 := abs_invariant_drift_le I fun j (hj : j < k) => h j (hj.trans_le hk)
  have h2 : (k : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hδ
  have h3 := abs_le.1 (h1.trans h2)
  rcases lt_abs.1 hc with h4 | h4 <;> constructor <;> intro h5 <;> linarith

end Geomnum
