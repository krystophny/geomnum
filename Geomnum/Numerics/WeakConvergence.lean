/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Weak error of a chain of random steps

A random step from `x` to `X` acts on functions by `(P f)(x) = E f(X)`. This operator is linear and does not increase
the bound of a function on the set `S` in which the chain stays. For the steps `P 0, …, P (n-1)` with independent
noise the mean `E f(X n)` is `P (n-1) ⋯ P 0 f`, where `P 0` belongs to the last step.

Let `V k` be functions with `V 0 = f` and `|P k (V k) - V (k+1)| ≤ τ k` on `S`, such as the solution of the backward
Kolmogorov equation at the times left. Then `|E f(X n) - V n| ≤ ∑_{k<n} τ k` on `S` (`weak_error`). A local error
`τ k = C h²` gives the weak order one, `C T h` on a time `T = n h`.
-/

open Finset

namespace Geomnum

variable {X : Type*}

/-- The product `P (n-1) ⋯ P 0` applied to a function. -/
def chain (P : ℕ → (X → ℝ) → X → ℝ) : ℕ → (X → ℝ) → X → ℝ
  | 0, f => f
  | n + 1, f => P n (chain P n f)

theorem chain_const (P : (X → ℝ) → X → ℝ) (n : ℕ) (f : X → ℝ) : chain (fun _ => P) n f = P^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **The weak error is at most the sum of the local weak errors.** -/
theorem weak_error {S : Set X} {P : ℕ → (X → ℝ) → X → ℝ} (hsub : ∀ k f g, P k (f - g) = P k f - P k g)
    (hP : ∀ k f c, (∀ x ∈ S, |f x| ≤ c) → ∀ x ∈ S, |P k f x| ≤ c) {V : ℕ → X → ℝ} {τ : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, ∀ x ∈ S, |P k (V k) x - V (k + 1) x| ≤ τ k) :
    ∀ x ∈ S, |chain P n (V 0) x - V n x| ≤ ∑ k ∈ range n, τ k := by
  induction n with
  | zero => intro x _; simp [chain]
  | succ n ih =>
    intro x hx
    have h1 := hP n (chain P n (V 0) - V n) _ (ih fun k hk => h k (by omega)) x hx
    rw [hsub, Pi.sub_apply] at h1
    have h2 := h n (Nat.lt_succ_self n) x hx
    have e : chain P (n + 1) (V 0) x - V (n + 1) x =
        (P n (chain P n (V 0)) x - P n (V n) x) + (P n (V n) x - V (n + 1) x) := by
      show P n (chain P n (V 0)) x - _ = _
      abel
    rw [e, sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Geomnum
