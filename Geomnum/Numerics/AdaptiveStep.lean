/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Variable steps with a tolerance

Let `y` solve `ẏ = v(t, y)` with `v` Lipschitz with constant `L`. A method gives values `u n` at times `t n`. Its local
error in step `n` is the distance `τ n` of `u (n+1)` from the exact solution that starts at `u n`.

* `variable_step_error`: `‖u n - y(t n)‖ ≤ e^{L (t n - t 0)} ∑_{k<n} τ k`. Nothing is assumed about the steps.
* `tolerance_error`: if the estimate `e k` of step `k` obeys `e k ≤ ε σ` and the true local error obeys
  `τ k ≤ κ (t (k+1) - t k) e k`, the global error is at most `κ σ (t n - t 0) e^{L (t n - t 0)} ε`.
* `tolerance_error_count`: if only `τ k ≤ κ e k` holds, the global error is at most `κ σ n e^{L (t n - t 0)} ε`, with
  the number of steps `n`.
* `local_error_le_estimate`: a pair of orders `p + 1` and `p` obeys the first condition with `κ = C/c` on steps with
  `τ ≤ C h^(p+2)` and `c h^(p+1) ≤ e`. The lower bound on the estimate is needed.
* `exists_blind_estimate`: for any nodes `c i` there is a polynomial right-hand side `q(t) ≥ 0` for which all stages
  vanish in the step from `0` to `1`. Every estimate from these stages is zero, the step is accepted for every
  tolerance, and its error is `∫₀¹ q > 0`. A tolerance therefore bounds the error only for steps that are small enough.
-/

open Set Finset

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ` solves `φ' = v(t, φ)` on `[a, b]` inside the sets `S t`. -/
structure SolvesOn (v : ℝ → E → E) (S : ℝ → Set E) (φ : ℝ → E) (a b : ℝ) : Prop where
  cont : ContinuousOn φ (Set.Icc a b)
  deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt φ (v t (φ t)) (Set.Ici t) t
  mem : ∀ t ∈ Set.Ico a b, φ t ∈ S t

theorem SolvesOn.mono {v : ℝ → E → E} {S : ℝ → Set E} {φ : ℝ → E} {a b a' b' : ℝ} (h : SolvesOn v S φ a b)
    (ha : a ≤ a') (hb : b' ≤ b) : SolvesOn v S φ a' b' :=
  ⟨h.cont.mono (Set.Icc_subset_Icc ha hb), fun t ht => h.deriv t (Set.Ico_subset_Ico ha hb ht),
    fun t ht => h.mem t (Set.Ico_subset_Ico ha hb ht)⟩

variable {v : ℝ → E → E} {S : ℝ → Set E} {L : NNReal} {t τ : ℕ → ℝ} {u : ℕ → E} {y : ℝ → E} {δ : ℝ} {N : ℕ}

/-- **The global error is at most `e^{L T}` times the sum of the local errors.** The condition on a step is used only
while the error is at most `δ`. -/
theorem variable_step_error (hL : ∀ s ∈ Set.Ico (t 0) (t N), LipschitzOnWith L (v s) (S s))
    (ht : ∀ n < N, t n ≤ t (n + 1)) (hy : SolvesOn v S y (t 0) (t N)) (h0 : u 0 = y (t 0)) (hτ : ∀ n < N, 0 ≤ τ n)
    (hδ : Real.exp (L * (t N - t 0)) * ∑ k ∈ range N, τ k ≤ δ)
    (hstep : ∀ n < N, ‖u n - y (t n)‖ ≤ δ → ∃ φ, SolvesOn v S φ (t n) (t (n + 1)) ∧ φ (t n) = u n ∧
      ‖u (n + 1) - φ (t (n + 1))‖ ≤ τ n) :
    ∀ n ≤ N, ‖u n - y (t n)‖ ≤ Real.exp (L * (t n - t 0)) * ∑ k ∈ range n, τ k := by
  have mono : ∀ {m n : ℕ}, m ≤ n → n ≤ N → t m ≤ t n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n _ ih => intro hn; exact (ih (by omega)).trans (ht n (by omega))
  have sum0 : ∀ n ≤ N, 0 ≤ ∑ k ∈ range n, τ k := fun n hn =>
    sum_nonneg fun k hk => hτ k ((Finset.mem_range.1 hk).trans_le hn)
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have ih := ih hn'.le
    have h1 : t 0 ≤ t n := mono (Nat.zero_le _) hn'.le
    have h2 : t n ≤ t (n + 1) := ht n hn'
    have h3 : t (n + 1) ≤ t N := mono hn le_rfl
    have hle : ‖u n - y (t n)‖ ≤ δ := by
      refine ih.trans (le_trans ?_ hδ)
      have : ∑ k ∈ range n, τ k ≤ ∑ k ∈ range N, τ k :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn'.le) fun k hk _ => hτ k (Finset.mem_range.1 hk)
      have := sum0 n hn'.le
      gcongr
      exact h2.trans h3
    obtain ⟨φ, hφ, hφ0, hφ1⟩ := hstep n hn' hle
    have hy' := hy.mono h1 h3
    have g := dist_le_of_trajectories_ODE_of_mem (fun s hs => hL s ⟨h1.trans hs.1, hs.2.trans_le h3⟩)
      hφ.cont hφ.deriv hφ.mem hy'.cont hy'.deriv hy'.mem (dist_eq_norm _ _).le (t (n + 1))
      ⟨h2, le_rfl⟩
    rw [dist_eq_norm, hφ0] at g
    have e : Real.exp (L * (t n - t 0)) * (∑ k ∈ range n, τ k) * Real.exp (L * (t (n + 1) - t n)) =
        Real.exp (L * (t (n + 1) - t 0)) * ∑ k ∈ range n, τ k := by
      rw [mul_right_comm, ← Real.exp_add]; ring_nf
    replace g := g.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    rw [e] at g
    have h4 : τ n ≤ Real.exp (L * (t (n + 1) - t 0)) * τ n :=
      le_mul_of_one_le_left (hτ n hn') (Real.one_le_exp (mul_nonneg L.2 (by linarith)))
    rw [sum_range_succ, mul_add]
    linarith [norm_sub_le_norm_sub_add_norm_sub (u (n + 1)) (φ (t (n + 1))) (y (t (n + 1)))]

/-- **Global error in terms of the tolerance `ε`**, if the local error is at most `κ` times step length times
estimate. -/
theorem tolerance_error {κ σ ε : ℝ} {e : ℕ → ℝ} (hκ : 0 ≤ κ)
    (hL : ∀ s ∈ Set.Ico (t 0) (t N), LipschitzOnWith L (v s) (S s)) (ht : ∀ n < N, t n ≤ t (n + 1))
    (hy : SolvesOn v S y (t 0) (t N)) (h0 : u 0 = y (t 0)) (he0 : ∀ n < N, 0 ≤ e n) (he : ∀ n < N, e n ≤ ε * σ)
    (hδ : κ * σ * (t N - t 0) * Real.exp (L * (t N - t 0)) * ε ≤ δ)
    (hstep : ∀ n < N, ‖u n - y (t n)‖ ≤ δ → ∃ φ, SolvesOn v S φ (t n) (t (n + 1)) ∧ φ (t n) = u n ∧
      ‖u (n + 1) - φ (t (n + 1))‖ ≤ κ * (t (n + 1) - t n) * e n) :
    ∀ n ≤ N, ‖u n - y (t n)‖ ≤ κ * σ * (t n - t 0) * Real.exp (L * (t n - t 0)) * ε := by
  have hs : ∀ n ≤ N, ∑ k ∈ range n, κ * (t (k + 1) - t k) * e k ≤ κ * σ * (t n - t 0) * ε := fun n hn => by
    calc _ ≤ ∑ k ∈ range n, κ * (t (k + 1) - t k) * (ε * σ) := sum_le_sum fun k hk => by
          have hk := (Finset.mem_range.1 hk).trans_le hn
          have := sub_nonneg.2 (ht k hk)
          exact mul_le_mul_of_nonneg_left (he k hk) (by positivity)
      _ = _ := by rw [← sum_mul, ← mul_sum, sum_range_sub]; ring
  have hb : ∀ n ≤ N, Real.exp (L * (t n - t 0)) * ∑ k ∈ range n, κ * (t (k + 1) - t k) * e k ≤
      κ * σ * (t n - t 0) * Real.exp (L * (t n - t 0)) * ε := fun n hn => by
    calc _ ≤ Real.exp (L * (t n - t 0)) * (κ * σ * (t n - t 0) * ε) := by gcongr; exact hs n hn
      _ = _ := by ring
  exact fun n hn => (variable_step_error hL ht hy h0 (fun k hk => by
    have := sub_nonneg.2 (ht k hk)
    have := he0 k hk
    positivity) ((hb N le_rfl).trans hδ) hstep n hn).trans (hb n hn)

/-- **Global error in terms of the tolerance `ε` and the number of steps**, if the local error is at most `κ` times
the estimate. -/
theorem tolerance_error_count {κ σ ε : ℝ} {e : ℕ → ℝ} (hκ : 0 ≤ κ)
    (hL : ∀ s ∈ Set.Ico (t 0) (t N), LipschitzOnWith L (v s) (S s)) (ht : ∀ n < N, t n ≤ t (n + 1))
    (hy : SolvesOn v S y (t 0) (t N)) (h0 : u 0 = y (t 0)) (he0 : ∀ n < N, 0 ≤ e n) (he : ∀ n < N, e n ≤ ε * σ)
    (hδ : κ * σ * N * Real.exp (L * (t N - t 0)) * ε ≤ δ)
    (hstep : ∀ n < N, ‖u n - y (t n)‖ ≤ δ → ∃ φ, SolvesOn v S φ (t n) (t (n + 1)) ∧ φ (t n) = u n ∧
      ‖u (n + 1) - φ (t (n + 1))‖ ≤ κ * e n) :
    ∀ n ≤ N, ‖u n - y (t n)‖ ≤ κ * σ * n * Real.exp (L * (t n - t 0)) * ε := by
  have hb : ∀ n ≤ N, Real.exp (L * (t n - t 0)) * ∑ k ∈ range n, κ * e k ≤
      κ * σ * n * Real.exp (L * (t n - t 0)) * ε := fun n hn => by
    calc _ ≤ Real.exp (L * (t n - t 0)) * ∑ _k ∈ range n, κ * (ε * σ) := by
          gcongr with k hk
          exact he k ((Finset.mem_range.1 hk).trans_le hn)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  exact fun n hn => (variable_step_error hL ht hy h0 (fun k hk => mul_nonneg hκ (he0 k hk))
    ((hb N le_rfl).trans hδ) hstep n hn).trans (hb n hn)

/-- A lower bound `c h^(p+1)` of the estimate turns the local error `C h^(p+2)` into `(C/c) h` times the estimate. -/
theorem local_error_le_estimate {p : ℕ} {C c h τ e : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ h)
    (hτ : τ ≤ C * h ^ (p + 2)) (he : c * h ^ (p + 1) ≤ e) : τ ≤ C / c * h * e := by
  calc τ ≤ C / c * h * (c * h ^ (p + 1)) := hτ.trans_eq (by field_simp; ring)
    _ ≤ _ := by gcongr

open Polynomial in
/-- **An estimate that sees nothing.** For any nodes there is a nonnegative polynomial that vanishes at the nodes and
has a positive integral over the step. -/
theorem exists_blind_estimate {s : ℕ} (c : Fin s → ℝ) :
    ∃ q : ℝ[X], (∀ i, q.eval (c i) = 0) ∧ (∀ x, 0 ≤ q.eval x) ∧ 0 < ∫ x in (0 : ℝ)..1, q.eval x := by
  refine ⟨(∏ i, (X - C (c i))) ^ 2, fun i => ?_, fun x => by rw [eval_pow]; positivity, ?_⟩
  · rw [eval_pow, eval_prod, prod_eq_zero (Finset.mem_univ i) (by simp)]; simp
  · have hc : Continuous fun x : ℝ => ((∏ i, (X - C (c i))) ^ 2 : ℝ[X]).eval x := Polynomial.continuous _
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ Set.range c :=
      ((Set.Ioo_infinite one_pos).sdiff (Set.finite_range c)).nonempty
    refine intervalIntegral.integral_pos one_pos hc.continuousOn (fun x _ => by rw [eval_pow]; positivity)
      ⟨x, Set.Ioo_subset_Icc_self hx, ?_⟩
    rw [eval_pow, eval_prod]
    have : ∏ i, eval x (X - C (c i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by
      simpa [sub_eq_zero] using fun h => hne ⟨i, h.symm⟩
    positivity

end Geomnum
