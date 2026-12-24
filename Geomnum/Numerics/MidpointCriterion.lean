/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ImplicitMidpoint

/-!
# Iterations for the midpoint equation

The step of the implicit midpoint rule needs the solution `m` of `m = z + (h/2) f(m)`. Let `f` be
`L`-Lipschitz and `Df` be `L₂`-Lipschitz on a closed ball.

* `midpoint_iterate`: for `|h| L < 2` the fixed-point iteration `m_{k+1} = z + (h/2) f(m_k)` has the
  error `|m_k - m| ≤ (|h| L/2)^k |m_0 - m|`.
* `midpoint_bound_sharp`: for `f(y) = L y` and `h L = 2` the equation has no solution with
  `z ≠ 0`, so the bound `|h| L < 2` cannot be raised.
* `newton_step_error`, `newton_converges`: Newton's method for `F(y) = 0` with `|v| ≤ β |DF(x) v|` and
  `DF` `M`-Lipschitz has `|x_{k+1} - y| ≤ (β M/2) |x_k - y|²`, and it converges for
  `(β M/2) |x_0 - y| < 1`.
* `midpoint_newton`: for the midpoint equation the condition is
  `|h| L₂ |m_0 - m| < 2 (2 - |h| L)`.
-/

open Set Metric Filter Topology

namespace Geomnum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Fixed-point iteration.** -/
theorem midpoint_iterate {f : E → E} {h r L : ℝ} {z m : E}
    (hL : ∀ y ∈ closedBall m r, ‖f y - f m‖ ≤ L * ‖y - m‖) (hL0 : 0 ≤ L) (hhL : |h| * L < 2)
    (hm : m = z + (h / 2) • f m) {y : ℕ → E} (h0 : y 0 ∈ closedBall m r)
    (hy : ∀ k, y (k + 1) = z + (h / 2) • f (y k)) (k : ℕ) :
    ‖y k - m‖ ≤ (|h| * L / 2) ^ k * ‖y 0 - m‖ := by
  have hq : 0 ≤ |h| * L / 2 := by positivity
  have hr : ‖y 0 - m‖ ≤ r := by rwa [← dist_eq_norm]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : y k ∈ closedBall m r := by
      rw [mem_closedBall, dist_eq_norm]
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ hq (by linarith) : (|h| * L / 2) ^ k ≤ 1)
        (norm_nonneg (y 0 - m))
      linarith
    have e : y (k + 1) - m = (h / 2) • (f (y k) - f m) := by
      nth_rewrite 1 [hm]
      rw [hy, smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    calc |h| / 2 * ‖f (y k) - f m‖ ≤ |h| / 2 * (L * ‖y k - m‖) := by gcongr; exact hL _ hk
      _ = |h| * L / 2 * ‖y k - m‖ := by ring
      _ ≤ |h| * L / 2 * ((|h| * L / 2) ^ k * ‖y 0 - m‖) := by gcongr
      _ = _ := by ring

/-- The bound `|h| L < 2` is sharp. -/
theorem midpoint_bound_sharp {h L : ℝ} (hhL : h * L = 2) {z : E} (hz : z ≠ 0) :
    ¬∃ m : E, m = z + (h / 2) • (L • m) := by
  rintro ⟨m, hm⟩
  have e : h / 2 * L = 1 := by linarith
  rw [smul_smul, e, one_smul] at hm
  exact hz (by simpa using hm)

/-- **One Newton step.** -/
theorem newton_step_error {G : E → F} {G' : E → E →L[ℝ] F} {s : Set E} (hs : Convex ℝ s)
    (hG : ∀ x ∈ s, HasFDerivWithinAt G (G' x) s x) {M β : ℝ}
    (hM : ∀ x ∈ s, ∀ y ∈ s, ‖G' x - G' y‖ ≤ M * ‖x - y‖) (hβ0 : 0 ≤ β) {x x' y : E}
    (hx : x ∈ s) (hy : y ∈ s) (hβ : ∀ v, ‖v‖ ≤ β * ‖G' x v‖) (hy0 : G y = 0)
    (hstep : G' x (x' - x) = -G x) : ‖x' - y‖ ≤ β * M / 2 * ‖x - y‖ ^ 2 := by
  -- Taylor's formula along the segment
  have key : ‖G y - G x - G' x (y - x)‖ ≤ M / 2 * ‖x - y‖ ^ 2 := by
    set g : ℝ → F := fun t => G (x + t • (y - x)) - G x - t • G' x (y - x) with hg
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ s := fun t ht =>
      hs.add_smul_sub_mem hx hy ht
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g ((G' (x + t • (y - x)) - G' x) (y - x))
        (Icc 0 1) t := fun t ht => by
      have h1 : HasDerivWithinAt (fun t : ℝ => x + t • (y - x)) (y - x) (Icc 0 1) t := by
        simpa using (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
      have h2 := (hG _ (hmem t ht)).comp_hasDerivWithinAt t h1 fun t ht => hmem t ht
      have h3 : HasDerivWithinAt (fun t : ℝ => t • G' x (y - x)) (G' x (y - x)) (Icc 0 1) t := by
        simpa using ((hasDerivAt_id t).smul_const (G' x (y - x))).hasDerivWithinAt
      exact HasDerivWithinAt.sub (h2.sub_const (G x)) h3
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ M / 2 * ‖x - y‖ ^ 2 * t ^ 2 := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (B' := fun t => M * ‖x - y‖ ^ 2 * t)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => ((hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht))) (by simp [hg]) (fun t => ?_) fun t ht => ?_
      · refine HasDerivAt.congr_deriv (HasDerivAt.const_mul (M / 2 * ‖x - y‖ ^ 2)
          (hasDerivAt_pow 2 t)) ?_
        simp; ring
      · have h1 := hM _ (hmem t ⟨ht.1, ht.2.le⟩) x hx
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev y x] at h1
        calc _ ≤ ‖G' (x + t • (y - x)) - G' x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (t * ‖x - y‖) * ‖x - y‖ := by
            rw [norm_sub_rev y x]; gcongr
          _ = _ := by ring
    have := hb 1 ⟨zero_le_one, le_rfl⟩
    simpa [hg] using this
  have e : G' x (x' - y) = G y - G x - G' x (y - x) := by
    have : x' - y = (x' - x) - (y - x) := by abel
    rw [this, map_sub, hstep, hy0]; abel
  calc ‖x' - y‖ ≤ β * ‖G' x (x' - y)‖ := hβ _
    _ ≤ β * (M / 2 * ‖x - y‖ ^ 2) := by rw [e]; gcongr
    _ = _ := by ring

/-- **Convergence of Newton's method.** With `q = (β M/2) |x_0 - y| < 1` the errors satisfy
`(β M/2) |x_k - y| ≤ q^(2^k)`. -/
theorem newton_converges {G : E → F} {G' : E → E →L[ℝ] F} {y : E} {r : ℝ}
    (hG : ∀ x ∈ closedBall y r, HasFDerivWithinAt G (G' x) (closedBall y r) x) {M β : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ closedBall y r, ∀ w ∈ closedBall y r, ‖G' x - G' w‖ ≤ M * ‖x - w‖)
    (hβ0 : 0 ≤ β) (hβ : ∀ x ∈ closedBall y r, ∀ v, ‖v‖ ≤ β * ‖G' x v‖) (hy0 : G y = 0) {x : ℕ → E}
    (hx0 : x 0 ∈ closedBall y r) (hq : β * M / 2 * ‖x 0 - y‖ < 1)
    (hx : ∀ k, G' (x k) (x (k + 1) - x k) = -G (x k)) (k : ℕ) :
    ‖x k - y‖ ≤ ‖x 0 - y‖ ∧ β * M / 2 * ‖x k - y‖ ≤ (β * M / 2 * ‖x 0 - y‖) ^ 2 ^ k := by
  have hc : 0 ≤ β * M / 2 := by positivity
  have hr : ‖x 0 - y‖ ≤ r := by rwa [← dist_eq_norm]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x k ∈ closedBall y r := by
      rw [mem_closedBall, dist_eq_norm]; exact ih.1.trans hr
    have h1 := newton_step_error (convex_closedBall y r) hG hM hβ0 hk
      (mem_closedBall_self ((norm_nonneg _).trans hr)) (hβ _ hk) hy0 (hx k)
    have h2 : β * M / 2 * ‖x k - y‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ih.1 hc
      linarith
    constructor
    · calc _ ≤ β * M / 2 * ‖x k - y‖ ^ 2 := h1
        _ = β * M / 2 * ‖x k - y‖ * ‖x k - y‖ := by ring
        _ ≤ 1 * ‖x k - y‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact ih.1
    · calc _ ≤ β * M / 2 * (β * M / 2 * ‖x k - y‖ ^ 2) := by gcongr
        _ = (β * M / 2 * ‖x k - y‖) ^ 2 := by ring
        _ ≤ ((β * M / 2 * ‖x 0 - y‖) ^ 2 ^ k) ^ 2 := by gcongr; exact ih.2
        _ = _ := by rw [← pow_mul, pow_succ]

/-- **Newton's method for the midpoint equation**, with `q = |h| L₂ |y_0 - m| / (2 (2 - |h| L))`. -/
theorem midpoint_newton {f : E → E} {f' : E → E →L[ℝ] E} {h r L L₂ : ℝ} {z m : E}
    (hf : ∀ x ∈ closedBall m r, HasFDerivWithinAt f (f' x) (closedBall m r) x)
    (hL : ∀ x ∈ closedBall m r, ‖f' x‖ ≤ L) (hhL : |h| * L < 2) (hL₂0 : 0 ≤ L₂)
    (hL₂ : ∀ x ∈ closedBall m r, ∀ w ∈ closedBall m r, ‖f' x - f' w‖ ≤ L₂ * ‖x - w‖)
    (hm : m = z + (h / 2) • f m) {y : ℕ → E} (hy0 : y 0 ∈ closedBall m r)
    (hq : |h| * L₂ * ‖y 0 - m‖ < 2 * (2 - |h| * L))
    (hy : ∀ k, y (k + 1) - y k - (h / 2) • f' (y k) (y (k + 1) - y k) =
      -(y k - z - (h / 2) • f (y k))) (k : ℕ) :
    ‖y k - m‖ ≤ ‖y 0 - m‖ ∧ |h| * L₂ / (2 * (2 - |h| * L)) * ‖y k - m‖ ≤
      (|h| * L₂ / (2 * (2 - |h| * L)) * ‖y 0 - m‖) ^ 2 ^ k := by
  have hd : 0 < 2 - |h| * L := by linarith
  have hh : ‖h / 2‖ = |h| / 2 := by rw [Real.norm_eq_abs, abs_div, abs_two]
  have ec : 2 / (2 - |h| * L) * (|h| / 2 * L₂) / 2 = |h| * L₂ / (2 * (2 - |h| * L)) := by
    field_simp
  have key := newton_converges (G := fun y => y - z - (h / 2) • f y)
    (G' := fun x => ContinuousLinearMap.id ℝ E - (h / 2) • f' x) (y := m) (r := r)
    (M := |h| / 2 * L₂) (β := 2 / (2 - |h| * L))
    (fun x hx => HasFDerivWithinAt.sub ((hasFDerivWithinAt_id x _).sub_const z)
      ((hf x hx).const_smul (h / 2))) (by positivity) (fun x hx w hw => by
        have e : (ContinuousLinearMap.id ℝ E - (h / 2) • f' x) -
            (ContinuousLinearMap.id ℝ E - (h / 2) • f' w) = -((h / 2) • (f' x - f' w)) := by
          rw [smul_sub]; abel
        rw [e, norm_neg, norm_smul, hh, mul_assoc]
        gcongr; exact hL₂ x hx w hw) (by positivity) (fun x hx v => by
        have h1 : ‖(h / 2) • f' x v‖ ≤ |h| / 2 * (L * ‖v‖) := by
          rw [norm_smul, hh]
          gcongr
          exact ((f' x).le_opNorm v).trans (by gcongr; exact hL x hx)
        have h2 : ‖v‖ - ‖(h / 2) • f' x v‖ ≤ ‖v - (h / 2) • f' x v‖ := norm_sub_norm_le _ _
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        change ‖v‖ * _ ≤ 2 * ‖v - (h / 2) • f' x v‖
        nlinarith) (by
        nth_rewrite 1 [hm]; abel) hy0 (by
        rw [ec, div_mul_eq_mul_div, div_lt_one (by positivity)]; exact hq) (fun k => hy k) k
  rwa [ec] at key

end Geomnum
