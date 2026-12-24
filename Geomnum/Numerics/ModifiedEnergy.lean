/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.Convergence
import Geomnum.Numerics.NewtonCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distance of the modified energy from the energy

For `dH = ω(f, ·)` and a step `h` from `x` with stages `Y i`, the generating function minus the
action of a curve `γ` from `x` to `Ψ x` within `O(h²)` of its chord is

  `h ∑ b i (½ ω(Y i, f(Y i)) + H(Y i)) - ∫₀¹ ½ ω(γ, γ') = h H(x) + O(h^(p + 1))`

with `p = 1` for `∑ b i = 1` and `p = 2` if also `∑ b i ∑ A i j = 1/2`
(`action_chord`, `stage_energy_one`, `stage_energy_two`).
-/

open Finset Metric

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : E →L[ℝ] E →L[ℝ] ℝ}

/-- The action of a curve close to its chord. -/
theorem action_chord (hω : ∀ u v, ω u v = -ω v u) {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) {x d : E}
    (h0 : γ 0 = x) (h1 : γ 1 = x + d) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - x - t • d‖ ≤ c)
    (hc' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t - d‖ ≤ c) :
    |(∫ t in (0 : ℝ)..1, 1 / 2 * ω (γ t) (deriv γ t)) - 1 / 2 * ω x d| ≤
      ‖ω‖ * (2 * c * ‖d‖ + c ^ 2) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  have hdd : ω d d = 0 := by linarith [hω d d]
  have cγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have dγ : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  have cx : Continuous fun t => ω x (deriv γ t) := (ω x).continuous.comp cγ'
  have cg : Continuous fun t => ω (γ t) (deriv γ t) :=
    (ω.continuous.comp hγ.continuous).clm_apply cγ'
  have ftc : ∫ t in (0 : ℝ)..1, ω x (deriv γ t) = ω x d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ω x (γ t))
      (fun t _ => (ω x).hasFDerivAt.comp_hasDerivAt t (dγ t)) (cx.intervalIntegrable _ _)]
    rw [h0, h1, map_add]; ring
  have e : (∫ t in (0 : ℝ)..1, 1 / 2 * ω (γ t) (deriv γ t)) - 1 / 2 * ω x d =
      ∫ t in (0 : ℝ)..1, 1 / 2 * (ω (γ t) (deriv γ t) - ω x (deriv γ t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cx.intervalIntegrable _ _), ftc]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖ω‖ * (2 * c * ‖d‖ + c ^ 2)) fun t ht => ?_).trans (by simp)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
  set η := γ t - x - t • d with hη
  set θ := deriv γ t - d with hθ
  have e1 : ω (γ t) (deriv γ t) - ω x (deriv γ t) = t * ω d θ + ω η d + ω η θ := by
    have a1 : γ t = x + t • d + η := by rw [hη]; abel
    have a2 : deriv γ t = d + θ := by rw [hθ]; abel
    rw [a1, a2]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hdd]
    ring
  rw [e1, Real.norm_eq_abs]
  have b1 : |ω d θ| ≤ ‖ω‖ * ‖d‖ * c := (ω.le_opNorm₂ d θ).trans (by gcongr; exact hc' t ht')
  have b2 : |ω η d| ≤ ‖ω‖ * c * ‖d‖ := (ω.le_opNorm₂ η d).trans (by gcongr; exact hc t ht')
  have b3 : |ω η θ| ≤ ‖ω‖ * c * c := (ω.le_opNorm₂ η θ).trans (by
    gcongr
    · exact hc t ht'
    · exact hc' t ht')
  have b1' : |t * ω d θ| ≤ ‖ω‖ * ‖d‖ * c := by
    rw [abs_mul, abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans b1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := (abs_add_le (t * ω d θ + ω η d) (ω η θ)).trans
    (add_le_add_left (abs_add_le (t * ω d θ) (ω η d)) _)
  have p1 : 0 ≤ ‖ω‖ * c * ‖d‖ := by positivity
  have p2 : 0 ≤ ‖ω‖ * c * c := by positivity
  nlinarith

variable {s : ℕ} {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} {f : E → E} {H : E → ℝ} {x : E}
  {h δ m L α β : ℝ} {Y : Fin s → E}

theorem norm_stage_sub_le' (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hm0 : 0 ≤ m) (hm : ∀ i, ‖f (Y i)‖ ≤ m)
    (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) (i : Fin s) : ‖Y i - x‖ ≤ α * m * |h| := by
  have e : Y i - x = h • ∑ j, A i j (f (Y j)) := by
    conv_lhs => rw [hY i]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, mul_comm]
  gcongr
  exact norm_sum_apply_le (hA i) hm0 hm

theorem abs_sum_weighted_le (hβ : ∑ i, |b i| ≤ β) {c : ℝ} (hc : 0 ≤ c) {v : Fin s → ℝ}
    (hv : ∀ i, |v i| ≤ c) : |∑ i, b i * v i| ≤ β * c := by
  simpa using norm_weighted_le (E := ℝ) hβ hc hv

/-- Order one. -/
theorem stage_energy_one (hδ : 0 ≤ δ) (hH : ∀ y ∈ closedBall x δ, HasFDerivAt H (ω (f y)) y)
    (hm0 : 0 ≤ m) (hm : ∀ y ∈ closedBall x δ, ‖f y‖ ≤ m) (hα : 0 ≤ α)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hb : ∑ i, b i = 1)
    (hYδ : ∀ i, Y i ∈ closedBall x δ) (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) :
    |∑ i, b i * (1 / 2 * ω (Y i) (f (Y i)) + H (Y i)) - 1 / 2 * ω x (∑ i, b i • f (Y i)) - H x| ≤
      β * (2 * ‖ω‖ * α * m ^ 2 * |h|) := by
  have e : ∑ i, b i * (1 / 2 * ω (Y i) (f (Y i)) + H (Y i)) - 1 / 2 * ω x (∑ i, b i • f (Y i)) -
      H x = ∑ i, b i * (1 / 2 * ω (Y i - x) (f (Y i)) + (H (Y i) - H x)) := by
    have : H x = ∑ i, b i * H x := by rw [← sum_mul, hb, one_mul]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; ring
  rw [e]
  refine abs_sum_weighted_le hβ (by positivity) fun i => ?_
  have hd := norm_stage_sub_le' hA hm0 (fun i => hm _ (hYδ i)) hY i
  have a1 : |ω (Y i - x) (f (Y i))| ≤ ‖ω‖ * (α * m * |h|) * m :=
    (ω.le_opNorm₂ _ _).trans (by gcongr; exact hm _ (hYδ i))
  have a2 : |H (Y i) - H x| ≤ ‖ω‖ * m * (α * m * |h|) := by
    refine ((convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := ‖ω‖ * m)
      (fun y hy => (hH y hy).hasFDerivWithinAt) (fun y hy => (ω.le_opNorm _).trans ?_)
      (mem_closedBall_self hδ) (hYδ i)).trans (by gcongr)
    gcongr; exact hm y hy
  have := abs_add_le (1 / 2 * ω (Y i - x) (f (Y i))) (H (Y i) - H x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  have p : 0 ≤ ‖ω‖ * α * m ^ 2 * |h| := by positivity
  nlinarith

/-- Order two. -/
theorem stage_energy_two (hω : ∀ u v, ω u v = -ω v u) (hδ : 0 ≤ δ)
    (hH : ∀ y ∈ closedBall x δ, HasFDerivAt H (ω (f y)) y)
    (hm0 : 0 ≤ m) (hm : ∀ y ∈ closedBall x δ, ‖f y‖ ≤ m) (hL0 : 0 ≤ L)
    (hL : ∀ u ∈ closedBall x δ, ∀ v ∈ closedBall x δ, ‖f u - f v‖ ≤ L * ‖u - v‖) (hα : 0 ≤ α)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hb : ∑ i, b i = 1)
    (hbA : ∀ v, ∑ i, b i • ∑ j, A i j v = (1 / 2 : ℝ) • v)
    (hYδ : ∀ i, Y i ∈ closedBall x δ) (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) :
    |∑ i, b i * (1 / 2 * ω (Y i) (f (Y i)) + H (Y i)) - 1 / 2 * ω x (∑ i, b i • f (Y i)) - H x| ≤
      β * (3 * ‖ω‖ * L * α ^ 2 * m ^ 2 * |h| ^ 2) := by
  have hx : x ∈ closedBall x δ := mem_closedBall_self hδ
  set F := f x with hF
  have hFF : ω F F = 0 := by linarith [hω F F]
  set a : Fin s → E := fun i => ∑ j, A i j F with ha
  -- the terms of first order cancel
  have hcancel : ∑ i, b i * (1 / 2 * ω (h • a i) F + ω F (h • a i)) = 0 := by
    have h1 : ω F (∑ i, b i • a i) = 0 := by rw [ha, hbA, map_smul, hFF, smul_zero]
    have h2 : ∀ i, b i * (1 / 2 * ω (h • a i) F + ω F (h • a i)) =
        h / 2 * (b i * ω F (a i)) := fun i => by
      rw [hω (h • a i) F, map_smul, smul_eq_mul]; ring
    simp only [h2, ← mul_sum]
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [h1, mul_zero]
  have e : ∑ i, b i * (1 / 2 * ω (Y i) (f (Y i)) + H (Y i)) - 1 / 2 * ω x (∑ i, b i • f (Y i)) -
      H x = ∑ i, b i * (1 / 2 * ω (Y i - x) (f (Y i)) + (H (Y i) - H x) -
        (1 / 2 * ω (h • a i) F + ω F (h • a i))) := by
    have h3 : ∑ i, b i * (1 / 2 * ω (Y i - x) (f (Y i)) + (H (Y i) - H x) -
        (1 / 2 * ω (h • a i) F + ω F (h • a i))) =
        ∑ i, b i * (1 / 2 * ω (Y i - x) (f (Y i)) + (H (Y i) - H x)) - 0 := by
      rw [← hcancel, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3, sub_zero]
    have : H x = ∑ i, b i * H x := by rw [← sum_mul, hb, one_mul]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; ring
  rw [e]
  refine abs_sum_weighted_le hβ (by positivity) fun i => ?_
  have hd := norm_stage_sub_le' hA hm0 (fun i => hm _ (hYδ i)) hY
  have hFj : ∀ j, ‖f (Y j) - F‖ ≤ L * (α * m * |h|) := fun j =>
    (hL _ (hYδ j) _ hx).trans (by gcongr; exact hd j)
  set r : E := ∑ j, A i j (f (Y j) - F) with hr
  have hrn : ‖r‖ ≤ α * (L * (α * m * |h|)) := norm_sum_apply_le (hA i) (by positivity) hFj
  have han : ‖a i‖ ≤ α * m := norm_sum_apply_le (hA i) hm0 fun _ => hm _ hx
  have hYi : Y i - x = h • a i + h • r := by
    conv_lhs => rw [hY i]
    simp only [hr, ha, map_sub, sum_sub_distrib, smul_sub]; abel
  have hT : |H (Y i) - H x - ω F (Y i - x)| ≤ ‖ω‖ * (L * (α * m * |h|)) * (α * m * |h|) := by
    have hsub : closedBall x ‖Y i - x‖ ⊆ closedBall x δ :=
      closedBall_subset_closedBall (by simpa [dist_eq_norm] using hYδ i)
    refine ((convex_closedBall x ‖Y i - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := ω F) (C := ‖ω‖ * (L * (α * m * |h|)))
      (fun y hy => (hH y (hsub hy)).hasFDerivWithinAt) (fun y hy => ?_)
      (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])).trans
        (by gcongr; exact hd i)
    rw [← map_sub]
    refine (ω.le_opNorm _).trans ?_
    gcongr
    refine (hL _ (hsub hy) _ hx).trans ?_
    gcongr
    rw [mem_closedBall, dist_eq_norm] at hy
    exact hy.trans (hd i)
  have split : 1 / 2 * ω (Y i - x) (f (Y i)) + (H (Y i) - H x) -
      (1 / 2 * ω (h • a i) F + ω F (h • a i)) =
      1 / 2 * (h * ω (a i) (f (Y i) - F)) + 1 / 2 * (h * ω r (f (Y i))) +
        (H (Y i) - H x - ω F (Y i - x)) + h * ω F r := by
    rw [hYi]
    simp only [map_add, map_sub, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [split]
  have t1 : |h * ω (a i) (f (Y i) - F)| ≤ |h| * (‖ω‖ * (α * m) * (L * (α * m * |h|))) := by
    rw [abs_mul]; gcongr
    exact (ω.le_opNorm₂ _ _).trans (by gcongr; exact hFj i)
  have t2 : |h * ω r (f (Y i))| ≤ |h| * (‖ω‖ * (α * (L * (α * m * |h|))) * m) := by
    rw [abs_mul]; gcongr
    exact (ω.le_opNorm₂ _ _).trans (by gcongr; exact hm _ (hYδ i))
  have t3 : |h * ω F r| ≤ |h| * (‖ω‖ * m * (α * (L * (α * m * |h|)))) := by
    rw [abs_mul]; gcongr
    exact (ω.le_opNorm₂ _ _).trans (by gcongr; exact hm _ hx)
  have half : ∀ z : ℝ, |1 / 2 * z| = 1 / 2 * |z| := fun z => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _).trans ?_
  rw [half, half]
  calc _ ≤ 1 / 2 * (|h| * (‖ω‖ * (α * m) * (L * (α * m * |h|)))) +
        1 / 2 * (|h| * (‖ω‖ * (α * (L * (α * m * |h|))) * m)) +
        ‖ω‖ * (L * (α * m * |h|)) * (α * m * |h|) +
        |h| * (‖ω‖ * m * (α * (L * (α * m * |h|)))) := by gcongr
    _ = _ := by ring

end Geomnum
