/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact 1-forms and vanishing periods

Let `ω` be a continuous 1-form on an open connected set `U` of a real normed space, with values
in a Banach space.

* `PolyPath U ω a b r`: a polygonal path in `U` runs from `a` to `b`, and `ω` integrates to `r`
  along it.
* `exact_iff_periods`: `ω = df` on `U` for some `f` if and only if `ω` integrates to zero along
  every closed polygonal path in `U`. No condition on the shape of `U` is needed.
-/

open MeasureTheory Set Topology

namespace Geomnum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The integral of `ω` along the segment from `b` to `c`. -/
noncomputable def segInt (ω : E → E →L[ℝ] F) (b c : E) : F :=
  ∫ t in (0 : ℝ)..1, ω (b + t • (c - b)) (c - b)

/-- A polygonal path in `U` from `a` to the second argument with integral `r`. -/
inductive PolyPath (U : Set E) (ω : E → E →L[ℝ] F) (a : E) : E → F → Prop
  | refl : PolyPath U ω a a 0
  | step {b c : E} {r : F} (h : PolyPath U ω a b r) (hs : segment ℝ b c ⊆ U) :
      PolyPath U ω a c (r + segInt ω b c)

variable {U : Set E} {ω : E → E →L[ℝ] F}

theorem mem_segment_param (b c : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    b + t • (c - b) ∈ segment ℝ b c := by
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

theorem segInt_swap (ω : E → E →L[ℝ] F) (b c : E) : segInt ω c b = -segInt ω b c := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => ω (b + t • (c - b)) (c - b)) 1
  rw [sub_self, sub_zero] at h
  rw [segInt, segInt, ← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : c + t • (b - c) = b + (1 - t) • (c - b) := by module
  simp only [h1]
  rw [← map_neg, neg_sub]

namespace PolyPath

variable {a b c : E} {r s : F}

theorem trans (h : PolyPath U ω a b r) (h' : PolyPath U ω b c s) : PolyPath U ω a c (r + s) := by
  induction h' with
  | refl => simpa using h
  | step _ hs ih => rw [← add_assoc]; exact ih.step hs

theorem symm (h : PolyPath U ω a b r) : PolyPath U ω b a (-r) := by
  induction h with
  | refl => simpa using PolyPath.refl
  | @step b c r _ hs ih =>
    have h1 : PolyPath U ω c b (0 + segInt ω c b) :=
      PolyPath.refl.step (by rwa [segment_symm])
    have h2 := h1.trans ih
    rwa [segInt_swap, zero_add, ← neg_add_rev] at h2

end PolyPath

/-- Along a polygonal path, `df` integrates to the difference of the end values. -/
theorem PolyPath.eq_sub [CompleteSpace F] (hω : ContinuousOn ω U) {f : E → F}
    (hf : ∀ x ∈ U, HasFDerivAt f (ω x) x) {a b : E} {r : F} (h : PolyPath U ω a b r) :
    r = f b - f a := by
  induction h with
  | refl => simp
  | @step b c r _ hs ih =>
    have hm : ∀ t ∈ uIcc (0 : ℝ) 1, b + t • (c - b) ∈ U := fun t ht =>
      hs (mem_segment_param b c (by rwa [uIcc_of_le zero_le_one] at ht))
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b + t • (c - b)) (c - b) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (c - b)).const_add b
    have h1 : segInt ω b c = f c - f b := by
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (f := fun t : ℝ => f (b + t • (c - b)))
        (fun t ht => (hf _ (hm t ht)).comp_hasDerivAt t (hl t))
        (ContinuousOn.intervalIntegrable ((hω.comp
          (fun t _ => (hl t).continuousAt.continuousWithinAt) hm).clm_apply continuousOn_const))
      refine h2.trans ?_
      simp
    rw [ih, h1]; abel

/-- Every point of an open connected set is reached by a polygonal path. -/
theorem exists_polyPath (hU : IsOpen U) (hc : IsPreconnected U) (ω : E → E →L[ℝ] F) {a : E}
    (ha : a ∈ U) {y : E} (hy : y ∈ U) : ∃ r, PolyPath U ω a y r := by
  set u : Set E := {y | y ∈ U ∧ ∃ r, PolyPath U ω a y r} with hu
  have hball : ∀ y ∈ U, ∃ ε > 0, Metric.ball y ε ⊆ U ∧
      ∀ z ∈ Metric.ball y ε, segment ℝ z y ⊆ U ∧ segment ℝ y z ⊆ U := fun y hy => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU y hy
    exact ⟨ε, hε, hb, fun z hz =>
      ⟨((convex_ball y ε).segment_subset hz (Metric.mem_ball_self hε)).trans hb,
        ((convex_ball y ε).segment_subset (Metric.mem_ball_self hε) hz).trans hb⟩⟩
  have hopen : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, r, hr⟩
    obtain ⟨ε, hε, hb, hs⟩ := hball y hy
    exact ⟨ε, hε, fun z hz => ⟨hb hz, _, hr.step (hs z hz).2⟩⟩
  have hsub : U ⊆ u := by
    refine hc.subset_of_closure_inter_subset hopen ⟨a, ha, ha, 0, PolyPath.refl⟩ ?_
    rintro y ⟨hy, hyU⟩
    obtain ⟨ε, hε, -, hs⟩ := hball y hyU
    obtain ⟨z, ⟨-, r, hr⟩, hz⟩ := Metric.mem_closure_iff.1 hy ε hε
    exact ⟨hyU, _, hr.step (hs z (by rwa [Metric.mem_ball, dist_comm])).1⟩
  exact (hsub hy).2

/-- **A continuous 1-form on an open connected set is exact if and only if its integral along
every closed polygonal path vanishes.** -/
theorem exact_iff_periods [CompleteSpace F] (hU : IsOpen U) (hc : IsPreconnected U)
    (hω : ContinuousOn ω U) : (∃ f : E → F, ∀ x ∈ U, HasFDerivAt f (ω x) x) ↔
      ∀ a ∈ U, ∀ r, PolyPath U ω a a r → r = 0 := by
  constructor
  · rintro ⟨f, hf⟩ a _ r h
    rw [h.eq_sub hω hf, sub_self]
  · intro h
    rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, fun x hx => hx.elim⟩
    classical
    let f : E → F := fun y => if hy : y ∈ U then (exists_polyPath hU hc ω ha hy).choose else 0
    have hf : ∀ y ∈ U, PolyPath U ω a y (f y) := fun y hy => by
      simp only [f, dif_pos hy]
      exact (exists_polyPath hU hc ω ha hy).choose_spec
    have huniq : ∀ {y : E} {r s : F}, PolyPath U ω a y r → PolyPath U ω a y s → r = s :=
      fun h1 h2 => sub_eq_zero.1 (by
        rw [sub_eq_add_neg]; exact h a ha _ (h1.trans h2.symm))
    refine ⟨f, fun x hx => ?_⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.1 (hω.continuousAt (hU.mem_nhds hx)) ε hε
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hseg : segment ℝ x y ⊆ Metric.ball x δ :=
      (convex_ball x δ).segment_subset (Metric.mem_ball_self hδ) hy
    have hsegU : segment ℝ x y ⊆ U :=
      (hseg.trans (Metric.ball_subset_ball (min_le_left _ _))).trans hb
    have h1 : f y = f x + segInt ω x y :=
      huniq (hf y (hb (Metric.ball_subset_ball (min_le_left _ _) hy))) ((hf x hx).step hsegU)
    have hm : ∀ t ∈ uIcc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht =>
      mem_segment_param x y (by rwa [uIcc_of_le zero_le_one] at ht)
    have hcont : ContinuousOn (fun t : ℝ => ω (x + t • (y - x)) (y - x)) (uIcc 0 1) :=
      ((hω.mono hsegU).comp (by fun_prop) hm).clm_apply continuousOn_const
    have h2 : f y - f x - ω x (y - x) =
        ∫ t in (0 : ℝ)..1, (ω (x + t • (y - x)) - ω x) (y - x) := by
      simp only [_root_.sub_apply]
      rw [intervalIntegral.integral_sub hcont.intervalIntegrable
        intervalIntegrable_const, h1, segInt]
      simp
    rw [h2]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε * ‖y - x‖) (f := fun t : ℝ => (ω (x + t • (y - x)) - ω x) (y - x)) fun t ht => by
        have ht' : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [← dist_eq_norm]
        exact (hc2 (Metric.ball_subset_ball (min_le_right _ _) (hseg (hm t ht')))).le
    simpa using h3

end Geomnum
