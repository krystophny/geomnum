/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Elements
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interpolation errors of the lowest-order elements

Let `r` bound the edges of a triangle with vertices `p` and `r² ≤ σ D`, `D` twice the area.
`σ` is the shape constant. Lengths are measured in the maximum norm of the plane.

* `nedelec_error`: if `a` varies by at most `δ` on the triangle, the Nédélec interpolant differs
  from `a` by at most `(1 + 12 σ) δ`.
* `curl_error`: the curl of the interpolant is the mean of `curl a`.
* `lagrange_error`: `|u - I u| ≤ L r²` if `∇u` has Lipschitz constant `L`.
* `Mesh.IsRegular σ h`: all edges are at most `h` long and all triangles have shape constant `σ`.
* `Mesh.nedelec_interp`, `Mesh.raviartThomas_interp`, `Mesh.lagrange_interp`: for fields of
  class `C²` the errors in the norms of `H(curl)`, `H(div)` and `H¹` are at most `K h`, with `K`
  independent of the mesh.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

universe u

namespace Geomnum

section Local

variable {p : Fin 3 → Plane}

theorem lam_triMap (hp : triDet p ≠ 0) (y : Plane) :
    lam p 0 (triMap p y) = 1 - y 0 - y 1 ∧ lam p 1 (triMap p y) = y 0 ∧
      lam p 2 (triMap p y) = y 1 := by
  simp only [lam]
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_iff hp] <;>
    simp [cross, triDet, triMap, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

theorem lam_nonneg (hp : triDet p ≠ 0) {x : Plane} (hx : x ∈ tri p) (i : Fin 3) :
    0 ≤ lam p i x := by
  obtain ⟨y, ⟨h0, h1, h2⟩, rfl⟩ := hx
  obtain ⟨e0, e1, e2⟩ := lam_triMap hp y
  fin_cases i
  · show 0 ≤ lam p 0 _
    rw [e0]; linarith
  · show 0 ≤ lam p 1 _
    rwa [e1]
  · show 0 ≤ lam p 2 _
    rwa [e2]

/-- `x = ∑ᵢ λᵢ(x) pᵢ` in the form `∑ᵢ λᵢ (pᵢ - y) = x - y`. -/
theorem sum_lam_smul (hp : triDet p ≠ 0) {x : Plane} (hx : x ∈ tri p) (y : Plane) :
    ∑ i, lam p i x • (p i - y) = x - y := by
  obtain ⟨z, -, rfl⟩ := hx
  obtain ⟨e0, e1, e2⟩ := lam_triMap hp z
  rw [Fin.sum_univ_three, e0, e1, e2, triMap]
  module

theorem sum_lam_univ (hp : triDet p ≠ 0) (x : Plane) : ∑ i, lam p i x = 1 := by
  rw [Fin.sum_univ_three, sum_lam hp]

theorem vert_mem_tri (p : Fin 3 → Plane) (i : Fin 3) : p i ∈ tri p := by
  fin_cases i
  · exact ⟨![0, 0], by simp [refTri], by simp [triMap]⟩
  · exact ⟨![1, 0], by simp [refTri], by simp [triMap]⟩
  · exact ⟨![0, 1], by simp [refTri], by simp [triMap]⟩

theorem convex_tri (p : Fin 3 → Plane) : Convex ℝ (tri p) := by
  have h : Convex ℝ refTri := by
    rintro x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · positivity
    · positivity
    · nlinarith
  have e : tri p = (fun z => p 0 + z) '' (triLin p '' refTri) := by
    rw [tri, image_image]
    exact image_congr fun y _ => triMap_eq p y
  rw [e]
  exact (h.linear_image (triLin p : Plane →ₗ[ℝ] Plane)).translate _

variable {r : ℝ}

theorem norm_vert_sub_le (h : ∀ i, ‖p (i + 1) - p i‖ ≤ r) (i j : Fin 3) : ‖p i - p j‖ ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | (rw [sub_self, norm_zero]; exact hr)
    | assumption
    | rwa [norm_sub_rev]

theorem norm_sub_le_of_mem_tri (hp : triDet p ≠ 0) (h : ∀ i, ‖p (i + 1) - p i‖ ≤ r)
    {x y : Plane} (hx : x ∈ tri p) (hy : y ∈ tri p) : ‖x - y‖ ≤ r := by
  have key : ∀ {x : Plane}, x ∈ tri p → ∀ z, (∀ i, ‖p i - z‖ ≤ r) → ‖x - z‖ ≤ r := by
    intro x hx z hz
    rw [← sum_lam_smul hp hx z]
    calc ‖∑ i, lam p i x • (p i - z)‖ ≤ ∑ i, lam p i x * r := norm_sum_le_of_le _ fun i _ => by
          rw [norm_smul, Real.norm_of_nonneg (lam_nonneg hp hx i)]
          exact mul_le_mul_of_nonneg_left (hz i) (lam_nonneg hp hx i)
      _ = r := by rw [← Finset.sum_mul, sum_lam_univ hp, one_mul]
  refine key hx y fun i => ?_
  rw [norm_sub_rev]
  exact key hy _ fun j => norm_vert_sub_le h j i

theorem vec2_norm_le (v : Vec 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

theorem norm_gradLam_le (hD : 0 < triDet p) (h : ∀ i, ‖p (i + 1) - p i‖ ≤ r) (i : Fin 3) :
    ‖gradLam p i‖ ≤ 2 * r / triDet p := by
  have h1 := norm_vert_sub_le h (i + 2) (i + 1)
  have h2 : ∀ k, |(p (i + 2) - p (i + 1)) k| ≤ r := fun k =>
    (norm_le_pi_norm (p (i + 2) - p (i + 1)) k).trans h1
  refine (vec2_norm_le _).trans ?_
  have e0 : gradLam p i 0 = -(p (i + 2) - p (i + 1)) 1 / triDet p := rfl
  have e1 : gradLam p i 1 = (p (i + 2) - p (i + 1)) 0 / triDet p := rfl
  rw [e0, e1, abs_div, abs_div, abs_neg, abs_of_pos hD, ← add_div]
  gcongr
  linarith [h2 0, h2 1]

/-- Stability of the Nédélec element in the edge values. -/
theorem norm_nedelec_le (hD : 0 < triDet p) (h : ∀ i, ‖p (i + 1) - p i‖ ≤ r) {c : Fin 3 → ℝ}
    {C : ℝ} (hc : ∀ i, |c i| ≤ C) {x : Plane} (hx : x ∈ tri p) :
    ‖nedelec p c x‖ ≤ 6 * C * r / triDet p := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hs := sum_lam_univ hD.ne' x
  have h0 := lam_nonneg hD.ne' hx
  have hl : ∀ i, lam p i x + lam p (i + 1) x ≤ 1 := fun i => by
    rw [Fin.sum_univ_three] at hs
    have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] <;> linarith
  have hG : 0 ≤ 2 * r / triDet p := by positivity
  have ht : ∀ i, ‖c i • (lam p i x • gradLam p (i + 1) - lam p (i + 1) x • gradLam p i)‖ ≤
      C * (2 * r / triDet p) := fun i => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hc i) ?_ (norm_nonneg _) hC
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (h0 i), Real.norm_of_nonneg (h0 (i + 1))]
    have g1 := mul_le_mul_of_nonneg_left (norm_gradLam_le hD h (i + 1)) (h0 i)
    have g2 := mul_le_mul_of_nonneg_left (norm_gradLam_le hD h i) (h0 (i + 1))
    nlinarith [hl i]
  refine (norm_sum_le_of_le _ fun i _ => ht i).trans (le_of_eq ?_)
  simp
  ring

/-- The Nédélec element reproduces constant fields. -/
theorem nedelec_const (hp : triDet p ≠ 0) (g : Vec 2) (x : Plane) :
    nedelec p (fun i => (p (i + 1) - p i) 0 * g 0 + (p (i + 1) - p i) 1 * g 1) x = g := by
  have hD : triDet p = (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := rfl
  have h := grad_lagrange hp (fun i => p i 0 * g 0 + p i 1 * g 1) x
  rw [classical_lagrange] at h
  rw [show (fun i => (p (i + 1) - p i) 0 * g 0 + (p (i + 1) - p i) 1 * g 1) =
    fun i => (p (i + 1) 0 * g 0 + p (i + 1) 1 * g 1) - (p i 0 * g 0 + p i 1 * g 1) from
      funext fun i => by simp only [Pi.sub_apply]; ring, ← h]
  ext k
  fin_cases k <;>
    simp [gradLam, Fin.sum_univ_three, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
    field_simp <;> rw [hD] <;> ring

/-- **Lagrange interpolation**, `|u - I u| ≤ L r²`. -/
theorem lagrange_error (hD : 0 < triDet p) (h : ∀ i, ‖p (i + 1) - p i‖ ≤ r) {u : Plane → ℝ}
    (hu : ∀ x ∈ tri p, DifferentiableAt ℝ u x) {L : ℝ}
    (hL : ∀ x ∈ tri p, ∀ y ∈ tri p, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {x : Plane} (hx : x ∈ tri p) : |u x - lagrange p (fun i => u (p i)) x| ≤ L * r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0)
  have h1 : ∀ i, |u (p i) - u x - fderiv ℝ u x (p i - x)| ≤ L * r ^ 2 := fun i => by
    have h2 := (convex_tri p).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := u)
      (f' := fderiv ℝ u) (φ := fderiv ℝ u x) (C := L * r)
      (fun y hy => (hu y hy).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (hL y hy x hx).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_tri hD.ne' h hy hx) hL0))
      hx (vert_mem_tri p i)
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_tri hD.ne' h (vert_mem_tri p i) hx) (mul_nonneg hL0 hr)
    linarith
  have e : u x - lagrange p (fun i => u (p i)) x =
      -∑ i, lam p i x * (u (p i) - u x - fderiv ℝ u x (p i - x)) := by
    have e1 : ∑ i, lam p i x * fderiv ℝ u x (p i - x) = 0 := by
      have := congrArg (fderiv ℝ u x) (sum_lam_smul hD.ne' hx x)
      simpa [map_sum] using this
    have e2 := sum_lam_univ hD.ne' x
    simp only [mul_sub] at e1 ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, e2, lagrange]
    simp only [mul_comm (u _)]
    simp only [map_sub, mul_sub] at e1 ⊢
    linarith
  rw [e, abs_neg]
  calc _ ≤ ∑ i, lam p i x * (L * r ^ 2) := Finset.abs_sum_le_sum_abs _ _ |>.trans
        (Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (lam_nonneg hD.ne' hx i)]
          exact mul_le_mul_of_nonneg_left (h1 i) (lam_nonneg hD.ne' hx i))
    _ = L * r ^ 2 := by rw [← Finset.sum_mul, sum_lam_univ hD.ne', one_mul]

end Local

namespace Mesh

variable {ι : Type*} [Fintype ι] {Ω : Set Plane} (m : Mesh ι Ω)

theorem circ_sub_const {a : Plane → Vec 2} {h : ι × Fin 3} (ha : ContinuousOn a (m.cell h.1))
    (g : Vec 2) : m.circ (fun x => a x - g) h =
      m.circ a h - ((m.stop h - m.start h) 0 * g 0 + (m.stop h - m.start h) 1 * g 1) := by
  have hi : ∀ k, IntervalIntegrable
      (fun s : ℝ => a (m.start h + s • (m.stop h - m.start h)) k) volume 0 1 := fun k => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (EuclideanSpace.proj (𝕜 := ℝ) k : Vec 2 →L[ℝ] ℝ).continuous.comp_continuousOn
      (ha.comp (by fun_prop) fun s hs => m.pt_mem_cell h hs)
  simp only [circ, edgeMean, PiLp.sub_apply]
  rw [intervalIntegral.integral_sub (hi 0) intervalIntegrable_const,
    intervalIntegral.integral_sub (hi 1) intervalIntegrable_const]
  simp
  ring

theorem abs_circ_le {a : Plane → Vec 2} {h : ι × Fin 3} {B r : ℝ}
    (ha : ∀ x ∈ m.cell h.1, ‖a x‖ ≤ B) (hr : ‖m.stop h - m.start h‖ ≤ r) :
    |m.circ a h| ≤ 2 * r * B := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have h1 : ∀ k, |edgeMean (fun x => a x k) (m.start h) (m.stop h)| ≤ B := fun k => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
      (f := fun s : ℝ => a (m.start h + s • (m.stop h - m.start h)) k) fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        exact (PiLp.norm_apply_le (a _) k).trans (ha _ (m.pt_mem_cell h ⟨hs.1.le, hs.2⟩))
    simpa [edgeMean] using this
  have h2 : ∀ k, |(m.stop h - m.start h) k| ≤ r := fun k => (norm_le_pi_norm _ k).trans hr
  rw [circ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e0 := mul_le_mul (h2 0) (h1 0) (abs_nonneg _) hr0
  have e1 := mul_le_mul (h2 1) (h1 1) (abs_nonneg _) hr0
  linarith

/-- **Nédélec interpolation.** If `a` varies by at most `δ` on the triangle `t`, then
`|a - I a| ≤ (1 + 12 σ) δ` there. -/
theorem nedelec_error {a : Plane → Vec 2} {t : ι} (ha : ContinuousOn a (m.cell t)) {δ σ r : ℝ}
    (hδ : ∀ x ∈ m.cell t, ∀ y ∈ m.cell t, ‖a x - a y‖ ≤ δ)
    (hr : ∀ i, ‖m.vert t (i + 1) - m.vert t i‖ ≤ r) (hσ : r ^ 2 ≤ σ * triDet (m.vert t))
    {x : Plane} (hx : x ∈ m.cell t) :
    ‖a x - nedelec (m.vert t) (fun i => m.circ a (t, i)) x‖ ≤ (1 + 12 * σ) * δ := by
  have hD := m.pos t
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x hx x hx)
  have hx0 : ∀ y ∈ m.cell t, ‖a y - a x‖ ≤ δ := fun y hy => hδ y hy x hx
  have e : nedelec (m.vert t) (fun i => m.circ a (t, i)) x - a x =
      nedelec (m.vert t) (fun i => m.circ (fun y => a y - a x) (t, i)) x := by
    conv_lhs => rw [← nedelec_const hD.ne' (a x) x]
    rw [sub_eq_iff_eq_add, ← nedelec_add]
    congr 1
    funext i
    rw [m.circ_sub_const (h := (t, i)) ha]
    simp only [start, stop]
    ring
  rw [norm_sub_rev, e]
  refine (norm_nedelec_le hD hr (C := 2 * r * δ)
    (fun i => m.abs_circ_le (h := (t, i)) hx0 (hr i)) hx).trans ?_
  have h1 : 6 * (2 * r * δ) * r / triDet (m.vert t) = 12 * δ * (r ^ 2 / triDet (m.vert t)) := by
    ring
  have h2 : r ^ 2 / triDet (m.vert t) ≤ σ := (div_le_iff₀ hD).2 hσ
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hδ0]

theorem volume_cell (t : ι) : ∫ _ in m.cell t, (1 : ℝ) = triDet (m.vert t) / 2 := by
  have h1 : ∫ _ in refTri, (1 : ℝ) = 1 / 2 := by
    rw [integral_refTri (f := fun _ => (1 : ℝ)) continuousOn_const]
    have h2 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t) 1, sub_self, sub_zero,
        integral_id]
      norm_num
    simpa using h2
  rw [cell, integral_tri (m.pos t).ne' (fun _ => (1 : ℝ)), h1, abs_of_pos (m.pos t)]
  simp [div_eq_mul_inv]

/-- The curl of the Nédélec interpolant is the mean of `curl a`, so it differs from `curl a` by at
most the variation of `curl a` on the triangle. -/
theorem curl_error {a : Plane → Vec 2} {t : ι} (ha : ∀ x ∈ m.cell t, ContDiffAt ℝ 1 a x) {δ : ℝ}
    (hδ : ∀ x ∈ m.cell t, ∀ y ∈ m.cell t,
      |classical dir curl2S a x - classical dir curl2S a y| ≤ δ) {x : Plane} (hx : x ∈ m.cell t) :
    |classical dir curl2S a x - 2 * (∑ i, m.circ a (t, i)) / triDet (m.vert t)| ≤ δ := by
  have hD := m.pos t
  have hc : ContinuousOn (classical dir curl2S a) (m.cell t) := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    unfold classical
    exact tendsto_finsetSum _ fun k _ => (curl2S k).continuous.continuousAt.comp
      ((ContDiffAt.fderiv_right (m := 0) (ha y hy) (by norm_num)).continuousAt.clm_apply
        continuousAt_const)
  have hi := hc.integrableOn_compact (μ := volume) (isCompact_tri (m.vert t))
  have hfin : volume (m.cell t) < (⊤ : ℝ≥0∞) := (isCompact_tri (m.vert t)).measure_lt_top
  have h1 : ∫ y in m.cell t, (classical dir curl2S a x - classical dir curl2S a y) =
      classical dir curl2S a x * (triDet (m.vert t) / 2) - ∑ i, m.circ a (t, i) := by
    rw [integral_sub (integrableOn_const hfin.ne) hi, m.sum_circ t ha, ← m.volume_cell t,
      ← integral_const_mul]
    simp
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin
    (f := fun y => classical dir curl2S a x - classical dir curl2S a y) (C := δ)
    fun y hy => hδ x hx y hy
  have h3 : volume.real (m.cell t) = triDet (m.vert t) / 2 := by
    rw [← m.volume_cell t]; simp
  rw [h1, h3, Real.norm_eq_abs] at h2
  have h4 : classical dir curl2S a x - 2 * (∑ i, m.circ a (t, i)) / triDet (m.vert t) =
      (classical dir curl2S a x * (triDet (m.vert t) / 2) - ∑ i, m.circ a (t, i)) /
        (triDet (m.vert t) / 2) := by
    field_simp
  rw [h4, abs_div, abs_of_pos (by linarith : 0 < triDet (m.vert t) / 2), div_le_iff₀ (by linarith)]
  exact h2

/-! ### Regular families of meshes -/

/-- All edges have length at most `h`, and the square of every edge is at most `σ` times twice the
area of its triangle. The second condition bounds the angles from below. -/
def IsRegular (σ h : ℝ) : Prop :=
  ∀ t i, ‖m.vert t (i + 1) - m.vert t i‖ ≤ h ∧
    ‖m.vert t (i + 1) - m.vert t i‖ ^ 2 ≤ σ * triDet (m.vert t)

variable {m}

theorem IsRegular.local {σ h : ℝ} (hm : m.IsRegular σ h) (t : ι) :
    ∃ r, r ≤ h ∧ r ^ 2 ≤ σ * triDet (m.vert t) ∧
      ∀ i, ‖m.vert t (i + 1) - m.vert t i‖ ≤ r := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => ‖m.vert t (i + 1) - m.vert t i‖) ⟨0, Finset.mem_univ 0⟩
  exact ⟨_, (hm t i).1, (hm t i).2, fun j => hi j (Finset.mem_univ j)⟩

variable (m)

theorem cell_ae_le (t : ι) : m.cell t ≤ᵐ[volume] Ω := by
  filter_upwards [m.cover] with x hx hxt
  exact hx.2 (mem_iUnion.2 ⟨t, hxt⟩)

/-- The triangles lie in the closure of `Ω`. -/
theorem cell_subset_closure (t : ι) : m.cell t ⊆ closure Ω := by
  have hv : volume (m.cell t) ≠ 0 := fun h0 => by
    have h1 := m.volume_cell t
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure] at h1
    have := m.pos t
    linarith
  have hint : (interior (m.cell t)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hv ?_
    have h2 := Convex.addHaar_frontier volume (convex_tri (m.vert t))
    have h3 : m.cell t ⊆ frontier (m.cell t) := by
      rw [frontier, h, sdiff_empty]; exact subset_closure
    exact measure_mono_null h3 h2
  have hae : volume (m.cell t \ Ω) = 0 := ae_subset.1 (m.cell_ae_le t)
  have h1 : interior (m.cell t) ⊆ closure Ω := by
    intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    by_contra hne
    have h2 : o ∩ interior (m.cell t) ⊆ m.cell t \ Ω := fun y hy =>
      ⟨interior_subset hy.2, fun hyΩ => hne ⟨y, hy.1, hyΩ⟩⟩
    exact ((ho.inter isOpen_interior).measure_pos volume ⟨x, hxo, hx⟩).ne'
      (measure_mono_null h2 hae)
  calc m.cell t ⊆ closure (m.cell t) := subset_closure
    _ = closure (interior (m.cell t)) :=
      ((convex_tri (m.vert t)).closure_interior_eq_closure_of_nonempty_interior hint).symm
    _ ⊆ closure Ω := closure_minimal h1 isClosed_closure

/-- A `C¹` function on a neighbourhood of the compact `closure Ω` has a Lipschitz constant that
holds on every triangle of every mesh of `Ω`. -/
theorem exists_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hb : Bornology.IsBounded Ω) {U : Set Plane} (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {f : Plane → F} (hf : ContDiffOn ℝ 1 f U) :
    ∃ L, 0 ≤ L ∧ ∀ s, Convex ℝ s → s ⊆ closure Ω → ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hΩU)).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun s hs hsΩ x hx y hy => ?_⟩
  refine hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (fun z hz => ?_) (fun z hz => ?_)
    hy hx
  · exact (hf.contDiffAt (hU.mem_nhds (hΩU (hsΩ hz)))).differentiableAt one_ne_zero
  · exact (hC _ (mem_image_of_mem _ (hsΩ hz))).trans (le_max_left _ _)

theorem contDiffOn_classical {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Fin 2 → F →L[ℝ] G} {U : Set Plane}
    (hU : IsOpen U) {f : Plane → F} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (classical dir P f) U :=
  ContDiffOn.sum fun k _ => (P k).contDiff.comp_contDiffOn
    ((hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)

section Global

variable {U : Set Plane}

/-- **First-order convergence of Nédélec interpolation**, uniformly on `Ω`: for `a` of class `C²`
the errors of `a` and `curl a` are at most `K h` on every mesh with shape constant `σ`. -/
theorem nedelec_interp (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {a : Plane → Vec 2} (ha : ContDiffOn ℝ 2 a U) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K, 0 ≤ K ∧ ∀ {ι : Type u} [Fintype ι] (m : Mesh ι Ω) (h : ℝ), 0 ≤ h → m.IsRegular σ h →
      ∀ᵐ x ∂volume.restrict Ω,
        ‖a x - m.glue (fun t => nedelec (m.vert t) fun i => m.circ a (t, i)) x‖ ≤ K * h ∧
        |classical dir curl2S a x -
          m.glue (fun t _ => 2 * (∑ i, m.circ a (t, i)) / triDet (m.vert t)) x| ≤ K * h := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hb hU hΩU (ha.of_le (by norm_num))
  obtain ⟨L', hL0', hL'⟩ := exists_lipschitz hb hU hΩU
    (contDiffOn_classical (P := curl2S) hU ha)
  refine ⟨(1 + 12 * σ) * L + L', by positivity, fun m h hh hm => m.ae_of_ae_cell fun t => ?_⟩
  obtain ⟨r, hrh, hrσ, hr⟩ := hm.local t
  have hsub := m.cell_subset_closure t
  have hcx := convex_tri (m.vert t)
  have hd : ∀ x ∈ m.cell t, ∀ y ∈ m.cell t, ‖x - y‖ ≤ h := fun x hx y hy =>
    (norm_sub_le_of_mem_tri (m.pos t).ne' hr hx hy).trans hrh
  filter_upwards [m.glue_ae (fun t => nedelec (m.vert t) fun i => m.circ a (t, i)) t,
    m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, m.circ a (t, i)) / triDet (m.vert t)) t,
    ae_restrict_mem (m.measurableSet_cell t)] with x h1 h2 hx
  rw [h1, h2]
  have e1 := m.nedelec_error (a := a) (t := t) (δ := L * h)
    (ha.continuousOn.mono (hsub.trans hΩU))
    (fun x hx y hy => (hL _ hcx hsub x hx y hy).trans
      (mul_le_mul_of_nonneg_left (hd x hx y hy) hL0)) hr hrσ hx
  have e2 := m.curl_error (a := a) (t := t) (δ := L' * h)
    (fun x hx => (ha.contDiffAt (hU.mem_nhds (hΩU (hsub hx)))).of_le (by norm_num))
    (fun x hx y hy => (hL' _ hcx hsub x hx y hy).trans
      (mul_le_mul_of_nonneg_left (hd x hx y hy) hL0')) hx
  have p1 : 0 ≤ (1 + 12 * σ) * L * h := by positivity
  have p2 : 0 ≤ L' * h := by positivity
  constructor <;> nlinarith

theorem rot90_rot90 (v : Vec 2) : rot90 (-rot90 v) = v := by
  ext k; fin_cases k <;> simp [rot90]

theorem norm_rot90 (v : Vec 2) : ‖rot90 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [rot90, Fin.sum_univ_two, add_comm]

/-- The flux `∫ (b₁ dx₂ - b₂ dx₁)` through a half-edge, the degrees of freedom of the
Raviart–Thomas interpolation. -/
noncomputable def edgeFlux (b : Plane → Vec 2) (h : ι × Fin 3) : ℝ :=
  (m.stop h - m.start h) 1 * edgeMean (fun x => b x 0) (m.start h) (m.stop h) -
    (m.stop h - m.start h) 0 * edgeMean (fun x => b x 1) (m.start h) (m.stop h)

theorem circ_rot90 (b : Plane → Vec 2) (h : ι × Fin 3) :
    m.circ (fun x => -rot90 (b x)) h = m.edgeFlux b h := by
  have e : ∀ x, (-rot90 (b x)) 0 = -(b x 1) ∧ (-rot90 (b x)) 1 = b x 0 := fun x => by
    simp [rot90]
  simp only [circ, edgeFlux, e, edgeMean, intervalIntegral.integral_neg]
  ring

/-- **First-order convergence of Raviart–Thomas interpolation** for `b` and `div b`. -/
theorem raviartThomas_interp (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {b : Plane → Vec 2} (hbU : ContDiffOn ℝ 2 b U) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K, 0 ≤ K ∧ ∀ {ι : Type u} [Fintype ι] (m : Mesh ι Ω) (h : ℝ), 0 ≤ h → m.IsRegular σ h →
      ∀ᵐ x ∂volume.restrict Ω,
        ‖b x - m.glue (fun t => raviartThomas (m.vert t) fun i => m.edgeFlux b (t, i)) x‖ ≤ K * h ∧
        |classical dir divS b x -
          m.glue (fun t _ => 2 * (∑ i, m.edgeFlux b (t, i)) / triDet (m.vert t)) x| ≤ K * h := by
  obtain ⟨K, hK0, hK⟩ := nedelec_interp hb hU hΩU (a := fun x => -rot90 (b x))
    (rot90.contDiff.comp_contDiffOn hbU).neg hσ
  refine ⟨K, hK0, fun m h hh hm => m.ae_of_ae_cell fun t => ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict (m.cell t), _ :=
    ae_mono (Measure.restrict_mono_ae (m.cell_ae_le t)) (hK m h hh hm)
  filter_upwards [hae, m.glue_ae (fun t => nedelec (m.vert t) fun i =>
      m.circ (fun x => -rot90 (b x)) (t, i)) t,
    m.glue_ae (fun t => raviartThomas (m.vert t) fun i => m.edgeFlux b (t, i)) t,
    ae_restrict_mem (m.measurableSet_cell t)] with x h1 h2 h3 hx
  simp only [circ_rot90] at h1 h2
  rw [h2] at h1
  rw [h3]
  have hd : DifferentiableAt ℝ (fun x => -rot90 (b x)) x :=
    ((rot90.contDiff.comp_contDiffOn hbU).neg.contDiffAt
      (hU.mem_nhds (hΩU (m.cell_subset_closure t hx)))).differentiableAt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [raviartThomas, ← rot90_rot90 (b x), ← map_sub, norm_rot90]
    exact h1.1
  · have e := div_rot90 hd
    simp only [rot90_rot90] at e
    rw [e]
    exact h1.2

/-- **Convergence of Lagrange interpolation** for `u` of class `C²`: order `h²` for `u` and `h` for
`grad u`. The gradient of the interpolant is the Nédélec interpolant of `grad u`. -/
theorem lagrange_interp (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K, 0 ≤ K ∧ ∀ {ι : Type u} [Fintype ι] (m : Mesh ι Ω) (h : ℝ), 0 ≤ h → m.IsRegular σ h →
      ∀ᵐ x ∂volume.restrict Ω,
        |u x - m.glue (fun t => lagrange (m.vert t) fun i => u (m.vert t i)) x| ≤ K * h ^ 2 ∧
        ‖classical dir gradS u x -
          m.glue (fun t => nedelec (m.vert t) fun i => m.diff u (t, i)) x‖ ≤ K * h := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz hb hU hΩU (f := fderiv ℝ u)
    (hu.fderiv_of_isOpen hU (by norm_num))
  have hg := contDiffOn_classical (P := gradS) hU hu
  obtain ⟨L', hL0', hL'⟩ := exists_lipschitz hb hU hΩU hg
  refine ⟨L + (1 + 12 * σ) * L', by positivity, fun m h hh hm => m.ae_of_ae_cell fun t => ?_⟩
  obtain ⟨r, hrh, hrσ, hr⟩ := hm.local t
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hsub := m.cell_subset_closure t
  have hut : ∀ x ∈ m.cell t, ContDiffAt ℝ 2 u x := fun x hx =>
    hu.contDiffAt (hU.mem_nhds (hΩU (hsub hx)))
  filter_upwards [m.glue_ae (fun t => lagrange (m.vert t) fun i => u (m.vert t i)) t,
    m.glue_ae (fun t => nedelec (m.vert t) fun i => m.diff u (t, i)) t,
    ae_restrict_mem (m.measurableSet_cell t)] with x h1 h2 hx
  rw [h1, h2]
  have e1 := lagrange_error (m.pos t) hr (fun x hx => (hut x hx).differentiableAt (by norm_num))
    (hL _ (convex_tri _) hsub) hL0 hx
  have e2 := m.nedelec_error (a := classical dir gradS u) (t := t) (δ := L' * h)
    (hg.continuousOn.mono (hsub.trans hΩU))
    (fun x hx y hy => (hL' _ (convex_tri _) hsub x hx y hy).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_of_mem_tri (m.pos t).ne' hr hx hy).trans hrh) hL0')) hr hrσ hx
  simp only [fun i => m.circ_grad (h := (t, i)) fun x hx => (hut x hx).of_le (by norm_num)] at e2
  have p1 : 0 ≤ (1 + 12 * σ) * L' := by positivity
  constructor
  · refine e1.trans ?_
    have : L * r ^ 2 ≤ L * h ^ 2 := by gcongr
    nlinarith [mul_nonneg p1 (sq_nonneg h)]
  · nlinarith [mul_nonneg hL0 hh]

end Global

end Mesh

end Geomnum
