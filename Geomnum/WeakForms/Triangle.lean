/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The divergence theorem on a triangle

`tri p` is the closed triangle with vertices `p 0, p 1, p 2` in the plane. For an edge from `a`
to `b` put `d = b - a`. The vector `(d₂, -d₁)` is the normal to the right of `d` with the length
of the edge, and `edgeMean f a b = ∫₀¹ f(a + s d) ds`.

* `integral_fderiv_tri`: for a counterclockwise triangle and `f` of class `C¹` near it,

    `∫_K ∂_v f = ∑_{edges} (v₁ d₂ - v₂ d₁) edgeMean f`,

  the divergence theorem for the field `f v`. All other Green formulas follow by choosing `f`
  and `v`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology

namespace Geomnum

/-- The plane `ℝ²` in coordinates. -/
abbrev Plane := Fin 2 → ℝ

/-- `v₁ w₂ - v₂ w₁`. -/
def cross (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The reference triangle `{y | 0 ≤ y₁, 0 ≤ y₂, y₁ + y₂ ≤ 1}`. -/
def refTri : Set Plane := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1}

/-- The affine map from the reference triangle, `y ↦ p₀ + y₁ (p₁ - p₀) + y₂ (p₂ - p₀)`. -/
def triMap (p : Fin 3 → Plane) (y : Plane) : Plane :=
  p 0 + (y 0 • (p 1 - p 0) + y 1 • (p 2 - p 0))

/-- The closed triangle with vertices `p`. -/
def tri (p : Fin 3 → Plane) : Set Plane := triMap p '' refTri

/-- Twice the signed area. -/
def triDet (p : Fin 3 → Plane) : ℝ := cross (p 1 - p 0) (p 2 - p 0)

theorem isCompact_refTri : IsCompact refTri := by
  have hcl : IsClosed refTri := by
    refine (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  refine (isCompact_Icc (a := (0 : Plane)) (b := 1)).of_isClosed_subset hcl ?_
  rintro y ⟨h0, h1, h2⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

theorem continuous_triMap (p : Fin 3 → Plane) : Continuous (triMap p) := by
  unfold triMap
  exact continuous_const.add (((continuous_apply 0).smul continuous_const).add
    ((continuous_apply 1).smul continuous_const))

theorem isCompact_tri (p : Fin 3 → Plane) : IsCompact (tri p) :=
  isCompact_refTri.image (continuous_triMap p)

theorem measurableSet_tri (p : Fin 3 → Plane) : MeasurableSet (tri p) :=
  (isCompact_tri p).measurableSet

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- `∫₀¹ f(a + s (b - a)) ds`. -/
noncomputable def edgeMean (f : Plane → W) (a b : Plane) : W :=
  ∫ s in (0 : ℝ)..1, f (a + s • (b - a))

theorem edgeMean_symm (f : Plane → W) (a b : Plane) : edgeMean f b a = edgeMean f a b := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun s : ℝ => f (b + s • (a - b))) 1
  simp only [sub_self, sub_zero] at h
  rw [edgeMean, ← h, edgeMean]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 1
  module

/-- Integral over the reference triangle by slices. -/
theorem integral_refTri {f : Plane → W} (hf : ContinuousOn f refTri) :
    ∫ y in refTri, f y = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), f ![s, t] := by
  have hm : MeasurableSet refTri := isCompact_refTri.measurableSet
  have hi : Integrable (refTri.indicator f) :=
    (integrable_indicator_iff hm).2 (hf.integrableOn_compact isCompact_refTri)
  rw [← MeasureTheory.integral_indicator hm]
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  have h1 : ∫ y, refTri.indicator f y = ∫ z : ℝ × ℝ, refTri.indicator f ![z.1, z.2] := by
    rw [← hmp.integral_comp' ]
    rfl
  have hi' : Integrable fun z : ℝ × ℝ => refTri.indicator f ![z.1, z.2] :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hi',
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ∫ s, refTri.indicator f ![s, t] = _
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht, intervalIntegral.integral_of_le (by linarith [ht.2]), ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    show refTri.indicator f ![s, t] = (Icc 0 (1 - t)).indicator (fun s => f ![s, t]) s
    by_cases hs : s ∈ Icc 0 (1 - t)
    · rw [indicator_of_mem hs, indicator_of_mem]
      exact ⟨hs.1, ht.1, by simpa using by linarith [hs.2]⟩
    · rw [indicator_of_notMem hs, indicator_of_notMem]
      rintro ⟨h0, -, h2⟩
      exact hs ⟨h0, by simp at h2; linarith⟩
  · rw [indicator_of_notMem ht]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
    show refTri.indicator f ![s, t] = 0
    rw [indicator_of_notMem]
    rintro ⟨h0, h1, h2⟩
    simp at h0 h1 h2
    exact ht ⟨h1, by linarith⟩

/-- The swap of the two coordinates. -/
theorem integral_refTri_swap (f : Plane → W) :
    ∫ y in refTri, f ![y 1, y 0] = ∫ y in refTri, f y := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)
  have he : ∀ y : Plane, MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1) y =
      ![y 1, y 0] := fun y => by
    ext i
    fin_cases i <;> simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f refTri
  rw [← h]
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)) ⁻¹' refTri =
      refTri := by
    ext y
    rw [mem_preimage, he]
    simp only [refTri, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h1, h0, by linarith⟩
  rw [hs]
  simp only [he]

/-- `∂₁` on the reference triangle. -/
theorem integral_refTri_fderiv_zero {g : Plane → W} (hg : ∀ y ∈ refTri, ContDiffAt ℝ 1 g y) :
    ∫ y in refTri, fderiv ℝ g y ![1, 0] =
      (∫ t in (0 : ℝ)..1, g ![1 - t, t]) - ∫ t in (0 : ℝ)..1, g ![0, t] := by
  have hd : ContinuousOn (fun y => fderiv ℝ g y ![1, 0]) refTri := fun y hy =>
    ((ContDiffAt.fderiv_right (m := 0) (hg y hy) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hgc : ContinuousOn g refTri := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  rw [integral_refTri hd, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hle : 0 ≤ 1 - t := by linarith [ht.2]
    have hmem : ∀ s ∈ Icc 0 (1 - t), ![s, t] ∈ refTri := fun s hs =>
      ⟨hs.1, ht.1, by simpa using by linarith [hs.2]⟩
    have hder : ∀ s ∈ uIcc 0 (1 - t),
        HasDerivAt (fun s => g ![s, t]) (fderiv ℝ g ![s, t] ![1, 0]) s := fun s hs => by
      rw [uIcc_of_le hle] at hs
      have h1 : HasDerivAt (fun s : ℝ => (![s, t] : Plane)) ![1, 0] s := by
        refine hasDerivAt_pi.2 fun i => ?_
        fin_cases i
        · exact hasDerivAt_id' s
        · exact hasDerivAt_const s t
      exact ((hg _ (hmem s hs)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s h1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hder ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact hd.comp (by fun_prop) hmem
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hgc.comp (by fun_prop) fun t ht => ⟨by simpa using ht.2, ht.1, by simp⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hgc.comp (by fun_prop) fun t ht => ⟨by simp, ht.1, by simpa using ht.2⟩

/-- `∂₂` on the reference triangle. -/
theorem integral_refTri_fderiv_one {g : Plane → W} (hg : ∀ y ∈ refTri, ContDiffAt ℝ 1 g y) :
    ∫ y in refTri, fderiv ℝ g y ![0, 1] =
      (∫ t in (0 : ℝ)..1, g ![t, 1 - t]) - ∫ t in (0 : ℝ)..1, g ![t, 0] := by
  let S : Plane →L[ℝ] Plane :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]
  have hS : ∀ y, S y = ![y 1, y 0] := fun y => by ext i; fin_cases i <;> rfl
  have hmem : ∀ y ∈ refTri, S y ∈ refTri := fun y hy => by
    rw [hS]; exact ⟨hy.2.1, hy.1, by simpa using by linarith [hy.2.2]⟩
  have h := integral_refTri_fderiv_zero (g := g ∘ S) fun y hy =>
    ContDiffAt.comp y (hg _ (hmem y hy)) S.contDiff.contDiffAt
  rw [← integral_refTri_swap]
  have h1 : ∫ y in refTri, fderiv ℝ (g ∘ S) y ![1, 0] =
      ∫ y in refTri, fderiv ℝ g ![y 1, y 0] ![0, 1] := by
    refine setIntegral_congr_fun isCompact_refTri.measurableSet fun y hy => ?_
    have h2 := (((hg _ (hmem y hy)).differentiableAt one_ne_zero).hasFDerivAt.comp y
      S.hasFDerivAt).fderiv
    show fderiv ℝ (g ∘ S) y ![1, 0] = _
    rw [h2, ContinuousLinearMap.comp_apply, hS, hS]
    simp
  rw [← h1, h]
  simp [hS]

/-- The linear part of `triMap`. -/
noncomputable def triLin (p : Fin 3 → Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (p 1 - p 0) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (p 2 - p 0)

theorem triMap_eq (p : Fin 3 → Plane) (y : Plane) : triMap p y = p 0 + triLin p y := by
  simp [triMap, triLin]

theorem hasFDerivAt_triMap (p : Fin 3 → Plane) (y : Plane) :
    HasFDerivAt (triMap p) (triLin p) y := by
  have : triMap p = fun y => p 0 + triLin p y := funext (triMap_eq p)
  rw [this]
  exact (triLin p).hasFDerivAt.const_add _

theorem det_triLin (p : Fin 3 → Plane) : (triLin p).det = triDet p := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [triLin, triDet, cross]
  ring

theorem injective_triMap {p : Fin 3 → Plane} (hp : triDet p ≠ 0) :
    Function.Injective (triMap p) := by
  intro y z h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [triMap, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
  have e0 : (y 0 - z 0) * triDet p = 0 := by
    simp only [triDet, cross, Pi.sub_apply]
    linear_combination (p 2 1 - p 0 1) * h0 - (p 2 0 - p 0 0) * h1
  have e1 : (y 1 - z 1) * triDet p = 0 := by
    simp only [triDet, cross, Pi.sub_apply]
    linear_combination (p 1 0 - p 0 0) * h1 - (p 1 1 - p 0 1) * h0
  ext i
  fin_cases i
  · exact sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_right hp)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hp)

/-- Integration over a triangle in reference coordinates. -/
theorem integral_tri {p : Fin 3 → Plane} (hp : triDet p ≠ 0) (f : Plane → W) :
    ∫ x in tri p, f x = |triDet p| • ∫ y in refTri, f (triMap p y) := by
  rw [tri, integral_image_eq_integral_abs_det_fderiv_smul volume isCompact_refTri.measurableSet
    (fun y _ => (hasFDerivAt_triMap p y).hasFDerivWithinAt) (injective_triMap hp).injOn,
    det_triLin, MeasureTheory.integral_smul]

/-- **Divergence theorem on a triangle.** For a counterclockwise triangle and `f` of class `C¹`
near it, `∫_K ∂_v f` is the sum over the edges of `(v₁ d₂ - v₂ d₁) ∫₀¹ f`, `d` the edge vector. -/
theorem integral_fderiv_tri {p : Fin 3 → Plane} (hp : 0 < triDet p) {f : Plane → W}
    (hf : ∀ x ∈ tri p, ContDiffAt ℝ 1 f x) (v : Plane) :
    ∫ x in tri p, fderiv ℝ f x v =
      cross v (p 1 - p 0) • edgeMean f (p 0) (p 1) + cross v (p 2 - p 1) • edgeMean f (p 1) (p 2) +
        cross v (p 0 - p 2) • edgeMean f (p 2) (p 0) := by
  set D := triDet p with hD
  -- coordinates of `v` in the edge basis
  set α := cross v (p 2 - p 0) / D
  set β := -cross v (p 1 - p 0) / D
  have hDne : D ≠ 0 := hp.ne'
  have hαβ : v = α • (p 1 - p 0) + β • (p 2 - p 0) := by
    have hD' : D = (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := rfl
    ext i
    fin_cases i <;> simp [α, β, cross] <;> field_simp <;> rw [hD'] <;> ring
  have hg : ∀ y ∈ refTri, ContDiffAt ℝ 1 (f ∘ triMap p) y := fun y hy => by
    refine ContDiffAt.comp y (hf _ (mem_image_of_mem _ hy)) ?_
    have : triMap p = fun y => p 0 + triLin p y := funext (triMap_eq p)
    rw [this]
    exact (contDiff_const.add (triLin p).contDiff).contDiffAt
  have hder : ∀ y ∈ refTri, fderiv ℝ f (triMap p y) v =
      α • fderiv ℝ (f ∘ triMap p) y ![1, 0] + β • fderiv ℝ (f ∘ triMap p) y ![0, 1] := by
    intro y hy
    have h1 := (((hf _ (mem_image_of_mem _ hy)).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hasFDerivAt_triMap p y)).fderiv
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hαβ]
    simp [triLin]
  have hint : ∀ w : Plane, IntegrableOn (fun y => fderiv ℝ (f ∘ triMap p) y w) refTri := fun w =>
    ContinuousOn.integrableOn_compact isCompact_refTri (fun y hy =>
      ((ContDiffAt.fderiv_right (m := 0) (hg y hy) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt)
  rw [integral_tri hDne, setIntegral_congr_fun isCompact_refTri.measurableSet hder,
    MeasureTheory.integral_add (f := fun y => α • fderiv ℝ (f ∘ triMap p) y ![1, 0])
      (g := fun y => β • fderiv ℝ (f ∘ triMap p) y ![0, 1])
      ((hint _).smul α) ((hint _).smul β),
    MeasureTheory.integral_smul, MeasureTheory.integral_smul,
    integral_refTri_fderiv_zero hg, integral_refTri_fderiv_one hg, abs_of_pos hp]
  have e1 : ∫ t in (0 : ℝ)..1, (f ∘ triMap p) ![1 - t, t] = edgeMean f (p 1) (p 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp_apply, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; module
  have e2 : ∫ t in (0 : ℝ)..1, (f ∘ triMap p) ![0, t] = edgeMean f (p 2) (p 0) := by
    rw [← edgeMean_symm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp_apply, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; module
  have e3 : ∫ t in (0 : ℝ)..1, (f ∘ triMap p) ![t, 1 - t] = edgeMean f (p 1) (p 2) := by
    rw [← edgeMean_symm]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp_apply, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; module
  have e4 : ∫ t in (0 : ℝ)..1, (f ∘ triMap p) ![t, 0] = edgeMean f (p 0) (p 1) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp_apply, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; module
  rw [e1, e2, e3, e4]
  have c1 : cross v (p 1 - p 0) = -(D * β) := by simp only [β]; field_simp
  have c3 : cross v (p 0 - p 2) = -(D * α) := by
    simp only [α]; field_simp; simp [cross]; ring
  have c2 : cross v (p 2 - p 1) = D * (α + β) := by
    simp only [α, β]; field_simp; simp [cross]; ring
  rw [c1, c2, c3]
  module

end Geomnum
