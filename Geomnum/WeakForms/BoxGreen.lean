/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Operator
import Geomnum.WeakForms.DeRham
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Green's formula with boundary term on a box

For a first-order operator `P u = ∑ₖ Pₖ ∂ₖ u` with constant symbols and its formal adjoint
`P* y = -∑ₖ Pₖᵀ ∂ₖ y`,

  `∫ ⟨P w, y⟩ - ∫ ⟨w, P* y⟩ = ∑ₖ (∫_{xₖ = bₖ} ⟨Pₖ w, y⟩ - ∫_{xₖ = aₖ} ⟨Pₖ w, y⟩)`

on the box `[a, b]`, for `C¹` fields up to the boundary (`box_green`). For the curl in space
`Pₖ w = eₖ × w`, and the boundary term is `∮ (n × w) · y`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Geomnum

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {d : ℕ}

/-- **Green's formula on a box.** `k.insertNth c x` is the point of the face `xₖ = c` with the other
coordinates `x`. -/
theorem box_green (P : Fin (d + 1) → F →L[ℝ] G) {a b : Fin (d + 1) → ℝ} (hab : a ≤ b)
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U) (hbU : Icc a b ⊆ U)
    {w : (Fin (d + 1) → ℝ) → F} {y : (Fin (d + 1) → ℝ) → G} (hw : ContDiffOn ℝ 1 w U)
    (hy : ContDiffOn ℝ 1 y U) :
    (∫ x in Icc a b, ⟪classical dir P w x, y x⟫_ℝ) -
        ∫ x in Icc a b, ⟪w x, classical dir (fun k => -(P k).adjoint) y x⟫_ℝ =
      ∑ k, ((∫ x in Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
          ⟪P k (w (k.insertNth (b k) x)), y (k.insertNth (b k) x)⟫_ℝ) -
        ∫ x in Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
          ⟪P k (w (k.insertNth (a k) x)), y (k.insertNth (a k) x)⟫_ℝ) := by
  have dw : ∀ x ∈ U, HasFDerivAt w (fderiv ℝ w x) x := fun x hx =>
    ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have dy : ∀ x ∈ U, HasFDerivAt y (fderiv ℝ y x) x := fun x hx =>
    ((hy.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have cw := (hw.continuousOn_fderiv_of_isOpen hU le_rfl).mono hbU
  have cy := (hy.continuousOn_fderiv_of_isOpen hU le_rfl).mono hbU
  have cP : ContinuousOn (classical dir P w) (Icc a b) :=
    continuousOn_finsetSum _ fun k _ =>
      (P k).continuous.comp_continuousOn (cw.clm_apply continuousOn_const)
  have cQ : ContinuousOn (classical dir (fun k => -(P k).adjoint) y) (Icc a b) :=
    continuousOn_finsetSum _ fun k _ =>
      (-(P k).adjoint).continuous.comp_continuousOn (cy.clm_apply continuousOn_const)
  have i1 : IntegrableOn (fun x => ⟪classical dir P w x, y x⟫_ℝ) (Icc a b) :=
    (cP.inner (hy.continuousOn.mono hbU)).integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun x => ⟪w x, classical dir (fun k => -(P k).adjoint) y x⟫_ℝ)
      (Icc a b) := ((hw.continuousOn.mono hbU).inner cQ).integrableOn_compact isCompact_Icc
  set f' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun k x =>
    (fderivInnerCLM ℝ (P k (w x), y x)).comp (((P k).comp (fderiv ℝ w x)).prod (fderiv ℝ y x))
  have hd : ∀ x ∈ U, ∀ k, HasFDerivAt (fun x => ⟪P k (w x), y x⟫_ℝ) (f' k x) x := fun x hx k =>
    ((P k).hasFDerivAt.comp x (dw x hx)).inner ℝ (dy x hx)
  have hsum : ∀ x, ∑ k, f' k x (Pi.single k 1) = ⟪classical dir P w x, y x⟫_ℝ -
      ⟪w x, classical dir (fun k => -(P k).adjoint) y x⟫_ℝ := fun x => by
    simp only [classical, sum_inner, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f', ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, _root_.neg_apply, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right, dir]
    ring
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun k x => ⟪P k (w x), y x⟫_ℝ) f' ∅ countable_empty
    (fun k x hx => (hd x (hbU hx) k).continuousAt.continuousWithinAt)
    (fun x hx k => hd x (hbU ⟨fun i => (hx.1 i trivial).1.le, fun i => (hx.1 i trivial).2.le⟩) k)
    (by simp only [hsum]; exact i1.sub i2)
  simp only [hsum] at h
  rw [integral_sub i1 i2] at h
  exact h

end Geomnum
