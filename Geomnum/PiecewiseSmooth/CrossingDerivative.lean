/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.ToLin
import Geomnum.PiecewiseSmooth.Saltation
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Derivative of a flow across a transversal face

Let `Φ₋(s, x)` and `Φ₊(s, y)` be the flows on the two sides of the face
`n y = c`, `T(x)` the time at which `Φ₋(·, x)` reaches the face, and

  `Ψ(x) = Φ₊(t - T(x), Φ₋(T(x), x))`

the flow over the total time `t`. With `f₋ = ∂ₛΦ₋` at the crossing and `f₊` the
field after it, `∂ₛΦ₊ = ∂_yΦ₊ f₊` (flow property), and `n f₋ ≠ 0`
(transversality), the derivative is

  `DΨ = ∂_yΦ₊ ∘ S ∘ ∂_xΦ₋`,   `S w = w + (n f₋)⁻¹ (n w) (f₊ - f₋)`

(`hasFDerivAt_crossing`). `S` is the saltation matrix `Geomnum.saltation`.
-/

open Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The saltation operator `w ↦ w + (n f₋)⁻¹ (n w) (f₊ - f₋)`. -/
noncomputable def saltationL (n : E →L[ℝ] ℝ) (fm fp : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (n fm)⁻¹ • n.smulRight (fp - fm)

theorem saltationL_apply (n : E →L[ℝ] ℝ) (fm fp w : E) :
    saltationL n fm fp w = w + ((n fm)⁻¹ * n w) • (fp - fm) := by
  simp [saltationL, smul_smul]

/-- Derivative of the flow across a transversal face. -/
theorem hasFDerivAt_crossing {Φm Φp : ℝ × E → E} {T : E → ℝ} {n : E →L[ℝ] ℝ} {c t : ℝ}
    {x₀ fp : E} {Dm Dp : ℝ × E →L[ℝ] E} {T' : E →L[ℝ] ℝ}
    (hm : HasFDerivAt Φm Dm (T x₀, x₀))
    (hp : HasFDerivAt Φp Dp (t - T x₀, Φm (T x₀, x₀)))
    (hT : HasFDerivAt T T' x₀)
    (hhit : ∀ᶠ x in 𝓝 x₀, n (Φm (T x, x)) = c)
    (hflow : Dp (1, 0) = Dp (0, fp))
    (htrans : n (Dm (1, 0)) ≠ 0) :
    HasFDerivAt (fun x => Φp (t - T x, Φm (T x, x)))
      ((Dp.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp
        ((saltationL n (Dm (1, 0)) fp).comp (Dm.comp (ContinuousLinearMap.inr ℝ ℝ E)))) x₀ := by
  set fm := Dm (1, 0)
  have hg : HasFDerivAt (fun x => (T x, x)) (T'.prod (ContinuousLinearMap.id ℝ E)) x₀ :=
    hT.prodMk (hasFDerivAt_id x₀)
  have hin : HasFDerivAt (fun x => Φm (T x, x)) (Dm.comp (T'.prod (ContinuousLinearMap.id ℝ E)))
      x₀ := HasFDerivAt.comp (g := Φm) (f := fun x => (T x, x)) x₀ hm hg
  have hout : HasFDerivAt (fun x => (t - T x, Φm (T x, x)))
      ((-T').prod (Dm.comp (T'.prod (ContinuousLinearMap.id ℝ E)))) x₀ :=
    (hT.const_sub t).prodMk hin
  have hΨ := HasFDerivAt.comp (g := Φp) (f := fun x => (t - T x, Φm (T x, x))) x₀ hp hout
  -- the hitting condition fixes `T'`
  have hzero : n.comp (Dm.comp (T'.prod (ContinuousLinearMap.id ℝ E))) = 0 := by
    have h1 : HasFDerivAt (fun x => n (Φm (T x, x)))
        (n.comp (Dm.comp (T'.prod (ContinuousLinearMap.id ℝ E)))) x₀ :=
      HasFDerivAt.comp (g := n) (f := fun x => Φm (T x, x)) x₀ n.hasFDerivAt hin
    have h2 : HasFDerivAt (fun x => n (Φm (T x, x))) (0 : E →L[ℝ] ℝ) x₀ :=
      (hasFDerivAt_const c x₀).congr_of_eventuallyEq hhit
    exact h1.unique h2
  have hsplit : ∀ (a : ℝ) (w : E), Dm (a, w) = a • fm + Dm (0, w) := fun a w => by
    rw [show ((a, w) : ℝ × E) = a • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) by simp, map_add,
      map_smul]
  have hsplitp : ∀ (a : ℝ) (w : E), Dp (a, w) = a • Dp (1, 0) + Dp (0, w) := fun a w => by
    rw [show ((a, w) : ℝ × E) = a • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) by simp, map_add,
      map_smul]
  have hT'v : ∀ v, T' v = -((n fm)⁻¹ * n (Dm (0, v))) := fun v => by
    have e : n (Dm (T' v, v)) = 0 := by
      simpa using congrArg (fun L : E →L[ℝ] ℝ => L v) hzero
    rw [hsplit (T' v) v, map_add, map_smul, smul_eq_mul] at e
    field_simp
    linear_combination e
  refine hΨ.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.inr_apply, saltationL_apply]
  rw [hsplitp, hflow, hsplit, hT'v]
  rw [show ((0 : ℝ), Dm (0, v) + ((n fm)⁻¹ * n (Dm (0, v))) • (fp - fm)) =
      ((0 : ℝ), Dm (0, v)) + ((n fm)⁻¹ * n (Dm (0, v))) • ((0 : ℝ), fp - fm) by simp,
    show ((0 : ℝ), -((n fm)⁻¹ * n (Dm (0, v))) • fm + Dm (0, v)) =
      ((0 : ℝ), Dm (0, v)) + (-((n fm)⁻¹ * n (Dm (0, v)))) • ((0 : ℝ), fm) by simp [add_comm],
    show ((0 : ℝ), fp - fm) = ((0 : ℝ), fp) - ((0 : ℝ), fm) by simp]
  simp only [map_add, map_smul, map_sub, smul_sub, neg_smul, neg_neg]
  rw [map_neg, map_smul]
  abel

end Geomnum

namespace Geomnum

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clm_eq_dotProduct (n : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) :
    n w = (fun i => n (Pi.single i 1)) ⬝ᵥ w := by
  conv_lhs => rw [pi_eq_sum_univ w]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The matrix of `saltationL` is the saltation matrix `Geomnum.saltation`. -/
theorem toMatrix'_saltationL (n : (ι → ℝ) →L[ℝ] ℝ) (fm fp : ι → ℝ) :
    LinearMap.toMatrix' (saltationL n fm fp : (ι → ℝ) →ₗ[ℝ] ι → ℝ) =
      saltation (fun i => n (Pi.single i 1)) fm fp := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, saltationL_apply, saltation, ← clm_eq_dotProduct,
    Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Maps that carry `Ω₁` to `Ω₂` and `Ω₂` to `Ω₃` compose to a map carrying `Ω₁` to `Ω₃`. -/
theorem preserves_comp {A B Ω₁ Ω₂ Ω₃ : Matrix ι ι ℝ} (hA : Aᵀ * Ω₂ * A = Ω₁)
    (hB : Bᵀ * Ω₃ * B = Ω₂) : (B * A)ᵀ * Ω₃ * (B * A) = Ω₁ := by
  rw [transpose_mul, ← hA, ← hB]
  simp only [Matrix.mul_assoc]

end Geomnum

namespace Geomnum

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The hitting time of a transversal face exists near a crossing and is `C¹`
(implicit function theorem). -/
theorem exists_hittingTime {Φm : ℝ × E → E} {n : E →L[ℝ] ℝ} {c s₀ : ℝ} {x₀ : E}
    (hm : ContDiffAt ℝ 1 Φm (s₀, x₀)) (hhit : n (Φm (s₀, x₀)) = c)
    (htrans : n (fderiv ℝ Φm (s₀, x₀) (1, 0)) ≠ 0) :
    ∃ T : E → ℝ, T x₀ = s₀ ∧ ContDiffAt ℝ 1 T x₀ ∧ ∀ᶠ x in 𝓝 x₀, n (Φm (T x, x)) = c := by
  set g : E × ℝ → ℝ := fun p => n (Φm (p.2, p.1))
  have hswap : ContDiffAt ℝ 1 (fun p : E × ℝ => (p.2, p.1)) (x₀, s₀) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hg : ContDiffAt ℝ 1 g (x₀, s₀) :=
    n.contDiff.contDiffAt.comp _ (hm.comp (x₀, s₀) hswap)
  have hgd : fderiv ℝ g (x₀, s₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      (n (fderiv ℝ Φm (s₀, x₀) (1, 0))) • ContinuousLinearMap.id ℝ ℝ := by
    have hΦ : HasFDerivAt Φm (fderiv ℝ Φm (s₀, x₀)) (s₀, x₀) :=
      (hm.differentiableAt one_ne_zero).hasFDerivAt
    have hs : HasFDerivAt (fun p : E × ℝ => (p.2, p.1))
        ((ContinuousLinearMap.snd ℝ E ℝ).prod (ContinuousLinearMap.fst ℝ E ℝ)) (x₀, s₀) :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have h := HasFDerivAt.comp (g := n) (x₀, s₀) n.hasFDerivAt
      (HasFDerivAt.comp (g := Φm) (f := fun p : E × ℝ => (p.2, p.1)) (x₀, s₀) hΦ hs)
    have h' : HasFDerivAt g _ (x₀, s₀) := h
    rw [h'.fderiv]
    ext
    simp
  have hne := htrans
  have if₂ : (fderiv ℝ g (x₀, s₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hgd]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (n (fderiv ℝ Φm (s₀, x₀) (1, 0)))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
      ext <;> simp [hne]
  refine ⟨hg.implicitFunction one_ne_zero if₂, ?_, ?_, ?_⟩
  · exact hg.implicitFunction_apply_self one_ne_zero if₂
  · exact hg.contDiffAt_implicitFunction one_ne_zero if₂
  · filter_upwards [hg.eventually_apply_implicitFunction one_ne_zero if₂] with x hx
    simpa [g, hhit] using hx

end Geomnum
