/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.LocalStep
import Geomnum.PiecewiseSmooth.Canonical
import Geomnum.Symplectic.Conjugation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symplectic steps carried out in a non-canonical chart

A chart `χ : U → ℝⁿ` maps non-canonical variables `z` to canonical ones, and `K = H ∘ χ⁻¹` is the
Hamiltonian in canonical variables with the field `P ∇K`, `P = Ω⁻¹` constant and antisymmetric.

* `exists_chart`: an injective `Cⁿ` map with invertible derivative on an open set `U` is a chart
  with a `Cⁿ` inverse on the open image.
* `hamField_isHamiltonian`: `DFᵀ Ω + Ω DF = 0` for `F = P ∇K` and `K ∈ C²` near the point.
* `chart_step_symplectic`: stages `Z i ∈ U` with
  `χ(Z i) = χ(z₀) + h ∑ j, A i j F(χ(Z j))` and `χ(z₁) = χ(z₀) + h ∑ b i F(χ(Z i))` continue to a
  `C¹` step map `Ψ` in `z` near `z₀`, and `DΨᵀ (Dχᵀ Ω Dχ)(z₁) DΨ = (Dχᵀ Ω Dχ)(z₀)`.
-/

open Finset Matrix Filter Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem mat_mulVec (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) (v : ι → ℝ) : mat T *ᵥ v = T v := by
  simp [mat, LinearMap.toMatrix'_mulVec]

/-- The derivative with nonzero determinant as a continuous linear equivalence. -/
noncomputable def equivOfDet (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) (h : IsUnit (mat T).det) :
    (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse T (Matrix.mulVecLin (mat T)⁻¹).toContinuousLinearMap
    (fun v => by
      show (mat T)⁻¹ *ᵥ (T v) = v
      rw [← mat_mulVec, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec])
    (fun v => by
      show T ((mat T)⁻¹ *ᵥ v) = v
      rw [← mat_mulVec, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec])

theorem coe_equivOfDet (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) (h : IsUnit (mat T).det) :
    (equivOfDet T h : (ι → ℝ) →L[ℝ] (ι → ℝ)) = T := by ext v; rfl

/-- **Chart.** -/
theorem exists_chart {n : WithTop ℕ∞} (hn : n ≠ 0) {χ : (ι → ℝ) → ι → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hχ : ContDiffOn ℝ n χ U) (hinj : Set.InjOn χ U)
    (hdet : ∀ z ∈ U, IsUnit (mat (fderiv ℝ χ z)).det) :
    ∃ e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ), e.source = U ∧ (∀ z, e z = χ z) ∧
      ContDiffOn ℝ n e.symm e.target := by
  have hc : ∀ z ∈ U, ContDiffAt ℝ n χ z := fun z hz => hχ.contDiffAt (hU.mem_nhds hz)
  have hd : ∀ z (hz : z ∈ U), HasStrictFDerivAt χ
      (equivOfDet _ (hdet z hz) : (ι → ℝ) →L[ℝ] (ι → ℝ)) z := fun z hz => by
    rw [coe_equivOfDet]; exact (hc z hz).hasStrictFDerivAt_fderiv hn
  have hopen : IsOpenMap (U.domRestrict χ) := by
    refine IsOpenMap.of_nhds_le fun z => ?_
    have h1 : map (U.domRestrict χ) (𝓝 z) = map χ (𝓝 (z : ι → ℝ)) := by
      rw [show U.domRestrict χ = χ ∘ ((↑) : U → ι → ℝ) from rfl, ← Filter.map_map,
        map_nhds_subtype_coe_eq_nhds z.2 (hU.mem_nhds z.2)]
    rw [h1, (hd z z.2).map_nhds_eq_of_equiv]
    exact le_rfl
  set pe : PartialEquiv (ι → ℝ) (ι → ℝ) := hinj.toPartialEquiv χ U with hpe
  set e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict pe hχ.continuousOn hopen hU with he
  refine ⟨e, rfl, fun _ => rfl, fun y hy => ?_⟩
  have hz : e.symm y ∈ U := e.map_target hy
  have hs := hd _ hz
  exact (e.contDiffAt_symm hy (f₀' := equivOfDet _ (hdet _ hz)) hs.hasFDerivAt
    (hc _ hz)).contDiffWithinAt

theorem contDiffAt_grad {K : (ι → ℝ) → ℝ} {y : ι → ℝ} (hK : ContDiffAt ℝ 2 K y) :
    ContDiffAt ℝ 1 (grad K) y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ K) y := hK.fderiv_right (by norm_num)
  exact contDiffAt_pi.2 fun i => h1.clm_apply contDiffAt_const

theorem contDiffAt_hamField (P : Matrix ι ι ℝ) {K : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hK : ContDiffAt ℝ 2 K y) : ContDiffAt ℝ 1 (hamField P K) y :=
  (Matrix.mulVecLin P).toContinuousLinearMap.contDiff.contDiffAt.comp y (contDiffAt_grad hK)

/-- The derivative of `P ∇K` is Hamiltonian: `DFᵀ Ω + Ω DF = 0`. -/
theorem hamField_isHamiltonian {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {K : (ι → ℝ) → ℝ} {y : ι → ℝ} (hK : ContDiffAt ℝ 2 K y) :
    (mat (fderiv ℝ (hamField P K) y))ᵀ * Ω + Ω * mat (fderiv ℝ (hamField P K) y) = 0 := by
  have hΩP : Ω * P = 1 := mul_eq_one_comm.1 hPΩ
  set S : Matrix ι ι ℝ := mat (fderiv ℝ (grad K) y) with hS
  have hg : HasFDerivAt (grad K) (fderiv ℝ (grad K) y) y :=
    ((contDiffAt_grad hK).differentiableAt one_ne_zero).hasFDerivAt
  have hF : mat (fderiv ℝ (hamField P K) y) = P * S := by
    have h := (Matrix.mulVecLin P).toContinuousLinearMap.hasFDerivAt.comp y hg
    have h' : fderiv ℝ (hamField P K) y =
        (Matrix.mulVecLin P).toContinuousLinearMap.comp (fderiv ℝ (grad K) y) := h.fderiv
    rw [h', mat_comp]
    congr 1
    ext i j
    simp [mat, LinearMap.toMatrix'_apply]
  -- the Hessian is symmetric
  have hentry : ∀ i j, S i j = fderiv ℝ (fderiv ℝ K) y (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    have h1 : DifferentiableAt ℝ (fderiv ℝ K) y :=
      (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun z => grad K z i)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (fderiv ℝ (fderiv ℝ K) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : ι → ℝ)).hasFDerivAt.comp y h1.hasFDerivAt
    have h3 := (hasFDerivAt_pi'.1 hg i).unique h2
    have h4 := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) h3
    simpa [hS, mat, LinearMap.toMatrix'_apply] using h4
  have hSsymm : Sᵀ = S := by
    ext i j
    rw [transpose_apply, hentry, hentry]
    exact (hK.isSymmSndFDerivAt (by simp)).eq _ _
  rw [hF, transpose_mul, hP, hSsymm, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hPΩ,
    Matrix.mul_one, ← Matrix.mul_assoc, hΩP, Matrix.one_mul, neg_add_cancel]

/-- The canonical field at `χ(z)` from the gradient of `H` in `z`:
`P ∇K(χ(z)) = P Dχ(z)⁻ᵀ ∇H(z)`. -/
theorem hamField_chart (P : Matrix ι ι ℝ) {χ ζ : (ι → ℝ) → ι → ℝ} {H : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hχ : DifferentiableAt ℝ χ z) (hdet : IsUnit (mat (fderiv ℝ χ z)).det)
    (hζ : DifferentiableAt ℝ ζ (χ z)) (hH : DifferentiableAt ℝ H z)
    (hζχ : ∀ᶠ w in 𝓝 z, ζ (χ w) = w) :
    hamField P (H ∘ ζ) (χ z) = P *ᵥ ((mat (fderiv ℝ χ z))⁻¹ᵀ *ᵥ grad H z) := by
  have h0 : ζ (χ z) = z := hζχ.self_of_nhds
  have hK : HasFDerivAt (H ∘ ζ) ((fderiv ℝ H z).comp (fderiv ℝ ζ (χ z))) (χ z) := by
    refine HasFDerivAt.comp (χ z) ?_ hζ.hasFDerivAt
    rw [h0]; exact hH.hasFDerivAt
  have hcomp : (fderiv ℝ ((H ∘ ζ)) (χ z)).comp (fderiv ℝ χ z) = fderiv ℝ H z := by
    have h1 : HasFDerivAt ((H ∘ ζ) ∘ χ) ((fderiv ℝ (H ∘ ζ) (χ z)).comp (fderiv ℝ χ z)) z :=
      HasFDerivAt.comp z hK.differentiableAt.hasFDerivAt hχ.hasFDerivAt
    refine h1.unique (hH.hasFDerivAt.congr_of_eventuallyEq ?_)
    filter_upwards [hζχ] with w hw
    simp [hw]
  have hgrad : grad H z = (mat (fderiv ℝ χ z))ᵀ *ᵥ grad (H ∘ ζ) (χ z) := by
    refine dotProduct_eq _ _ fun v => ?_
    rw [grad_dotProduct, ← hcomp, mulVec_transpose, ← dotProduct_mulVec, grad_dotProduct,
      mat_mulVec]
    rfl
  have hinv : (mat (fderiv ℝ χ z))⁻¹ᵀ *ᵥ grad H z = grad (H ∘ ζ) (χ z) := by
    rw [hgrad, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ hdet, transpose_one, one_mulVec]
  rw [hinv, hamField]

/-- **Symplectic steps in a non-canonical chart.** -/
theorem chart_step_symplectic {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {Pq Pp : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hsplit : mat Pq + mat Pp = 1)
    (hq : (mat Pq)ᵀ * Ω * mat Pq = 0) (hp : (mat Pp)ᵀ * Ω * mat Pp = 0)
    {a â : Fin s → Fin s → ℝ} {b : Fin s → ℝ} (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j)
    {χ : (ι → ℝ) → ι → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hχ : ContDiffOn ℝ 2 χ U)
    (hinj : Set.InjOn χ U) (hdet : ∀ z ∈ U, IsUnit (mat (fderiv ℝ χ z)).det)
    {H : (ι → ℝ) → ℝ} (hH : ContDiffOn ℝ 2 H U) {h : ℝ} {z₀ z₁ : ι → ℝ} {Z : Fin s → ι → ℝ}
    (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U) (hZ : ∀ i, Z i ∈ U) {F : (ι → ℝ) → ι → ℝ}
    (hF : ∀ z ∈ U, F z = P *ᵥ ((mat (fderiv ℝ χ z))⁻¹ᵀ *ᵥ grad H z))
    (hstage : ∀ i, χ (Z i) = χ z₀ + h • ∑ j, (a i j • Pq + â i j • Pp) (F (Z j)))
    (hstep : χ z₁ = χ z₀ + h • ∑ i, b i • F (Z i)) :
    ∃ e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ), e.source = U ∧ (∀ z, e z = χ z) ∧
      (∀ z ∈ U, F z = hamField P (H ∘ e.symm) (χ z)) ∧
      ((stageJac (fun i j => a i j • Pq + â i j • Pp) h (hamField P (H ∘ e.symm))
          (fun i => χ (Z i))).IsInvertible →
        ∃ Ψ : (ι → ℝ) → ι → ℝ, Ψ z₀ = z₁ ∧ ContDiffAt ℝ 1 Ψ z₀ ∧
          (∀ᶠ z in 𝓝 z₀, Ψ z ∈ U ∧ ∃ W : Fin s → ι → ℝ, (∀ i, W i ∈ U) ∧
            (∀ i, χ (W i) = χ z + h • ∑ j, (a i j • Pq + â i j • Pp) (F (W j))) ∧
            χ (Ψ z) = χ z + h • ∑ i, b i • F (W i)) ∧
          (mat (fderiv ℝ Ψ z₀))ᵀ * ((mat (fderiv ℝ χ z₁))ᵀ * Ω * mat (fderiv ℝ χ z₁)) *
            mat (fderiv ℝ Ψ z₀) = (mat (fderiv ℝ χ z₀))ᵀ * Ω * mat (fderiv ℝ χ z₀)) := by
  obtain ⟨e, hes, heχ, hsymm⟩ := exists_chart two_ne_zero hU hχ hinj hdet
  have dχ : ∀ z ∈ U, DifferentiableAt ℝ χ z := fun z hz =>
    (hχ.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero
  have hmem : ∀ {z}, z ∈ U → χ z ∈ e.target := fun {z} hz => by
    rw [← heχ]; exact e.map_source (by rw [hes]; exact hz)
  have hleft : ∀ {z}, z ∈ U → e.symm (χ z) = z := fun {z} hz => by
    rw [← heχ]; exact e.left_inv (by rw [hes]; exact hz)
  have cζ : ∀ {z}, z ∈ U → ContDiffAt ℝ 2 e.symm (χ z) := fun {z} hz =>
    hsymm.contDiffAt (e.open_target.mem_nhds (hmem hz))
  have cK : ∀ {z}, z ∈ U → ContDiffAt ℝ 2 (H ∘ e.symm) (χ z) := fun {z} hz => by
    refine ContDiffAt.comp (χ z) ?_ (cζ hz)
    rw [hleft hz]; exact hH.contDiffAt (hU.mem_nhds hz)
  have hFK : ∀ z ∈ U, F z = hamField P (H ∘ e.symm) (χ z) := fun z hz => by
    rw [hF z hz, hamField_chart P (dχ z hz) (hdet z hz) ((cζ hz).differentiableAt two_ne_zero)
      ((hH.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero)]
    filter_upwards [hU.mem_nhds hz] with w hw using hleft hw
  refine ⟨e, hes, heχ, hFK, fun hinv => ?_⟩
  set f := hamField P (H ∘ e.symm) with hf
  obtain ⟨Ψc, hΨ0, hΨc, hΨs, hΨJ⟩ := exists_local_step_symplectic (J := Ω) (f := f) (n := 1)
    (x := χ z₀) (Y := fun i => χ (Z i)) (U := e.target) hsplit hq hp hcoef one_ne_zero
    e.open_target (fun i => hmem (hZ i)) (fun i => contDiffAt_hamField P (cK (hZ i)))
    (fun i => hamField_isHamiltonian hP hPΩ (cK (hZ i)))
    (fun i => by simpa only [hFK _ (hZ _)] using hstage i) hinv
  have hΨ1 : Ψc (χ z₀) = χ z₁ := by
    rw [hΨ0, hstep]; simp only [hFK _ (hZ _), hf]
  have c0 : ContDiffAt ℝ 1 χ z₀ := (hχ.contDiffAt (hU.mem_nhds hz₀)).of_le (by norm_num)
  have c1 : ContDiffAt ℝ 1 e.symm (Ψc (χ z₀)) := by
    rw [hΨ1]; exact (cζ hz₁).of_le (by norm_num)
  have c2 : ContDiffAt ℝ 1 (fun z => Ψc (χ z)) z₀ := ContDiffAt.comp z₀ hΨc c0
  refine ⟨fun z => e.symm (Ψc (χ z)), by simp only [hΨ1, hleft hz₁], ContDiffAt.comp z₀ c1 c2,
    ?_, ?_⟩
  · have ht : ∀ᶠ z in 𝓝 z₀, Ψc (χ z) ∈ e.target :=
      c2.continuousAt.eventually (e.open_target.mem_nhds (by
        show Ψc (χ z₀) ∈ e.target
        rw [hΨ1]; exact hmem hz₁))
    filter_upwards [c0.continuousAt.eventually hΨs, ht] with z hz hzt
    obtain ⟨Y, hYU, hY, hy⟩ := hz
    have hW : ∀ i, e.symm (Y i) ∈ U := fun i => by rw [← hes]; exact e.map_target (hYU i)
    have hχW : ∀ {y}, y ∈ e.target → χ (e.symm y) = y := fun {y} hy => by
      rw [← heχ]; exact e.right_inv hy
    refine ⟨by rw [← hes]; exact e.map_target hzt, fun i => e.symm (Y i), hW, fun i => ?_, ?_⟩
    · simp only [hFK _ (hW _), hχW (hYU _)]; exact hY i
    · simp only [hFK _ (hW _), hχW (hYU _), hχW hzt]; exact hy
  · have d2 : HasFDerivAt (fun z => Ψc (χ z)) ((fderiv ℝ Ψc (χ z₀)).comp (fderiv ℝ χ z₀)) z₀ :=
      HasFDerivAt.comp z₀ (hΨc.differentiableAt one_ne_zero).hasFDerivAt
        (dχ z₀ hz₀).hasFDerivAt
    have d3 := HasFDerivAt.comp z₀ (c1.differentiableAt one_ne_zero).hasFDerivAt d2
    have hD : fderiv ℝ (fun z => e.symm (Ψc (χ z))) z₀ = _ := d3.fderiv
    rw [hD, mat_comp, mat_comp, hΨ1]
    -- the inverse chart has the inverse Jacobian
    have hinvJ : mat (fderiv ℝ e.symm (χ z₁)) = (mat (fderiv ℝ χ z₁))⁻¹ := by
      refine (Matrix.inv_eq_left_inv ?_).symm
      rw [← mat_comp, ← mat_id (ι := ι)]
      congr 1
      have h1 := HasFDerivAt.comp z₁ ((cζ hz₁).differentiableAt two_ne_zero).hasFDerivAt
        (dχ z₁ hz₁).hasFDerivAt
      refine h1.unique ((hasFDerivAt_id z₁).congr_of_eventuallyEq ?_)
      filter_upwards [hU.mem_nhds hz₁] with w hw using hleft hw
    rw [hinvJ]
    have key := conj_preserves_pullback (Cx := mat (fderiv ℝ χ z₀)) hΨJ (hdet z₁ hz₁)
    simpa only [Matrix.mul_assoc] using key

end Geomnum
