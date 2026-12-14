/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.Presymplectic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Flows of presymplectic Hamiltonian vector fields, matrix form

The matrix version of `Geomnum.variational_preserves` on `ι → ℝ`. The form is
`ω_y(a, b) = a ⬝ᵥ (Ω y *ᵥ b)` with entries `Ω y i j` that are differentiable
scalar functions, and `dΩ y w` is the matrix of their derivatives in direction
`w`. On an open set `U` let `Ω` be antisymmetric and closed,

  `v ⬝ᵥ (dΩ y u *ᵥ w) + w ⬝ᵥ (dΩ y v *ᵥ u) + u ⬝ᵥ (dΩ y w *ᵥ v) = 0`,

and `f y ⬝ᵥ (Ω y *ᵥ v) = dH y v` for a `C²` Hamiltonian `H`. Along an orbit in `U`
every matrix solution of the variational equation `Ṁ = Df(φ) M` keeps
`Mᵀ Ω(φ) M` constant (`variational_preserves_matrix`). `Ω` may be degenerate.
-/

open Set Filter Topology Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Derivative of the entries of `Ω` at `y` in direction `w`. -/
noncomputable def dMat (Ω : (ι → ℝ) → Matrix ι ι ℝ) (y w : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fun y => Ω y i j) y w

/-- Jacobian matrix of `f` at `y`. -/
noncomputable def jac (f : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f y : (ι → ℝ) →ₗ[ℝ] ι → ℝ)

theorem jac_mulVec (f : (ι → ℝ) → ι → ℝ) (y a : ι → ℝ) : jac f y *ᵥ a = fderiv ℝ f y a := by
  simp [jac, LinearMap.toMatrix'_mulVec]

/-- Matrix entries of an operator solution of the variational equation solve the matrix
variational equation. -/
theorem hasDerivWithinAt_toMatrix' {f : (ι → ℝ) → ι → ℝ} {φ : ℝ → ι → ℝ}
    {M : ℝ → (ι → ℝ) →L[ℝ] ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M ((fderiv ℝ f (φ t)).comp (M t)) s t) (i j : ι) :
    HasDerivWithinAt (fun t => LinearMap.toMatrix' (M t : (ι → ℝ) →ₗ[ℝ] ι → ℝ) i j)
      ((jac f (φ t) * LinearMap.toMatrix' (M t : (ι → ℝ) →ₗ[ℝ] ι → ℝ)) i j) s t := by
  have h := hasDerivWithinAt_pi.1 (hM.clm_apply (hasDerivWithinAt_const t s (Pi.single j 1))) i
  have e : (jac f (φ t) * LinearMap.toMatrix' (M t : (ι → ℝ) →ₗ[ℝ] ι → ℝ)) i j =
      fderiv ℝ f (φ t) (M t (Pi.single j 1)) i := by
    rw [← jac_mulVec]
    simp [Matrix.mul_apply, mulVec, dotProduct, LinearMap.toMatrix'_apply]
  rw [e]
  simpa [LinearMap.toMatrix'_apply] using h

omit [DecidableEq ι] in
/-- Pointwise core: `a ⬝ᵥ (dΩ (f x) *ᵥ b) + (Df a) ⬝ᵥ (Ω *ᵥ b) + a ⬝ᵥ (Ω *ᵥ Df b) = 0`. -/
theorem lie_derivative_zero_matrix {Ω : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
    {H : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hx : x ∈ U)
    (hΩ : ∀ i j, DifferentiableAt ℝ (fun y => Ω y i j) x)
    (hanti : ∀ y ∈ U, (Ω y)ᵀ = -Ω y)
    (hclosed : ∀ u v w, v ⬝ᵥ (dMat Ω x u *ᵥ w) + w ⬝ᵥ (dMat Ω x v *ᵥ u) +
      u ⬝ᵥ (dMat Ω x w *ᵥ v) = 0)
    (hf : DifferentiableAt ℝ f x) (hH : ContDiffAt ℝ 2 H x)
    (hham : ∀ y ∈ U, ∀ v, f y ⬝ᵥ (Ω y *ᵥ v) = fderiv ℝ H y v) (a b : ι → ℝ) :
    a ⬝ᵥ (dMat Ω x (f x) *ᵥ b) + fderiv ℝ f x a ⬝ᵥ (Ω x *ᵥ b) +
      a ⬝ᵥ (Ω x *ᵥ fderiv ℝ f x b) = 0 := by
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  set B : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ := fun w a b => a ⬝ᵥ (dMat Ω x w *ᵥ b)
  have hfi : ∀ i, HasFDerivAt (fun y => f y i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ f x)) x := fun i =>
    hasFDerivAt_pi'.1 hf.hasFDerivAt i
  -- derivative of `y ↦ f y ⬝ᵥ (Ω y *ᵥ v)` in direction `a`
  have e1 : ∀ a v, B a (f x) v + fderiv ℝ f x a ⬝ᵥ (Ω x *ᵥ v) =
      fderiv ℝ (fderiv ℝ H) x a v := fun a v => by
    have hl : HasFDerivAt (fun y => ∑ i, ∑ j, f y i * (Ω y i j * v j))
        (∑ i, ∑ j, (f x i • (v j • fderiv ℝ (fun y => Ω y i j) x) +
          (Ω x i j * v j) • (ContinuousLinearMap.proj i).comp (fderiv ℝ f x))) x :=
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
        (hfi i).mul (((hΩ i j).hasFDerivAt.mul_const (v j)).congr_fderiv (by simp))
    have hdH : DifferentiableAt ℝ (fderiv ℝ H) x :=
      (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hr : HasFDerivAt (fun y => fderiv ℝ H y v) ((fderiv ℝ (fderiv ℝ H) x).flip v) x := by
      simpa using hdH.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have heq : (fun y => ∑ i, ∑ j, f y i * (Ω y i j * v j)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ H y v := by
      filter_upwards [hUx] with y hy
      rw [← hham y hy v]
      simp [dotProduct, mulVec, Finset.mul_sum]
    have := congrArg (fun T : (ι → ℝ) →L[ℝ] ℝ => T a)
      (hl.unique (hr.congr_of_eventuallyEq heq))
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.flip_apply] at this
    rw [← this]
    simp only [B, dMat, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsym : fderiv ℝ (fderiv ℝ H) x a b = fderiv ℝ (fderiv ℝ H) x b a :=
    (hH.isSymmSndFDerivAt (by simp)).eq a b
  -- antisymmetry of `dΩ`
  have hantiD : ∀ w, (dMat Ω x w)ᵀ = -dMat Ω x w := fun w => by
    ext i j
    have heq : (fun y => Ω y j i) =ᶠ[𝓝 x] fun y => -Ω y i j := by
      filter_upwards [hUx] with y hy
      have := congrFun (congrFun (hanti y hy) i) j
      simpa using this
    simp only [transpose_apply, dMat, Matrix.neg_apply]
    rw [heq.fderiv_eq]
    simp
  have hantiB : ∀ w a b, B w a b = -B w b a := fun w a b => by
    simp only [B]
    rw [dotProduct_mulVec, ← mulVec_transpose, hantiD w, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have h5 : a ⬝ᵥ (Ω x *ᵥ fderiv ℝ f x b) = -(fderiv ℝ f x b ⬝ᵥ (Ω x *ᵥ a)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hanti x hx, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have hc := hclosed (f x) a b
  have ea := e1 a b
  have eb := e1 b a
  have h3 := hantiB a b (f x)
  change B (f x) a b + _ + _ = 0
  change B (f x) a b + B a b (f x) + B b (f x) a = 0 at hc
  linear_combination hc + ea - eb + h5 - h3 + hsym

/-- Invariance of `Mᵀ Ω M` along an orbit of a presymplectic Hamiltonian vector field
for every solution `M` of the variational equation. -/
theorem variational_preserves_matrix {Ω : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
    {H : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hΩ : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => Ω y i j) y)
    (hanti : ∀ y ∈ U, (Ω y)ᵀ = -Ω y)
    (hclosed : ∀ y ∈ U, ∀ u v w, v ⬝ᵥ (dMat Ω y u *ᵥ w) + w ⬝ᵥ (dMat Ω y v *ᵥ u) +
      u ⬝ᵥ (dMat Ω y w *ᵥ v) = 0)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y) (hH : ∀ y ∈ U, ContDiffAt ℝ 2 H y)
    (hham : ∀ y ∈ U, ∀ v, f y ⬝ᵥ (Ω y *ᵥ v) = fderiv ℝ H y v)
    {φ : ℝ → ι → ℝ} {M : ℝ → Matrix ι ι ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hφU : ∀ t ∈ Icc t₀ t₁, φ t ∈ U)
    (hφ : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt φ (f (φ t)) (Icc t₀ t₁) t)
    (hM : ∀ t ∈ Icc t₀ t₁, ∀ i j,
      HasDerivWithinAt (fun t => M t i j) ((jac f (φ t) * M t) i j) (Icc t₀ t₁) t) :
    (M t₁)ᵀ * Ω (φ t₁) * M t₁ = (M t₀)ᵀ * Ω (φ t₀) * M t₀ := by
  ext p q
  set g : ℝ → ℝ := fun t => ∑ i, ∑ j, M t i p * (Ω (φ t) i j * M t j q)
  have hgeq : ∀ t, ((M t)ᵀ * Ω (φ t) * M t) p q = g t := fun t => by
    simp only [g, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgeq, hgeq]
  have hg : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt g 0 (Icc t₀ t₁) t := fun t ht' => by
    have hx := hφU t ht'
    set a : ι → ℝ := fun i => M t i p
    set b : ι → ℝ := fun j => M t j q
    have hΩt : ∀ i j, HasDerivWithinAt (fun t => Ω (φ t) i j) (dMat Ω (φ t) (f (φ t)) i j)
        (Icc t₀ t₁) t :=
      fun i j => ((hΩ _ hx i j).hasFDerivAt).comp_hasDerivWithinAt t (hφ t ht')
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
        (hM t ht' i p).mul ((hΩt i j).mul (hM t ht' j q))
    refine hsum.congr_deriv ?_
    have core := lie_derivative_zero_matrix hU hx (hΩ _ hx) hanti (hclosed _ hx) (hf _ hx)
      (hH _ hx) hham a b
    have hja : fderiv ℝ f (φ t) a = fun i => (jac f (φ t) * M t) i p := by
      rw [← jac_mulVec]
      ext i
      simp [a, Matrix.mul_apply, mulVec, dotProduct]
    have hjb : fderiv ℝ f (φ t) b = fun j => (jac f (φ t) * M t) j q := by
      rw [← jac_mulVec]
      ext i
      simp [b, Matrix.mul_apply, mulVec, dotProduct]
    rw [hja, hjb] at core
    rw [← core]
    simp only [a, b, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcont : ContinuousOn g (Icc t₀ t₁) := fun t ht' => (hg t ht').continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun t ht' => (hg t (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht')) t₁ ⟨ht, le_rfl⟩

end Geomnum
