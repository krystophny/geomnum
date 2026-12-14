/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Flows of presymplectic Hamiltonian vector fields

On an open set `U` of a normed space `E` let `ω x` be an antisymmetric bilinear
form that is closed,

  `Dω(x)[u](v, w) + Dω(x)[v](w, u) + Dω(x)[w](u, v) = 0`,

and let `f` be a vector field with `ω x (f x) = dH x` for a `C²` Hamiltonian `H`.
The form `ω` may be degenerate. Along an orbit `φ` of `f` in `U`, every solution
`M` of the variational equation `Ṁ = Df(φ) M` keeps `ω(φ t)(M t u, M t v)`
constant (`variational_preserves`). For the flow map `M t = DΦ_t`, this is
`Φ_t^* ω = ω`.

For `ω = dθ` with `C²` `θ` closedness is the symmetry of the second derivative.
-/

open Set Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `x ↦ ω x u v` is `z ↦ Dω(x)[z](u, v)`. -/
theorem hasFDerivAt_eval₂ {ω : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hω : DifferentiableAt ℝ ω x) (u v : E) :
    HasFDerivAt (fun y => ω y u v) (((fderiv ℝ ω x).flip u).flip v) x := by
  simpa using (hω.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)

/-- Pointwise core: under the hypotheses, `Dω(x)[f x](a, b) + ω(Df a, b) + ω(a, Df b) = 0`. -/
theorem lie_derivative_zero {ω : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {H : E → ℝ}
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hω : ∀ y ∈ U, DifferentiableAt ℝ ω y)
    (hanti : ∀ y ∈ U, ∀ u v, ω y u v = -ω y v u)
    (hclosed : ∀ u v w, fderiv ℝ ω x u v w + fderiv ℝ ω x v w u + fderiv ℝ ω x w u v = 0)
    (hf : DifferentiableAt ℝ f x) (hH : ContDiffAt ℝ 2 H x)
    (hham : ∀ y ∈ U, ∀ v, ω y (f y) v = fderiv ℝ H y v) (a b : E) :
    fderiv ℝ ω x (f x) a b + ω x (fderiv ℝ f x a) b + ω x a (fderiv ℝ f x b) = 0 := by
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  -- derivative of `y ↦ ω y (f y) v`
  have hl : ∀ v, HasFDerivAt (fun y => ω y (f y) v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp
        ((ω x).comp (fderiv ℝ f x) + (fderiv ℝ ω x).flip (f x))) x := fun v => by
    have h1 : HasFDerivAt (fun y => ω y (f y))
        ((ω x).comp (fderiv ℝ f x) + (fderiv ℝ ω x).flip (f x)) x :=
      (hω x hx).hasFDerivAt.clm_apply hf.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1
  -- derivative of `y ↦ dH y v`
  have hH1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 H y := hH.eventually (by simp)
  have hdH : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hr : ∀ v, HasFDerivAt (fun y => fderiv ℝ H y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ H) x)) x := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdH.hasFDerivAt
  have heq : ∀ v, (fun y => ω y (f y) v) =ᶠ[𝓝 x] fun y => fderiv ℝ H y v := fun v => by
    filter_upwards [hUx] with y hy using hham y hy v
  have e1 : ∀ a v, fderiv ℝ ω x a (f x) v + ω x (fderiv ℝ f x a) v =
      fderiv ℝ (fderiv ℝ H) x a v := fun a v => by
    have := congrArg (fun T : E →L[ℝ] ℝ => T a)
      ((hl v).unique ((hr v).congr_of_eventuallyEq (heq v)))
    simpa [add_comm] using this
  have hsym : fderiv ℝ (fderiv ℝ H) x a b = fderiv ℝ (fderiv ℝ H) x b a :=
    (hH.isSymmSndFDerivAt (by simp)).eq a b
  -- antisymmetry of `Dω`
  have hanti' : ∀ z u v, fderiv ℝ ω x z u v = -fderiv ℝ ω x z v u := fun z u v => by
    have h1 := hasFDerivAt_eval₂ (hω x hx) u v
    have h2 := (hasFDerivAt_eval₂ (hω x hx) v u).neg
    have heq' : (fun y => ω y u v) =ᶠ[𝓝 x] fun y => -ω y v u := by
      filter_upwards [hUx] with y hy using hanti y hy u v
    have := congrArg (fun T : E →L[ℝ] ℝ => T z) (h1.unique (h2.congr_of_eventuallyEq heq'))
    simpa using this
  have hc := hclosed (f x) a b
  have ea := e1 a b
  have eb := e1 b a
  have h3 := hanti' a b (f x)
  have h5 := hanti x hx a (fderiv ℝ f x b)
  linear_combination hc + ea - eb + h5 - h3 + hsym

/-- Invariance of `ω` under the linearized flow of a presymplectic Hamiltonian vector
field, on a time interval `[t₀, t₁]` along which the orbit stays in `U`. -/
theorem variational_preserves {ω : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {H : E → ℝ}
    {U : Set E} (hU : IsOpen U)
    (hω : ∀ y ∈ U, DifferentiableAt ℝ ω y)
    (hanti : ∀ y ∈ U, ∀ u v, ω y u v = -ω y v u)
    (hclosed : ∀ y ∈ U, ∀ u v w,
      fderiv ℝ ω y u v w + fderiv ℝ ω y v w u + fderiv ℝ ω y w u v = 0)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y) (hH : ∀ y ∈ U, ContDiffAt ℝ 2 H y)
    (hham : ∀ y ∈ U, ∀ v, ω y (f y) v = fderiv ℝ H y v)
    {φ : ℝ → E} {M : ℝ → E →L[ℝ] E} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hφU : ∀ t ∈ Icc t₀ t₁, φ t ∈ U)
    (hφ : ∀ t ∈ Icc t₀ t₁, HasDerivAt φ (f (φ t)) t)
    (hM : ∀ t ∈ Icc t₀ t₁, HasDerivAt M ((fderiv ℝ f (φ t)).comp (M t)) t) (u v : E) :
    ω (φ t₁) (M t₁ u) (M t₁ v) = ω (φ t₀) (M t₀ u) (M t₀ v) := by
  set g : ℝ → ℝ := fun t => ω (φ t) (M t u) (M t v)
  have hg : ∀ t ∈ Icc t₀ t₁, HasDerivAt g 0 t := fun t ht' => by
    have hx := hφU t ht'
    have hW := (hω _ hx).hasFDerivAt.comp t (hφ t ht').hasFDerivAt
    have ha := (hM t ht').hasFDerivAt.clm_apply (hasFDerivAt_const u t)
    have hb := (hM t ht').hasFDerivAt.clm_apply (hasFDerivAt_const v t)
    have hWab := (hW.clm_apply ha).clm_apply hb
    have hd := hWab.hasDerivAt
    have := lie_derivative_zero hU hx hω hanti (hclosed _ hx) (hf _ hx) (hH _ hx) hham
      (M t u) (M t v)
    refine HasDerivAt.congr_deriv (f := g) hd ?_
    simp
    linear_combination this
  have hcont : ContinuousOn g (Icc t₀ t₁) := fun t ht' =>
    (hg t ht').continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont
    (fun t ht' => (hg t (Ico_subset_Icc_self ht')).hasDerivWithinAt) t₁ ⟨ht, le_rfl⟩
  exact this

end Geomnum
