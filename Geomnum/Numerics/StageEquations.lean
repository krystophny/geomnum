/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.PartitionedRungeKutta
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Stage equations of implicit one-step methods

An `s`-stage method with coefficient operators `A i j : E →L[ℝ] E` solves the
stage equations

  `Y i = y + h • ∑ j, A i j (f (Y j))`

and steps to `y + h • ∑ i, b i • f (Y i)`. Runge–Kutta methods have
`A i j = a i j • id`, partitioned methods `A i j = a i j • Pq + â i j • Pp`.

* `stageMap_contracting`: if `f` is `L`-Lipschitz and `∑ j, ‖A i j‖ ≤ α` for
  every `i`, the stage map is a contraction for `|h| * α * L < 1`, so the stage
  equations have exactly one solution (`stages_isFixedPt`, `stages_unique`).
* `stages_contDiff`: for `C¹` `f` under the same bound the solution depends
  `C¹` on `y` (implicit function theorem).
* `hasFDerivAt_stages`: its derivative solves the linearized stage equations.
* `rkStep_symplectic`, `prkStep_symplectic`: on `ι → ℝ`, a Hamiltonian `f`
  and coefficients satisfying the symplecticity condition give a step map whose
  derivative preserves `J` at every point.
-/

open Finset Matrix

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

/-- The right-hand side of the stage equations. -/
def stageMap (A : Fin s → Fin s → E →L[ℝ] E) (h : ℝ) (f : E → E) (y : E)
    (Y : Fin s → E) : Fin s → E :=
  fun i => y + h • ∑ j, A i j (f (Y j))

theorem stageMap_dist_le {A : Fin s → Fin s → E →L[ℝ] E} {h : ℝ} {f : E → E} {L α : NNReal}
    (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (y : E) (Y Z : Fin s → E) :
    dist (stageMap A h f y Y) (stageMap A h f y Z) ≤ (|h| * α * L) * dist Y Z := by
  have hpos : 0 ≤ |h| * α * L * dist Y Z := by positivity
  refine (dist_pi_le_iff hpos).2 fun i => ?_
  rw [dist_eq_norm]
  simp only [stageMap, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib,
    ← map_sub, norm_smul, Real.norm_eq_abs]
  have hj : ∀ j, ‖A i j (f (Y j) - f (Z j))‖ ≤ ‖A i j‖ * (L * dist Y Z) := fun j => by
    refine (A i j).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist Y Z j) L.coe_nonneg)
  calc |h| * ‖∑ j, A i j (f (Y j) - f (Z j))‖
      ≤ |h| * ∑ j, ‖A i j‖ * (L * dist Y Z) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j))
          (abs_nonneg h)
    _ = |h| * (∑ j, ‖A i j‖) * (L * dist Y Z) := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ |h| * α * (L * dist Y Z) := by
        gcongr
        exact hA i
    _ = |h| * α * L * dist Y Z := by ring

/-- The stage map is a contraction for `|h| * α * L < 1`. -/
theorem stageMap_contracting {A : Fin s → Fin s → E →L[ℝ] E} {h : ℝ} {f : E → E}
    {L α : NNReal} (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) (y : E) :
    ContractingWith (‖h‖₊ * α * L) (stageMap A h f y) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun Y Z => ?_⟩
  · rw [← NNReal.coe_lt_coe]
    simpa using hsmall
  · simpa using stageMap_dist_le (h := h) hf hA y Y Z

open Classical in
/-- The stage values: the fixed point of the stage map when it exists. -/
noncomputable def stages (A : Fin s → Fin s → E →L[ℝ] E) (h : ℝ) (f : E → E) (y : E) :
    Fin s → E :=
  if hx : ∃ Y, Function.IsFixedPt (stageMap A h f y) Y then hx.choose else 0

section Contraction

variable [CompleteSpace E] {A : Fin s → Fin s → E →L[ℝ] E} {h : ℝ} {f : E → E}
  {L α : NNReal}

theorem stages_isFixedPt (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) (y : E) :
    Function.IsFixedPt (stageMap A h f y) (stages A h f y) := by
  have hc := stageMap_contracting hf hA hsmall y
  have hx : ∃ Y, Function.IsFixedPt (stageMap A h f y) Y := ⟨_, hc.fixedPoint_isFixedPt⟩
  simp only [stages, hx, ↓reduceDIte]
  exact hx.choose_spec

/-- The stage equations have exactly one solution. -/
theorem stages_unique (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) {y : E} {Y : Fin s → E}
    (hY : Function.IsFixedPt (stageMap A h f y) Y) : Y = stages A h f y :=
  (stageMap_contracting hf hA hsmall y).fixedPoint_unique' hY
    (stages_isFixedPt hf hA hsmall y)

theorem stages_eq (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) (y : E) (i : Fin s) :
    stages A h f y i = y + h • ∑ j, A i j (f (stages A h f y j)) :=
  (congrFun (stages_isFixedPt hf hA hsmall y) i).symm

end Contraction

section Derivative

variable [CompleteSpace E] {A : Fin s → Fin s → E →L[ℝ] E} {h : ℝ} {f : E → E}
  {L α : NNReal}

/-- The linearization of the stage map in the stage variables at `Y`. -/
noncomputable def stageLin (A : Fin s → Fin s → E →L[ℝ] E) (h : ℝ) (f : E → E)
    (Y : Fin s → E) : (Fin s → E) →L[ℝ] (Fin s → E) :=
  ContinuousLinearMap.pi fun i =>
    h • ∑ j, (A i j).comp ((fderiv ℝ f (Y j)).comp (ContinuousLinearMap.proj j))

omit [CompleteSpace E] in
theorem norm_stageLin_lt (hf : LipschitzWith L f) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) (Y : Fin s → E) : ‖stageLin A h f Y‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun δ => ?_) hsmall
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [stageLin, ContinuousLinearMap.pi_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, norm_smul, Real.norm_eq_abs]
  have hj : ∀ j, ‖A i j (fderiv ℝ f (Y j) (δ j))‖ ≤ ‖A i j‖ * (L * ‖δ‖) := fun j => by
    refine (A i j).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hf) (norm_le_pi_norm δ j)
      (norm_nonneg _) L.coe_nonneg
  calc |h| * ‖∑ j, A i j (fderiv ℝ f (Y j) (δ j))‖
      ≤ |h| * ∑ j, ‖A i j‖ * (L * ‖δ‖) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j))
          (abs_nonneg h)
    _ = |h| * (∑ j, ‖A i j‖) * (L * ‖δ‖) := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ |h| * α * (L * ‖δ‖) := by
        gcongr
        exact hA i
    _ = |h| * α * L * ‖δ‖ := by ring

/-- The defect of the stage equations, whose zeros are the stage values. -/
def stageDefect (A : Fin s → Fin s → E →L[ℝ] E) (h : ℝ) (f : E → E)
    (p : E × (Fin s → E)) : Fin s → E :=
  p.2 - stageMap A h f p.1 p.2

omit [CompleteSpace E] in
theorem hasFDerivAt_stageDefect (hf : ContDiff ℝ 1 f) (p : E × (Fin s → E)) :
    HasFDerivAt (stageDefect A h f)
      (ContinuousLinearMap.snd ℝ E (Fin s → E) -
        ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.fst ℝ E (Fin s → E)) -
        (stageLin A h f p.2).comp (ContinuousLinearMap.snd ℝ E (Fin s → E))) p := by
  have hd : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hf.differentiable one_ne_zero z).hasFDerivAt
  have hcomp : HasFDerivAt (fun q : E × (Fin s → E) => stageMap A h f q.1 q.2)
      (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.fst ℝ E (Fin s → E)) +
        (stageLin A h f p.2).comp (ContinuousLinearMap.snd ℝ E (Fin s → E))) p := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    have hsum : HasFDerivAt (fun q : E × (Fin s → E) => h • ∑ j, A i j (f (q.2 j)))
        (h • ∑ j, (A i j).comp ((fderiv ℝ f (p.2 j)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => E) j).comp (ContinuousLinearMap.snd ℝ E (Fin s → E))))) p := by
      refine HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun j _ => ?_) h
      exact (A i j).hasFDerivAt.comp p ((hd (p.2 j)).comp p
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => E) j).comp
          (ContinuousLinearMap.snd ℝ E (Fin s → E))).hasFDerivAt)
    convert (hasFDerivAt_fst).add hsum using 1
    · funext q
      simp [stageMap]
    · ext q <;> simp [stageLin]
  exact (hasFDerivAt_snd).sub hcomp |>.congr_fderiv (by abel)

omit [CompleteSpace E] in
theorem contDiff_stageDefect (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (stageDefect A h f) := by
  unfold stageDefect stageMap
  fun_prop

/-- For `C¹` `f` under the contraction bound, the stage values depend `C¹` on `y`. -/
theorem stages_contDiff (hfc : ContDiff ℝ 1 f) (hf : LipschitzWith L f)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hsmall : |h| * α * L < 1) :
    ContDiff ℝ 1 (stages A h f) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  set u : E × (Fin s → E) := (y, stages A h f y)
  have cdf : ContDiffAt ℝ 1 (stageDefect A h f) u := (contDiff_stageDefect hfc).contDiffAt
  have hD := hasFDerivAt_stageDefect (A := A) (h := h) hfc u
  have hinr : fderiv ℝ (stageDefect A h f) u ∘L ContinuousLinearMap.inr ℝ E (Fin s → E) =
      1 - stageLin A h f u.2 := by
    rw [hD.fderiv]
    ext δ i
    simp
  have hunit : IsUnit (1 - stageLin A h f u.2) :=
    isUnit_one_sub_of_norm_lt_one (norm_stageLin_lt hf hA hsmall u.2)
  have if₂ : (fderiv ℝ (stageDefect A h f) u ∘L
      ContinuousLinearMap.inr ℝ E (Fin s → E)).IsInvertible := by
    rw [hinr]
    obtain ⟨w, hw⟩ := hunit
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑w⁻¹) ?_ ?_
    · rw [← hw]; exact w.mul_inv
    · rw [← hw]; exact w.inv_mul
  have hzero : stageDefect A h f u = 0 := by
    simp only [stageDefect, u]
    rw [stages_isFixedPt hf hA hsmall y, sub_self]
  have hψ := cdf.contDiffAt_implicitFunction one_ne_zero if₂
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero if₂] with x hx
  rw [hzero] at hx
  exact (stages_unique hf hA hsmall (sub_eq_zero.1 hx).symm).symm

/-- The derivative `D` of the stage values satisfies the linearized stage equations
`proj i ∘ D = id + h • ∑ j, A i j ∘ Df(Y j) ∘ proj j ∘ D`. -/
theorem hasFDerivAt_stages (hfc : ContDiff ℝ 1 f) (hf : LipschitzWith L f)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hsmall : |h| * α * L < 1) (y : E) (i : Fin s) :
    (ContinuousLinearMap.proj i).comp (fderiv ℝ (stages A h f) y) =
      ContinuousLinearMap.id ℝ E + h • ∑ j, (A i j).comp ((fderiv ℝ f (stages A h f y j)).comp
        ((ContinuousLinearMap.proj j).comp (fderiv ℝ (stages A h f) y))) := by
  have hY : HasFDerivAt (stages A h f) (fderiv ℝ (stages A h f) y) y :=
    ((stages_contDiff hfc hf hA hsmall).differentiable one_ne_zero y).hasFDerivAt
  have hd : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hfc.differentiable one_ne_zero z).hasFDerivAt
  have hl : HasFDerivAt (fun x => stages A h f x i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (stages A h f) y)) y :=
    hasFDerivAt_pi'.1 hY i
  have hr : HasFDerivAt (fun x => x + h • ∑ j, A i j (f (stages A h f x j)))
      (ContinuousLinearMap.id ℝ E + h • ∑ j, (A i j).comp ((fderiv ℝ f (stages A h f y j)).comp
        ((ContinuousLinearMap.proj j).comp (fderiv ℝ (stages A h f) y)))) y := by
    refine (hasFDerivAt_id y).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun j _ => ?_) h)
    exact (A i j).hasFDerivAt.comp y ((hd _).comp y
      (hasFDerivAt_pi'.1 hY j))
  have heq : (fun x => stages A h f x i) = fun x => x + h • ∑ j, A i j (f (stages A h f x j)) :=
    funext fun x => stages_eq hf hA hsmall x i
  rw [heq] at hl
  exact hl.unique hr

end Derivative

section Symplectic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The step map `y ↦ y + h • ∑ i, b i • f (Y i)` of a method with coefficient
operators `A`. -/
noncomputable def oneStep (A : Fin s → Fin s → (ι → ℝ) →L[ℝ] (ι → ℝ)) (b : Fin s → ℝ)
    (h : ℝ) (f : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  y + h • ∑ i, b i • f (stages A h f y i)

/-- Matrix of a continuous linear map on `ι → ℝ`. -/
noncomputable abbrev mat (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))

theorem mat_comp (T U : (ι → ℝ) →L[ℝ] (ι → ℝ)) : mat (T.comp U) = mat T * mat U := by
  simp [mat, LinearMap.toMatrix'_comp]

theorem mat_id : mat (ContinuousLinearMap.id ℝ (ι → ℝ)) = 1 := by
  simp [mat, LinearMap.toMatrix'_id]

theorem mat_add (T U : (ι → ℝ) →L[ℝ] (ι → ℝ)) : mat (T + U) = mat T + mat U := by
  simp [mat]

theorem mat_smul (c : ℝ) (T : (ι → ℝ) →L[ℝ] (ι → ℝ)) : mat (c • T) = c • mat T := by
  simp [mat]

theorem mat_sum (T : Fin s → (ι → ℝ) →L[ℝ] (ι → ℝ)) : mat (∑ j, T j) = ∑ j, mat (T j) := by
  simp [mat, map_sum]

variable {A : Fin s → Fin s → (ι → ℝ) →L[ℝ] (ι → ℝ)} {b : Fin s → ℝ} {h : ℝ}
  {f : (ι → ℝ) → ι → ℝ} {L α : NNReal}

/-- Matrix form of the linearized stage and step equations. -/
theorem oneStep_matrices (hfc : ContDiff ℝ 1 f) (hf : LipschitzWith L f)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hsmall : |h| * α * L < 1) (y : ι → ℝ) :
    let F : Fin s → Matrix ι ι ℝ := fun i => mat (fderiv ℝ f (stages A h f y i))
    let Y : Fin s → Matrix ι ι ℝ :=
      fun i => mat ((ContinuousLinearMap.proj i).comp (fderiv ℝ (stages A h f) y))
    (∀ i, Y i = 1 + h • ∑ j, mat (A i j) * (F j * Y j)) ∧
      mat (fderiv ℝ (oneStep A b h f) y) = 1 + h • ∑ i, b i • (F i * Y i) := by
  intro F Y
  have hY : HasFDerivAt (stages A h f) (fderiv ℝ (stages A h f) y) y :=
    ((stages_contDiff hfc hf hA hsmall).differentiable one_ne_zero y).hasFDerivAt
  have hd : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    (hfc.differentiable one_ne_zero z).hasFDerivAt
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Y, F, hasFDerivAt_stages hfc hf hA hsmall y i, mat_add, mat_id, mat_smul,
      mat_sum, mat_comp]
  · have hstep : HasFDerivAt (oneStep A b h f)
        (ContinuousLinearMap.id ℝ (ι → ℝ) + h • ∑ i, b i • ((fderiv ℝ f (stages A h f y i)).comp
          ((ContinuousLinearMap.proj i).comp (fderiv ℝ (stages A h f) y)))) y := by
      refine (hasFDerivAt_id y).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun i _ => ?_) h)
      exact ((hd _).comp y (hasFDerivAt_pi'.1 hY i)).const_smul (b i)
    rw [hstep.fderiv]
    simp only [F, Y, mat_add, mat_id, mat_smul, mat_sum, mat_comp]

/-- A partitioned Runge–Kutta step map with `b i * â i j + b j * a j i = b i * b j`
applied to a Hamiltonian vector field is symplectic for `|h| * α * L < 1`. -/
theorem prkStep_symplectic (J : Matrix ι ι ℝ) (Pq Pp : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hP : mat Pq + mat Pp = 1) (hq : (mat Pq)ᵀ * J * mat Pq = 0)
    (hp : (mat Pp)ᵀ * J * mat Pp = 0) (a â : Fin s → Fin s → ℝ) (b : Fin s → ℝ)
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j)
    (hfc : ContDiff ℝ 1 f) (hf : LipschitzWith L f)
    (hHam : ∀ z, (mat (fderiv ℝ f z))ᵀ * J + J * mat (fderiv ℝ f z) = 0)
    (hA : ∀ i, ∑ j, ‖a i j • Pq + â i j • Pp‖ ≤ α) (hsmall : |h| * α * L < 1) (y : ι → ℝ) :
    let D := mat (fderiv ℝ (oneStep (fun i j => a i j • Pq + â i j • Pp) b h f) y)
    Dᵀ * J * D = J := by
  intro D
  obtain ⟨hY, hΨ⟩ := oneStep_matrices (A := fun i j => a i j • Pq + â i j • Pp) (b := b)
    hfc hf hA hsmall y
  refine prk_symplectic J (mat Pq) (mat Pp) hP hq hp a â b h _ _ D (fun i => hHam _)
    (fun i => ?_) hΨ hcoef
  have := hY i
  simp only [mat_add, mat_smul] at this
  exact this

/-- A Runge–Kutta step map with `b i * a i j + b j * a j i = b i * b j` applied to a
Hamiltonian vector field is symplectic for `|h| * α * L < 1`, where `α` bounds the
row sums `∑ j, |a i j|`. -/
theorem rkStep_symplectic (J : Matrix ι ι ℝ) (a : Fin s → Fin s → ℝ) (b : Fin s → ℝ)
    (hcoef : ∀ i j, b i * a i j + b j * a j i = b i * b j)
    (hfc : ContDiff ℝ 1 f) (hf : LipschitzWith L f)
    (hHam : ∀ z, (mat (fderiv ℝ f z))ᵀ * J + J * mat (fderiv ℝ f z) = 0)
    (hA : ∀ i, ∑ j, ‖a i j • ContinuousLinearMap.id ℝ (ι → ℝ)‖ ≤ α)
    (hsmall : |h| * α * L < 1) (y : ι → ℝ) :
    let D := mat (fderiv ℝ (oneStep (fun i j => a i j • ContinuousLinearMap.id ℝ (ι → ℝ))
      b h f) y)
    Dᵀ * J * D = J := by
  intro D
  obtain ⟨hY, hΨ⟩ := oneStep_matrices
    (A := fun i j => a i j • ContinuousLinearMap.id ℝ (ι → ℝ)) (b := b) hfc hf hA hsmall y
  refine rk_symplectic J a b h _ _ D (fun i => hHam _) (fun i => ?_) hΨ hcoef
  have := hY i
  simp only [mat_smul, mat_id, Matrix.smul_mul, Matrix.one_mul] at this
  exact this

end Symplectic

end Geomnum
