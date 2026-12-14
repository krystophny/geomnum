/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Saltation matrix

A trajectory of a piecewise smooth vector field that crosses the hyperplane
`n ⬝ᵥ x = c` transversally, with field `bm` before and `bp` after the crossing,
has a flow derivative that jumps by the saltation matrix

  `S = 1 + (n ⬝ᵥ bm)⁻¹ • (bp - bm) ⊗ n`.

Main results:

* `saltation_mulVec`: `S` maps `bm` to `bp`.
* `det_saltation`: `det S = (n ⬝ᵥ bp) / (n ⬝ᵥ bm)`, so `det S = 1` when the
  normal component of the field is continuous (`det_saltation_eq_one`).
* `det_saltation_updateCol`: with continuous normal component `S` carries the
  flux form `i_b vol` of `bm` to that of `bp`.
* `saltation_symplectic`: if `bm = P *ᵥ gm` and `bp = P *ᵥ gp` for an
  antisymmetric `P` with inverse `Ω`, and the gradient jump `gp - gm` is
  normal to the hyperplane (as for a Hamiltonian that is continuous across
  it), then `Sᵀ * Ω * S = Ω`.
-/

open Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Saltation matrix for crossing the hyperplane with normal `n` from field `bm`
to field `bp`. -/
noncomputable def saltation (n bm bp : ι → ℝ) : Matrix ι ι ℝ :=
  1 + vecMulVec ((n ⬝ᵥ bm)⁻¹ • (bp - bm)) n

theorem saltation_mulVec {n bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0) :
    saltation n bm bp *ᵥ bm = bp := by
  ext i
  simp only [saltation, add_mulVec, one_mulVec, vecMulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  field_simp
  ring

theorem det_saltation {n bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0) :
    (saltation n bm bp).det = (n ⬝ᵥ bp) / (n ⬝ᵥ bm) := by
  rw [saltation, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  field_simp
  ring

/-- With continuous normal component the saltation matrix preserves volume. -/
theorem det_saltation_eq_one {n bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (hflux : n ⬝ᵥ bp = n ⬝ᵥ bm) : (saltation n bm bp).det = 1 := by
  rw [det_saltation h, hflux, div_self h]

theorem mul_updateCol_eq (S M : Matrix ι ι ℝ) (j : ι) (v : ι → ℝ) :
    S * M.updateCol j v = (S * M).updateCol j (S *ᵥ v) := by
  ext i k
  by_cases hk : k = j
  · subst hk
    simp [Matrix.mul_apply, mulVec, dotProduct]
  · simp [Matrix.mul_apply, hk]

/-- The flux form `i_b vol`: evaluating the volume form with the field `bm` in
column `j` before the crossing equals evaluating it with `bp` in column `j` on the
transported columns after the crossing. -/
theorem det_saltation_updateCol {n bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (hflux : n ⬝ᵥ bp = n ⬝ᵥ bm) (M : Matrix ι ι ℝ) (j : ι) :
    ((saltation n bm bp * M).updateCol j bp).det = (M.updateCol j bm).det := by
  have hv : saltation n bm bp *ᵥ bm = bp := saltation_mulVec h
  calc ((saltation n bm bp * M).updateCol j bp).det
      = ((saltation n bm bp * M).updateCol j (saltation n bm bp *ᵥ bm)).det := by rw [hv]
    _ = (saltation n bm bp * M.updateCol j bm).det := by rw [mul_updateCol_eq]
    _ = (M.updateCol j bm).det := by rw [det_mul, det_saltation_eq_one h hflux, one_mul]

omit [DecidableEq ι] in
theorem dotProduct_mulVec_self_of_antisymm {P : Matrix ι ι ℝ} (hP : Pᵀ = -P)
    (v : ι → ℝ) : v ⬝ᵥ (P *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (P *ᵥ v) = -(v ⬝ᵥ (P *ᵥ v)) := by
    calc v ⬝ᵥ (P *ᵥ v) = (v ᵥ* P) ⬝ᵥ v := dotProduct_mulVec v P v
      _ = (Pᵀ *ᵥ v) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = -(v ⬝ᵥ (P *ᵥ v)) := by rw [hP, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Symplecticity of the saltation matrix for a Hamiltonian that is continuous
across the hyperplane: the field is `P` times the gradient on each side, and the
gradients differ by a multiple of the normal. -/
theorem saltation_symplectic {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hΩP : Ω * P = 1)
    (hPΩ : P * Ω = 1) {n gm gp : ι → ℝ} {β : ℝ} (hjump : gp - gm = β • n) :
    (saltation n (P *ᵥ gm) (P *ᵥ gp))ᵀ * Ω * saltation n (P *ᵥ gm) (P *ᵥ gp) = Ω := by
  set a : ℝ := (n ⬝ᵥ (P *ᵥ gm))⁻¹ * β
  set X : Matrix ι ι ℝ := vecMulVec (P *ᵥ n) n
  have hS : saltation n (P *ᵥ gm) (P *ᵥ gp) = 1 + a • X := by
    rw [saltation, ← mulVec_sub, hjump, mulVec_smul, smul_smul]
    simp only [X, a]
    rw [show ((n ⬝ᵥ (P *ᵥ gm))⁻¹ * β) • vecMulVec (P *ᵥ n) n
        = vecMulVec (((n ⬝ᵥ (P *ᵥ gm))⁻¹ * β) • (P *ᵥ n)) n by
      ext i k; simp [vecMulVec_apply, mul_assoc]]
  have h1 : Ω * X = vecMulVec n n := by
    rw [mul_vecMulVec, mulVec_mulVec, hΩP, one_mulVec]
  have hv : (P *ᵥ n) ᵥ* Ω = -n := by
    rw [← vecMul_transpose, vecMul_vecMul, hP, Matrix.neg_mul, hPΩ, vecMul_neg, vecMul_one]
  have h2 : Xᵀ * Ω = -vecMulVec n n := by
    rw [transpose_vecMulVec, vecMulVec_mul, hv]
    ext i k
    simp [vecMulVec_apply]
  have h3 : vecMulVec n n * X = 0 := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_mulVec_self_of_antisymm hP, zero_smul,
      vecMulVec_zero]
  rw [hS, transpose_add, transpose_one, transpose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, h1, h2, Matrix.neg_mul, h3, neg_zero, smul_neg,
    smul_zero, add_zero]
  abel

end Geomnum

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Crossing for a non-canonical, possibly degenerate structure. On each side the
field `f±` satisfies `Ω± *ᵥ f± = g±` with antisymmetric `Ω±`. If the Hamiltonian is
continuous across the face (`g₊ - g₋ = β • n`) and the one-form `θ` with
`dθ = Ω` is continuous across it (`Ω₊ - Ω₋ = n ∧ k`, see
`exists_dtheta_jump`), the saltation matrix maps `Ω₊` back to `Ω₋`. -/
theorem saltation_presymplectic {Ωm Ωp : Matrix ι ι ℝ} (hΩp : Ωpᵀ = -Ωp)
    {n k fm fp gm gp : ι → ℝ} {β : ℝ}
    (hjumpΩ : Ωp - Ωm = vecMulVec n k - vecMulVec k n)
    (hfm : Ωm *ᵥ fm = gm) (hfp : Ωp *ᵥ fp = gp) (hg : gp - gm = β • n)
    (h : n ⬝ᵥ fm ≠ 0) :
    (saltation n fm fp)ᵀ * Ωp * saltation n fm fp = Ωm := by
  set c : ℝ := (n ⬝ᵥ fm)⁻¹
  set d : ι → ℝ := c • (fp - fm)
  have hΩpfm : Ωp *ᵥ fm = gm + (k ⬝ᵥ fm) • n - (n ⬝ᵥ fm) • k := by
    have : Ωp = Ωm + (vecMulVec n k - vecMulVec k n) := by rw [← hjumpΩ]; abel
    rw [this, add_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hfm]
    ext i
    simp [smul_eq_mul, mul_comm]
    ring
  have hw : Ωp *ᵥ d = (c * (β - k ⬝ᵥ fm)) • n + k := by
    simp only [d, mulVec_smul, mulVec_sub, hfp, hΩpfm]
    ext i
    have hgi := congrFun hg i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hgi ⊢
    simp only [c]
    field_simp
    linear_combination hgi
  have hdd : d ⬝ᵥ (Ωp *ᵥ d) = 0 := dotProduct_mulVec_self_of_antisymm hΩp d
  have hS : saltation n fm fp = 1 + vecMulVec d n := rfl
  have e1 : Ωp * vecMulVec d n = vecMulVec (Ωp *ᵥ d) n := mul_vecMulVec _ _ _
  have e2 : vecMulVec n d * Ωp = -vecMulVec n (Ωp *ᵥ d) := by
    rw [vecMulVec_mul, ← mulVec_transpose, hΩp, neg_mulVec]
    ext i j
    simp [vecMulVec_apply]
  have e3 : vecMulVec n (Ωp *ᵥ d) * vecMulVec d n = 0 := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_comm, hdd, zero_smul, vecMulVec_zero]
  rw [hS, transpose_add, transpose_one, transpose_vecMulVec]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, e1, e2,
    Matrix.neg_mul, e3, neg_zero, add_zero]
  have hΩm : Ωm = Ωp - (vecMulVec n k - vecMulVec k n) := by rw [← hjumpΩ]; abel
  rw [hΩm, hw]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Geomnum
