/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear symplectic algebra on the phase plane

The canonical symplectic form on `ℝ²` is `J = (0,1;-1,0)`. A linear map `A`
is symplectic when it preserves the form: `Aᵀ J A = J`. For `2×2` real matrices
this is exactly unit determinant (`Sp(2,ℝ) = SL(2,ℝ)`), proved here from the
pointwise identity `Aᵀ J A = (det A) • J`.

Mathlib's `Matrix.symplecticGroup` covers the general `2n × 2n` group but proves
only `IsUnit (det A)`, not `det A = 1`. On the plane we get the sharp `det A = 1`
characterization, which the structure-preserving numerics layer builds on.

## Main results

* `symplectic_iff_det` : `Symplectic A ↔ A.det = 1`.
* `symplectic_one`, `symplectic_rotation`, `symplectic_shear` : worked symplectic maps.
* `not_symplectic_scaling` : a non-unit scaling breaks the form.
-/

namespace Geomnum

open Matrix Real

/-- The canonical symplectic form `J = (0,1;-1,0)` on the phase plane. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- A `2×2` real linear map is symplectic when it preserves the form `J`. -/
def Symplectic (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Aᵀ * J * A = J

/-- For any `2×2` matrix, `Aᵀ J A` scales `J` by the determinant. -/
theorem transpose_mul_J_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Aᵀ * J * A = A.det • J := by
  rw [Matrix.det_fin_two A]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.smul_apply] <;> ring

/-- The symplectic form is nonzero (entry `(0,1)` is `1`). -/
theorem J_ne_zero : J ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [J] at this

/-- For `2×2` real matrices, symplecticity is exactly unit determinant. -/
theorem symplectic_iff_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Symplectic A ↔ A.det = 1 := by
  unfold Symplectic
  rw [transpose_mul_J_mul]
  constructor
  · intro h
    have hzero : (A.det - 1) • J = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp hzero with hd | hJ
    · linarith [sub_eq_zero.mp hd]
    · exact absurd hJ J_ne_zero
  · intro h; rw [h, one_smul]

/-- A symplectic map is volume-preserving: its determinant is `1` (linear Liouville). -/
theorem symplectic_det_one {A : Matrix (Fin 2) (Fin 2) ℝ} (h : Symplectic A) :
    A.det = 1 := (symplectic_iff_det A).mp h

/-- The identity map is symplectic. -/
theorem symplectic_one : Symplectic (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [symplectic_iff_det]; simp

/-- Symplectic maps are closed under composition (matrix product). -/
theorem symplectic_mul {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Symplectic A) (hB : Symplectic B) : Symplectic (A * B) := by
  rw [symplectic_iff_det] at hA hB ⊢
  rw [Matrix.det_mul, hA, hB, mul_one]

/-- The form matrix `J` is itself symplectic. -/
theorem symplectic_J : Symplectic J := by
  rw [symplectic_iff_det, J, Matrix.det_fin_two_of]; ring

/-- `J² = -1`: the form squares to minus the identity. -/
theorem J_sq : J * J = -1 := by
  rw [J]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The harmonic-oscillator rotation `(cos t, -sin t; sin t, cos t)` is symplectic
    for every angle `t` (`sin² + cos² = 1`). -/
theorem symplectic_rotation (t : ℝ) :
    Symplectic !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := by
  rw [symplectic_iff_det, Matrix.det_fin_two_of]
  have h := Real.sin_sq_add_cos_sq t
  ring_nf; nlinarith [h]

/-- The shear `(1, s; 0, 1)` is symplectic for every shear amount `s`. -/
theorem symplectic_shear (s : ℝ) : Symplectic !![1, s; 0, 1] := by
  rw [symplectic_iff_det, Matrix.det_fin_two_of]; ring

/-- A non-unit scaling `(a, 0; 0, a)` with `a² ≠ 1` is not symplectic. -/
theorem not_symplectic_scaling {a : ℝ} (ha : a ^ 2 ≠ 1) :
    ¬ Symplectic !![a, 0; 0, a] := by
  rw [symplectic_iff_det, Matrix.det_fin_two_of]
  intro h; apply ha; nlinarith [h]

/-- Concrete witness: scaling by `2` is not symplectic (determinant `4`). -/
theorem not_symplectic_scaling_two : ¬ Symplectic !![(2 : ℝ), 0; 0, 2] := by
  rw [symplectic_iff_det, Matrix.det_fin_two_of]; norm_num

end Geomnum
