/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.LagrangeOneForm
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The radial component of a one-form with two angles

Coordinates `z = (s, θ, φ, ρ)`. The one-form `R ds + P dθ + Q dφ` has `P`, `Q` that depend on
`(s, ρ)` only and `R` that depends on all coordinates. Subscripts are partial derivatives,

  `D₀ = P_s Q_ρ - P_ρ Q_s`,  `D = D₀ - (R_θ Q_ρ - R_φ P_ρ)`.

* `lagrangeEq_radial_iff`: the equations of motion with Hamiltonian `H` in components.
* `radial_solve_iff`: for `D ≠ 0` they have the unique solution `radialVelocity`.
* `radialVelocity_diff`: `D v - D₀ v₀` for the solutions `v` with `R` and `v₀` with `R = 0`. The
  component along `s` vanishes, so `R` only rescales the radial velocity by `D₀ / D`.
-/

open Filter Topology

namespace Geomnum

/-- Partial derivative in the direction of the `i`-th coordinate. -/
noncomputable def pd (f : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

lemma fderiv_eq_pd (f : (Fin 4 → ℝ) → ℝ) (z v : Fin 4 → ℝ) :
    fderiv ℝ f z v = v 0 * pd f z 0 + v 1 * pd f z 1 + v 2 * pd f z 2 + v 3 * pd f z 3 := by
  have h : v = ∑ i, v i • (Pi.single i 1 : Fin 4 → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, Fin.sum_univ_four, smul_eq_mul, pd]

/-- The coordinates `(s, ρ)`. -/
def srL : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)

@[simp] lemma srL_apply (z : Fin 4 → ℝ) : srL z = (z 0, z 3) := rfl

/-- Partial derivatives of a function of `(s, ρ)`. -/
noncomputable def pdS (P : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := fderiv ℝ P u (1, 0)

/-- See `pdS`. -/
noncomputable def pdRho (P : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := fderiv ℝ P u (0, 1)

lemma fderiv_eq_pdS_pdRho (P : ℝ × ℝ → ℝ) (u : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ P u (a, b) = a * pdS P u + b * pdRho P u := by
  have h : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
  rw [h, map_add, map_smul, map_smul]; rfl

/-- The one-form `R ds + P dθ + Q dφ`. -/
noncomputable def radialForm (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] ℝ :=
  R z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
    + P (srL z) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
    + Q (srL z) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2

lemma radialForm_apply (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (z w : Fin 4 → ℝ) :
    radialForm R P Q z w = R z * w 0 + P (z 0, z 3) * w 1 + Q (z 0, z 3) * w 2 := rfl

/-- `D₀ = P_s Q_ρ - P_ρ Q_s`. -/
noncomputable def det₀ (P Q : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ := pdS P u * pdRho Q u - pdRho P u * pdS Q u

/-- `D = D₀ - (R_θ Q_ρ - R_φ P_ρ)`. -/
noncomputable def radialDet (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  det₀ P Q (z 0, z 3) - (pd R z 1 * pdRho Q (z 0, z 3) - pd R z 2 * pdRho P (z 0, z 3))

variable {R H : (Fin 4 → ℝ) → ℝ} {P Q : ℝ × ℝ → ℝ} {z v : Fin 4 → ℝ}

lemma hasFDerivAt_radialForm (hR : DifferentiableAt ℝ R z) (hP : DifferentiableAt ℝ P (z 0, z 3))
    (hQ : DifferentiableAt ℝ Q (z 0, z 3)) :
    DifferentiableAt ℝ (radialForm R P Q) z ∧ ∀ v w, fderiv ℝ (radialForm R P Q) z v w =
      fderiv ℝ R z v * w 0 + fderiv ℝ P (z 0, z 3) (v 0, v 3) * w 1
        + fderiv ℝ Q (z 0, z 3) (v 0, v 3) * w 2 := by
  have hP' : HasFDerivAt (fun y => P (srL y)) ((fderiv ℝ P (z 0, z 3)).comp srL) z :=
    HasFDerivAt.comp (g := P) z hP.hasFDerivAt srL.hasFDerivAt
  have hQ' : HasFDerivAt (fun y => Q (srL y)) ((fderiv ℝ Q (z 0, z 3)).comp srL) z :=
    HasFDerivAt.comp (g := Q) z hQ.hasFDerivAt srL.hasFDerivAt
  have h := ((hR.hasFDerivAt.smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)).add (hP'.smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1))).add (hQ'.smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2))
  have h' : HasFDerivAt (radialForm R P Q) _ z := h
  exact ⟨h'.differentiableAt, fun v w => by rw [h'.fderiv]; rfl⟩

/-- **Equations of motion** of `R ds + P dθ + Q dφ - H dt`. -/
theorem lagrangeEq_radial_iff (hR : DifferentiableAt ℝ R z)
    (hP : DifferentiableAt ℝ P (z 0, z 3)) (hQ : DifferentiableAt ℝ Q (z 0, z 3)) :
    LagrangeEq (radialForm R P Q) H z v ↔
      (v 1 * (pd R z 1 - pdS P (z 0, z 3)) + v 2 * (pd R z 2 - pdS Q (z 0, z 3))
          + v 3 * pd R z 3 = -pd H z 0) ∧
      (v 0 * (pdS P (z 0, z 3) - pd R z 1) + v 3 * pdRho P (z 0, z 3) = -pd H z 1) ∧
      (v 0 * (pdS Q (z 0, z 3) - pd R z 2) + v 3 * pdRho Q (z 0, z 3) = -pd H z 2) ∧
      (v 0 * pd R z 3 + v 1 * pdRho P (z 0, z 3) + v 2 * pdRho Q (z 0, z 3) = pd H z 3) := by
  have hd := (hasFDerivAt_radialForm hR hP hQ).2
  unfold LagrangeEq
  simp only [hd, fderiv_eq_pdS_pdRho, fderiv_eq_pd]
  constructor
  · intro h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    have h2 := h (Pi.single 2 1)
    have h3 := h (Pi.single 3 1)
    simp at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ w
    linear_combination w 0 * h0 + w 1 * h1 + w 2 * h2 - w 3 * h3

/-- Solution of the equations of motion times `D`. With `R = 0` it is `D₀ v₀`. -/
noncomputable def radialNum (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (H : (Fin 4 → ℝ) → ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![pdRho P (z 0, z 3) * pd H z 2 - pdRho Q (z 0, z 3) * pd H z 1,
    pdRho Q (z 0, z 3) * pd H z 0 - (pdS Q (z 0, z 3) - pd R z 2) * pd H z 3 - pd R z 3 * pd H z 2,
    (pdS P (z 0, z 3) - pd R z 1) * pd H z 3 - pdRho P (z 0, z 3) * pd H z 0 + pd R z 3 * pd H z 1,
    (pdS Q (z 0, z 3) - pd R z 2) * pd H z 1 - (pdS P (z 0, z 3) - pd R z 1) * pd H z 2]

/-- The vector field of `R ds + P dθ + Q dφ - H dt`. -/
noncomputable def radialVelocity (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (H : (Fin 4 → ℝ) → ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ := (radialDet R P Q z)⁻¹ • radialNum R P Q H z

/-- **Non-degeneracy.** Where `D ≠ 0` the equations of motion determine the velocity. -/
theorem radial_solve_iff (hR : DifferentiableAt ℝ R z)
    (hP : DifferentiableAt ℝ P (z 0, z 3)) (hQ : DifferentiableAt ℝ Q (z 0, z 3))
    (hD : radialDet R P Q z ≠ 0) :
    LagrangeEq (radialForm R P Q) H z v ↔ v = radialVelocity R P Q H z := by
  rw [lagrangeEq_radial_iff hR hP hQ]
  have hD' := hD
  unfold radialDet det₀ at hD'
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    rw [radialVelocity, Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hD, radialDet, det₀]
    fin_cases i
    · simp [radialNum]
      linear_combination pdRho Q (z 0, z 3) * h1 - pdRho P (z 0, z 3) * h2
    · simp [radialNum]
      linear_combination -pdRho Q (z 0, z 3) * h0 + pd R z 3 * h2
        - (pdS Q (z 0, z 3) - pd R z 2) * h3
    · simp [radialNum]
      linear_combination pdRho P (z 0, z 3) * h0 - pd R z 3 * h1
        + (pdS P (z 0, z 3) - pd R z 1) * h3
    · simp [radialNum]
      linear_combination (pdS P (z 0, z 3) - pd R z 1) * h2 - (pdS Q (z 0, z 3) - pd R z 2) * h1
  · rintro rfl
    simp only [radialVelocity, Pi.smul_apply, smul_eq_mul, radialNum,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> simp only [radialDet, det₀] <;> ring

/-- Change of `D v` by the radial component. -/
theorem radialNum_diff (R : (Fin 4 → ℝ) → ℝ) (P Q : ℝ × ℝ → ℝ) (H : (Fin 4 → ℝ) → ℝ)
    (z : Fin 4 → ℝ) : radialNum R P Q H z = radialNum 0 P Q H z +
      ![0, pd R z 2 * pd H z 3 - pd R z 3 * pd H z 2, pd R z 3 * pd H z 1 - pd R z 1 * pd H z 3,
        pd R z 1 * pd H z 2 - pd R z 2 * pd H z 1] := by
  have h0 : ∀ i, pd 0 z i = 0 := fun i => by simp [pd]
  ext i
  fin_cases i <;> simp [radialNum, h0] <;> ring

lemma radialDet_zero (P Q : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ) :
    radialDet 0 P Q z = det₀ P Q (z 0, z 3) := by simp [radialDet, pd]

/-- **Difference of the two vector fields.** -/
theorem radialVelocity_diff (hD : radialDet R P Q z ≠ 0) (hD0 : det₀ P Q (z 0, z 3) ≠ 0) :
    radialVelocity R P Q H z = (det₀ P Q (z 0, z 3) / radialDet R P Q z) •
        radialVelocity 0 P Q H z + (radialDet R P Q z)⁻¹ •
      ![0, pd R z 2 * pd H z 3 - pd R z 3 * pd H z 2, pd R z 3 * pd H z 1 - pd R z 1 * pd H z 3,
        pd R z 1 * pd H z 2 - pd R z 2 * pd H z 1] := by
  rw [radialVelocity, radialNum_diff, radialVelocity, radialDet_zero, smul_add, smul_smul]
  congr 2
  field_simp

/-- **Radial velocity.** The component `R` changes it by the factor `D₀ / D`. -/
theorem radialVelocity_zero (hD : radialDet R P Q z ≠ 0) (hD0 : det₀ P Q (z 0, z 3) ≠ 0) :
    radialVelocity R P Q H z 0
      = det₀ P Q (z 0, z 3) / radialDet R P Q z * radialVelocity 0 P Q H z 0 := by
  rw [radialVelocity_diff hD hD0]; simp

end Geomnum
