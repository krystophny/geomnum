/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic

/-!
# Conjugation by a change of coordinates

A coordinate change `χ` pulls the canonical form `J` back to the non-canonical
form `Ω(x) = Dχ(x)ᵀ * J * Dχ(x)`. A step that is symplectic in canonical
coordinates, with derivative `A`, becomes `χ⁻¹ ∘ Ψ ∘ χ` in the original
coordinates, with derivative `Dχ(y)⁻¹ * A * Dχ(x)` at `x ↦ y`.

* `conj_preserves_pullback`: that derivative maps `Ω(y)` back to `Ω(x)`.

This is the algebraic core of integration in non-canonical coordinates through
canonical ones.
-/

open Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conj_preserves_pullback {J A Cx Cy : Matrix ι ι ℝ} (hA : Aᵀ * J * A = J)
    (hCy : IsUnit Cy.det) :
    (Cy⁻¹ * A * Cx)ᵀ * (Cyᵀ * J * Cy) * (Cy⁻¹ * A * Cx) = Cxᵀ * J * Cx := by
  have hinv : Cy * Cy⁻¹ = 1 := mul_nonsing_inv Cy hCy
  have hinvT : (Cy⁻¹)ᵀ * Cyᵀ = 1 := by rw [← transpose_mul, hinv, transpose_one]
  calc (Cy⁻¹ * A * Cx)ᵀ * (Cyᵀ * J * Cy) * (Cy⁻¹ * A * Cx)
      = Cxᵀ * Aᵀ * ((Cy⁻¹)ᵀ * Cyᵀ) * J * (Cy * Cy⁻¹) * A * Cx := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Cxᵀ * (Aᵀ * J * A) * Cx := by
        rw [hinv, hinvT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Cxᵀ * J * Cx := by rw [hA]

end Geomnum
