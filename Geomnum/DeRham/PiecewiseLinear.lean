/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.Crossing
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Curl of a continuous piecewise linear vector potential

An affine vector potential `A(x) = M *ᵥ x + a` on `ℝ³` has the constant curl
`B^i = ε^{ijk} ∂_j A_k = ε^{ijk} M k j` (`curlOf M`). If two affine potentials
agree on the plane `n ⬝ᵥ x = c`, the normal components of their curls agree:
the curl of a continuous piecewise linear potential has a continuous normal
component, so it lies in the lowest-order Raviart–Thomas space.
-/

open Matrix

namespace Geomnum

/-- Curl `B^i = ε^{ijk} ∂_j A_k` of the affine potential `x ↦ M *ᵥ x + a`. -/
def curlOf (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1]

theorem curlOf_sub (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    curlOf (M - N) = curlOf M - curlOf N := by
  ext i
  fin_cases i <;> simp [curlOf] <;> ring

theorem curlOf_vecMulVec (β n : Fin 3 → ℝ) : curlOf (vecMulVec β n) = n ⨯₃ β := by
  ext i
  fin_cases i <;> simp [curlOf, vecMulVec_apply, cross_apply] <;> ring

/-- Two affine potentials that agree on a plane have curls with equal normal
component. -/
theorem curlOf_normal_eq {n : Fin 3 → ℝ} {c : ℝ} {Mm Mp : Matrix (Fin 3) (Fin 3) ℝ}
    {am ap : Fin 3 → ℝ} (hn : n ≠ 0)
    (hagree : ∀ x, n ⬝ᵥ x = c → Mp *ᵥ x + ap = Mm *ᵥ x + am) :
    n ⬝ᵥ curlOf Mp = n ⬝ᵥ curlOf Mm := by
  have hrow : ∀ i, ∃ β : ℝ, Mp i - Mm i = β • n := fun i =>
    exists_jump_eq_smul_normal (am := am i) (ap := ap i) hn fun x hx => by
      have := congrFun (hagree x hx) i
      simpa [mulVec, dotProduct_comm] using this
  choose β hβ using hrow
  have hD : Mp - Mm = vecMulVec β n := by
    ext i k
    have := congrFun (hβ i) k
    simpa [vecMulVec_apply] using this
  have : n ⬝ᵥ curlOf (Mp - Mm) = 0 := by
    rw [hD, curlOf_vecMulVec, dot_self_cross]
  rw [curlOf_sub, dotProduct_sub, sub_eq_zero] at this
  exact this

end Geomnum
