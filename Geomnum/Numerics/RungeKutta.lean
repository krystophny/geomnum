/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Symplecticity of Runge–Kutta methods

Hairer, Lubich and Wanner, *Geometric Numerical Integration*, Theorem VI.4.3. An
`s`-stage Runge–Kutta method with coefficients `a i j`, `b i` applied to a
Hamiltonian system has a step derivative `Ψ` and stage derivatives `Y i` with

  `Y i = 1 + h • ∑ j, a i j • (F j * Y j)`,  `Ψ = 1 + h • ∑ i, b i • (F i * Y i)`,

where `F i` is the Jacobian of the vector field at stage `i`, a Hamiltonian matrix
with respect to `J` (`(F i)ᵀ * J + J * F i = 0`). If
`b i * a i j + b j * a j i = b i * b j` for all `i, j`, then `Ψᵀ * J * Ψ = J`
(`rk_symplectic`).
-/

open Matrix Finset

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- One stage: `Kᵢᵀ J + J Kᵢ = -h ∑ⱼ aᵢⱼ (Kᵢᵀ J Kⱼ + Kⱼᵀ J Kᵢ)` with `Kᵢ = Fᵢ Yᵢ`. -/
theorem rk_stage (J : Matrix ι ι ℝ) (a : Fin s → Fin s → ℝ) (h : ℝ)
    (F Y : Fin s → Matrix ι ι ℝ) (hF : ∀ i, (F i)ᵀ * J + J * F i = 0)
    (hY : ∀ i, Y i = 1 + h • ∑ j, a i j • (F j * Y j)) (i : Fin s) :
    (F i * Y i)ᵀ * J + J * (F i * Y i) =
      -(h • ∑ j, a i j • ((F i * Y i)ᵀ * J * (F j * Y j) +
        (F j * Y j)ᵀ * J * (F i * Y i))) := by
  set A : Matrix ι ι ℝ := ∑ j, a i j • (F j * Y j)
  have h1 : (1 : Matrix ι ι ℝ) = Y i - h • A := by rw [hY i]; abel
  have hzero : (F i * Y i)ᵀ * J * Y i + (Y i)ᵀ * J * (F i * Y i) = 0 := by
    have : (F i * Y i)ᵀ * J * Y i + (Y i)ᵀ * J * (F i * Y i)
        = (Y i)ᵀ * ((F i)ᵀ * J + J * F i) * Y i := by
      simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, hF i, Matrix.mul_zero, Matrix.zero_mul]
  have hAt : Aᵀ = ∑ j, a i j • (F j * Y j)ᵀ := by
    simp only [A, transpose_sum, transpose_smul]
  have eL : (F i * Y i)ᵀ * J = (F i * Y i)ᵀ * J * Y i - h • ∑ j, a i j •
      ((F i * Y i)ᵀ * J * (F j * Y j)) := by
    conv_lhs => rw [← Matrix.mul_one ((F i * Y i)ᵀ * J), h1]
    simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum]
  have h1t : (1 : Matrix ι ι ℝ) = (Y i)ᵀ - h • Aᵀ := by
    rw [← transpose_smul, ← transpose_sub, ← h1, transpose_one]
  have eR : J * (F i * Y i) = (Y i)ᵀ * J * (F i * Y i) - h • ∑ j, a i j •
      ((F j * Y j)ᵀ * J * (F i * Y i)) := by
    calc J * (F i * Y i) = 1 * J * (F i * Y i) := by rw [Matrix.one_mul]
      _ = ((Y i)ᵀ - h • Aᵀ) * J * (F i * Y i) := by rw [← h1t]
      _ = _ := by
        rw [hAt]
        simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul]
  have hsplit : ∑ j, a i j • ((F i * Y i)ᵀ * J * (F j * Y j) + (F j * Y j)ᵀ * J * (F i * Y i))
      = ∑ j, a i j • ((F i * Y i)ᵀ * J * (F j * Y j)) +
        ∑ j, a i j • ((F j * Y j)ᵀ * J * (F i * Y i)) := by
    simp only [smul_add, Finset.sum_add_distrib]
  conv_lhs => rw [eL, eR]
  rw [hsplit, smul_add]
  calc (F i * Y i)ᵀ * J * Y i - h • ∑ j, a i j • ((F i * Y i)ᵀ * J * (F j * Y j)) +
        ((Y i)ᵀ * J * (F i * Y i) - h • ∑ j, a i j • ((F j * Y j)ᵀ * J * (F i * Y i)))
      = ((F i * Y i)ᵀ * J * Y i + (Y i)ᵀ * J * (F i * Y i)) -
        (h • ∑ j, a i j • ((F i * Y i)ᵀ * J * (F j * Y j)) +
          h • ∑ j, a i j • ((F j * Y j)ᵀ * J * (F i * Y i))) := by abel
    _ = _ := by rw [hzero, zero_sub]

/-- Hairer–Lubich–Wanner, Theorem VI.4.3: the Runge–Kutta condition
`b i * a i j + b j * a j i = b i * b j` makes the step derivative preserve `J`. -/
theorem rk_symplectic (J : Matrix ι ι ℝ) (a : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (h : ℝ)
    (F Y : Fin s → Matrix ι ι ℝ) (Ψ : Matrix ι ι ℝ)
    (hF : ∀ i, (F i)ᵀ * J + J * F i = 0)
    (hY : ∀ i, Y i = 1 + h • ∑ j, a i j • (F j * Y j))
    (hΨ : Ψ = 1 + h • ∑ i, b i • (F i * Y i))
    (hcoef : ∀ i j, b i * a i j + b j * a j i = b i * b j) :
    Ψᵀ * J * Ψ = J := by
  set K : Fin s → Matrix ι ι ℝ := fun i => F i * Y i with hK
  set X : Fin s → Fin s → Matrix ι ι ℝ := fun i j => (K i)ᵀ * J * K j with hX
  set P : Matrix ι ι ℝ := ∑ i, b i • K i with hP
  have hΨ' : Ψ = 1 + h • P := hΨ
  have hexp : Ψᵀ * J * Ψ = J + h • (Pᵀ * J + J * P) + (h * h) • (Pᵀ * J * P) := by
    rw [hΨ', transpose_add, transpose_one, transpose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    abel
  have hlin : Pᵀ * J + J * P = ∑ i, b i • ((K i)ᵀ * J + J * K i) := by
    simp only [hP, transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
  have hquad : Pᵀ * J * P = ∑ i, ∑ j, (b i * b j) • X i j := by
    simp only [hP, transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hX]
    rw [mul_comm]
  have hstage : ∀ i, (K i)ᵀ * J + J * K i = -(h • ∑ j, a i j • (X i j + X j i)) :=
    fun i => rk_stage J a h F Y hF hY i
  have hswap : ∑ i, ∑ j, (b i * a i j) • X j i = ∑ i, ∑ j, (b j * a j i) • X i j :=
    Finset.sum_comm
  have key : ∑ i, ∑ j, (b i * a i j) • (X i j + X j i) = ∑ i, ∑ j, (b i * b j) • X i j := by
    calc ∑ i, ∑ j, (b i * a i j) • (X i j + X j i)
        = ∑ i, ∑ j, (b i * a i j) • X i j + ∑ i, ∑ j, (b i * a i j) • X j i := by
          simp only [smul_add, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (b i * a i j + b j * a j i) • X i j := by
          rw [hswap]; simp only [add_smul, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (b i * b j) • X i j := by simp only [hcoef]
  have hsym : ∑ i, b i • ((K i)ᵀ * J + J * K i) = -(h • ∑ i, ∑ j, (b i * b j) • X i j) := by
    calc ∑ i, b i • ((K i)ᵀ * J + J * K i)
        = ∑ i, b i • -(h • ∑ j, a i j • (X i j + X j i)) := by simp only [hstage]
      _ = -(h • ∑ i, ∑ j, (b i * a i j) • (X i j + X j i)) := by
          simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_)
          rw [mul_left_comm]
      _ = -(h • ∑ i, ∑ j, (b i * b j) • X i j) := by rw [key]
  rw [hexp, hlin, hsym, hquad, smul_neg, smul_smul]
  abel

/-- Implicit midpoint (`a = 1/2`, `b = 1`) satisfies the symplecticity condition. -/
theorem midpoint_symplectic_coef :
    let a : Fin 1 → Fin 1 → ℝ := ![![1 / 2]]
    let b : Fin 1 → ℝ := ![1]
    ∀ i j, b i * a i j + b j * a j i = b i * b j := by
  intro a b i j
  fin_cases i; fin_cases j
  simp [a, b]
  norm_num

/-- Two-stage Gauss–Legendre coefficients satisfy the symplecticity condition. -/
theorem gauss2_symplectic_coef :
    let a : Fin 2 → Fin 2 → ℝ :=
      ![![1 / 4, 1 / 4 - Real.sqrt 3 / 6], ![1 / 4 + Real.sqrt 3 / 6, 1 / 4]]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∀ i j, b i * a i j + b j * a j i = b i * b j := by
  intro a b i j
  fin_cases i <;> fin_cases j <;> simp [a, b] <;> ring

end Geomnum

namespace Geomnum

variable {ι : Type*} [Fintype ι] {s : ℕ}

/-- A Runge–Kutta step `y₁ = y₀ + h • ∑ i, b i • f (Y i)` preserves every linear
invariant `c ⬝ᵥ y` of the vector field, such as the toroidal canonical momentum
of an axisymmetric field. -/
theorem rk_linear_invariant (f : (ι → ℝ) → ι → ℝ) (c : ι → ℝ)
    (hc : ∀ y, c ⬝ᵥ f y = 0) (b : Fin s → ℝ) (h : ℝ) (Y : Fin s → ι → ℝ) (y₀ : ι → ℝ) :
    c ⬝ᵥ (y₀ + h • ∑ i, b i • f (Y i)) = c ⬝ᵥ y₀ := by
  simp [dotProduct_add, dotProduct_smul, dotProduct_sum, hc]

end Geomnum
