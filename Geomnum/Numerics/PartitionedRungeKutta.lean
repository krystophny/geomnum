/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.RungeKutta

/-!
# Symplecticity of partitioned Runge–Kutta methods

Hairer, Lubich and Wanner, *Geometric Numerical Integration*, Theorem VI.4.6.
Phase space splits into position and momentum components through projections
`Pq + Pp = 1`, both Lagrangian for `J` (`Pqᵀ * J * Pq = 0`, `Ppᵀ * J * Pp = 0`).
A partitioned Runge–Kutta method integrates the position components with
coefficients `a i j` and the momentum components with `â i j`, both with
weights `b i`. Its stage derivatives `Y i` and step derivative `Ψ` satisfy

  `Y i = 1 + h • ∑ j, (a i j • Pq + â i j • Pp) * (F j * Y j)`,
  `Ψ = 1 + h • ∑ i, b i • (F i * Y i)`,

with `F i` Hamiltonian with respect to `J`. If
`b i * â i j + b j * a j i = b i * b j` for all `i, j`, then `Ψᵀ * J * Ψ = J`
(`prk_symplectic`). Instances: both symplectic Euler variants and
Störmer–Verlet.
-/

open Matrix Finset

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- Stage identity for stage equations `Y i = 1 + h • ∑ j, G i j * K j` with
`K i = F i * Y i` and Hamiltonian `F i`. -/
theorem stage_identity (J : Matrix ι ι ℝ) (h : ℝ) (G : Fin s → Fin s → Matrix ι ι ℝ)
    (F Y : Fin s → Matrix ι ι ℝ) (hF : ∀ i, (F i)ᵀ * J + J * F i = 0)
    (hY : ∀ i, Y i = 1 + h • ∑ j, G i j * (F j * Y j)) (i : Fin s) :
    (F i * Y i)ᵀ * J + J * (F i * Y i) =
      -(h • ∑ j, ((F i * Y i)ᵀ * J * (G i j * (F j * Y j)) +
        (G i j * (F j * Y j))ᵀ * J * (F i * Y i))) := by
  set K := F i * Y i
  set A : Matrix ι ι ℝ := ∑ j, G i j * (F j * Y j) with hA
  have h1 : (1 : Matrix ι ι ℝ) = Y i - h • A := by rw [hY i]; abel
  have hzero : Kᵀ * J * Y i + (Y i)ᵀ * J * K = 0 := by
    have : Kᵀ * J * Y i + (Y i)ᵀ * J * K = (Y i)ᵀ * ((F i)ᵀ * J + J * F i) * Y i := by
      simp only [K, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, hF i, Matrix.mul_zero, Matrix.zero_mul]
  have eL : Kᵀ * J = Kᵀ * J * Y i - h • ∑ j, Kᵀ * J * (G i j * (F j * Y j)) := by
    conv_lhs => rw [← Matrix.mul_one (Kᵀ * J), h1]
    simp only [hA, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum]
  have h1t : (1 : Matrix ι ι ℝ) = (Y i)ᵀ - h • Aᵀ := by
    rw [← transpose_smul, ← transpose_sub, ← h1, transpose_one]
  have eR : J * K = (Y i)ᵀ * J * K - h • ∑ j, (G i j * (F j * Y j))ᵀ * J * K := by
    calc J * K = 1 * J * K := by rw [Matrix.one_mul]
      _ = ((Y i)ᵀ - h • Aᵀ) * J * K := by rw [← h1t]
      _ = _ := by
        simp only [hA, transpose_sum, Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul]
  conv_lhs => rw [eL, eR]
  rw [Finset.sum_add_distrib, smul_add]
  calc Kᵀ * J * Y i - h • ∑ j, Kᵀ * J * (G i j * (F j * Y j)) +
        ((Y i)ᵀ * J * K - h • ∑ j, (G i j * (F j * Y j))ᵀ * J * K)
      = (Kᵀ * J * Y i + (Y i)ᵀ * J * K) -
        (h • ∑ j, Kᵀ * J * (G i j * (F j * Y j)) +
          h • ∑ j, (G i j * (F j * Y j))ᵀ * J * K) := by abel
    _ = _ := by rw [hzero, zero_sub]

/-- Hairer–Lubich–Wanner, Theorem VI.4.6: a partitioned Runge–Kutta method whose
coefficients satisfy `b i * â i j + b j * a j i = b i * b j` has a step
derivative that preserves `J`. -/
theorem prk_symplectic (J Pq Pp : Matrix ι ι ℝ) (hP : Pq + Pp = 1)
    (hq : Pqᵀ * J * Pq = 0) (hp : Ppᵀ * J * Pp = 0)
    (a â : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (h : ℝ)
    (F Y : Fin s → Matrix ι ι ℝ) (Ψ : Matrix ι ι ℝ)
    (hF : ∀ i, (F i)ᵀ * J + J * F i = 0)
    (hY : ∀ i, Y i = 1 + h • ∑ j, (a i j • Pq + â i j • Pp) * (F j * Y j))
    (hΨ : Ψ = 1 + h • ∑ i, b i • (F i * Y i))
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j) :
    Ψᵀ * J * Ψ = J := by
  set K : Fin s → Matrix ι ι ℝ := fun i => F i * Y i with hK
  -- `U i j` pairs position rows of `K i` with momentum rows of `K j`, `V i j` the reverse.
  set U : Fin s → Fin s → Matrix ι ι ℝ := fun i j => (Pq * K i)ᵀ * J * (Pp * K j) with hU
  set V : Fin s → Fin s → Matrix ι ι ℝ := fun i j => (Pp * K i)ᵀ * J * (Pq * K j) with hV
  have hsplit : ∀ X : Matrix ι ι ℝ, X = Pq * X + Pp * X := fun X => by
    rw [← Matrix.add_mul, hP, Matrix.one_mul]
  have hJq : ∀ i j, (K i)ᵀ * J * (Pq * K j) = V i j := fun i j => by
    have : (K i)ᵀ * J * (Pq * K j) =
        (K i)ᵀ * (Pqᵀ * J * Pq) * K j + (Pp * K i)ᵀ * J * (Pq * K j) := by
      conv_lhs => rw [hsplit (K i)]
      simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, hq, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have hJp : ∀ i j, (K i)ᵀ * J * (Pp * K j) = U i j := fun i j => by
    have : (K i)ᵀ * J * (Pp * K j) =
        (Pq * K i)ᵀ * J * (Pp * K j) + (K i)ᵀ * (Ppᵀ * J * Pp) * K j := by
      conv_lhs => rw [hsplit (K i)]
      simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, hp, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hqJ : ∀ i j, (Pq * K j)ᵀ * J * K i = U j i := fun i j => by
    have : (Pq * K j)ᵀ * J * K i =
        (K j)ᵀ * (Pqᵀ * J * Pq) * K i + (Pq * K j)ᵀ * J * (Pp * K i) := by
      conv_lhs => rw [hsplit (K i)]
      simp only [transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [this, hq, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have hpJ : ∀ i j, (Pp * K j)ᵀ * J * K i = V j i := fun i j => by
    have : (Pp * K j)ᵀ * J * K i =
        (Pp * K j)ᵀ * J * (Pq * K i) + (K j)ᵀ * (Ppᵀ * J * Pp) * K i := by
      conv_lhs => rw [hsplit (K i)]
      simp only [transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [this, hp, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hKK : ∀ i j, (K i)ᵀ * J * K j = U i j + V i j := fun i j => by
    rw [← hJp, ← hJq, ← Matrix.mul_add, add_comm (Pp * K j), ← hsplit]
  have hterm : ∀ i j, (K i)ᵀ * J * ((a i j • Pq + â i j • Pp) * K j) +
      ((a i j • Pq + â i j • Pp) * K j)ᵀ * J * K i =
      a i j • V i j + â i j • U i j + a i j • U j i + â i j • V j i := fun i j => by
    rw [show (a i j • Pq + â i j • Pp) * K j = a i j • (Pq * K j) + â i j • (Pp * K j) by
      simp only [Matrix.add_mul, Matrix.smul_mul]]
    simp only [Matrix.mul_add, Matrix.mul_smul, transpose_add, transpose_smul, Matrix.add_mul,
      Matrix.smul_mul]
    rw [hJq, hJp, hqJ, hpJ]
    abel
  have hstage : ∀ i, (K i)ᵀ * J + J * K i =
      -(h • ∑ j, (a i j • V i j + â i j • U i j + a i j • U j i + â i j • V j i)) :=
    fun i => by
      rw [stage_identity J h (fun i j => a i j • Pq + â i j • Pp) F Y hF hY i]
      simp only [hK] at hterm
      simp only [hterm]
  set P : Matrix ι ι ℝ := ∑ i, b i • K i with hP'
  have hexp : Ψᵀ * J * Ψ = J + h • (Pᵀ * J + J * P) + (h * h) • (Pᵀ * J * P) := by
    rw [hΨ, transpose_add, transpose_one, transpose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    abel
  have hlin : Pᵀ * J + J * P = ∑ i, b i • ((K i)ᵀ * J + J * K i) := by
    simp only [hP', transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
  have hquad : Pᵀ * J * P = ∑ i, ∑ j, (b i * b j) • (U i j + V i j) := by
    simp only [hP', transpose_sum, transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, ← hKK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have key : ∑ i, ∑ j, b i • (a i j • V i j + â i j • U i j + a i j • U j i + â i j • V j i)
      = ∑ i, ∑ j, (b i * b j) • (U i j + V i j) := by
    have hsw1 : ∑ i, ∑ j, (b i * a i j) • U j i = ∑ i, ∑ j, (b j * a j i) • U i j :=
      Finset.sum_comm
    have hsw2 : ∑ i, ∑ j, (b i * â i j) • V j i = ∑ i, ∑ j, (b j * â j i) • V i j :=
      Finset.sum_comm
    calc ∑ i, ∑ j, b i • (a i j • V i j + â i j • U i j + a i j • U j i + â i j • V j i)
        = ∑ i, ∑ j, (b i * a i j) • V i j + ∑ i, ∑ j, (b i * â i j) • U i j +
          ∑ i, ∑ j, (b i * a i j) • U j i + ∑ i, ∑ j, (b i * â i j) • V j i := by
          simp only [smul_add, smul_smul, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (b i * â i j + b j * a j i) • U i j +
          ∑ i, ∑ j, (b i * a i j + b j * â j i) • V i j := by
          rw [hsw1, hsw2]
          simp only [add_smul, Finset.sum_add_distrib]
          abel
      _ = ∑ i, ∑ j, (b i * b j) • (U i j + V i j) := by
          have hc2 : ∀ i j, b i * a i j + b j * â j i = b i * b j := fun i j => by
            rw [add_comm, hcoef j i, mul_comm]
          simp only [hcoef, hc2, smul_add, Finset.sum_add_distrib]
  have hsym : ∑ i, b i • ((K i)ᵀ * J + J * K i) =
      -(h • ∑ i, ∑ j, (b i * b j) • (U i j + V i j)) := by
    rw [← key]
    simp only [hstage, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_comm]
  rw [hexp, hlin, hsym, hquad, smul_neg, smul_smul]
  abel

/-- The canonical splitting of `Fin n ⊕ Fin n` into positions and momenta is
Lagrangian for `J = [[0, 1], [-1, 0]]`. -/
theorem canonical_splitting (n : ℕ) :
    let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 0 1 (-1) 0
    let Pq : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 1 0 0 0
    let Pp : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks 0 0 0 1
    Pq + Pp = 1 ∧ Pqᵀ * J * Pq = 0 ∧ Ppᵀ * J * Pp = 0 := by
  intro J Pq Pp
  refine ⟨?_, ?_, ?_⟩
  · simp [Pq, Pp, fromBlocks_add, fromBlocks_one]
  · simp [J, Pq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_zero]
  · simp [J, Pp, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_zero]

/-- Symplectic Euler with implicit positions and explicit momenta. -/
theorem symplecticEulerA_coef :
    let a : Fin 1 → Fin 1 → ℝ := ![![1]]
    let â : Fin 1 → Fin 1 → ℝ := ![![0]]
    let b : Fin 1 → ℝ := ![1]
    ∀ i j, b i * â i j + b j * a j i = b i * b j := by
  intro a â b i j
  fin_cases i; fin_cases j
  simp [a, â, b]

/-- Symplectic Euler with explicit positions and implicit momenta. -/
theorem symplecticEulerB_coef :
    let a : Fin 1 → Fin 1 → ℝ := ![![0]]
    let â : Fin 1 → Fin 1 → ℝ := ![![1]]
    let b : Fin 1 → ℝ := ![1]
    ∀ i j, b i * â i j + b j * a j i = b i * b j := by
  intro a â b i j
  fin_cases i; fin_cases j
  simp [a, â, b]

/-- Störmer–Verlet as the Lobatto IIIA–IIIB pair. -/
theorem stormerVerlet_coef :
    let a : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1 / 2, 1 / 2]]
    let â : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1 / 2, 0]]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∀ i j, b i * â i j + b j * a j i = b i * b j := by
  intro a â b i j
  fin_cases i <;> fin_cases j <;> simp [a, â, b]

end Geomnum
