/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.Saltation

/-!
# Flow of a piecewise constant field across a hyperplane

The field is `bm` on the side `n ⬝ᵥ x < c` and `bp` on the side `n ⬝ᵥ x > c`.
A point `x` with `n ⬝ᵥ x ≤ c` moves along `bm`, reaches the hyperplane after the
hitting time `hittingTime n c bm x`, and then moves along `bp`. After a total time
`T` beyond the hitting time it is at `crossingMap n c bm bp T x`.

Main results:

* `trajectory_hittingTime`, `trajectory_before`, `trajectory_after`: the
  trajectory reaches the hyperplane at the hitting time, stays on the side of
  `bm` before it and on the side of `bp` after it.
* `crossingMap_sub`: the crossing map is affine with linear part the saltation
  matrix, `Φ x - Φ y = S *ᵥ (x - y)`.
* `exists_jump_eq_smul_normal`: two affine functions that agree on the
  hyperplane have gradients differing by a multiple of the normal. This is the
  hypothesis of `saltation_symplectic` for a continuous piecewise linear
  Hamiltonian.
-/

open Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Time for `x` moving along `bm` to reach the hyperplane `n ⬝ᵥ x = c`. -/
noncomputable def hittingTime (n : ι → ℝ) (c : ℝ) (bm x : ι → ℝ) : ℝ :=
  (c - n ⬝ᵥ x) / (n ⬝ᵥ bm)

/-- Position at time `t` of the trajectory starting at `x`. -/
noncomputable def trajectory (n : ι → ℝ) (c : ℝ) (bm bp x : ι → ℝ) (t : ℝ) : ι → ℝ :=
  if t ≤ hittingTime n c bm x then x + t • bm
  else x + hittingTime n c bm x • bm + (t - hittingTime n c bm x) • bp

/-- Crossing map: position at time `T` after the crossing. -/
noncomputable def crossingMap (n : ι → ℝ) (c : ℝ) (bm bp : ι → ℝ) (T : ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  x + hittingTime n c bm x • bm + (T - hittingTime n c bm x) • bp

omit [DecidableEq ι] in
theorem trajectory_hittingTime {n : ι → ℝ} {c : ℝ} {bm : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (x : ι → ℝ) : n ⬝ᵥ (x + hittingTime n c bm x • bm) = c := by
  rw [dotProduct_add, dotProduct_smul, hittingTime, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq ι] in
/-- Before the hitting time the trajectory is strictly on the side of `bm`. -/
theorem trajectory_before {n : ι → ℝ} {c : ℝ} {bm bp x : ι → ℝ} (h : 0 < n ⬝ᵥ bm)
    {t : ℝ} (ht : t < hittingTime n c bm x) :
    n ⬝ᵥ trajectory n c bm bp x t < c := by
  rw [trajectory, ite_eq_left ht.le, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hittingTime, lt_div_iff₀ h] at ht
  linarith

omit [DecidableEq ι] in
/-- After the hitting time the trajectory is strictly on the side of `bp`. -/
theorem trajectory_after {n : ι → ℝ} {c : ℝ} {bm bp x : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (hp : 0 < n ⬝ᵥ bp) {t : ℝ} (ht : hittingTime n c bm x < t) :
    c < n ⬝ᵥ trajectory n c bm bp x t := by
  rw [trajectory, ite_eq_right (not_le.mpr ht), dotProduct_add, trajectory_hittingTime h,
    dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.mpr ht) hp]

omit [DecidableEq ι] in
theorem trajectory_eq_crossingMap {n : ι → ℝ} {c : ℝ} {bm bp x : ι → ℝ} {t : ℝ}
    (ht : hittingTime n c bm x < t) :
    trajectory n c bm bp x t = crossingMap n c bm bp t x := by
  rw [trajectory, ite_eq_right (not_le.mpr ht), crossingMap]

/-- The crossing map is affine with the saltation matrix as linear part. -/
theorem crossingMap_sub {n : ι → ℝ} {c : ℝ} {bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0) (T : ℝ)
    (x y : ι → ℝ) :
    crossingMap n c bm bp T x - crossingMap n c bm bp T y =
      saltation n bm bp *ᵥ (x - y) := by
  ext i
  simp only [crossingMap, hittingTime, saltation, add_mulVec, one_mulVec, vecMulVec_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_sub]
  field_simp
  ring

omit [DecidableEq ι] in
/-- A vector orthogonal to everything orthogonal to `n` is a multiple of `n`. -/
theorem eq_smul_of_orthogonal {n d : ι → ℝ} (hn : n ≠ 0)
    (horth : ∀ u, n ⬝ᵥ u = 0 → d ⬝ᵥ u = 0) :
    d = ((d ⬝ᵥ n) / (n ⬝ᵥ n)) • n := by
  have hnn : n ⬝ᵥ n ≠ 0 := fun h => hn (dotProduct_self_eq_zero.mp h)
  set u := d - ((d ⬝ᵥ n) / (n ⬝ᵥ n)) • n
  have hnu : n ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm n d]
    field_simp
    ring
  have hdu : d ⬝ᵥ u = 0 := horth u hnu
  have huu : u ⬝ᵥ u = 0 := by
    calc u ⬝ᵥ u = d ⬝ᵥ u - ((d ⬝ᵥ n) / (n ⬝ᵥ n)) * (n ⬝ᵥ u) := by
          simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [hdu, hnu, mul_zero, sub_zero]
  have := dotProduct_self_eq_zero.mp huu
  exact (sub_eq_zero.mp this)

omit [DecidableEq ι] in
/-- Two affine functions that agree on the hyperplane `n ⬝ᵥ x = c` have gradients
that differ by a multiple of `n`. -/
theorem exists_jump_eq_smul_normal {n gm gp : ι → ℝ} {c am ap : ℝ} (hn : n ≠ 0)
    (hagree : ∀ x, n ⬝ᵥ x = c → gp ⬝ᵥ x + ap = gm ⬝ᵥ x + am) :
    ∃ β : ℝ, gp - gm = β • n := by
  have hnn : n ⬝ᵥ n ≠ 0 := fun h => hn (dotProduct_self_eq_zero.mp h)
  set x0 := (c / (n ⬝ᵥ n)) • n
  have hx0 : n ⬝ᵥ x0 = c := by
    simp only [x0, dotProduct_smul, smul_eq_mul]
    field_simp
  refine ⟨((gp - gm) ⬝ᵥ n) / (n ⬝ᵥ n), eq_smul_of_orthogonal hn fun u hu => ?_⟩
  have h1 := hagree x0 hx0
  have h2 := hagree (x0 + u) (by rw [dotProduct_add, hx0, hu, add_zero])
  simp only [dotProduct_add, sub_dotProduct] at h1 h2 ⊢
  linarith

end Geomnum
