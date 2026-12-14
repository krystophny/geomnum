/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.Crossing

/-!
# Chains of crossings

Inside a cell a piecewise constant field moves points by a translation, and each
transversal crossing of a face is affine with the saltation matrix as linear part
(`crossingMap_sub`). A trajectory through finitely many cells is therefore an
affine map whose linear part is a product of saltation matrices.

Main results:

* `IsAffineWith.comp`: composition multiplies linear parts.
* `crossingMap_volume_flux`: with continuous normal component a crossing
  preserves volume and carries the field before to the field after.
* `crossingMap_symplectic`: for a continuous Hamiltonian that is affine on both
  sides, the crossing preserves the symplectic form `Ω = P⁻¹`.
* `crossingMap_presymplectic`: for a phase-space Lagrangian `θ · ẋ - H` with `θ`
  and `H` affine on both sides and continuous across the face, the crossing
  preserves `dθ`, also when it is degenerate.
* `IsAffineWith.symplectic_comp`, `IsAffineWith.det_comp`: both properties pass
  to compositions.
-/

open Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Φ` is affine with linear part `L`. -/
def IsAffineWith (Φ : (ι → ℝ) → ι → ℝ) (L : Matrix ι ι ℝ) : Prop :=
  ∀ x y, Φ x - Φ y = L *ᵥ (x - y)

theorem isAffineWith_translation (v : ι → ℝ) :
    IsAffineWith (fun x => x + v) (1 : Matrix ι ι ℝ) := by
  intro x y
  ext i
  simp only [one_mulVec, Pi.sub_apply, Pi.add_apply]
  ring

omit [DecidableEq ι] in
theorem IsAffineWith.comp {Φ Ψ : (ι → ℝ) → ι → ℝ} {L K : Matrix ι ι ℝ}
    (hΦ : IsAffineWith Φ L) (hΨ : IsAffineWith Ψ K) : IsAffineWith (Ψ ∘ Φ) (K * L) := by
  intro x y
  simp only [Function.comp_apply]
  rw [hΨ, hΦ, mulVec_mulVec]

theorem isAffineWith_crossingMap {n : ι → ℝ} {c : ℝ} {bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (T : ℝ) : IsAffineWith (crossingMap n c bm bp T) (saltation n bm bp) :=
  crossingMap_sub h T

/-- A crossing with continuous normal component preserves volume and carries the
field before the crossing to the field after it. -/
theorem crossingMap_volume_flux {n : ι → ℝ} {c : ℝ} {bm bp : ι → ℝ} (h : n ⬝ᵥ bm ≠ 0)
    (hflux : n ⬝ᵥ bp = n ⬝ᵥ bm) (T : ℝ) :
    ∃ L, IsAffineWith (crossingMap n c bm bp T) L ∧ L.det = 1 ∧ L *ᵥ bm = bp :=
  ⟨saltation n bm bp, isAffineWith_crossingMap h T, det_saltation_eq_one h hflux,
    saltation_mulVec h⟩

/-- A crossing of a Hamiltonian field `P *ᵥ ∇H` whose Hamiltonian is affine on both
sides and continuous across the face preserves `Ω`. -/
theorem crossingMap_symplectic {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hΩP : Ω * P = 1)
    (hPΩ : P * Ω = 1) {n gm gp : ι → ℝ} {c am ap : ℝ} (hn : n ≠ 0)
    (hagree : ∀ x, n ⬝ᵥ x = c → gp ⬝ᵥ x + ap = gm ⬝ᵥ x + am)
    (h : n ⬝ᵥ (P *ᵥ gm) ≠ 0) (T : ℝ) :
    ∃ L, IsAffineWith (crossingMap n c (P *ᵥ gm) (P *ᵥ gp) T) L ∧ Lᵀ * Ω * L = Ω := by
  obtain ⟨β, hβ⟩ := exists_jump_eq_smul_normal hn hagree
  exact ⟨_, isAffineWith_crossingMap h T, saltation_symplectic hP hΩP hPΩ hβ⟩

theorem IsAffineWith.det_comp {L K : Matrix ι ι ℝ} (hL : L.det = 1) (hK : K.det = 1) :
    (K * L).det = 1 := by
  rw [det_mul, hL, hK, one_mul]

omit [DecidableEq ι] in
theorem IsAffineWith.symplectic_comp {Ω L K : Matrix ι ι ℝ} (hL : Lᵀ * Ω * L = Ω)
    (hK : Kᵀ * Ω * K = Ω) : (K * L)ᵀ * Ω * (K * L) = Ω := by
  calc (K * L)ᵀ * Ω * (K * L) = Lᵀ * (Kᵀ * Ω * K) * L := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Ω := by rw [hK, hL]

/-- The flux form `i_b vol` is carried along a composition. -/
theorem det_updateCol_of_transport {L : Matrix ι ι ℝ} (hL : L.det = 1) {bm bp : ι → ℝ}
    (hb : L *ᵥ bm = bp) (M : Matrix ι ι ℝ) (j : ι) :
    ((L * M).updateCol j bp).det = (M.updateCol j bm).det := by
  rw [← hb, ← mul_updateCol_eq, det_mul, hL, one_mul]

omit [DecidableEq ι] in
/-- Two affine one-forms `θ±(x) = M± *ᵥ x + b±` that agree on the face
`n ⬝ᵥ x = c` have exterior derivatives `Ω± = M±ᵀ - M±` differing by `n ∧ k`. -/
theorem exists_dtheta_jump {n : ι → ℝ} {c : ℝ} {Mm Mp : Matrix ι ι ℝ} {bm bp : ι → ℝ}
    (hn : n ≠ 0) (hagree : ∀ x, n ⬝ᵥ x = c → Mp *ᵥ x + bp = Mm *ᵥ x + bm) :
    ∃ k : ι → ℝ, (Mpᵀ - Mp) - (Mmᵀ - Mm) = vecMulVec n k - vecMulVec k n := by
  have hrow : ∀ i, ∃ β : ℝ, Mp i - Mm i = β • n := fun i =>
    exists_jump_eq_smul_normal (am := bm i) (ap := bp i) hn fun x hx => by
      have := congrFun (hagree x hx) i
      simpa [mulVec, dotProduct_comm] using this
  choose k hk using hrow
  refine ⟨k, ?_⟩
  ext i j
  have hi := congrFun (hk i) j
  have hj := congrFun (hk j) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi hj
  simp only [Matrix.sub_apply, Matrix.transpose_apply, vecMulVec_apply]
  linear_combination hj - hi

/-- Phase-space Lagrangian `L = θ(x) · ẋ - H(x)` with `θ` and `H` affine on each side
of the face and continuous across it. Its Euler–Lagrange field `f±` solves
`Ω± *ᵥ f± = ∇H±` with `Ω± = M±ᵀ - M±`. The exact crossing map is affine with a
linear part `L` that satisfies `Lᵀ * Ω₊ * L = Ω₋`, also when `Ω` is degenerate. -/
theorem crossingMap_presymplectic {n : ι → ℝ} {c : ℝ} {Mm Mp : Matrix ι ι ℝ}
    {bm bp gm gp fm fp : ι → ℝ} {am ap : ℝ} (hn : n ≠ 0)
    (hθ : ∀ x, n ⬝ᵥ x = c → Mp *ᵥ x + bp = Mm *ᵥ x + bm)
    (hH : ∀ x, n ⬝ᵥ x = c → gp ⬝ᵥ x + ap = gm ⬝ᵥ x + am)
    (hfm : (Mmᵀ - Mm) *ᵥ fm = gm) (hfp : (Mpᵀ - Mp) *ᵥ fp = gp)
    (h : n ⬝ᵥ fm ≠ 0) (T : ℝ) :
    ∃ L, IsAffineWith (crossingMap n c fm fp T) L ∧
      Lᵀ * (Mpᵀ - Mp) * L = Mmᵀ - Mm := by
  obtain ⟨k, hk⟩ := exists_dtheta_jump hn hθ
  obtain ⟨β, hβ⟩ := exists_jump_eq_smul_normal hn hH
  have hanti : (Mpᵀ - Mp)ᵀ = -(Mpᵀ - Mp) := by
    rw [transpose_sub, transpose_transpose, neg_sub]
  exact ⟨_, isAffineWith_crossingMap h T,
    saltation_presymplectic hanti hk hfm hfp hβ h⟩

end Geomnum
