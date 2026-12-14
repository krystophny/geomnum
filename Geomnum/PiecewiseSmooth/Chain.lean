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

end Geomnum
