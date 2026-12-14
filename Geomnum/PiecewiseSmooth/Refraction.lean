/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.Saltation

/-!
# Crossings with a jump in the Hamiltonian

When the Hamiltonian jumps across an interface, as for a potential step, a
trajectory is continued by a jump map `R` (refraction or reflection, see Tao and
Jin, J. Comput. Phys. 2021, arXiv:2101.11018). Its flow derivative jumps by the
saltation matrix of an impact,

  `S = R + (ℓ ⬝ᵥ f₋)⁻¹ • (f₊ - R f₋) ⊗ ℓ`,

where `ℓ` is the phase-space normal of the interface, `f₋` the field before and
`f₊` the field after the jump, and `R` the derivative of the jump map.

* `jumpSaltation_preserves`: if `R` carries `Ω₋` to `Ω₊` on vectors tangent to the
  interface and `f₊ ⬝ᵥ Ω₊ R w = f₋ ⬝ᵥ Ω₋ w` for those vectors, then
  `Sᵀ Ω₊ S = Ω₋`. The second condition holds when `f± ⬝ᵥ Ω± = dH±` and the energy
  is matched along the interface, `H₊ ∘ R = H₋`.
* `momentumKick_preserves`: in canonical coordinates the derivative of the kick
  `(q, p) ↦ (q, p + λ(q, p) ∇s(q))`, which is the refraction and the reflection map
  at the interface `s(q) = 0`, preserves `dq ∧ dp` on vectors tangent to the
  interface.
-/

open Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Saltation matrix of a crossing with jump map derivative `R`. -/
noncomputable def jumpSaltation (ℓ fm fp : ι → ℝ) (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  R + vecMulVec ((ℓ ⬝ᵥ fm)⁻¹ • (fp - R *ᵥ fm)) ℓ

omit [DecidableEq ι] in
theorem jumpSaltation_mulVec {ℓ fm fp : ι → ℝ} {R : Matrix ι ι ℝ} (h : ℓ ⬝ᵥ fm ≠ 0)
    (u : ι → ℝ) :
    jumpSaltation ℓ fm fp R *ᵥ u =
      R *ᵥ (u - ((ℓ ⬝ᵥ u) / (ℓ ⬝ᵥ fm)) • fm) + ((ℓ ⬝ᵥ u) / (ℓ ⬝ᵥ fm)) • fp := by
  ext i
  simp only [jumpSaltation, add_mulVec, vecMulVec_mulVec, mulVec_sub, mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  field_simp
  ring

/-- A crossing with jump map `R` is presymplectic when `R` is presymplectic on the
interface and matches the energy differential. -/
theorem jumpSaltation_preserves {Ωm Ωp R : Matrix ι ι ℝ} {ℓ fm fp : ι → ℝ}
    (hΩm : Ωmᵀ = -Ωm) (hΩp : Ωpᵀ = -Ωp)
    (hR : ∀ v w, ℓ ⬝ᵥ v = 0 → ℓ ⬝ᵥ w = 0 → (R *ᵥ v) ⬝ᵥ (Ωp *ᵥ (R *ᵥ w)) = v ⬝ᵥ (Ωm *ᵥ w))
    (hf : ∀ w, ℓ ⬝ᵥ w = 0 → fp ⬝ᵥ (Ωp *ᵥ (R *ᵥ w)) = fm ⬝ᵥ (Ωm *ᵥ w))
    (h : ℓ ⬝ᵥ fm ≠ 0) :
    (jumpSaltation ℓ fm fp R)ᵀ * Ωp * jumpSaltation ℓ fm fp R = Ωm := by
  -- bilinear form identity on all pairs of vectors
  have hanti : ∀ (Ω : Matrix ι ι ℝ), Ωᵀ = -Ω → ∀ x y : ι → ℝ,
      x ⬝ᵥ (Ω *ᵥ y) = -(y ⬝ᵥ (Ω *ᵥ x)) := fun Ω hΩ x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΩ, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hself : ∀ (Ω : Matrix ι ι ℝ), Ωᵀ = -Ω → ∀ x : ι → ℝ, x ⬝ᵥ (Ω *ᵥ x) = 0 :=
    fun Ω hΩ x => dotProduct_mulVec_self_of_antisymm hΩ x
  set S := jumpSaltation ℓ fm fp R
  have key : ∀ u u' : ι → ℝ, (S *ᵥ u) ⬝ᵥ (Ωp *ᵥ (S *ᵥ u')) = u ⬝ᵥ (Ωm *ᵥ u') := by
    intro u u'
    set c := (ℓ ⬝ᵥ u) / (ℓ ⬝ᵥ fm)
    set c' := (ℓ ⬝ᵥ u') / (ℓ ⬝ᵥ fm)
    set v := u - c • fm
    set v' := u' - c' • fm
    have hv : ℓ ⬝ᵥ v = 0 := by
      simp only [v, c, dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [div_mul_cancel₀ _ h, sub_self]
    have hv' : ℓ ⬝ᵥ v' = 0 := by
      simp only [v', c', dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [div_mul_cancel₀ _ h, sub_self]
    have hu : u = v + c • fm := by simp [v]
    have hu' : u' = v' + c' • fm := by simp [v']
    rw [jumpSaltation_mulVec h, jumpSaltation_mulVec h]
    change (R *ᵥ v + c • fp) ⬝ᵥ (Ωp *ᵥ (R *ᵥ v' + c' • fp)) = u ⬝ᵥ (Ωm *ᵥ u')
    rw [hu, hu']
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    have e1 := hR v v' hv hv'
    have e2 := hf v' hv'
    have e3 : (R *ᵥ v) ⬝ᵥ (Ωp *ᵥ fp) = -(fm ⬝ᵥ (Ωm *ᵥ v)) := by
      rw [hanti Ωp hΩp, hf v hv]
    have e4 : v ⬝ᵥ (Ωm *ᵥ fm) = -(fm ⬝ᵥ (Ωm *ᵥ v)) := hanti Ωm hΩm v fm
    rw [e1, e2, e3, e4, hself Ωp hΩp fp, hself Ωm hΩm fm]
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  have hr : Pi.single i 1 ⬝ᵥ (Ωm *ᵥ Pi.single j 1) = Ωm i j := by
    simp [single_dotProduct, mulVec_single]
  rw [hr] at this
  rw [← this]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Geomnum

namespace Geomnum

variable {κ : Type*} [Fintype κ]

/-- The canonical form `ω((a, b), (c, d)) = a ⬝ᵥ d - b ⬝ᵥ c` on `(q, p)`. -/
def canonicalForm (a b c d : κ → ℝ) : ℝ := a ⬝ᵥ d - b ⬝ᵥ c

/-- Derivative of the momentum kick `(q, p) ↦ (q, p + λ ν(q))` at a point of the interface
with normal `ν = ∇s`, Hessian `K = D²s` and kick strength `λ` with gradient `(g_q, g_p)`. -/
def kickDeriv (ν gq gp : κ → ℝ) (lam : ℝ) (K : Matrix κ κ ℝ) (a b : κ → ℝ) :
    (κ → ℝ) × (κ → ℝ) :=
  (a, b + (gq ⬝ᵥ a + gp ⬝ᵥ b) • ν + lam • (K *ᵥ a))

/-- The momentum kick preserves `dq ∧ dp` on vectors tangent to the interface. This
covers refraction (`λ` chosen so that `H₊ ∘ R = H₋`) and reflection
(`λ = -2 (p ⬝ᵥ ν)/(ν ⬝ᵥ ν)` for `H = |p|²/2 + V`). -/
theorem momentumKick_preserves {ν gq gp : κ → ℝ} {lam : ℝ} {K : Matrix κ κ ℝ} (hK : Kᵀ = K)
    {a b c d : κ → ℝ} (ha : ν ⬝ᵥ a = 0) (hc : ν ⬝ᵥ c = 0) :
    canonicalForm (kickDeriv ν gq gp lam K a b).1 (kickDeriv ν gq gp lam K a b).2
      (kickDeriv ν gq gp lam K c d).1 (kickDeriv ν gq gp lam K c d).2 = canonicalForm a b c d := by
  have hsym : a ⬝ᵥ (K *ᵥ c) = (K *ᵥ a) ⬝ᵥ c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]
  have ha' : a ⬝ᵥ ν = 0 := by rw [dotProduct_comm]; exact ha
  simp only [canonicalForm, kickDeriv, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, ha', hc, hsym]
  ring

end Geomnum
