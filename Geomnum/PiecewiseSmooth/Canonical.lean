/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.FlowMap

/-!
# Piecewise-smooth Hamiltonians with a constant symplectic form

Cell `i` carries a `C²` Hamiltonian `H i` and the field `f = P ∇H` for a constant
antisymmetric `P` with inverse `Ω`. Neighbouring Hamiltonians agree on the face between
their cells, so `H` is continuous and only its gradient jumps.

* `hamField_preservesAlong`: each cell flow preserves `Ω`.
* `energy_const`: `H` is constant along each cell orbit.
* `canonical_chain_preserves`: the flow map through `k` transversal faces has a derivative
  `D` with `Dᵀ Ω D = Ω`.
* `canonical_chain_energy`: the energy at the end equals the energy at the start.
-/

open Set Filter Topology Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamiltonian field `P ∇H`. -/
noncomputable def hamField (P : Matrix ι ι ℝ) (H : (ι → ℝ) → ℝ) (z : ι → ℝ) : ι → ℝ :=
  P *ᵥ grad H z

theorem grad_dotProduct (H : (ι → ℝ) → ℝ) (z v : ι → ℝ) :
    grad H z ⬝ᵥ v = fderiv ℝ H z v := by
  rw [clm_eq_dotProduct (fderiv ℝ H z) v]
  rfl

theorem contDiff_grad {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) : ContDiff ℝ 1 (grad H) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  exact contDiff_pi.2 fun i => h1.clm_apply contDiff_const

theorem contDiff_hamField (P : Matrix ι ι ℝ) {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (hamField P H) :=
  (Matrix.mulVecLin P).toContinuousLinearMap.contDiff.comp (contDiff_grad hH)

theorem hasFDerivAt_hamField (P : Matrix ι ι ℝ) {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    (y : ι → ℝ) : HasFDerivAt (hamField P H) (fderiv ℝ (hamField P H) y) y :=
  ((contDiff_hamField P hH).differentiable one_ne_zero y).hasFDerivAt

theorem continuous_fderiv_hamField (P : Matrix ι ι ℝ) {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) : Continuous (fderiv ℝ (hamField P H)) :=
  (contDiff_hamField P hH).continuous_fderiv one_ne_zero

theorem PreservesAlong.neg {f : (ι → ℝ) → ι → ℝ}
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {U : Set (ι → ℝ)} {Ω : (ι → ℝ) → Matrix ι ι ℝ}
    (h : PreservesAlong f f' U Ω) : PreservesAlong f f' U (fun y => -Ω y) := by
  intro φ M L hφU hφ hM0 hM s hs
  have := h hφU hφ hM0 hM s hs
  simp only [Matrix.mul_neg, Matrix.neg_mul, this]

theorem transpose_inv_of_antisymm {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1) :
    Ωᵀ = -Ω := by
  have h1 : (-Ωᵀ) * P = 1 := by
    have : Ωᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPΩ, Matrix.transpose_one]
    rw [hP, Matrix.mul_neg] at this
    rw [Matrix.neg_mul]; exact this
  have h2 : -Ωᵀ = Ω := by
    calc -Ωᵀ = -Ωᵀ * (P * Ω) := by rw [hPΩ, Matrix.mul_one]
      _ = (-Ωᵀ * P) * Ω := by rw [Matrix.mul_assoc]
      _ = Ω := by rw [h1, Matrix.one_mul]
  calc Ωᵀ = -(-Ωᵀ) := by rw [neg_neg]
    _ = -Ω := by rw [h2]

theorem mulVec_dotProduct_neg_inv {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    (g v : ι → ℝ) : (P *ᵥ g) ⬝ᵥ (-Ω *ᵥ v) = g ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hP, Matrix.neg_mulVec,
    Matrix.neg_mulVec, mulVec_neg, neg_neg, mulVec_mulVec, hPΩ, one_mulVec, dotProduct_comm]

/-- The flow of `P ∇H` preserves `Ω = P⁻¹`. -/
theorem hamField_preservesAlong {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) :
    PreservesAlong (hamField P H) (fderiv ℝ (hamField P H)) univ (fun _ => Ω) := by
  have h := preservesAlong_of_constant (Ω := -Ω) (f' := fderiv ℝ (hamField P H)) (H := H)
    isOpen_univ (fun y _ => hasFDerivAt_hamField P hH y)
    (by rw [Matrix.transpose_neg, transpose_inv_of_antisymm hP hPΩ])
    (fun y _ => hH.contDiffAt) (fun y _ v => by
      rw [← grad_dotProduct, hamField, mulVec_dotProduct_neg_inv hP hPΩ])
  simpa using h.neg

/-- `H` is constant along every orbit of `P ∇H`. -/
theorem energy_const {P : Matrix ι ι ℝ} (hP : Pᵀ = -P) {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) {φ : ℝ → ι → ℝ} {L : ℝ}
    (hφ : ∀ s ∈ Icc 0 L, HasDerivWithinAt φ (hamField P H (φ s)) (Icc 0 L) s) :
    ∀ s ∈ Icc 0 L, H (φ s) = H (φ 0) := by
  have hd : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s => H (φ s)) 0 (Icc 0 L) s := fun s hs => by
    have h := ((hH.differentiable two_ne_zero) (φ s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hφ s hs)
    have h0 : fderiv ℝ H (φ s) (hamField P H (φ s)) = 0 := by
      rw [← grad_dotProduct, hamField, dotProduct_mulVec_self_of_antisymm hP]
    rwa [h0] at h
  refine constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt) ?_
  intro s hs
  exact ((hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs))

/-- **Orbit through `k` faces of a piecewise-smooth Hamiltonian.** Cell `i` has a `C²`
Hamiltonian `H i`, neighbouring Hamiltonians agree on the face `n i ⬝ᵥ x = c i`, and the
orbit crosses every face transversally. The composition of the `k` segment flow maps
(`chain_preserves_of_orbits`) has a derivative at the start point that preserves `Ω`. -/
theorem canonical_chain_preserves {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {H : ℕ → (ι → ℝ) → ℝ} {n : ℕ → ι → ℝ} {c : ℕ → ℝ} (k : ℕ)
    (hH : ∀ i, ContDiff ℝ 2 (H i)) (hn : ∀ i < k, n i ≠ 0)
    (hagree : ∀ i < k, ∀ x, n i ⬝ᵥ x = c i → H (i + 1) x = H i x)
    {ψ χ : ℕ → ℝ → ι → ℝ} {Lm Lp s t : ℕ → ℝ}
    (hψ : ∀ i < k, ∀ τ ∈ Icc 0 (Lm i),
      HasDerivWithinAt (ψ i) (hamField P (H i) (ψ i τ)) (Icc 0 (Lm i)) τ)
    (hs : ∀ i < k, s i ∈ Ioo 0 (Lm i)) (hz : ∀ i < k, n i ⬝ᵥ ψ i (s i) = c i)
    (htrans : ∀ i < k, n i ⬝ᵥ hamField P (H i) (ψ i (s i)) ≠ 0)
    (hχ : ∀ i < k, ∀ τ ∈ Icc 0 (Lp i),
      HasDerivWithinAt (χ i) (hamField P (H (i + 1)) (χ i τ)) (Icc 0 (Lp i)) τ)
    (hχ0 : ∀ i < k, χ i 0 = ψ i (s i)) (ht : ∀ i < k, t i - s i ∈ Ioo 0 (Lp i))
    (hnext : ∀ i < k, χ i (t i - s i) = ψ (i + 1) 0) :
    ∃ g : ℕ → (ι → ℝ) → ι → ℝ,
      (∀ i < k, ∃ Φm Φp : (ι → ℝ) → ℝ → ι → ℝ, ∃ T : (ι → ℝ) → ℝ,
        g i = (fun x => Φp (Φm x (T x)) (t i - T x)) ∧ Φm (ψ i 0) = ψ i ∧
        Φp (ψ i (s i)) = χ i ∧
        (∀ᶠ x in 𝓝 (ψ i 0), Φm x 0 = x ∧ ∀ τ ∈ Icc 0 (Lm i),
          HasDerivWithinAt (Φm x) (hamField P (H i) (Φm x τ)) (Icc 0 (Lm i)) τ) ∧
        (∀ᶠ y in 𝓝 (ψ i (s i)), Φp y 0 = y ∧ ∀ τ ∈ Icc 0 (Lp i),
          HasDerivWithinAt (Φp y) (hamField P (H (i + 1)) (Φp y τ)) (Icc 0 (Lp i)) τ) ∧
        T (ψ i 0) = s i ∧ ContDiffAt ℝ 1 T (ψ i 0) ∧
        ∀ᶠ x in 𝓝 (ψ i 0), n i ⬝ᵥ Φm x (T x) = c i) ∧
      chainMap g k (ψ 0 0) = ψ k 0 ∧
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (chainMap g k) D (ψ 0 0) ∧
        (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ω *
          LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ω := by
  have hΩP : Ω * P = 1 := mul_eq_one_comm.mp hPΩ
  exact chain_preserves_of_orbits (f := fun i => hamField P (H i))
    (f' := fun i => fderiv ℝ (hamField P (H i))) (U := fun _ => univ) (Ω := fun _ _ => Ω) k
    (fun _ => isOpen_univ) (fun i y _ => hasFDerivAt_hamField P (hH i) y)
    (fun i => (continuous_fderiv_hamField P (hH i)).continuousOn)
    (fun i => hamField_preservesAlong hP hPΩ (hH i)) hψ (fun _ _ _ _ => mem_univ _) hs hz
    htrans (fun i hi => saltation_of_agree hP hΩP hPΩ (hn i hi) (hagree i hi) (hz i hi)
      ((hH i).differentiable two_ne_zero _) ((hH (i + 1)).differentiable two_ne_zero _))
    hχ (fun _ _ _ _ => mem_univ _) hχ0 ht hnext

/-- **One face with global flows.** For `C²` Hamiltonians `H₋`, `H₊` that agree on the face
`n ⬝ᵥ x = c`, global flows `Φ±` of `P ∇H±` and an orbit that meets the face transversally
at time `s₀ > 0`, the hitting time `T` is `C¹` and the time-`t` flow map
`x ↦ Φ₊ (Φ₋ x (T x)) (t - T x)`, `t > s₀`, has a derivative `D` with `Dᵀ Ω D = Ω`. -/
theorem canonical_flowMap_preserves {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {Hm Hp : (ι → ℝ) → ℝ} (hHm : ContDiff ℝ 2 Hm) (hHp : ContDiff ℝ 2 Hp) {n : ι → ℝ} {c : ℝ}
    (hn : n ≠ 0) (hagree : ∀ x, n ⬝ᵥ x = c → Hp x = Hm x)
    {Φm Φp : (ι → ℝ) → ℝ → ι → ℝ}
    (hΦm : ∀ x s, HasDerivAt (Φm x) (hamField P Hm (Φm x s)) s) (hΦm0 : ∀ x, Φm x 0 = x)
    (hΦp : ∀ y s, HasDerivAt (Φp y) (hamField P Hp (Φp y s)) s) (hΦp0 : ∀ y, Φp y 0 = y)
    {z₀ : ι → ℝ} {s₀ t : ℝ} (hs₀ : 0 < s₀) (hst : s₀ < t) (hz : n ⬝ᵥ Φm z₀ s₀ = c)
    (htrans : n ⬝ᵥ hamField P Hm (Φm z₀ s₀) ≠ 0) :
    ∃ T : (ι → ℝ) → ℝ, T z₀ = s₀ ∧ ContDiffAt ℝ 1 T z₀ ∧
      (∀ᶠ x in 𝓝 z₀, n ⬝ᵥ Φm x (T x) = c) ∧
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ,
        HasFDerivAt (fun x => Φp (Φm x (T x)) (t - T x)) D z₀ ∧
        (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ω *
            LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ω := by
  have hΩP : Ω * P = 1 := mul_eq_one_comm.mp hPΩ
  exact flowMap_preserves (Ωm := fun _ => Ω) (Ωp := fun _ => Ω) (Lm := s₀ + 1)
    (Lp := t - s₀ + 1) isOpen_univ (fun y _ => hasFDerivAt_hamField P hHm y)
    (continuous_fderiv_hamField P hHm).continuousOn isOpen_univ
    (fun y _ => hasFDerivAt_hamField P hHp y) (continuous_fderiv_hamField P hHp).continuousOn
    (hamField_preservesAlong hP hPΩ hHm) (hamField_preservesAlong hP hPΩ hHp)
    (Eventually.of_forall fun x => ⟨hΦm0 x, fun s _ => (hΦm x s).hasDerivWithinAt⟩)
    (fun _ _ => mem_univ _) ⟨hs₀, by linarith⟩ hz htrans
    (saltation_of_agree hP hΩP hPΩ hn hagree hz ((hHm.differentiable two_ne_zero) _)
      ((hHp.differentiable two_ne_zero) _))
    (Eventually.of_forall fun y => ⟨hΦp0 y, fun s _ => (hΦp y s).hasDerivWithinAt⟩)
    (fun _ _ => mem_univ _) ⟨by linarith, by linarith⟩

/-- **Energy through `k` faces.** Along the same orbit the energy at the start of every
segment equals the energy at the start. -/
theorem canonical_chain_energy {P : Matrix ι ι ℝ} (hP : Pᵀ = -P)
    {H : ℕ → (ι → ℝ) → ℝ} {n : ℕ → ι → ℝ} {c : ℕ → ℝ} (k : ℕ)
    (hH : ∀ i, ContDiff ℝ 2 (H i))
    (hagree : ∀ i < k, ∀ x, n i ⬝ᵥ x = c i → H (i + 1) x = H i x)
    {ψ χ : ℕ → ℝ → ι → ℝ} {Lm Lp s t : ℕ → ℝ}
    (hψ : ∀ i < k, ∀ τ ∈ Icc 0 (Lm i),
      HasDerivWithinAt (ψ i) (hamField P (H i) (ψ i τ)) (Icc 0 (Lm i)) τ)
    (hs : ∀ i < k, s i ∈ Ioo 0 (Lm i)) (hz : ∀ i < k, n i ⬝ᵥ ψ i (s i) = c i)
    (hχ : ∀ i < k, ∀ τ ∈ Icc 0 (Lp i),
      HasDerivWithinAt (χ i) (hamField P (H (i + 1)) (χ i τ)) (Icc 0 (Lp i)) τ)
    (hχ0 : ∀ i < k, χ i 0 = ψ i (s i)) (ht : ∀ i < k, t i - s i ∈ Ioo 0 (Lp i))
    (hnext : ∀ i < k, χ i (t i - s i) = ψ (i + 1) 0) :
    ∀ i ≤ k, H i (ψ i 0) = H 0 (ψ 0 0) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hik : i < k := by omega
    rw [← ih (by omega), ← hnext i hik,
      energy_const hP (hH (i + 1)) (hχ i hik) _ (Ioo_subset_Icc_self (ht i hik)), hχ0 i hik,
      hagree i hik _ (hz i hik),
      energy_const hP (hH i) (hψ i hik) _ ⟨(hs i hik).1.le, (hs i hik).2.le⟩]

omit [DecidableEq ι] in
/-- A function invariant under translations along `e` has zero derivative along `e`. -/
theorem fderiv_eq_zero_of_invariant {H : (ι → ℝ) → ℝ} {e z : ι → ℝ}
    (hinv : ∀ y (r : ℝ), H (y + r • e) = H y) (hd : DifferentiableAt ℝ H z) :
    fderiv ℝ H z e = 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hH : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • e) := by simpa using hd.hasFDerivAt
  have h1 := hH.comp_hasDerivAt (0 : ℝ) hl
  have h0 : HasDerivAt (fun r : ℝ => H (z + r • e)) 0 0 := by
    simp only [hinv]
    exact hasDerivAt_const _ _
  exact h1.unique h0

/-- **Momentum of a cyclic coordinate.** If `H` is invariant under translations along `e`,
then `μ(z) = (Ω e) ⬝ᵥ z` is constant along every orbit of `P ∇H`. -/
theorem momentum_const {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {H : (ι → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) {e : ι → ℝ}
    (hinv : ∀ y (r : ℝ), H (y + r • e) = H y) {φ : ℝ → ι → ℝ} {L : ℝ}
    (hφ : ∀ s ∈ Icc 0 L, HasDerivWithinAt φ (hamField P H (φ s)) (Icc 0 L) s) :
    ∀ s ∈ Icc 0 L, (Ω *ᵥ e) ⬝ᵥ φ s = (Ω *ᵥ e) ⬝ᵥ φ 0 := by
  have hd : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s => (Ω *ᵥ e) ⬝ᵥ φ s) 0 (Icc 0 L) s :=
    fun s hs => by
      have h := (dotL (Ω *ᵥ e)).hasFDerivAt.comp_hasDerivWithinAt s (hφ s hs)
      have h0 : dotL (Ω *ᵥ e) (hamField P H (φ s)) = 0 := by
        have key := mulVec_dotProduct_neg_inv hP hPΩ (grad H (φ s)) e
        rw [Matrix.neg_mulVec, dotProduct_neg, grad_dotProduct,
          fderiv_eq_zero_of_invariant hinv ((hH.differentiable two_ne_zero) _)] at key
        rw [dotL_apply, hamField, dotProduct_comm]
        linarith
      simp only [Function.comp_def, dotL_apply] at h
      rwa [← dotL_apply, h0] at h
  refine constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt) ?_
  intro s hs
  exact (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

/-- **Cyclic momentum through `k` faces.** If every cell Hamiltonian is invariant under
translations along `e`, then `(Ω e) ⬝ᵥ z` at the start of every segment equals its value
at the start. -/
theorem canonical_chain_momentum {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hPΩ : P * Ω = 1)
    {H : ℕ → (ι → ℝ) → ℝ} (k : ℕ) (hH : ∀ i, ContDiff ℝ 2 (H i)) {e : ι → ℝ}
    (hinv : ∀ i, ∀ y (r : ℝ), H i (y + r • e) = H i y)
    {ψ χ : ℕ → ℝ → ι → ℝ} {Lm Lp s t : ℕ → ℝ}
    (hψ : ∀ i < k, ∀ τ ∈ Icc 0 (Lm i),
      HasDerivWithinAt (ψ i) (hamField P (H i) (ψ i τ)) (Icc 0 (Lm i)) τ)
    (hs : ∀ i < k, s i ∈ Ioo 0 (Lm i))
    (hχ : ∀ i < k, ∀ τ ∈ Icc 0 (Lp i),
      HasDerivWithinAt (χ i) (hamField P (H (i + 1)) (χ i τ)) (Icc 0 (Lp i)) τ)
    (hχ0 : ∀ i < k, χ i 0 = ψ i (s i)) (ht : ∀ i < k, t i - s i ∈ Ioo 0 (Lp i))
    (hnext : ∀ i < k, χ i (t i - s i) = ψ (i + 1) 0) :
    ∀ i ≤ k, (Ω *ᵥ e) ⬝ᵥ ψ i 0 = (Ω *ᵥ e) ⬝ᵥ ψ 0 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hik : i < k := by omega
    rw [← ih (by omega), ← hnext i hik,
      momentum_const hP hPΩ (hH (i + 1)) (hinv (i + 1)) (hχ i hik) _
        (Ioo_subset_Icc_self (ht i hik)), hχ0 i hik,
      momentum_const hP hPΩ (hH i) (hinv i) (hψ i hik) _ ⟨(hs i hik).1.le, (hs i hik).2.le⟩]

end Geomnum
