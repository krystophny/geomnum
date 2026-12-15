/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.InitialData
import Geomnum.Flows.PresymplecticMatrix
import Geomnum.PiecewiseSmooth.CrossingDerivative
import Geomnum.PiecewiseSmooth.Crossing

/-!
# Flow maps across a transversal face preserve a 2-form

Two cells `-` and `+` share the face `n ⬝ᵥ x = c`. Each cell has a `C¹` vector field
`f±` on an open set `U±` and a matrix field `Ω±` that its flow preserves
(`PreservesAlong`). If the saltation matrix at the crossing point `z` carries
`Ω₊(z)` to `Ω₋(z)`, then the time-`t` flow map

  `x ↦ Φ₊ (Φ₋ x (T x)) (t - T x)`

has a derivative `D` at the start point `z₀` with `Dᵀ Ω₊(z₁) D = Ω₋(z₀)`
(`flowMap_preserves_of_orbits`). Only the two orbits through `z₀` and through `z` are
assumed. The flows from nearby points, the `C¹` hitting time `T` and the variational
equation come from `Geomnum.Flows.InitialData`.

`preservesAlong_of_hamiltonian` gives `PreservesAlong` for the flow of a Hamiltonian
field of a closed form, and `saltation_canonical` gives the face condition for a
constant symplectic form and a Hamiltonian that is continuous across the face.
-/

open Set Filter Topology Matrix

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The functional `x ↦ n ⬝ᵥ x`. -/
noncomputable def dotL (n : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, n i • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
theorem dotL_apply (n x : ι → ℝ) : dotL n x = n ⬝ᵥ x := by
  simp [dotL, dotProduct]

theorem dotL_single (n : ι → ℝ) : (fun i => dotL n (Pi.single i 1)) = n := by
  ext i
  simp [dotL_apply]

/-- The flow of `f` on `U` carries `Ω` at the start of every orbit to `Ω` along it: the
matrix of every solution `M` of the variational equation with `M 0 = 1` satisfies
`M(s)ᵀ Ω(φ s) M(s) = Ω(φ 0)`. -/
def PreservesAlong (f : (ι → ℝ) → ι → ℝ) (f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ)
    (U : Set (ι → ℝ)) (Ω : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ ⦃φ : ℝ → ι → ℝ⦄ ⦃M : ℝ → (ι → ℝ) →L[ℝ] ι → ℝ⦄ ⦃L : ℝ⦄,
    (∀ s ∈ Icc 0 L, φ s ∈ U) →
    (∀ s ∈ Icc 0 L, HasDerivWithinAt φ (f (φ s)) (Icc 0 L) s) → M 0 = 1 →
    (∀ s ∈ Icc 0 L, HasDerivWithinAt M ((f' (φ s)).comp (M s)) (Icc 0 L) s) →
    ∀ s ∈ Icc 0 L, (LinearMap.toMatrix' (M s : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ω (φ s) *
      LinearMap.toMatrix' (M s : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ω (φ 0)

/-- The flow of a Hamiltonian field `f` of a closed antisymmetric `Ω` preserves `Ω`. -/
theorem preservesAlong_of_hamiltonian {Ω : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {H : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y)
    (hΩ : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => Ω y i j) y)
    (hanti : ∀ y ∈ U, (Ω y)ᵀ = -Ω y)
    (hclosed : ∀ y ∈ U, ∀ u v w, v ⬝ᵥ (dMat Ω y u *ᵥ w) + w ⬝ᵥ (dMat Ω y v *ᵥ u) +
      u ⬝ᵥ (dMat Ω y w *ᵥ v) = 0)
    (hH : ∀ y ∈ U, ContDiffAt ℝ 2 H y)
    (hham : ∀ y ∈ U, ∀ v, f y ⬝ᵥ (Ω y *ᵥ v) = fderiv ℝ H y v) :
    PreservesAlong f f' U Ω := by
  intro φ M L hφU hφ hM0 hM s hs
  have hsub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc le_rfl hs.2
  have hM' : ∀ τ ∈ Icc 0 s, HasDerivWithinAt M ((fderiv ℝ f (φ τ)).comp (M τ)) (Icc 0 s) τ :=
    fun τ hτ => by
      rw [(hf _ (hφU τ (hsub hτ))).fderiv]
      exact (hM τ (hsub hτ)).mono hsub
  have h := variational_preserves_matrix hU hΩ hanti hclosed
    (fun y hy => (hf y hy).differentiableAt) hH hham
    (M := fun τ => LinearMap.toMatrix' (M τ : (ι → ℝ) →ₗ[ℝ] ι → ℝ)) hs.1
    (fun τ hτ => hφU τ (hsub hτ)) (fun τ hτ => (hφ τ (hsub hτ)).mono hsub)
    (fun τ hτ i j => hasDerivWithinAt_toMatrix' (hM' τ hτ) i j)
  rw [h, hM0]
  simp

/-- The flow of a Hamiltonian field of a constant antisymmetric `Ω` preserves `Ω`. -/
theorem preservesAlong_of_constant {Ω : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {H : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hanti : Ωᵀ = -Ω)
    (hH : ∀ y ∈ U, ContDiffAt ℝ 2 H y)
    (hham : ∀ y ∈ U, ∀ v, f y ⬝ᵥ (Ω *ᵥ v) = fderiv ℝ H y v) :
    PreservesAlong f f' U (fun _ => Ω) := by
  have hd : ∀ y w, dMat (fun _ => Ω) y w = 0 := fun y w => by
    ext i j
    simp [dMat]
  exact preservesAlong_of_hamiltonian hU hf (fun _ _ _ _ => differentiableAt_const _)
    (fun _ _ => hanti) (fun y _ u v w => by simp [hd]) hH hham

/-- At a point where two Hamiltonians agree to first order along the face, a constant
symplectic form is preserved by the saltation matrix: if `P = Ω⁻¹` is antisymmetric,
`f± = P ∇H±` and `∇H₊ - ∇H₋ = β n`, then `Sᵀ Ω S = Ω`. -/
theorem saltation_canonical {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hΩP : Ω * P = 1)
    (hPΩ : P * Ω = 1) {n gm gp : ι → ℝ} {β : ℝ} (hjump : gp - gm = β • n) :
    (saltation n (P *ᵥ gm) (P *ᵥ gp))ᵀ * Ω * saltation n (P *ᵥ gm) (P *ᵥ gp) = Ω :=
  saltation_symplectic hP hΩP hPΩ hjump

/-- Two functions that agree on the hyperplane `n ⬝ᵥ x = c` and are differentiable at one
of its points have gradients there that differ by a multiple of `n`. -/
theorem exists_gradient_jump {Hm Hp : (ι → ℝ) → ℝ} {n x₀ : ι → ℝ} {c : ℝ} (hn : n ≠ 0)
    (hagree : ∀ x, n ⬝ᵥ x = c → Hp x = Hm x) (hx₀ : n ⬝ᵥ x₀ = c)
    (hm : DifferentiableAt ℝ Hm x₀) (hp : DifferentiableAt ℝ Hp x₀) :
    ∃ β : ℝ, (fun i => fderiv ℝ Hp x₀ (Pi.single i 1)) -
      (fun i => fderiv ℝ Hm x₀ (Pi.single i 1)) = β • n := by
  set d : ι → ℝ := (fun i => fderiv ℝ Hp x₀ (Pi.single i 1)) -
    (fun i => fderiv ℝ Hm x₀ (Pi.single i 1))
  have hd : ∀ u, d ⬝ᵥ u = (fderiv ℝ Hp x₀ - fderiv ℝ Hm x₀) u := fun u => by
    rw [clm_eq_dotProduct (fderiv ℝ Hp x₀ - fderiv ℝ Hm x₀) u]
    congr 1
  refine ⟨(d ⬝ᵥ n) / (n ⬝ᵥ n), eq_smul_of_orthogonal hn fun u hu => ?_⟩
  -- along a tangent direction the difference `Hp - Hm` vanishes identically
  have hline : ∀ s : ℝ, (Hp - Hm) (x₀ + s • u) = 0 := fun s => by
    have : n ⬝ᵥ (x₀ + s • u) = c := by
      rw [dotProduct_add, dotProduct_smul, hu, hx₀]; simp
    simp [hagree _ this]
  have hg : HasDerivAt (fun s : ℝ => (Hp - Hm) (x₀ + s • u))
      ((fderiv ℝ Hp x₀ - fderiv ℝ Hm x₀) u) 0 := by
    have hpm : HasFDerivAt (Hp - Hm) (fderiv ℝ Hp x₀ - fderiv ℝ Hm x₀) x₀ :=
      hp.hasFDerivAt.sub hm.hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => x₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
    have hpm' : HasFDerivAt (Hp - Hm) (fderiv ℝ Hp x₀ - fderiv ℝ Hm x₀)
        (x₀ + (0 : ℝ) • u) := by simpa using hpm
    exact hpm'.comp_hasDerivAt (0 : ℝ) hl
  have h0 : HasDerivAt (fun s : ℝ => (Hp - Hm) (x₀ + s • u)) 0 0 := by
    simp only [hline]
    exact hasDerivAt_const _ _
  rw [hd, hg.unique h0]

/-- Gradient vector of `H` at `y`. -/
noncomputable def grad (H : (ι → ℝ) → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i => fderiv ℝ H y (Pi.single i 1)

/-- **Face condition for a constant symplectic form.** If `P = Ω⁻¹` is antisymmetric, the
fields at a face point are `f± = P ∇H±`, and `H₊ = H₋` on the face, then the saltation
matrix preserves `Ω`. -/
theorem saltation_of_agree {P Ω : Matrix ι ι ℝ} (hP : Pᵀ = -P) (hΩP : Ω * P = 1)
    (hPΩ : P * Ω = 1) {Hm Hp : (ι → ℝ) → ℝ} {n z : ι → ℝ} {c : ℝ} (hn : n ≠ 0)
    (hagree : ∀ x, n ⬝ᵥ x = c → Hp x = Hm x) (hz : n ⬝ᵥ z = c)
    (hm : DifferentiableAt ℝ Hm z) (hp : DifferentiableAt ℝ Hp z) :
    (saltation n (P *ᵥ grad Hm z) (P *ᵥ grad Hp z))ᵀ * Ω *
      saltation n (P *ᵥ grad Hm z) (P *ᵥ grad Hp z) = Ω := by
  obtain ⟨β, hβ⟩ := exists_gradient_jump hn hagree hz hm hp
  exact saltation_canonical hP hΩP hPΩ hβ

/-- **Flow map across a transversal face, given the flows.** `Φm x` and `Φp y` solve the
two cell equations from every `x` near `z₀` and every `y` near the crossing point
`z = Φm z₀ s₀`. The time-`t` flow map across the face has a derivative at `z₀` that carries
`Ω₋` at `z₀` to `Ω₊` at the end point. -/
theorem flowMap_preserves {fm fp : (ι → ℝ) → ι → ℝ}
    {fm' fp' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {Um Up : Set (ι → ℝ)}
    {Ωm Ωp : (ι → ℝ) → Matrix ι ι ℝ} {n : ι → ℝ} {c : ℝ}
    (hUm : IsOpen Um) (hfm : ∀ y ∈ Um, HasFDerivAt fm (fm' y) y) (hfm' : ContinuousOn fm' Um)
    (hUp : IsOpen Up) (hfp : ∀ y ∈ Up, HasFDerivAt fp (fp' y) y) (hfp' : ContinuousOn fp' Up)
    (hcm : PreservesAlong fm fm' Um Ωm) (hcp : PreservesAlong fp fp' Up Ωp)
    {Φm Φp : (ι → ℝ) → ℝ → ι → ℝ} {z₀ : ι → ℝ} {Lm Lp s₀ t : ℝ}
    (hΦm : ∀ᶠ x in 𝓝 z₀, Φm x 0 = x ∧ ∀ s ∈ Icc 0 Lm,
      HasDerivWithinAt (Φm x) (fm (Φm x s)) (Icc 0 Lm) s)
    (hlm : ∀ s ∈ Icc 0 Lm, Φm z₀ s ∈ Um)
    (hs₀ : s₀ ∈ Ioo 0 Lm) (hz : n ⬝ᵥ Φm z₀ s₀ = c) (htrans : n ⬝ᵥ fm (Φm z₀ s₀) ≠ 0)
    (hface : (saltation n (fm (Φm z₀ s₀)) (fp (Φm z₀ s₀)))ᵀ * Ωp (Φm z₀ s₀) *
      saltation n (fm (Φm z₀ s₀)) (fp (Φm z₀ s₀)) = Ωm (Φm z₀ s₀))
    (hΦp : ∀ᶠ y in 𝓝 (Φm z₀ s₀), Φp y 0 = y ∧ ∀ s ∈ Icc 0 Lp,
      HasDerivWithinAt (Φp y) (fp (Φp y s)) (Icc 0 Lp) s)
    (hlp : ∀ s ∈ Icc 0 Lp, Φp (Φm z₀ s₀) s ∈ Up)
    (ht : t - s₀ ∈ Ioo 0 Lp) :
    ∃ T : (ι → ℝ) → ℝ, T z₀ = s₀ ∧ ContDiffAt ℝ 1 T z₀ ∧
      (∀ᶠ x in 𝓝 z₀, n ⬝ᵥ Φm x (T x) = c) ∧
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ,
        HasFDerivAt (fun x => Φp (Φm x (T x)) (t - T x)) D z₀ ∧
        (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ωp (Φp (Φm z₀ s₀) (t - s₀)) *
            LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ωm z₀ := by
  have hLm : 0 ≤ Lm := hs₀.1.le.trans hs₀.2.le
  have hLp : 0 ≤ Lp := ht.1.le.trans ht.2.le
  set z := Φm z₀ s₀
  obtain ⟨h0m, hψm⟩ := hΦm.self_of_nhds
  obtain ⟨h0p, hψp⟩ := hΦp.self_of_nhds
  -- cell `-`: variational solution, joint derivative, `C¹`
  obtain ⟨Mm, hMm0, hMm⟩ := exists_variational (φ := Φm) (x₀ := z₀) hLm hfm'
    (fun s hs => (hψm s hs).continuousWithinAt) hlm
  have hDm := hasFDerivAt_uncurry_of_variational hLm hUm hfm hfm' hΦm hlm hMm0 hMm hs₀
  have hCm := contDiffAt_uncurry_of_flow hLm hUm hfm hfm' hΦm hlm hs₀
  have hzs : Φm z₀ s₀ = z := rfl
  have hDm1 : ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (fm (Φm z₀ s₀)) +
      (Mm s₀).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) (1, 0) = fm z := by simp [hzs]
  -- the hitting time
  obtain ⟨T, hT0, hTc, hhit⟩ := exists_hittingTime (Φm := fun p => Φm p.2 p.1)
    (n := dotL n) (c := c) hCm (by rw [dotL_apply]; simpa [hzs] using hz)
    (by rw [hDm.fderiv, hDm1, dotL_apply]; exact htrans)
  -- cell `+`
  obtain ⟨Mp, hMp0, hMp⟩ := exists_variational (φ := Φp) (x₀ := z) hLp hfp'
    (fun s hs => (hψp s hs).continuousWithinAt) hlp
  have hDp := hasFDerivAt_uncurry_of_variational hLp hUp hfp hfp' hΦp hlp hMp0 hMp ht
  have htransport := variational_apply_field hfp hfp' hψp hlp hMp0 hMp (t - s₀)
    (Ioo_subset_Icc_self ht)
  rw [h0p] at htransport
  -- the crossing
  have hcross := hasFDerivAt_crossing (Φm := fun p => Φm p.2 p.1)
    (Φp := fun p => Φp p.2 p.1) (T := T) (n := dotL n) (c := c) (t := t) (x₀ := z₀)
    (fp := fp z) (by rw [hT0]; exact hDm) (by rw [hT0, hzs]; exact hDp)
    (hTc.differentiableAt one_ne_zero).hasFDerivAt hhit
    (by simp [htransport])
    (by rw [hDm1, dotL_apply]; exact htrans)
  refine ⟨T, hT0, hTc, hhit.mono fun x hx => by rwa [dotL_apply] at hx, _, hcross, ?_⟩
  -- matrices
  have hinr : ∀ (A : (ι → ℝ) →L[ℝ] ι → ℝ) (v : ι → ℝ),
      ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight v +
        A.comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) = A := fun A v => by
    ext w; simp
  rw [hDm1, hinr, hinr]
  have hmat : ∀ A B : (ι → ℝ) →L[ℝ] ι → ℝ,
      LinearMap.toMatrix' ((A.comp B : (ι → ℝ) →L[ℝ] ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) =
      LinearMap.toMatrix' (A : (ι → ℝ) →ₗ[ℝ] ι → ℝ) *
        LinearMap.toMatrix' (B : (ι → ℝ) →ₗ[ℝ] ι → ℝ) := fun A B =>
    LinearMap.toMatrix'_comp _ _
  rw [hmat, hmat, toMatrix'_saltationL, dotL_single]
  have hcm' := hcm hlm hψm hMm0 hMm s₀ ⟨hs₀.1.le, hs₀.2.le⟩
  have hcp' := hcp hlp hψp hMp0 hMp (t - s₀) (Ioo_subset_Icc_self ht)
  rw [h0m, hzs] at hcm'
  rw [h0p] at hcp'
  have h := preserves_comp (preserves_comp hcm' hface) hcp'
  simpa only [Matrix.mul_assoc] using h


/-- **Flow map across a transversal face.** The time-`t` flow map across the face has a
derivative at `z₀` that carries `Ω₋` at `z₀` to `Ω₊` at the end point, provided both cell
flows preserve their forms and the saltation matrix at the crossing carries `Ω₊` to
`Ω₋`. -/
theorem flowMap_preserves_of_orbits {fm fp : (ι → ℝ) → ι → ℝ}
    {fm' fp' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {Um Up : Set (ι → ℝ)}
    {Ωm Ωp : (ι → ℝ) → Matrix ι ι ℝ} {n : ι → ℝ} {c : ℝ}
    (hUm : IsOpen Um) (hfm : ∀ y ∈ Um, HasFDerivAt fm (fm' y) y) (hfm' : ContinuousOn fm' Um)
    (hUp : IsOpen Up) (hfp : ∀ y ∈ Up, HasFDerivAt fp (fp' y) y) (hfp' : ContinuousOn fp' Up)
    (hcm : PreservesAlong fm fm' Um Ωm) (hcp : PreservesAlong fp fp' Up Ωp)
    {φm φp : ℝ → ι → ℝ} {Lm Lp s₀ t : ℝ}
    (hφm : ∀ s ∈ Icc 0 Lm, HasDerivWithinAt φm (fm (φm s)) (Icc 0 Lm) s)
    (hφmU : ∀ s ∈ Icc 0 Lm, φm s ∈ Um)
    (hs₀ : s₀ ∈ Ioo 0 Lm) (hz : n ⬝ᵥ φm s₀ = c) (htrans : n ⬝ᵥ fm (φm s₀) ≠ 0)
    (hface : (saltation n (fm (φm s₀)) (fp (φm s₀)))ᵀ * Ωp (φm s₀) *
      saltation n (fm (φm s₀)) (fp (φm s₀)) = Ωm (φm s₀))
    (hφp : ∀ s ∈ Icc 0 Lp, HasDerivWithinAt φp (fp (φp s)) (Icc 0 Lp) s)
    (hp0 : φp 0 = φm s₀) (hφpU : ∀ s ∈ Icc 0 Lp, φp s ∈ Up)
    (ht : t - s₀ ∈ Ioo 0 Lp) :
    ∃ Φm Φp : (ι → ℝ) → ℝ → ι → ℝ, Φm (φm 0) = φm ∧ Φp (φm s₀) = φp ∧
      (∀ᶠ x in 𝓝 (φm 0), Φm x 0 = x ∧ ∀ s ∈ Icc 0 Lm,
        HasDerivWithinAt (Φm x) (fm (Φm x s)) (Icc 0 Lm) s) ∧
      (∀ᶠ y in 𝓝 (φm s₀), Φp y 0 = y ∧ ∀ s ∈ Icc 0 Lp,
        HasDerivWithinAt (Φp y) (fp (Φp y s)) (Icc 0 Lp) s) ∧
      ∃ T : (ι → ℝ) → ℝ, T (φm 0) = s₀ ∧ ContDiffAt ℝ 1 T (φm 0) ∧
        (∀ᶠ x in 𝓝 (φm 0), n ⬝ᵥ Φm x (T x) = c) ∧
        ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ,
          HasFDerivAt (fun x => Φp (Φm x (T x)) (t - T x)) D (φm 0) ∧
          (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ωp (φp (t - s₀)) *
              LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ωm (φm 0) := by
  have hLm : 0 ≤ Lm := hs₀.1.le.trans hs₀.2.le
  have hLp : 0 ≤ Lp := ht.1.le.trans ht.2.le
  obtain ⟨Φm, hΦm0, hΦm⟩ := exists_flow_family hLm hUm hfm hfm' hφm hφmU
  obtain ⟨Φp, hΦp0, hΦp⟩ := exists_flow_family hLp hUp hfp hfp' hφp hφpU
  set z₀ := φm 0
  set z := φm s₀
  have hΦpz : Φp z = φp := by rw [← hp0]; exact hΦp0
  rw [hp0] at hΦp
  have hΦmz : ∀ s, Φm z₀ s = φm s := fun s => by rw [hΦm0]
  refine ⟨Φm, Φp, hΦm0, hΦpz, hΦm, hΦp, ?_⟩
  have hlm : ∀ s ∈ Icc 0 Lm, Φm z₀ s ∈ Um := fun s hs => by rw [hΦmz]; exact hφmU s hs
  have hlp : ∀ s ∈ Icc 0 Lp, Φp (Φm z₀ s₀) s ∈ Up := fun s hs => by
    rw [hΦmz, hΦpz]; exact hφpU s hs
  have hΦp' : ∀ᶠ y in 𝓝 (Φm z₀ s₀), Φp y 0 = y ∧ ∀ s ∈ Icc 0 Lp,
      HasDerivWithinAt (Φp y) (fp (Φp y s)) (Icc 0 Lp) s := by rw [hΦmz]; exact hΦp
  obtain ⟨T, hT0, hTc, hhit, D, hD, hW⟩ := flowMap_preserves (n := n) (c := c) hUm hfm hfm' hUp
    hfp hfp' hcm hcp hΦm hlm hs₀ (by rw [hΦmz]; exact hz) (by rw [hΦmz]; exact htrans)
    (by rw [hΦmz]; exact hface) hΦp' hlp ht
  refine ⟨T, hT0, hTc, hhit, D, hD, ?_⟩
  rw [hΦmz, hΦpz] at hW
  exact hW

/-- The composition `g (k-1) ∘ ⋯ ∘ g 0`. -/
def chainMap {α : Type*} (g : ℕ → α → α) : ℕ → α → α
  | 0 => id
  | k + 1 => g k ∘ chainMap g k

/-- A chain of maps, each differentiable at the end point of the previous one and carrying
`W i` to `W (i+1)`, composes to a map carrying `W 0` to `W k`. -/
theorem chainMap_preserves {g : ℕ → (ι → ℝ) → ι → ℝ} {D : ℕ → (ι → ℝ) →L[ℝ] ι → ℝ}
    {x : ℕ → ι → ℝ} {W : ℕ → Matrix ι ι ℝ} (k : ℕ)
    (hg : ∀ i < k, HasFDerivAt (g i) (D i) (x i)) (hx : ∀ i < k, g i (x i) = x (i + 1))
    (hW : ∀ i < k, (LinearMap.toMatrix' (D i : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * W (i + 1) *
      LinearMap.toMatrix' (D i : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = W i) :
    chainMap g k (x 0) = x k ∧ ∃ D' : (ι → ℝ) →L[ℝ] ι → ℝ,
      HasFDerivAt (chainMap g k) D' (x 0) ∧
      (LinearMap.toMatrix' (D' : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * W k *
        LinearMap.toMatrix' (D' : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = W 0 := by
  induction k with
  | zero =>
    refine ⟨rfl, ContinuousLinearMap.id ℝ _, hasFDerivAt_id _, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨hk, D', hD', hW'⟩ := ih (fun i hi => hg i (by omega)) (fun i hi => hx i (by omega))
      (fun i hi => hW i (by omega))
    have hgk := hg k (by omega)
    rw [← hk] at hgk
    refine ⟨by simp [chainMap, hk, hx k (by omega)], (D k).comp D', hgk.comp (x 0) hD', ?_⟩
    have hmat : LinearMap.toMatrix' (((D k).comp D' : (ι → ℝ) →L[ℝ] ι → ℝ) :
        (ι → ℝ) →ₗ[ℝ] ι → ℝ) = LinearMap.toMatrix' (D k : (ι → ℝ) →ₗ[ℝ] ι → ℝ) *
        LinearMap.toMatrix' (D' : (ι → ℝ) →ₗ[ℝ] ι → ℝ) := LinearMap.toMatrix'_comp _ _
    rw [hmat]
    exact preserves_comp hW' (hW k (by omega))

/-- **Orbit through `k` faces.** Segment `i` starts at `ψ i 0` in cell `i`, meets the face
`n i ⬝ᵥ x = c i` transversally at time `s i` and continues in cell `i + 1` along `χ i` up to
total time `t i`, where segment `i + 1` starts. If every cell flow preserves its form and
every saltation matrix carries the form of the next cell back to that of the previous one,
the composition of the `k` segment flow maps has a derivative at `ψ 0 0` that carries
`Ω 0` there to `Ω k` at the end point. -/
theorem chain_preserves_of_orbits {f : ℕ → (ι → ℝ) → ι → ℝ}
    {f' : ℕ → (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} {U : ℕ → Set (ι → ℝ)}
    {Ω : ℕ → (ι → ℝ) → Matrix ι ι ℝ} {n : ℕ → ι → ℝ} {c : ℕ → ℝ} (k : ℕ)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ∀ y ∈ U i, HasFDerivAt (f i) (f' i y) y)
    (hf' : ∀ i, ContinuousOn (f' i) (U i)) (hc : ∀ i, PreservesAlong (f i) (f' i) (U i) (Ω i))
    {ψ χ : ℕ → ℝ → ι → ℝ} {Lm Lp s t : ℕ → ℝ}
    (hψ : ∀ i < k, ∀ τ ∈ Icc 0 (Lm i), HasDerivWithinAt (ψ i) (f i (ψ i τ)) (Icc 0 (Lm i)) τ)
    (hψU : ∀ i < k, ∀ τ ∈ Icc 0 (Lm i), ψ i τ ∈ U i)
    (hs : ∀ i < k, s i ∈ Ioo 0 (Lm i)) (hz : ∀ i < k, n i ⬝ᵥ ψ i (s i) = c i)
    (htrans : ∀ i < k, n i ⬝ᵥ f i (ψ i (s i)) ≠ 0)
    (hface : ∀ i < k, (saltation (n i) (f i (ψ i (s i))) (f (i + 1) (ψ i (s i))))ᵀ *
      Ω (i + 1) (ψ i (s i)) * saltation (n i) (f i (ψ i (s i))) (f (i + 1) (ψ i (s i))) =
      Ω i (ψ i (s i)))
    (hχ : ∀ i < k, ∀ τ ∈ Icc 0 (Lp i),
      HasDerivWithinAt (χ i) (f (i + 1) (χ i τ)) (Icc 0 (Lp i)) τ)
    (hχU : ∀ i < k, ∀ τ ∈ Icc 0 (Lp i), χ i τ ∈ U (i + 1))
    (hχ0 : ∀ i < k, χ i 0 = ψ i (s i)) (ht : ∀ i < k, t i - s i ∈ Ioo 0 (Lp i))
    (hnext : ∀ i < k, χ i (t i - s i) = ψ (i + 1) 0) :
    ∃ g : ℕ → (ι → ℝ) → ι → ℝ,
      (∀ i < k, ∃ Φm Φp : (ι → ℝ) → ℝ → ι → ℝ, ∃ T : (ι → ℝ) → ℝ,
        g i = (fun x => Φp (Φm x (T x)) (t i - T x)) ∧ Φm (ψ i 0) = ψ i ∧
        Φp (ψ i (s i)) = χ i ∧
        (∀ᶠ x in 𝓝 (ψ i 0), Φm x 0 = x ∧ ∀ τ ∈ Icc 0 (Lm i),
          HasDerivWithinAt (Φm x) (f i (Φm x τ)) (Icc 0 (Lm i)) τ) ∧
        (∀ᶠ y in 𝓝 (ψ i (s i)), Φp y 0 = y ∧ ∀ τ ∈ Icc 0 (Lp i),
          HasDerivWithinAt (Φp y) (f (i + 1) (Φp y τ)) (Icc 0 (Lp i)) τ) ∧
        T (ψ i 0) = s i ∧ ContDiffAt ℝ 1 T (ψ i 0) ∧
        ∀ᶠ x in 𝓝 (ψ i 0), n i ⬝ᵥ Φm x (T x) = c i) ∧
      chainMap g k (ψ 0 0) = ψ k 0 ∧
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (chainMap g k) D (ψ 0 0) ∧
        (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ω k (ψ k 0) *
          LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ω 0 (ψ 0 0) := by
  have key : ∀ i, i < k → ∃ Φm Φp : (ι → ℝ) → ℝ → ι → ℝ, Φm (ψ i 0) = ψ i ∧
      Φp (ψ i (s i)) = χ i ∧
      (∀ᶠ x in 𝓝 (ψ i 0), Φm x 0 = x ∧ ∀ τ ∈ Icc 0 (Lm i),
        HasDerivWithinAt (Φm x) (f i (Φm x τ)) (Icc 0 (Lm i)) τ) ∧
      (∀ᶠ y in 𝓝 (ψ i (s i)), Φp y 0 = y ∧ ∀ τ ∈ Icc 0 (Lp i),
        HasDerivWithinAt (Φp y) (f (i + 1) (Φp y τ)) (Icc 0 (Lp i)) τ) ∧
      ∃ T : (ι → ℝ) → ℝ, T (ψ i 0) = s i ∧ ContDiffAt ℝ 1 T (ψ i 0) ∧
        (∀ᶠ x in 𝓝 (ψ i 0), n i ⬝ᵥ Φm x (T x) = c i) ∧
        ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ,
          HasFDerivAt (fun x => Φp (Φm x (T x)) (t i - T x)) D (ψ i 0) ∧
          (LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ))ᵀ * Ω (i + 1) (χ i (t i - s i)) *
              LinearMap.toMatrix' (D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Ω i (ψ i 0) := fun i hi =>
    flowMap_preserves_of_orbits (hU i) (hf i) (hf' i) (hU (i + 1)) (hf (i + 1)) (hf' (i + 1))
      (hc i) (hc (i + 1)) (hψ i hi) (hψU i hi) (hs i hi) (hz i hi) (htrans i hi) (hface i hi)
      (hχ i hi) (hχ0 i hi) (hχU i hi) (ht i hi)
  choose! Φm Φp hΦm0 hΦp0 hΦm hΦp T hT0 hTc hhit D hD hW using key
  set g : ℕ → (ι → ℝ) → ι → ℝ := fun i x => Φp i (Φm i x (T i x)) (t i - T i x)
  have hgx : ∀ i < k, g i (ψ i 0) = ψ (i + 1) 0 := fun i hi => by
    simp only [g, hT0 i hi, hΦm0 i hi, hΦp0 i hi, hnext i hi]
  obtain ⟨hend, D', hD', hW'⟩ := chainMap_preserves (g := g) (D := D) (x := fun i => ψ i 0)
    (W := fun i => Ω i (ψ i 0)) k (fun i hi => hD i hi) hgx
    (fun i hi => by simpa [hnext i hi] using hW i hi)
  exact ⟨g, fun i hi => ⟨Φm i, Φp i, T i, rfl, hΦm0 i hi, hΦp0 i hi, hΦm i hi, hΦp i hi,
    hT0 i hi, hTc i hi, hhit i hi⟩, hend, D', hD', hW'⟩

/-- A continuous function on `[a, b]` whose zeros are all simple has finitely many zeros
there. -/
theorem finite_zeros {g g' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, g t = 0 → HasDerivAt g (g' t) t)
    (hs : ∀ t ∈ Icc a b, g t = 0 → g' t ≠ 0) :
    {t | t ∈ Icc a b ∧ g t = 0}.Finite := by
  have hZ : IsCompact {t | t ∈ Icc a b ∧ g t = 0} :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) (fun t ht => ht.1)
  refine hZ.finite (isDiscrete_iff_nhdsNE.mpr fun t ht => ?_)
  have h : ∀ᶠ u in 𝓝[≠] t, g u ≠ 0 := (hd t ht.1 ht.2).eventually_ne (hs t ht.1 ht.2)
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [h] with u hu hmem
  exact hu hmem.2

omit [DecidableEq ι] in
/-- **No accumulation of crossings.** An orbit that meets the face `n ⬝ᵥ x = c` only
transversally meets it finitely often in a compact time interval, however short the time
between crossings. -/
theorem finite_crossings {f : (ι → ℝ) → ι → ℝ} {φ : ℝ → ι → ℝ} {n : ι → ℝ} {c a b : ℝ}
    (hc : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Icc a b, n ⬝ᵥ φ t = c → HasDerivAt φ (f (φ t)) t)
    (htrans : ∀ t ∈ Icc a b, n ⬝ᵥ φ t = c → n ⬝ᵥ f (φ t) ≠ 0) :
    {t | t ∈ Icc a b ∧ n ⬝ᵥ φ t = c}.Finite := by
  have h := finite_zeros (g := fun t => dotL n (φ t) - c) (g' := fun t => dotL n (f (φ t)))
    (((dotL n).continuous.comp_continuousOn hc).sub continuousOn_const)
    (fun t ht h0 => ((dotL n).hasFDerivAt.comp_hasDerivAt t
      (hd t ht (by simpa [dotL_apply, sub_eq_zero] using h0))).sub_const c)
    (fun t ht h0 => by
      simpa [dotL_apply] using htrans t ht (by simpa [dotL_apply, sub_eq_zero] using h0))
  simpa [dotL_apply, sub_eq_zero] using h

end Geomnum
