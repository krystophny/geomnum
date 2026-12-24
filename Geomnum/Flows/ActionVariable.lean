/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.PeriodicFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The action variable of closed orbits that depend on slow variables

Coordinates are `((q, p), (a, b))`. The frozen system of `H` is `q̇ = ∂_p H`, `ṗ = -∂_q H` with
constant `(a, b)`. Its orbits are closed with period `T` (`PeriodicFlow (frozen H) W φ T`).

* `action φ T H x = ∮ p dq` over the frozen orbit through `x`.
* `fderiv_action`: `dJ = T dH - (∮ ∂_a H dt) da - (∮ ∂_b H dt) db`.
* `contDiffOn_action`: `J` is `C¹` for `H ∈ C²`.
-/

open Set Filter Topology intervalIntegral

namespace Geomnum

/-- Phase space `((q, p), (a, b))`. -/
abbrev FastSlow : Type := (ℝ × ℝ) × (ℝ × ℝ)

namespace FastSlow

/-- Partial derivatives. -/
noncomputable def dq (H : FastSlow → ℝ) (x : FastSlow) : ℝ := fderiv ℝ H x ((1, 0), (0, 0))
@[inherit_doc dq] noncomputable def dp (H : FastSlow → ℝ) (x : FastSlow) : ℝ :=
  fderiv ℝ H x ((0, 1), (0, 0))
@[inherit_doc dq] noncomputable def da (H : FastSlow → ℝ) (x : FastSlow) : ℝ :=
  fderiv ℝ H x ((0, 0), (1, 0))
@[inherit_doc dq] noncomputable def db (H : FastSlow → ℝ) (x : FastSlow) : ℝ :=
  fderiv ℝ H x ((0, 0), (0, 1))

theorem fderiv_eq (H : FastSlow → ℝ) (x v : FastSlow) :
    fderiv ℝ H x v = dq H x * v.1.1 + dp H x * v.1.2 + da H x * v.2.1 + db H x * v.2.2 := by
  have e : v = v.1.1 • (((1, 0), (0, 0)) : FastSlow) + v.1.2 • (((0, 1), (0, 0)) : FastSlow) +
      v.2.1 • (((0, 0), (1, 0)) : FastSlow) + v.2.2 • (((0, 0), (0, 1)) : FastSlow) := by
    ext <;> simp
  conv_lhs => rw [e]
  simp only [map_add, map_smul, smul_eq_mul, dq, dp, da, db]
  ring

/-- The frozen Hamiltonian field. -/
noncomputable def frozen (H : FastSlow → ℝ) (x : FastSlow) : FastSlow :=
  ((dp H x, -dq H x), (0, 0))

theorem fderiv_frozen (H : FastSlow → ℝ) (x : FastSlow) : fderiv ℝ H x (frozen H x) = 0 := by
  rw [fderiv_eq]; simp [frozen]; ring

/-- `J = ∮ p dq` over the frozen orbit through `x`. -/
noncomputable def action (φ : FastSlow → ℝ → FastSlow) (T : FastSlow → ℝ) (H : FastSlow → ℝ) :
    FastSlow → ℝ :=
  PeriodicFlow.orbitInt φ T fun x => x.1.2 * dp H x

variable {H : FastSlow → ℝ} {W : Set FastSlow} {φ : FastSlow → ℝ → FastSlow} {T : FastSlow → ℝ}

theorem contDiffOn_partial (hW : IsOpen W) (hH : ContDiffOn ℝ 2 H W) (v : FastSlow) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ H x v) W :=
  (hH.fderiv_of_isOpen hW (by norm_num)).clm_apply contDiffOn_const

section

variable (P : PeriodicFlow (frozen H) W φ T) (hH : ContDiffOn ℝ 2 H W)
include P

theorem slow_const {x : FastSlow} (hx : x ∈ W) (t : ℝ) : (φ x t).2 = x.2 := by
  have h : ∀ t, HasDerivAt (fun t => (φ x t).2) 0 t := fun t => (P.deriv x hx t).snd
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simpa [P.zero x hx] using this

include hH

theorem energy_const {x : FastSlow} (hx : x ∈ W) (t : ℝ) : H (φ x t) = H x := by
  have h : ∀ t, HasDerivAt (fun t => H (φ x t)) 0 t := fun t => by
    have h1 := ((hH.contDiffAt (P.isOpen.mem_nhds (P.mem x hx t))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt t (P.deriv x hx t)
    rwa [fderiv_frozen] at h1
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simpa [P.zero x hx] using this

theorem contDiffOn_action : ContDiffOn ℝ 1 (action φ T H) W :=
  P.contDiffOn_orbitInt (contDiff_fst.snd.contDiffOn.mul (contDiffOn_partial P.isOpen hH _))

/-- **Derivative of the action.** -/
theorem fderiv_action {x : FastSlow} (hx : x ∈ W) (v : FastSlow) :
    fderiv ℝ (action φ T H) x v = T x * fderiv ℝ H x v -
      PeriodicFlow.orbitInt φ T (da H) x * v.2.1 - PeriodicFlow.orbitInt φ T (db H) x * v.2.2 := by
  have hWo := P.isOpen
  have hdp : ContDiffOn ℝ 1 (dp H) W := contDiffOn_partial hWo hH _
  set Q : FastSlow → ℝ := fun x => x.1.2 * dp H x with hQ
  have hQC : ContDiffOn ℝ 1 Q W := contDiff_fst.snd.contDiffOn.mul hdp
  -- the loops and their derivatives
  set Γ : FastSlow × ℝ → FastSlow := fun p => φ p.1 (p.2 * T p.1) with hΓ
  have hΓC : ∀ y ∈ W, ∀ s, ContDiffAt ℝ 1 Γ (y, s) := fun y hy s =>
    P.contDiffOn_loop.contDiffAt ((hWo.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  have hΓW : ∀ s, Γ (x, s) ∈ W := fun s => P.mem x hx _
  set δ : ℝ → FastSlow := fun s => fderiv ℝ Γ (x, s) (v, 0) with hδ
  have hδd : ∀ s, HasFDerivAt (fun y => Γ (y, s))
      ((fderiv ℝ Γ (x, s)).comp (ContinuousLinearMap.inl ℝ FastSlow ℝ)) x := fun s =>
    HasFDerivAt.comp (g := Γ) (f := fun y => (y, s)) x
      ((hΓC x hx s).differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left x s)
  have hδc : Continuous δ := by
    have h1 : ContinuousOn (fderiv ℝ Γ) (W ×ˢ univ) :=
      P.contDiffOn_loop.continuousOn_fderiv_of_isOpen (hWo.prod isOpen_univ) le_rfl
    exact (h1.comp_continuous (by fun_prop : Continuous fun s : ℝ => (x, s))
      fun s => ⟨hx, mem_univ _⟩).clm_apply continuous_const
  have hγc : Continuous fun s => Γ (x, s) :=
    (P.continuous hx).comp (by fun_prop : Continuous fun s : ℝ => s * T x)
  have hγd : ∀ s, HasDerivAt (fun s => Γ (x, s)) (T x • frozen H (Γ (x, s))) s := fun s => by
    exact HasDerivAt.scomp (h := fun s => s * T x) s (P.deriv x hx (s * T x))
      (hasDerivAt_mul_const (T x))
  -- values at the ends
  have hend : ∀ s, (∀ y ∈ W, Γ (y, s) = y) → δ s = v := fun s hs => by
    have h1 : HasFDerivAt (fun y => Γ (y, s)) (ContinuousLinearMap.id ℝ FastSlow) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hWo.mem_nhds hx] with y hy using hs y hy)
    have h2 := congrArg (fun L : FastSlow →L[ℝ] FastSlow => L v) ((hδd s).unique h1)
    simpa [hδ] using h2
  have hδ0 : δ 0 = v := hend 0 fun y hy => by simp [hΓ, P.zero y hy]
  have hδ1 : δ 1 = v := hend 1 fun y hy => by simp [hΓ, P.closed y hy]
  -- slow components and energy
  have hδs : ∀ s, (δ s).2 = v.2 := fun s => by
    have h1 : HasFDerivAt (fun y => (Γ (y, s)).2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) x :=
      hasFDerivAt_snd.congr_of_eventuallyEq (by
        filter_upwards [hWo.mem_nhds hx] with y hy using slow_const P hy _)
    have h2 := congrArg (fun L : FastSlow →L[ℝ] ℝ × ℝ => L v) ((hδd s).snd.unique h1)
    simpa [hδ] using h2
  have hHd : ∀ y ∈ W, HasFDerivAt H (fderiv ℝ H y) y := fun y hy =>
    ((hH.contDiffAt (hWo.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
  have hδH : ∀ s, fderiv ℝ H (Γ (x, s)) (δ s) = fderiv ℝ H x v := fun s => by
    have h1 : HasFDerivAt (fun y => H (Γ (y, s))) (fderiv ℝ H x) x :=
      (hHd x hx).congr_of_eventuallyEq (by
        filter_upwards [hWo.mem_nhds hx] with y hy using energy_const P hH hy _)
    have h2 := congrArg (fun L : FastSlow →L[ℝ] ℝ => L v)
      ((HasFDerivAt.comp (g := H) x (hHd _ (hΓW s)) (hδd s)).unique h1)
    simpa [hδ] using h2
  -- the variation solves the linearized equation
  have hTd : HasFDerivAt T (fderiv ℝ T x) x :=
    ((P.period.contDiffAt (hWo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  set τ := fderiv ℝ T x v with hτ
  have hTp := P.pos x hx
  obtain ⟨M, -, hM, hMd⟩ := P.exists_variational hx (2 * T x) (by positivity)
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, s * T x ∈ Ioo 0 (2 * T x) := fun s hs =>
    ⟨mul_pos hs.1 hTp, by nlinarith [hs.2]⟩
  have hδM : ∀ s ∈ Ioo (0 : ℝ) 1, δ s = (s * τ) • frozen H (Γ (x, s)) + M (s * T x) v := by
    intro s hs
    have h1 := HasFDerivAt.comp (g := fun p : ℝ × FastSlow => φ p.2 p.1)
      (f := fun y : FastSlow => (s * T y, y)) x (hMd _ (hin s hs))
      ((hTd.const_mul s).prodMk (hasFDerivAt_id x))
    have h2 := congrArg (fun L : FastSlow →L[ℝ] FastSlow => L v) ((hδd s).unique h1)
    simpa [hδ, hτ, mul_comm] using h2
  have hδ' : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt δ
      (τ • frozen H (Γ (x, s)) + T x • fderiv ℝ (frozen H) (Γ (x, s)) (δ s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => frozen H (Γ (x, s)))
        (fderiv ℝ (frozen H) (Γ (x, s)) (T x • frozen H (Γ (x, s)))) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => Γ (x, s)) s (P.hasFDerivAt_field (hΓW s)) (hγd s)
    have h2 : HasDerivAt (fun s => M (s * T x) v)
        (T x • fderiv ℝ (frozen H) (Γ (x, s)) (M (s * T x) v)) s := by
      have h3 := ((hM _ (Ioo_subset_Icc_self (hin s hs))).hasDerivAt
        (Icc_mem_nhds (hin s hs).1 (hin s hs).2)).clm_apply (hasDerivAt_const _ v)
      exact HasDerivAt.congr_deriv (HasDerivAt.scomp (h := fun s => s * T x) s h3
        (hasDerivAt_mul_const (T x))) (by simp [hΓ])
    have h5 := HasDerivAt.add (HasDerivAt.smul ((hasDerivAt_id s).mul_const τ) h1) h2
    refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hδM r hr
    · rw [hδM s hs, map_add, map_smul, map_smul]
      simp only [id, one_mul, smul_add]
      rw [smul_comm (s * τ) (T x)]
      abel
  -- derivative of the integrand
  have hF : ContDiffOn ℝ 1 (fun p : FastSlow × ℝ => T p.1 * Q (Γ p)) (W ×ˢ univ) :=
    (P.period.comp contDiffOn_fst fun p hp => (mem_prod.1 hp).1).mul (P.contDiffOn_comp_loop hQC)
  have hJ : HasFDerivAt (action φ T H)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun y => T y * Q (Γ (y, s))) x) x := by
    refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hWo.mem_nhds hx)
      (f := fun y s => T y * Q (Γ (y, s))) (hF.mono (prod_mono_right (subset_univ _)))
        ).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hx] with y hy using P.orbitInt_eq hy
  have hQd : ∀ y ∈ W, ∀ w, fderiv ℝ Q y w = w.1.2 * dp H y + y.1.2 * fderiv ℝ (dp H) y w := by
    intro y hy w
    have h1 : HasFDerivAt (fun x : FastSlow => x.1.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) y :=
      hasFDerivAt_fst.snd
    have h2 := h1.mul ((hdp.contDiffAt (hWo.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    rw [show Q = (fun x : FastSlow => x.1.2) * dp H from rfl, h2.fderiv]
    simp
    ring
  have hint : ∀ s, fderiv ℝ (fun y => T y * Q (Γ (y, s))) x v =
      τ * Q (Γ (x, s)) + T x * fderiv ℝ Q (Γ (x, s)) (δ s) := fun s => by
    have h1 := HasFDerivAt.comp (g := Q) x
      ((hQC.contDiffAt (hWo.mem_nhds (hΓW s))).differentiableAt one_ne_zero).hasFDerivAt (hδd s)
    have h2 := hTd.mul h1
    have h3 : fderiv ℝ (fun y => T y * Q (Γ (y, s))) x = _ := h2.fderiv
    rw [h3]
    simp [hδ, hτ]
    ring
  -- `p δq` is the primitive
  have hfz : ∀ y ∈ W, ∀ w, (fderiv ℝ (frozen H) y w).1.1 = fderiv ℝ (dp H) y w := by
    intro y hy w
    have h1 : HasFDerivAt (dp H) (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).comp (fderiv ℝ (frozen H) y)) y :=
      (P.hasFDerivAt_field hy).fst.fst
    rw [h1.fderiv]; rfl
  have hprim : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => (Γ (x, s)).1.2 * (δ s).1.1)
      (τ * Q (Γ (x, s)) + T x * fderiv ℝ Q (Γ (x, s)) (δ s) - (T x * fderiv ℝ H x v -
        T x * da H (Γ (x, s)) * v.2.1 - T x * db H (Γ (x, s)) * v.2.2)) s := fun s hs => by
    refine HasDerivAt.congr_deriv (HasDerivAt.mul (hγd s).fst.snd (hδ' s hs).fst.fst) ?_
    have h1 := hδH s
    rw [fderiv_eq, hδs s] at h1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hfz _ (hΓW s), hQd _ (hΓW s), Prod.smul_snd]
    simp only [frozen, hQ]
    linear_combination -(T x) * h1
  have ca : Continuous fun s => da H (Γ (x, s)) :=
    (contDiffOn_partial hWo hH _).continuousOn.comp_continuous hγc hΓW
  have cb : Continuous fun s => db H (Γ (x, s)) :=
    (contDiffOn_partial hWo hH _).continuousOn.comp_continuous hγc hΓW
  have hcQ : Continuous fun s => τ * Q (Γ (x, s)) + T x * fderiv ℝ Q (Γ (x, s)) (δ s) :=
    (continuous_const.mul (hQC.continuousOn.comp_continuous hγc hΓW)).add (continuous_const.mul
      (((hQC.continuousOn_fderiv_of_isOpen hWo le_rfl).comp_continuous hγc hΓW).clm_apply hδc))
  have hcR : Continuous fun s => T x * fderiv ℝ H x v -
      T x * da H (Γ (x, s)) * v.2.1 - T x * db H (Γ (x, s)) * v.2.2 := by fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (((hγc.fst.snd).mul hδc.fst.fst).continuousOn) hprim ((hcQ.sub hcR).intervalIntegrable _ _)
  simp only [Pi.mul_apply] at hFTC
  rw [hδ0, hδ1, show Γ (x, 1) = x by simp [hΓ, P.closed x hx],
    show Γ (x, 0) = x by simp [hΓ, P.zero x hx], sub_self,
    integral_sub (hcQ.intervalIntegrable _ _) (hcR.intervalIntegrable _ _), sub_eq_zero] at hFTC
  have hintF : IntervalIntegrable (fun s => fderiv ℝ (fun y => T y * Q (Γ (y, s))) x)
      MeasureTheory.volume 0 1 := by
    have h1 : ContinuousOn (fderiv ℝ fun p : FastSlow × ℝ => T p.1 * Q (Γ p)) (W ×ˢ univ) :=
      hF.continuousOn_fderiv_of_isOpen (hWo.prod isOpen_univ) le_rfl
    have h2 : ∀ s, fderiv ℝ (fun y => T y * Q (Γ (y, s))) x =
        (fderiv ℝ (fun p : FastSlow × ℝ => T p.1 * Q (Γ p)) (x, s)).comp
          (ContinuousLinearMap.inl ℝ FastSlow ℝ) := fun s =>
      (HasFDerivAt.comp (g := fun p : FastSlow × ℝ => T p.1 * Q (Γ p)) (f := fun y => (y, s)) x
        ((hF.contDiffAt ((hWo.prod isOpen_univ).mem_nhds ⟨hx, mem_univ s⟩)).differentiableAt
          one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left x s)).fderiv
    rw [funext h2]
    exact ((h1.comp_continuous (by fun_prop : Continuous fun s : ℝ => (x, s))
      fun s => ⟨hx, mem_univ _⟩).clm_comp continuous_const).intervalIntegrable _ _
  rw [hJ.fderiv, ContinuousLinearMap.intervalIntegral_apply hintF v]
  simp only [hint]
  rw [hFTC, P.orbitInt_eq hx, P.orbitInt_eq hx,
    integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_const,
    integral_mul_const, integral_mul_const]
  simp [hΓ]

end

end FastSlow

end Geomnum
