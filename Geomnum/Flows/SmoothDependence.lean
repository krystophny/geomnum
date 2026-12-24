/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Analysis.PostComposition
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Clopen

/-!
# Smooth and analytic dependence of solutions on time, initial point and parameters

Let `g` be `C^n` on an open subset `U` of a Banach space, `1 ≤ n ≤ ω`, where `ω` means real-analytic,
and let `t ↦ φ p t` solve `ẏ = g(y)` in `U` on an interval `J` for every `p ∈ V`. If the point
`φ p t₀` is `C^n` in `p`, then `(p, t) ↦ φ p t` is `C^n` on `V × J`, end points of `J` included
(`contDiffOn_flow`). Time and parameters in the equation are components of `y`.

Near one point (`exists_local_flow`) the curve `u(s) = y(τ s)`, `0 ≤ s ≤ 1`, solves
`u = x + τ ∫ g(u)`. At `τ = 0` the linearization in `u` is the identity, so the implicit function
theorem in `C([0, 1], E)` applies. Longer times follow by composition.
-/

open Set Filter Metric Topology MeasureTheory
open scoped unitInterval NNReal ContDiff

namespace Geomnum

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant curves. -/
noncomputable def constCurve (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const I x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl

theorem constCurve_apply (x : E) : constCurve E x = ContinuousMap.const I x := rfl

/-- Extension of a curve to the line. -/
noncomputable def extend (w : C(I, E)) : ℝ → E := IccExtend zero_le_one w

omit [NormedSpace ℝ E] in
theorem continuous_extend (w : C(I, E)) : Continuous (extend w) := w.continuous.Icc_extend'

omit [NormedSpace ℝ E] in
theorem extend_of_mem (w : C(I, E)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : extend w s = w ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

/-- The integral `∫₀ˢ w`. -/
noncomputable def integrate (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(I, E) →L[ℝ] C(I, E) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun s => ∫ ξ in (0 : ℝ)..s, extend w ξ,
        (intervalIntegral.continuous_primitive
          (fun a b => (continuous_extend w).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun v w => by
        ext s
        exact intervalIntegral.integral_add ((continuous_extend v).intervalIntegrable _ _)
          ((continuous_extend w).intervalIntegrable _ _)
      map_smul' := fun c w => by
        ext s
        exact intervalIntegral.integral_smul c (extend w) } 1 fun w => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s : ℝ))
      (f := extend w) (C := ‖w‖) fun ξ _ => w.norm_coe_le_norm _
    refine h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2

theorem integrate_apply (w : C(I, E)) (s : I) :
    integrate E w s = ∫ ξ in (0 : ℝ)..s, extend w ξ := rfl

/-- Uniqueness on `[0, 1]` in a set where the field is locally Lipschitz. -/
theorem eqOn_unit_of_locallyLipschitz {f : E → E} {U : Set E} (hf : LocallyLipschitzOn U f)
    {y z : ℝ → E} (hy : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (f (y s)) (Icc 0 1) s ∧ y s ∈ U)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (f (z s)) (Icc 0 1) s ∧ z s ∈ U)
    (h0 : y 0 = z 0) : EqOn y z (Icc 0 1) := by
  have cy : ContinuousOn y (Icc 0 1) := fun s hs => (hy s hs).1.continuousWithinAt
  have cz : ContinuousOn z (Icc 0 1) := fun s hs => (hz s hs).1.continuousWithinAt
  obtain ⟨K, hK⟩ := (hf.mono (union_subset (by rintro _ ⟨s, hs, rfl⟩; exact (hy s hs).2)
    (by rintro _ ⟨s, hs, rfl⟩; exact (hz s hs).2) :
      y '' Icc 0 1 ∪ z '' Icc 0 1 ⊆ U)).exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cy).union (isCompact_Icc.image_of_continuousOn cz))
  have r : ∀ {w : ℝ → E} {w' : E} {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → HasDerivWithinAt w w' (Icc 0 1) s →
      HasDerivWithinAt w w' (Ici s) s := fun hs h =>
    h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (K := K)
    (s := fun _ => y '' Icc 0 1 ∪ z '' Icc 0 1) (fun _ _ => hK) cy
    (fun s hs => r hs (hy s (Ico_subset_Icc_self hs)).1)
    (fun s hs => Or.inl (mem_image_of_mem y (Ico_subset_Icc_self hs))) cz
    (fun s hs => r hs (hz s (Ico_subset_Icc_self hs)).1)
    (fun s hs => Or.inr (mem_image_of_mem z (Ico_subset_Icc_self hs))) h0

/-- A solution on `[t₀, t₀ + τ]` in rescaled time. -/
theorem rescaled_solution {f : E → E} {U : Set E} {y : ℝ → E} {t₀ τ : ℝ}
    (hy : ∀ t ∈ uIcc t₀ (t₀ + τ), HasDerivWithinAt y (f (y t)) (uIcc t₀ (t₀ + τ)) t ∧ y t ∈ U) :
    ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => y (t₀ + τ * s)) (τ • f (y (t₀ + τ * s)))
      (Icc 0 1) s ∧ y (t₀ + τ * s) ∈ U := by
  intro s hs
  have hm : MapsTo (fun s : ℝ => t₀ + τ * s) (Icc 0 1) (uIcc t₀ (t₀ + τ)) := fun s hs => by
    rw [mem_uIcc]
    rcases le_total 0 τ with h | h
    · left; constructor <;> nlinarith [hs.1, hs.2]
    · right; constructor <;> nlinarith [hs.1, hs.2]
  have h4 : HasDerivAt (fun s : ℝ => t₀ + τ * s) τ s := by
    simpa using ((hasDerivAt_id s).const_mul τ).const_add t₀
  obtain ⟨h5, h6⟩ := hy (t₀ + τ * s) (hm hs)
  exact ⟨HasDerivWithinAt.scomp (h := fun s : ℝ => t₀ + τ * s) s h5 h4.hasDerivWithinAt hm, h6⟩

variable [CompleteSpace E] {g : E → E} {U : Set E} {n : ℕ∞ω}

/-- The equation `u - x - τ ∫ g(u) = 0` for `p = ((x, τ), u)`. -/
noncomputable def curveDefect (g : E → E) (p : (E × ℝ) × C(I, E)) : C(I, E) :=
  p.2 - constCurve E p.1.1 - p.1.2 • integrate E (postcomp I g p.2)

theorem contDiffAt_curveDefect (hn : n ≠ (⊤ : ℕ∞)) (hU : IsOpen U) (hg : ContDiffOn ℝ n g U)
    {x₀ : E} (hx : x₀ ∈ U) : ContDiffAt ℝ n (curveDefect g) ((x₀, 0), constCurve E x₀) := by
  have h1 : ContDiffAt ℝ n (fun p : (E × ℝ) × C(I, E) => postcomp I g p.2)
      ((x₀, 0), constCurve E x₀) :=
    ContDiffAt.comp ((x₀, 0), constCurve E x₀) (g := postcomp I g) (f := Prod.snd)
      (contDiffAt_postcomp_const hn hU hg hx) contDiffAt_snd
  exact (contDiffAt_snd.sub ((constCurve E).contDiff.contDiffAt.comp _
    (contDiffAt_fst.fst))).sub ((contDiffAt_fst.snd).smul
      ((integrate E).contDiff.contDiffAt.comp _ h1))

/-- **Local flow.** -/
theorem exists_local_flow (hn0 : n ≠ 0) (hn : n ≠ (⊤ : ℕ∞)) (hU : IsOpen U)
    (hg : ContDiffOn ℝ n g U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ ε > 0, ∃ Φ : E × ℝ → E, (∀ x ∈ ball x₀ ε, ∀ τ ∈ ball (0 : ℝ) ε, ContDiffAt ℝ n Φ (x, τ)) ∧
      ∀ x ∈ ball x₀ ε, ∀ τ ∈ ball (0 : ℝ) ε, ∀ (y : ℝ → E) (t₀ : ℝ), y t₀ = x →
        (∀ t ∈ uIcc t₀ (t₀ + τ), HasDerivWithinAt y (g (y t)) (uIcc t₀ (t₀ + τ)) t ∧ y t ∈ U) →
        y (t₀ + τ) = Φ (x, τ) := by
  have hn1 : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn0
  have hF := contDiffAt_curveDefect hn hU hg hx
  have hinv : (fderiv ℝ (curveDefect g) ((x₀, 0), constCurve E x₀) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) C(I, E)) = ContinuousLinearMap.id ℝ C(I, E) := by
    have h1 := (hF.differentiableAt hn0).hasFDerivAt.comp (constCurve E x₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) ((x₀, 0) : E × ℝ) (constCurve E x₀))
    have h2 : (curveDefect g ∘ fun w => (((x₀, 0) : E × ℝ), w)) = fun w => w - constCurve E x₀ := by
      funext w; simp [curveDefect]
    rw [h2] at h1
    exact h1.unique ((hasFDerivAt_id _).sub_const _)
  have hi : (fderiv ℝ (curveDefect g) ((x₀, 0), constCurve E x₀) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) C(I, E)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _, hinv.symm⟩
  set ψ := hF.implicitFunction hn0 hi with hψ
  have hψ0 : ψ (x₀, 0) = constCurve E x₀ := hF.implicitFunction_apply_self hn0 hi
  have hψc : ContDiffAt ℝ n ψ (x₀, 0) := hF.contDiffAt_implicitFunction hn0 hi
  have e1 := hψc.eventually hn
  have e2 : ∀ᶠ p in 𝓝 ((x₀, 0) : E × ℝ), curveDefect g (p, ψ p) = 0 := by
    have := hF.eventually_apply_implicitFunction hn0 hi
    filter_upwards [this] with p hp
    rw [hp]; simp [curveDefect]
  have e3 : ∀ᶠ p in 𝓝 ((x₀, 0) : E × ℝ), ∀ s, ψ p s ∈ U :=
    hψc.continuousAt.eventually ((isOpen_curvesIn (K := I) hU).mem_nhds (by
      rw [hψ0]; exact fun _ => hx))
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  have hmem : ∀ {x τ}, x ∈ ball x₀ ε → τ ∈ ball (0 : ℝ) ε → ((x, τ) : E × ℝ) ∈ ball (x₀, 0) ε :=
    fun h1 h2 => by rw [← ball_prod_same]; exact ⟨h1, h2⟩
  refine ⟨ε, hε, fun p => ψ p 1, fun x hx τ hτ => ?_, fun x hx' τ hτ y t₀ hy0 hy => ?_⟩
  · exact (ContinuousMap.evalCLM ℝ (1 : I)).contDiff.contDiffAt.comp (x, τ) (H _ (hmem hx hτ)).1
  · obtain ⟨-, h2, h3⟩ := H _ (hmem hx' hτ)
    set w := ψ (x, τ) with hw
    have hgc := hg.continuousOn
    -- `w` solves the rescaled equation
    set W : ℝ → E := fun s => x + τ • ∫ ξ in (0 : ℝ)..s, extend (postcomp I g w) ξ with hW
    have hWw : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), W s = w ⟨s, hs⟩ := fun s hs => by
      have h4 := congrArg (fun v : C(I, E) => v ⟨s, hs⟩) h2
      have h5 : w ⟨s, hs⟩ - x - τ • ∫ ξ in (0 : ℝ)..s, extend (postcomp I g w) ξ = 0 := h4
      rw [hW]
      exact (sub_eq_zero.1 (by rw [← sub_sub]; exact h5)).symm
    have hWd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (τ • g (W s)) (Icc 0 1) s ∧ W s ∈ U :=
      fun s hs => by
        have hc := continuous_extend (postcomp I g w)
        have h4 := (((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_smul τ).const_add x)
        rw [extend_of_mem _ hs, postcomp_apply hgc h3, ← hWw s hs] at h4
        exact ⟨h4.hasDerivWithinAt, (hWw s hs).symm ▸ h3 ⟨s, hs⟩⟩
    have hYd := rescaled_solution hy
    have hL : LocallyLipschitzOn U fun z => τ • g z := fun z hz => by
      have : ContDiffAt ℝ 1 (fun z => τ • g z) z :=
        ((hg.contDiffAt (hU.mem_nhds hz)).of_le hn1).const_smul τ
      obtain ⟨C, t, ht, hC⟩ := this.exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have := eqOn_unit_of_locallyLipschitz hL hYd hWd (by simp [hW, hy0]) h1
    simp only [mul_one] at this
    rw [this, hWw 1 h1]; rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Smooth and analytic dependence on time and parameters.** -/
theorem contDiffOn_flow (hn0 : n ≠ 0) (hU : IsOpen U) (hg : ContDiffOn ℝ n g U) {J : Set ℝ}
    (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {V : Set P} {φ : P → ℝ → E}
    (h0 : ContDiffOn ℝ n (fun p => φ p t₀) V)
    (hφ : ∀ p ∈ V, ∀ t ∈ J, HasDerivWithinAt (φ p) (g (φ p t)) J t ∧ φ p t ∈ U) :
    ContDiffOn ℝ n (fun q : P × ℝ => φ q.1 q.2) (V ×ˢ J) := by
  -- the class `∞` follows from the finite classes
  suffices key : ∀ m : ℕ∞ω, m ≠ 0 → m ≠ (⊤ : ℕ∞) → m ≤ n →
      ContDiffOn ℝ m (fun q : P × ℝ => φ q.1 q.2) (V ×ˢ J) by
    rcases eq_or_ne n (⊤ : ℕ∞) with rfl | hn
    · refine contDiffOn_infty.2 fun k => ?_
      refine (key ((k + 1 : ℕ) : ℕ∞ω) (by exact_mod_cast Nat.succ_ne_zero k)
        (by exact_mod_cast ENat.natCast_ne_top (k + 1)) (by exact_mod_cast le_top)).of_le
        (by exact_mod_cast Nat.le_succ k)
    · exact key n hn0 hn le_rfl
  intro m hm0 hm hmn
  replace h0 := h0.of_le hmn
  replace hg := hg.of_le hmn
  rintro ⟨p₀, t⟩ ⟨hp₀, ht⟩
  -- smoothness in `p` at time `a` near `t₁` gives joint smoothness at all times near `t₁`
  have step : ∀ t₁ ∈ J, ∃ ε > 0, ∀ a ∈ J, |a - t₁| < ε → ∀ b ∈ J, |b - t₁| < ε →
      ContDiffWithinAt ℝ m (fun p => φ p a) V p₀ →
      ContDiffWithinAt ℝ m (fun q : P × ℝ => φ q.1 q.2) (V ×ˢ J) (p₀, b) := by
    intro t₁ ht₁
    obtain ⟨ε, hε, Φ, hΦ, huniq⟩ := exists_local_flow hm0 hm hU hg (hφ p₀ hp₀ t₁ ht₁).2
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1
      (hφ p₀ hp₀ t₁ ht₁).1.continuousWithinAt ε hε
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun a ha hat b hb hbt hC => ?_⟩
    have hya : φ p₀ a ∈ ball (φ p₀ t₁) ε :=
      hδ' ha (by rw [Real.dist_eq]; exact hat.trans_le (min_le_left _ _))
    have hba : b - a ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      have h1 := hat.trans_le (min_le_right δ (ε / 2))
      have h2 := hbt.trans_le (min_le_right δ (ε / 2))
      calc |b - a| = |(b - t₁) - (a - t₁)| := by ring_nf
        _ ≤ |b - t₁| + |a - t₁| := abs_sub _ _
        _ < ε := by linarith
    have hin : ContDiffWithinAt ℝ m (fun q : P × ℝ => (φ q.1 a, q.2 - a)) (V ×ˢ J) (p₀, b) := by
      refine ContDiffWithinAt.prodMk ?_ (contDiffWithinAt_snd.sub contDiffWithinAt_const)
      exact ContDiffWithinAt.comp (p₀, b) (g := fun p => φ p a) (t := V) hC contDiffWithinAt_fst
        fun q hq => hq.1
    have hcomp : ContDiffWithinAt ℝ m (fun q : P × ℝ => Φ (φ q.1 a, q.2 - a)) (V ×ˢ J) (p₀, b) :=
      (hΦ _ hya _ hba).comp_contDiffWithinAt (p₀, b) hin
    refine hcomp.congr_of_eventuallyEq_of_mem ?_ ⟨hp₀, hb⟩
    have hopen : ball (φ p₀ t₁) ε ×ˢ ball (0 : ℝ) ε ∈ 𝓝 (φ p₀ a, b - a) :=
      prod_mem_nhds (isOpen_ball.mem_nhds hya) (isOpen_ball.mem_nhds hba)
    filter_upwards [hin.continuousWithinAt.eventually hopen, self_mem_nhdsWithin] with q hq hqV
    have hsub : uIcc a (a + (q.2 - a)) ⊆ J := by
      rw [add_sub_cancel]; exact hJ.uIcc_subset ha hqV.2
    have := huniq _ hq.1 _ hq.2 (φ q.1) a rfl fun s hs =>
      ⟨(hφ q.1 hqV.1 s (hsub hs)).1.mono hsub, (hφ q.1 hqV.1 s (hsub hs)).2⟩
    rwa [add_sub_cancel] at this
  have slice : ∀ b ∈ J, ContDiffWithinAt ℝ m (fun q : P × ℝ => φ q.1 q.2) (V ×ˢ J) (p₀, b) →
      ContDiffWithinAt ℝ m (fun p => φ p b) V p₀ := fun b hb h =>
    ContDiffWithinAt.comp p₀ (g := fun q : P × ℝ => φ q.1 q.2) (f := fun p => (p, b)) h
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const) fun p hp => ⟨hp, hb⟩
  have near : ∀ t₁ ∈ J, ∀ ε > 0, ∀ᶠ s in 𝓝[J] t₁, s ∈ J ∧ |s - t₁| < ε := fun t₁ _ ε hε => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t₁ hε)]
      with s h1 h2
    exact ⟨h1, by rwa [mem_ball, Real.dist_eq] at h2⟩
  have all : ContDiffWithinAt ℝ m (fun p => φ p t) V p₀ := by
    refine hJ.isPreconnected.induction₂' (fun a b => ContDiffWithinAt ℝ m (fun p => φ p a) V p₀ →
      ContDiffWithinAt ℝ m (fun p => φ p b) V p₀) (fun t₁ ht₁ => ?_)
      (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) ht₀ ht (h0 p₀ hp₀)
    obtain ⟨ε, hε, H⟩ := step t₁ ht₁
    filter_upwards [near t₁ ht₁ ε hε] with s hs
    exact ⟨fun h => slice s hs.1 (H t₁ ht₁ (by simpa using hε) s hs.1 hs.2 h),
      fun h => slice t₁ ht₁ (H s hs.1 hs.2 t₁ ht₁ (by simpa using hε) h)⟩
  obtain ⟨ε, hε, H⟩ := step t ht
  exact H t ht (by simpa using hε) t ht (by simpa using hε) all

end Geomnum
