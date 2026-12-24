/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Analysis.Complexify
import Geomnum.Numerics.ModifiedEnergy
import Geomnum.Numerics.NewtonAnalytic
import Geomnum.Numerics.StepMap

/-!
# Holomorphic extension of the step map

For a real-analytic field the step map extends near every point to a holomorphic map with
`‖Ψ z - z‖ ≤ G |h|` on a complex ball whose radius does not depend on `h`
(`exists_complex_step`). The interpolation of a numerical orbit extends accordingly, and the
bounds of `defect_analytic` hold on the real line (`defect_real`).
-/

open Finset Filter Metric Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

section Step

omit [DecidableEq ι] in
/-- The stages of a complex-linear method with a holomorphic field are holomorphic. -/
theorem differentiableAt_ballStages {A : Fin s → Fin s → (ι → ℂ) →L[ℂ] ι → ℂ}
    {F : (ι → ℂ) → ι → ℂ} {U V : Set (ι → ℂ)} {δ h₀ m L : ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℂ 1 F U)
    (R : IsStepRegion (fun i j => (A i j).restrictScalars ℝ) F 1 U V δ h₀ m L) {z : ι → ℂ}
    (hz : z ∈ V) {h : ℝ} (hh : |h| < h₀) :
    DifferentiableAt ℂ (ballStages (fun i j => (A i j).restrictScalars ℝ) F δ h) z := by
  set Ar : Fin s → Fin s → (ι → ℂ) →L[ℝ] ι → ℂ := fun i j => (A i j).restrictScalars ℝ with hAr
  set Y := ballStages Ar F δ h z with hY
  have hYU : ∀ i, Y i ∈ U := fun i => R.ball z hz (R.mem z hz h hh i)
  have hFd : ∀ i, ContDiffAt ℂ 1 F (Y i) := fun i => hF.contDiffAt (hU.mem_nhds (hYU i))
  have hconv : ∀ v w : ι → ℂ, z + h • v = w → z + (h : ℂ) • v = w := fun v w e => by
    rw [Complex.coe_smul]; exact e
  have hYe : ∀ i, Y i = z + (h : ℂ) • ∑ j, A i j (F (Y j)) := fun i =>
    (hconv _ _ (R.eqn z hz h hh i).symm).symm
  have hinv : (stageJac A (h : ℂ) F Y).IsInvertible := by
    have e : ∀ v, stageJac A (h : ℂ) F Y v = stageJac Ar h F Y v := fun v => by
      funext i
      simp [stageJac, hAr, ((hFd _).differentiableAt one_ne_zero).fderiv_restrictScalars ℝ]
    obtain ⟨T, hT⟩ := R.regular z hz h hh
    have hinj : Function.Injective (stageJac A (h : ℂ) F Y) := fun v w hvw => by
      rw [e, e, hY, ← hT] at hvw
      exact T.injective hvw
    refine ⟨(LinearEquiv.ofInjectiveEndo (stageJac A (h : ℂ) F Y).toLinearMap
      hinj).toContinuousLinearEquiv, ?_⟩
    ext v; rfl
  obtain ⟨φ, -, hφc, -, hφu⟩ := exists_local_stages one_ne_zero hFd hYe hinv
  have hcont : ContinuousAt (fun z' => (((h : ℂ), z'), ballStages Ar F δ h z')) z :=
    (by fun_prop : ContinuousAt (fun z' : ι → ℂ => ((h : ℂ), z')) z).prodMk
      (R.contDiffAt_stages_left hz hh).continuousAt
  have hev : ballStages Ar F δ h =ᶠ[𝓝 z] fun z' => φ ((h : ℂ), z') := by
    filter_upwards [hcont.eventually hφu, R.isOpen.mem_nhds hz] with z' h1 h2
    refine h1 fun i => ?_
    show ballStages Ar F δ h z' i = z' + (h : ℂ) • ∑ j, A i j (F (ballStages Ar F δ h z' j))
    rw [Complex.coe_smul]
    exact R.eqn z' h2 h hh i
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact DifferentiableAt.comp z (g := φ) (f := fun z' : ι → ℂ => ((h : ℂ), z'))
    (hφc.differentiableAt one_ne_zero) (by fun_prop)

/-- **Holomorphic extension of the step map.** -/
theorem exists_complex_step {A : Fin s → Fin s → (ι → ℝ) →L[ℝ] ι → ℝ} (b : Fin s → ℝ)
    {f : (ι → ℝ) → ι → ℝ} {n : WithTop ℕ∞} {U V : Set (ι → ℝ)} {δ h₀ m L : ℝ}
    (hf : AnalyticOnNhd ℝ f U) (R : IsStepRegion A f n U V δ h₀ m L) (hδ : 0 ≤ δ) (hh₀ : 0 < h₀)
    (hm0 : 0 ≤ m) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ V) :
    ∃ r > 0, ∃ G > 0, ∃ h₁ > 0, ball x₀ (2 * r) ⊆ V ∧ ∀ h, |h| < h₁ → |h| < h₀ ∧
      ∃ Ψ : (ι → ℂ) → ι → ℂ, DifferentiableOn ℂ Ψ (ball (toC x₀) (2 * r)) ∧
        (∀ z ∈ ball (toC x₀) (2 * r), ‖Ψ z - z‖ ≤ |h| * G) ∧
        ∀ y ∈ ball x₀ (2 * r), toC (stepMap A b f δ h y) = Ψ (toC y) := by
  obtain ⟨R₀, hR₀, F, hF, hFf⟩ :=
    exists_complex_extension (hf x₀ (R.ball x₀ hx₀ (mem_closedBall_self hδ)))
  have hFC : ContDiffOn ℂ 1 F (ball (toC x₀) R₀) := hF.contDiffOn isOpen_ball.uniqueDiffOn
  set Ar : Fin s → Fin s → (ι → ℂ) →L[ℝ] ι → ℂ :=
    fun i j => (complexify (A i j)).restrictScalars ℝ with hAr
  obtain ⟨Vc, hKV, δc, hδc, hc, hhc, mc, hmc0, Lc, -, Rc⟩ := exists_stepMap Ar
    (isOpen_ball (x := toC x₀) (ε := R₀)) isCompact_singleton
    (Set.singleton_subset_iff.2 (mem_ball_self hR₀)) le_rfl (hFC.restrict_scalars ℝ)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 Rc.isOpen _ (hKV rfl)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 R.isOpen _ hx₀
  set α : ℝ := ∑ i, ∑ j, ‖A i j‖ with hα
  have hα0 : 0 ≤ α := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ α := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  set β : ℝ := ∑ i, |b i| with hβ
  have hβ0 : 0 ≤ β := sum_nonneg fun i _ => abs_nonneg _
  set r : ℝ := min r₁ (min r₂ (R₀ / 2)) / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 * r = min r₁ (min r₂ (R₀ / 2)) := by rw [hr]; ring
  have hr1 : 2 * r ≤ r₁ := h2r ▸ min_le_left _ _
  have hr2 : 2 * r ≤ r₂ := h2r ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : 2 * r ≤ R₀ / 2 := h2r ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, β * mc + 1, by positivity, min (min hc h₀) (min (R₀ / 2) δc / (α * m + 1)),
    lt_min (lt_min hhc hh₀) (by positivity), (ball_subset_ball hr2).trans hb₂, fun h hh => ?_⟩
  have hhc' : |h| < hc := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh0' : |h| < h₀ := hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs : |h| * (α * m + 1) < min (R₀ / 2) δc :=
    (lt_div_iff₀ (by positivity)).1 (hh.trans_le (min_le_right _ _))
  have hs' : α * m * |h| < min (R₀ / 2) δc := by nlinarith [abs_nonneg h]
  refine ⟨hh0', stepMap Ar b F δc h, fun z hz => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · have hz' := hb₁ (ball_subset_ball hr1 hz)
    have hst := differentiableAt_ballStages isOpen_ball hFC Rc hz' hhc'
    refine DifferentiableAt.differentiableWithinAt ?_
    have e : stepMap Ar b F δc h = fun z => z + (h : ℂ) • ∑ i, (b i : ℂ) •
        F (ballStages Ar F δc h z i) := by
      funext z; simp only [stepMap, Complex.coe_smul]
    rw [e]
    refine differentiableAt_id.fun_add (DifferentiableAt.fun_const_smul (DifferentiableAt.fun_sum
      fun i _ => DifferentiableAt.fun_const_smul ?_ _) _)
    exact DifferentiableAt.comp z (g := F) (f := fun z => ballStages Ar F δc h z i)
      ((hFC.contDiffAt (isOpen_ball.mem_nhds
        (Rc.ball z hz' (Rc.mem z hz' h hhc' i)))).differentiableAt one_ne_zero)
      (differentiableAt_pi.1 hst i)
  · have hz' := hb₁ (ball_subset_ball hr1 hz)
    have e : stepMap Ar b F δc h z - z = h • ∑ i, b i • F (ballStages Ar F δc h z i) := by
      simp [stepMap]
    rw [e, norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_weighted_le (le_refl β) hmc0 fun i =>
      Rc.bound z hz' _ (Rc.mem z hz' h hhc' i)).trans (by linarith)
  · have hyV : y ∈ V := hb₂ (ball_subset_ball hr2 hy)
    have hyc : toC y ∈ Vc := hb₁ (ball_subset_ball hr1 (toC_mem_ball.2 hy))
    set Y := ballStages A f δ h y with hY
    have hYy : ∀ i, ‖Y i - y‖ < min (R₀ / 2) δc := fun i =>
      (norm_stage_sub_le' hA hm0 (fun i => R.bound y hyV _ (R.mem y hyV h hh0' i))
        (R.eqn y hyV h hh0') i).trans_lt hs'
    have hYF : ∀ i, F (toC (Y i)) = toC (f (Y i)) := fun i => hFf _ <| by
      have h1 := (hYy i).trans_le (min_le_left _ _)
      rw [mem_ball] at hy ⊢
      rw [← dist_eq_norm] at h1
      linarith [dist_triangle (Y i) y x₀]
    have huniq : (fun i => toC (Y i)) = ballStages Ar F δc h (toC y) := by
      refine Rc.unique _ hyc h hhc' _ (fun i => ?_) fun i => ?_
      · rw [mem_closedBall, dist_toC, dist_eq_norm]
        exact ((hYy i).trans_le (min_le_right _ _)).le
      · have := congrArg toC (R.eqn y hyV h hh0' i)
        rw [← hY] at this
        rw [this]
        simp only [map_add, map_smul, map_sum, hYF, hAr, ContinuousLinearMap.coe_restrictScalars',
          complexify_toC]
    show toC (stepMap A b f δ h y) = stepMap Ar b F δc h (toC y)
    simp only [stepMap, ← huniq, hYF, map_add, map_smul, map_sum, ← hY]

end Step

section Transfer

variable {Ψ : (ι → ℝ) → ι → ℝ} {Φ : (ι → ℂ) → ι → ℂ} {S : Set (ι → ℝ)}

omit [Fintype ι] [DecidableEq ι] in
theorem toC_orbitDiff (hS : ∀ y ∈ S, toC (Ψ y) = Φ (toC y)) (j : ℕ) :
    ∀ x, (∀ l < j, Ψ^[l] x ∈ S) → toC (orbitDiff Ψ j x) = orbitDiff Φ j (toC x) := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    simp only [orbitDiff, map_sub]
    rw [ih x fun l hl => hx l (by omega), ih (Ψ x) fun l hl => by
      rw [← Function.iterate_succ_apply]; exact hx (l + 1) (by omega), hS x (hx 0 (by omega))]

omit [DecidableEq ι] in
theorem toC_newtonCurve (hS : ∀ y ∈ S, toC (Ψ y) = Φ (toC y)) {M : ℕ} {x : ι → ℝ}
    (hx : ∀ l < M, Ψ^[l] x ∈ S) (t : ℝ) :
    toC (newtonCurve ℝ Ψ M x t) = newtonCurve ℂ Φ M (toC x) (t : ℂ) := by
  simp only [newtonCurve, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [map_smul, toC_orbitDiff hS j x fun l hl => hx l (by omega)]
  have : (binom j (t : ℂ)) = ((binom j t : ℝ) : ℂ) := by simp [binom]
  rw [this, Complex.coe_smul]

omit [DecidableEq ι] in
theorem toC_deriv {g : ℝ → ι → ℝ} {k : ℂ → ι → ℂ} {t : ℝ}
    (he : ∀ᶠ u in 𝓝 t, toC (g u) = k (u : ℂ)) (hg : DifferentiableAt ℝ g t)
    (hk : DifferentiableAt ℂ k (t : ℂ)) : toC (deriv g t) = deriv k (t : ℂ) := by
  have h1 : HasDerivAt (fun u => toC (g u)) (toC (deriv g t)) t :=
    toC.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => k (u : ℂ)) (deriv k (t : ℂ)) t := by
    have h3 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def] using HasDerivAt.scomp t hk.hasDerivAt h3
  exact h1.unique (h2.congr_of_eventuallyEq he)

omit [DecidableEq ι] in
/-- `defect_analytic` on the real line. -/
theorem defect_real {x₀ : ι → ℝ} {r η : ℝ} (hη : 0 < η)
    (hd : DifferentiableOn ℂ Φ (ball (toC x₀) (2 * r)))
    (hb : ∀ z ∈ ball (toC x₀) (2 * r), ‖Φ z - z‖ ≤ η)
    (hS : ∀ y ∈ ball x₀ (2 * r), toC (Ψ y) = Φ (toC y))
    (hΨ : ∀ y ∈ ball x₀ (2 * r), DifferentiableAt ℝ Ψ y) {M : ℕ} (hM : 1 ≤ M)
    (hMr : 234 * M * η ≤ r) {x : ι → ℝ} (hx : x ∈ ball x₀ (r / 2)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    newtonCurve ℝ Ψ M x t ∈ ball x₀ (2 * r) ∧
    ‖Ψ (newtonCurve ℝ Ψ M x t) - newtonCurve ℝ Ψ M (Ψ x) t‖ ≤ r * (1 / 3) ^ (M + 1) ∧
    ‖deriv (fun t => Ψ (newtonCurve ℝ Ψ M x t) - newtonCurve ℝ Ψ M (Ψ x) t) t‖ ≤
      r * (1 / 3) ^ (M + 1) ∧
    ‖newtonCurve ℝ Ψ M (Ψ x) t‖ ≤ ‖x₀‖ + 2 * r ∧
    ‖deriv (newtonCurve ℝ Ψ M (Ψ x)) t‖ ≤ ‖x₀‖ + 2 * r ∧
    ‖newtonCurve ℝ Ψ M x t - x - t • (Ψ x - x)‖ ≤ 32 * η ^ 2 / r ∧
    ‖deriv (newtonCurve ℝ Ψ M x) t - (Ψ x - x)‖ ≤ 32 * η ^ 2 / r := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hMr
  have hb' : ∀ y ∈ ball x₀ (2 * r), ‖Ψ y - y‖ ≤ η := fun y hy => by
    rw [← norm_toC, map_sub, hS y hy]; exact hb _ (toC_mem_ball.2 hy)
  have hx' := hx
  rw [mem_ball, dist_eq_norm] at hx'
  have hit : ∀ l ≤ M + 1, ‖Ψ^[l] x - x‖ ≤ l * η ∧ Ψ^[l] x ∈ ball x₀ (2 * r) := by
    have hball : ∀ l ≤ M + 1, ‖Ψ^[l] x - x‖ ≤ l * η → Ψ^[l] x ∈ ball x₀ (2 * r) := fun l hl h1 => by
      have : (l : ℝ) ≤ M + 1 := by exact_mod_cast hl
      rw [mem_ball, dist_eq_norm]
      have h3 : (l : ℝ) * η ≤ (M + 1) * η := by gcongr
      nlinarith [norm_sub_le_norm_sub_add_norm_sub (Ψ^[l] x) x x₀]
    intro l
    induction l with
    | zero => intro hl; exact ⟨by simp, hball 0 hl (by simp)⟩
    | succ l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : ‖Ψ^[l + 1] x - x‖ ≤ (l + 1 : ℕ) * η := by
        rw [Function.iterate_succ_apply']
        have := norm_sub_le_norm_sub_add_norm_sub (Ψ (Ψ^[l] x)) (Ψ^[l] x) x
        push_cast
        linarith [hb' _ h2]
      exact ⟨h3, hball _ hl h3⟩
  have c1 : ∀ t : ℝ, toC (newtonCurve ℝ Ψ M x t) = newtonCurve ℂ Φ M (toC x) (t : ℂ) :=
    toC_newtonCurve hS fun l hl => (hit l (by omega)).2
  have hx2 : x ∈ ball x₀ (2 * r) := (hit 0 (by omega)).2
  have c2 : ∀ t : ℝ, toC (newtonCurve ℝ Ψ M (Ψ x) t) =
      newtonCurve ℂ Φ M (Φ (toC x)) (t : ℂ) := fun t => by
    rw [← hS x hx2]
    refine toC_newtonCurve hS (fun l hl => ?_) t
    rw [← Function.iterate_succ_apply]; exact (hit (l + 1) (by omega)).2
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
    defect_analytic hη hd hb hM hMr (toC_mem_ball.2 hx) ht'
  have b1 : newtonCurve ℝ Ψ M x t ∈ ball x₀ (2 * r) := by
    rw [← c1, toC_mem_ball] at a1; exact ball_subset_ball (by linarith) a1
  have dR : ∀ y, Differentiable ℝ (newtonCurve ℝ Ψ M y) := fun y =>
    (contDiff_newtonCurve (n := 1) Ψ M y).differentiable one_ne_zero
  have dC : ∀ y, Differentiable ℂ (newtonCurve ℂ Φ M y) := fun y =>
    (contDiff_newtonCurve (n := 1) Φ M y).differentiable one_ne_zero
  have hΨt : toC (Ψ x - x) = Φ (toC x) - toC x := by rw [map_sub, hS x hx2]
  refine ⟨b1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← norm_toC, map_sub, hS _ b1, c1, c2]; exact a2
  · have he : ∀ᶠ u : ℝ in 𝓝 t,
        toC (Ψ (newtonCurve ℝ Ψ M x u) - newtonCurve ℝ Ψ M (Ψ x) u) =
          (fun u : ℂ => Φ (newtonCurve ℂ Φ M (toC x) u) - newtonCurve ℂ Φ M (Φ (toC x)) u) u := by
      filter_upwards [(dR x).continuous.continuousAt.eventually (isOpen_ball.mem_nhds b1)] with u hu
      simp only [map_sub, hS _ hu, c1, c2]
    have hg : DifferentiableAt ℝ
        (fun u => Ψ (newtonCurve ℝ Ψ M x u) - newtonCurve ℝ Ψ M (Ψ x) u) t :=
      DifferentiableAt.sub (DifferentiableAt.comp t (g := Ψ) (hΨ _ b1) (dR x t)) (dR (Ψ x) t)
    have hk : DifferentiableAt ℂ (fun u => Φ (newtonCurve ℂ Φ M (toC x) u) -
        newtonCurve ℂ Φ M (Φ (toC x)) u) (t : ℂ) := by
      refine DifferentiableAt.sub (DifferentiableAt.comp (t : ℂ) (g := Φ) ?_ (dC (toC x) _))
        (dC (Φ (toC x)) _)
      exact hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) a1))
    have := toC_deriv he hg hk
    rw [← norm_toC, this]; exact a3
  · rw [← norm_toC, c2]; rwa [norm_toC] at a4
  · rw [← norm_toC, toC_deriv (Eventually.of_forall c2) (dR _ t) (dC _ _)]
    rwa [norm_toC] at a5
  · rw [← norm_toC, map_sub, map_sub, map_smul, hΨt, c1, ← Complex.coe_smul]; exact a6
  · rw [← norm_toC, map_sub, hΨt, toC_deriv (Eventually.of_forall c1) (dR _ t) (dC _ _)]
    exact a7

end Transfer

end Geomnum
