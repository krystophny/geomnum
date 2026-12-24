/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.InitialData
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiable dependence for time-dependent equations

Let `f : [a, b] × U → E` be continuously differentiable in `y ∈ U` with a derivative that is
continuous in `(t, y)`, and only continuous in `t` (`TimeC1`). If `φ x` solves `ẏ = f(t, y)` on
`[a, b]` with `φ x a = x` for every `x` near `x₀` and `φ x₀` stays in `U`, then `x ↦ φ x t` is `C¹`
near `x₀` for every `t ∈ [a, b]`, end points included (`contDiffAt_of_timeC1`). Parameters are
components of `y` with zero velocity.

Sums, products, quotients and compositions of `TimeC1` maps are `TimeC1`, and so is the restriction
of a `C¹` function on the strip `[a, b] × F` (`TimeC1.of_strip`).
-/

open Set Filter Metric Asymptotics
open scoped NNReal Topology

namespace Geomnum

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f t y` is continuous on `I × U` with a derivative in `y` that is continuous on `I × U`. -/
structure TimeC1 (f : ℝ → E → F) (I : Set ℝ) (U : Set E) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (I ×ˢ U)
  exists_deriv : ∃ f' : ℝ → E → E →L[ℝ] F, (∀ t ∈ I, ∀ y ∈ U, HasFDerivAt (f t) (f' t y) y) ∧
    ContinuousOn (fun p : ℝ × E => f' p.1 p.2) (I ×ˢ U)

namespace TimeC1

variable {I : Set ℝ} {U : Set E}

theorem of_contDiff {g : E → F} (hg : ContDiff ℝ 1 g) : TimeC1 (fun _ => g) I U :=
  ⟨(hg.continuous.comp continuous_snd).continuousOn, fun _ => fderiv ℝ g,
    fun _ _ y _ => (hg.differentiable one_ne_zero y).hasFDerivAt,
    ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn⟩

theorem of_continuousOn {c : ℝ → F} (hc : ContinuousOn c I) :
    TimeC1 (fun t (_ : E) => c t) I U :=
  ⟨hc.comp continuousOn_fst fun _ hp => hp.1, fun _ _ => 0,
    fun _ _ _ _ => hasFDerivAt_const _ _, continuousOn_const⟩

theorem of_strip {X : ℝ × E → F} (hI : UniqueDiffOn ℝ I) (hX : ContDiffOn ℝ 1 X (I ×ˢ univ)) :
    TimeC1 (fun t y => X (t, y)) I univ := by
  have hu : UniqueDiffOn ℝ (I ×ˢ (univ : Set E)) := hI.prod uniqueDiffOn_univ
  refine ⟨hX.continuousOn, fun t y =>
    (fderivWithin ℝ X (I ×ˢ univ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E),
    fun t ht y _ => ?_, ?_⟩
  · have h1 := (hX.differentiableOn one_ne_zero (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) univ y :=
      (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
    exact (h1.comp y h2 fun z _ => ⟨ht, mem_univ _⟩).hasFDerivAt univ_mem
  · exact (hX.continuousOn_fderivWithin hu le_rfl).clm_comp continuousOn_const

theorem prodMk {f : ℝ → E → F} {g : ℝ → E → G} (hf : TimeC1 f I U) (hg : TimeC1 g I U) :
    TimeC1 (fun t y => (f t y, g t y)) I U := by
  obtain ⟨cf, f', h1, h2⟩ := hf
  obtain ⟨cg, g', k1, k2⟩ := hg
  refine ⟨cf.prodMk cg, fun t y => (f' t y).prod (g' t y),
    fun t ht y hy => (h1 t ht y hy).prodMk (k1 t ht y hy), ?_⟩
  exact (ContinuousLinearMap.prodL ℝ (E := E) (F := F) (G := G)).continuous.comp_continuousOn (h2.prodMk k2)

theorem comp {f : ℝ → F → G} {g : ℝ → E → F} {W : Set F} (hf : TimeC1 f I W) (hg : TimeC1 g I U)
    (hW : ∀ t ∈ I, ∀ y ∈ U, g t y ∈ W) : TimeC1 (fun t y => f t (g t y)) I U := by
  obtain ⟨cf, f', h1, h2⟩ := hf
  obtain ⟨cg, g', k1, k2⟩ := hg
  have cm : ContinuousOn (fun p : ℝ × E => (p.1, g p.1 p.2)) (I ×ˢ U) := continuousOn_fst.prodMk cg
  have hm : MapsTo (fun p : ℝ × E => (p.1, g p.1 p.2)) (I ×ˢ U) (I ×ˢ W) := fun p hp =>
    ⟨hp.1, hW p.1 hp.1 p.2 hp.2⟩
  exact ⟨cf.comp cm hm, fun t y => (f' t (g t y)).comp (g' t y),
    fun t ht y hy => (h1 t ht _ (hW t ht y hy)).comp y (k1 t ht y hy),
    (h2.comp cm hm).clm_comp k2⟩

theorem comp_contDiff {f : F → G} (hf : ContDiff ℝ 1 f) {g : ℝ → E → F} (hg : TimeC1 g I U) :
    TimeC1 (fun t y => f (g t y)) I U :=
  (of_contDiff (U := univ) hf).comp hg fun _ _ _ _ => mem_univ _

theorem add {f g : ℝ → E → F} (hf : TimeC1 f I U) (hg : TimeC1 g I U) :
    TimeC1 (fun t y => f t y + g t y) I U :=
  comp_contDiff (f := fun p : F × F => p.1 + p.2) (by fun_prop) (hf.prodMk hg)

theorem neg {f : ℝ → E → F} (hf : TimeC1 f I U) : TimeC1 (fun t y => -f t y) I U :=
  comp_contDiff (f := fun p : F => -p) (by fun_prop) hf

theorem mul {f g : ℝ → E → ℝ} (hf : TimeC1 f I U) (hg : TimeC1 g I U) :
    TimeC1 (fun t y => f t y * g t y) I U :=
  comp_contDiff (f := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) (hf.prodMk hg)

theorem div {f g : ℝ → E → ℝ} (hf : TimeC1 f I U) (hg : TimeC1 g I U)
    (h0 : ∀ t ∈ I, ∀ y ∈ U, g t y ≠ 0) : TimeC1 (fun t y => f t y / g t y) I U := by
  have hinv : TimeC1 (fun _ (x : ℝ) => x⁻¹) I {x : ℝ | x ≠ 0} := by
    refine ⟨continuousOn_inv₀.comp continuousOn_snd
      fun (p : ℝ × ℝ) (hp : p ∈ I ×ˢ {x : ℝ | x ≠ 0}) => hp.2, fun _ x =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(x ^ 2)⁻¹),
      fun t _ x hx => (hasDerivAt_inv hx).hasFDerivAt, ?_⟩
    refine (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn ?_
    have hne : ∀ p ∈ I ×ˢ {x : ℝ | x ≠ 0}, p.2 ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 hp.2
    exact ((continuousOn_snd.pow 2).inv₀ hne).neg
  have := hf.mul (hinv.comp hg h0)
  simpa only [div_eq_mul_inv] using this

theorem mono {f : ℝ → E → F} (hf : TimeC1 f I U) {U' : Set E} (h : U' ⊆ U) : TimeC1 f I U' := by
  obtain ⟨cf, f', h1, h2⟩ := hf
  exact ⟨cf.mono (prod_mono_right h), f', fun t ht y hy => h1 t ht y (h hy),
    h2.mono (prod_mono_right h)⟩

end TimeC1

variable [FiniteDimensional ℝ E] {f : ℝ → E → E} {f' : ℝ → E → E →L[ℝ] E} {φ : E → ℝ → E} {x₀ : E}
  {U : Set E} {a b : ℝ}

/-- Around a curve in `U` the derivative is bounded and uniformly continuous. -/
theorem exists_time_tube (hU : IsOpen U)
    (hf' : ContinuousOn (fun p : ℝ × E => f' p.1 p.2) (Icc a b ×ˢ U)) {ψ : ℝ → E}
    (hψ : ContinuousOn ψ (Icc a b)) (hψU : ∀ t ∈ Icc a b, ψ t ∈ U) :
    ∃ r > 0, ∃ C : ℝ≥0, (∀ t ∈ Icc a b, closedBall (ψ t) r ⊆ U) ∧
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall (ψ t) r, ‖f' t y‖ ≤ C) ∧
      ∀ ε > 0, ∃ δ > 0, δ ≤ r ∧ ∀ t ∈ Icc a b, ∀ y ∈ closedBall (ψ t) δ,
        ‖f' t y - f' t (ψ t)‖ ≤ ε := by
  have := FiniteDimensional.proper_real E
  have hK : IsCompact (ψ '' Icc a b) := isCompact_Icc.image_of_continuousOn hψ
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU (by
    rintro _ ⟨t, ht, rfl⟩; exact hψU t ht)
  have hball : ∀ t ∈ Icc a b, closedBall (ψ t) r ⊆ U := fun t ht y hy =>
    hrU (mem_cthickening_of_dist_le y (ψ t) r _ ⟨t, ht, rfl⟩ hy)
  set Q : Set (ℝ × E) := (fun p : ℝ × E => (p.1, ψ p.1 + p.2)) '' (Icc a b ×ˢ closedBall 0 r)
    with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod (isCompact_closedBall 0 r)).image_of_continuousOn
    (continuousOn_fst.prodMk ((hψ.comp continuousOn_fst
      fun (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ closedBall 0 r) => hp.1).add continuousOn_snd))
  have hmem : ∀ t ∈ Icc a b, ∀ y ∈ closedBall (ψ t) r, (t, y) ∈ Q := fun t ht y hy =>
    ⟨(t, y - ψ t), ⟨ht, by simpa [dist_eq_norm] using hy⟩, by simp⟩
  have hQU : Q ⊆ Icc a b ×ˢ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, hball p.1 hp.1 (by simpa [dist_eq_norm] using hp.2)⟩
  obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn (hf'.mono hQU)
  have huc := hQc.uniformContinuousOn_of_continuous (hf'.mono hQU)
  refine ⟨r, hr, Real.toNNReal C, hball, fun t ht y hy =>
    (hC _ (hmem t ht y hy)).trans (Real.le_coe_toNNReal C), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun t ht y hy => ?_⟩
  rw [← dist_eq_norm]
  refine h (t, y) (hmem t ht y (closedBall_subset_closedBall (min_le_right _ _) hy)) (t, ψ t)
    (hmem t ht _ (mem_closedBall_self hr.le)) ?_
  rw [Prod.dist_eq, dist_self]
  exact max_le hδ.le (hy.trans (min_le_left _ _))

/-- Solutions from nearby points stay close. -/
theorem eventually_dist_le (hU : IsOpen U)
    (hf : ∀ t ∈ Icc a b, ∀ y ∈ U, HasFDerivAt (f t) (f' t y) y)
    (hf' : ContinuousOn (fun p : ℝ × E => f' p.1 p.2) (Icc a b ×ˢ U))
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f t (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, φ x t ∈ closedBall (φ x₀ t) ρ := by
  obtain ⟨h0, hφ0⟩ := hφ.self_of_nhds
  obtain ⟨r, hr, C, hball, hCb, -⟩ := exists_time_tube hU hf'
    (fun t ht => (hφ0 t ht).continuousWithinAt) hφU
  have hE := Real.exp_pos (C * (b - a))
  filter_upwards [hφ, ball_mem_nhds x₀ (div_pos (lt_min hr hρ) hE)] with x ⟨hxa, hx⟩ hxb t ht
  have hsmall : dist x x₀ * Real.exp (C * (b - a)) < min r ρ := (lt_div_iff₀ hE).1 hxb
  have := dist_le_of_tube (C := C) (r := r) (fun t ht =>
    (convex_closedBall (φ x₀ t) r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy => (hf t ht y (hball t ht hy)).hasFDerivWithinAt) fun y hy => hCb t ht y hy)
    hφ0 hx (by rw [hxa, h0]; exact hsmall.trans_le (min_le_left _ _)) t ht
  rw [hxa, h0] at this
  refine this.trans (le_trans ?_ (hsmall.le.trans (min_le_right _ _)))
  gcongr
  exact ht.2

/-- **Strict derivative in the initial point.** -/
theorem hasStrictFDerivAt_of_timeDependent (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ t ∈ Icc a b, ∀ y ∈ U, HasFDerivAt (f t) (f' t y) y)
    (hf' : ContinuousOn (fun p : ℝ × E => f' p.1 p.2) (Icc a b ×ˢ U))
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f t (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) :
    ∃ M : ℝ → E →L[ℝ] E, M a = 1 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt M ((f' t (φ x₀ t)).comp (M t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, HasStrictFDerivAt (fun x => φ x t) (M t) x₀ := by
  obtain ⟨h0, hφ0⟩ := hφ.self_of_nhds
  have hφc : ContinuousOn (φ x₀) (Icc a b) := fun t ht => (hφ0 t ht).continuousWithinAt
  obtain ⟨M, hM0, hM⟩ := exists_linearODE_solution (F := E →L[ℝ] E) hab
    (A := fun t => ContinuousLinearMap.compL ℝ E E E (f' t (φ x₀ t)))
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn
      (hf'.comp (continuousOn_id.prodMk hφc) fun t ht => ⟨ht, hφU t ht⟩)) 1
  refine ⟨M, hM0, hM, fun t ht => ?_⟩
  obtain ⟨r, hr, C, hball, hCb, hdiff⟩ := exists_time_tube hU hf' hφc hφU
  set E₁ := Real.exp (C * (b - a)) with hE₁
  have hE₁0 : 0 < E₁ := Real.exp_pos _
  set g := gronwallBound 0 C 1 (b - a) with hg
  have hg0 : 0 ≤ g := by
    have := gronwallBound_mono le_rfl zero_le_one C.2 (sub_nonneg.2 hab)
    simpa [g, gronwallBound_x0] using this
  refine HasStrictFDerivAt.of_isLittleO (isLittleO_iff.2 fun ε hε => ?_)
  set ε' := ε / (E₁ * g + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδr, hδf⟩ := hdiff ε' hε'0
  have hev := hφ.and (eventually_dist_le hU hf hf' hφ hφU hδ)
  rw [nhds_prod_eq]
  filter_upwards [hev.prod_mk hev] with ⟨y, x⟩ ⟨⟨⟨hya, hy⟩, hyt⟩, ⟨⟨hxa, hx⟩, hxt⟩⟩
  -- both trajectories stay in the convex tube, so their distance is controlled
  have hdist : ∀ τ ∈ Icc a b, ‖φ y τ - φ x τ‖ ≤ ‖y - x‖ * E₁ := fun τ hτ => by
    have := dist_le_of_trajectories_ODE_of_mem (v := f) (K := C)
      (s := fun t => closedBall (φ x₀ t) δ)
      (fun t ht => (convex_closedBall (φ x₀ t) δ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun z hz => (hf t (Ico_subset_Icc_self ht) z (hball t (Ico_subset_Icc_self ht)
          (closedBall_subset_closedBall hδr hz))).hasFDerivWithinAt)
        fun z hz => hCb t (Ico_subset_Icc_self ht) z (closedBall_subset_closedBall hδr hz))
      (fun t ht => (hy t ht).continuousWithinAt)
      (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun t ht => hyt t (Ico_subset_Icc_self ht))
      (fun t ht => (hx t ht).continuousWithinAt)
      (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun t ht => hxt t (Ico_subset_Icc_self ht))
      (le_of_eq (by rw [hya, hxa])) τ hτ
    rw [dist_eq_norm, dist_eq_norm] at this
    refine this.trans ?_
    rw [hE₁]; gcongr; exact hτ.2
  set ρ : ℝ → E := fun t => φ y t - φ x t - M t (y - x) with hρ
  have hρd : ∀ t ∈ Icc a b, HasDerivWithinAt ρ
      (f t (φ y t) - f t (φ x t) - f' t (φ x₀ t) (M t (y - x))) (Icc a b) t := fun t ht => by
    have := ((hy t ht).fun_sub (hx t ht)).fun_sub ((hM t ht).clm_apply (hasDerivWithinAt_const t _
      (y - x)))
    convert this using 1
    simp
  have hρb : ∀ t ∈ Ico a b, ‖f t (φ y t) - f t (φ x t) - f' t (φ x₀ t) (M t (y - x))‖ ≤
      C * ‖ρ t‖ + ε' * (‖y - x‖ * E₁) := fun t ht => by
    have ht' := Ico_subset_Icc_self ht
    have hsplit : f t (φ y t) - f t (φ x t) - f' t (φ x₀ t) (M t (y - x)) =
        (f t (φ y t) - f t (φ x t) - f' t (φ x₀ t) (φ y t - φ x t)) + f' t (φ x₀ t) (ρ t) := by
      simp only [ρ, map_sub]; abel
    rw [hsplit]
    have h1 := (convex_closedBall (φ x₀ t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := f' t (φ x₀ t)) (C := ε')
      (fun z hz => (hf t ht' z (hball t ht'
        (closedBall_subset_closedBall hδr hz))).hasFDerivWithinAt)
      (fun z hz => hδf t ht' z hz) (hxt t ht') (hyt t ht')
    have h2 : ‖f' t (φ x₀ t) (ρ t)‖ ≤ C * ‖ρ t‖ :=
      ((f' t _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hCb t ht' _ (mem_closedBall_self hr.le)) (norm_nonneg _))
    calc _ ≤ ε' * ‖φ y t - φ x t‖ + C * ‖ρ t‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ ε' * (‖y - x‖ * E₁) + C * ‖ρ t‖ := by gcongr; exact hdist t ht'
      _ = _ := add_comm _ _
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    (fun t ht => (hρd t ht).continuousWithinAt)
    (fun t ht => (hρd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [ρ, hya, hxa, hM0]) hρb
  calc ‖φ y t - φ x t - M t (y - x)‖ ≤ gronwallBound 0 C (ε' * (‖y - x‖ * E₁)) (t - a) := hgr t ht
    _ ≤ gronwallBound 0 C (ε' * (‖y - x‖ * E₁)) (b - a) :=
        gronwallBound_mono (ε := ε' * (‖y - x‖ * E₁)) le_rfl (by positivity) C.2
          (by linarith [ht.2])
    _ = ε' * (E₁ * g) * ‖y - x‖ := by rw [gronwallBound_zero_eq_mul]; ring
    _ ≤ ε * ‖y - x‖ := by
        gcongr
        rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hE₁0.le hg0]

/-- A function with a strict derivative at every point near `x₀` is `C¹` there. -/
theorem contDiffAt_one_of_hasStrictFDerivAt {g : F → G} {x : F}
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ HasStrictFDerivAt g (fderiv ℝ g y) y) :
    ContDiffAt ℝ 1 g x := by
  refine contDiffAt_one_iff.2 ⟨fderiv ℝ g, _, hg, fun y hy => ?_, fun y hy => hy.1.hasFDerivAt⟩
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (isLittleO_iff.1 hy.2.isLittleO (half_pos hε))
  refine ⟨r, hr, fun {z} hzu hz => ?_⟩
  have h2 : HasFDerivAt (fun w => g w - fderiv ℝ g y w) (fderiv ℝ g z - fderiv ℝ g y) z :=
    HasFDerivAt.fun_sub hzu.1.hasFDerivAt (fderiv ℝ g y).hasFDerivAt
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h2.le_of_lip' (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hz)] with w hw
  have := h (w, z) (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hw hz)
  rw [map_sub] at this
  convert this using 2
  abel

/-- **`C¹` dependence on the initial point.** -/
theorem contDiffAt_of_timeC1 (hab : a ≤ b) (hU : IsOpen U) (hf : TimeC1 f (Icc a b) U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f t (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiffAt ℝ 1 (fun x => φ x t) x₀ := by
  obtain ⟨-, f', h1, h2⟩ := hf
  have hc : ContinuousOn (φ x₀) (Icc a b) := fun t ht =>
    ((hφ.self_of_nhds).2 t ht).continuousWithinAt
  obtain ⟨r, hr, -, hball, -⟩ := exists_time_tube hU h2 hc hφU
  refine contDiffAt_one_of_hasStrictFDerivAt ?_
  filter_upwards [hφ.eventually_nhds, eventually_dist_le hU h1 h2 hφ hφU hr] with y hy hyU
  obtain ⟨M, -, -, hM⟩ := hasStrictFDerivAt_of_timeDependent hab hU h1 h2 hy
    fun t ht => hball t ht (hyU t ht)
  have := hM t ht
  exact ⟨this.hasFDerivAt.differentiableAt, by rw [this.hasFDerivAt.fderiv]; exact this⟩

end Geomnum
