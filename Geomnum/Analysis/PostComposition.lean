/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smoothness of the postcomposition operator

For compact `K` and `g : E → F` the operator `postcomp g : C(K, E) → C(K, F)`, `u ↦ g ∘ u`, inherits
the smoothness of `g`:

* `contDiffOn_postcomp`: it is `C^k`, `k` finite, on the curves in an open set on which `g` is `C^k`.
* `analyticAt_postcomp_const`: it is analytic at the constant curve `x₀` if `g` is analytic at `x₀`.
* `contDiffAt_postcomp_const`: both cases at a constant curve.
-/

open Set Filter Metric Topology
open scoped ContDiff ENNReal

namespace Geomnum

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

open Classical in
/-- `u ↦ g ∘ u`, with the value `0` where `g ∘ u` is not continuous. -/
noncomputable def postcomp (K : Type*) [TopologicalSpace K] (g : E → F) (u : C(K, E)) : C(K, F) :=
  if h : Continuous (fun s => g (u s)) then ⟨fun s => g (u s), h⟩ else 0

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem postcomp_apply {g : E → F} {U : Set E} (hg : ContinuousOn g U) {u : C(K, E)}
    (hu : ∀ s, u s ∈ U) (s : K) : postcomp K g u s = g (u s) := by
  have h : Continuous (fun s => g (u s)) := hg.comp_continuous u.continuous hu
  simp [postcomp, h]

omit [NormedSpace ℝ E] in
theorem isOpen_curvesIn {U : Set E} (hU : IsOpen U) : IsOpen {u : C(K, E) | ∀ s, u s ∈ U} := by
  have := ContinuousMap.isOpen_setOfPred_mapsTo (X := K) (Y := E) isCompact_univ hU
  simpa [MapsTo] using this

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousAt_postcomp {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContinuousOn g U)
    {u : C(K, E)} (hu : ∀ s, u s ∈ U) : ContinuousAt (postcomp K g) u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc := (isCompact_range u.continuous).uniformContinuousAt_of_continuousAt g
    (by rintro _ ⟨s, rfl⟩; exact hg.continuousAt (hU.mem_nhds (hu s)))
    (Metric.dist_mem_uniformity (half_pos hε))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_uniformity_dist.1 hc
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 (isOpen_curvesIn (K := K) hU) u hu
  refine ⟨min δ ρ, lt_min hδ hρ, fun {w} hw => ?_⟩
  have hwU : ∀ s, w s ∈ U := hρ' (hw.trans_le (min_le_right _ _))
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun s => ?_) (half_lt_self hε)
  rw [postcomp_apply hg hwU, postcomp_apply hg hu, dist_comm]
  have h1 : dist (u s) (w s) < δ := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist s).trans_lt (hw.trans_le (min_le_left _ _))
  exact le_of_lt (hδ' h1 (mem_range_self s))

/-- Pointwise application of a curve of linear maps to a curve. -/
noncomputable def applyCurve (K : Type*) [TopologicalSpace K] [CompactSpace K] (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (v : C(K, E)) =>
        (⟨fun s => A s (v s), A.continuous.clm_apply v.continuous⟩ : C(K, F)))
      (fun A B v => by ext s; simp) (fun c A v => by ext s; simp) (fun A v w => by ext s; simp)
      (fun c A v => by ext s; simp)) 1 fun A v => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    refine ((A s).le_opNorm _).trans ?_
    gcongr
    · exact A.norm_coe_le_norm s
    · exact v.norm_coe_le_norm s

@[simp] theorem applyCurve_apply (A : C(K, E →L[ℝ] F)) (v : C(K, E)) (s : K) :
    applyCurve K E F A v s = A s (v s) := rfl

theorem hasFDerivAt_postcomp {g : E → F} {g' : E → E →L[ℝ] F} {U : Set E} (hU : IsOpen U)
    (hg : ∀ x ∈ U, HasFDerivAt g (g' x) x) (hg' : ContinuousOn g' U) {u : C(K, E)}
    (hu : ∀ s, u s ∈ U) :
    HasFDerivAt (postcomp K g) (applyCurve K E F (postcomp K g' u)) u := by
  have hgc : ContinuousOn g U := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (continuousAt_postcomp hU hg' hu) ε hε
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 (isOpen_curvesIn (K := K) hU) u hu
  filter_upwards [ball_mem_nhds u (lt_min hδ hρ)] with w hw
  rw [mem_ball] at hw
  have hwU : ∀ s, w s ∈ U := hρ' (hw.trans_le (min_le_right _ _))
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  show ‖postcomp K g w s - postcomp K g u s - postcomp K g' u s (w s - u s)‖ ≤ _
  rw [postcomp_apply hgc hwU, postcomp_apply hgc hu, postcomp_apply hg' hu]
  -- the points of the segment are values of curves close to `u`
  have hseg : ∀ x ∈ segment ℝ (u s) (w s), x ∈ U ∧ ‖g' x - g' (u s)‖ ≤ ε := by
    rintro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    set v : C(K, E) := u + θ • (w - u) with hv
    have hd : dist v u < min δ ρ := by
      refine lt_of_le_of_lt ?_ hw
      rw [dist_eq_norm, dist_eq_norm, hv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have hvU : ∀ s, v s ∈ U := hρ' (hd.trans_le (min_le_right _ _))
    refine ⟨hvU s, ?_⟩
    have h1 := (ContinuousMap.dist_apply_le_dist s).trans_lt (hδ' (hd.trans_le (min_le_left _ _)))
    rw [postcomp_apply hg' hvU, postcomp_apply hg' hu, dist_eq_norm] at h1
    exact h1.le
  have h2 := (convex_segment (u s) (w s)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := g' (u s)) (fun x hx => (hg x (hseg x hx).1).hasFDerivWithinAt)
    (fun x hx => (hseg x hx).2) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  exact (w - u).norm_coe_le_norm s

/-- **Finite smoothness of the postcomposition.** -/
theorem contDiffOn_postcomp {U : Set E} (hU : IsOpen U) (k : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}, ContDiffOn ℝ k g U →
      ContDiffOn ℝ k (postcomp K g) {u : C(K, E) | ∀ s, u s ∈ U} := by
  induction k with
  | zero =>
    intro F _ _ g hg
    exact contDiffOn_zero.2 fun u hu =>
      (continuousAt_postcomp hU hg.continuousOn hu).continuousWithinAt
  | succ k ih =>
    intro F _ _ g hg
    push_cast at hg ⊢
    obtain ⟨h1, -, h2⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hU).1 hg
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (isOpen_curvesIn hU).uniqueDiffOn).2 ⟨by simp, fun u => applyCurve K E F
        (postcomp K (fderiv ℝ g) u), ?_, fun u hu => ?_⟩
    · exact (applyCurve K E F).contDiff.comp_contDiffOn (ih h2)
    · exact (hasFDerivAt_postcomp hU (fun x hx => ((h1 x hx).differentiableAt
        (hU.mem_nhds hx)).hasFDerivAt) h2.continuousOn hu).hasFDerivWithinAt

/-- Postcomposition with a multilinear map. -/
noncomputable def postcompMultilinear (K : Type*) [TopologicalSpace K] [CompactSpace K] {n : ℕ}
    (q : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ⟨fun s => q fun i => v i s,
        q.cont.comp (continuous_pi fun i => (v i).continuous)⟩
      map_update_add' := fun v i x y => by
        ext s
        have h : ∀ z : C(K, E), (fun j => Function.update v i z j s) =
            Function.update (fun j => v j s) i (z s) := fun z => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        simp [h]
      map_update_smul' := fun v i c x => by
        ext s
        have h : ∀ z : C(K, E), (fun j => Function.update v i z j s) =
            Function.update (fun j => v j s) i (z s) := fun z => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        simp [h] } ‖q‖ fun v => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    refine (q.le_opNorm _).trans ?_
    gcongr with i
    exact (v i).norm_coe_le_norm s

theorem postcompMultilinear_apply {n : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) (s : K) : postcompMultilinear K q v s = q fun i => v i s := rfl

theorem norm_postcompMultilinear_le {n : ℕ}
    (q : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) : ‖postcompMultilinear K q‖ ≤ ‖q‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- **Analyticity of the postcomposition** at a constant curve. -/
theorem analyticAt_postcomp_const [CompleteSpace F] {g : E → F} {x₀ : E} (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (postcomp K g) (ContinuousMap.const K x₀) := by
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr'0' : 0 < r' := by exact_mod_cast hr'0
  have hr'p : (r' : ℝ≥0∞) < p.radius := hr'.trans_le hp.r_le
  have hc : ContinuousOn g (Metric.eball x₀ r) := hp.continuousOn
  refine ⟨fun n => postcompMultilinear K (p n), r', ?_, by exact_mod_cast hr'0', fun {v} hv => ?_⟩
  · obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'p
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    exact (mul_le_mul_of_nonneg_right (norm_postcompMultilinear_le (p n)) (by positivity)).trans
      (hC n)
  · have hvn : ‖v‖₊ < r' := by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm] at hv; exact_mod_cast hv
    have hvs : ∀ s, v s ∈ Metric.eball (0 : E) r := fun s => by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      refine lt_of_le_of_lt ?_ ((ENNReal.coe_lt_coe.2 hvn).trans hr')
      exact ENNReal.coe_le_coe.2 (v.norm_coe_le_norm s)
    have hmem : ∀ s, (ContinuousMap.const K x₀ + v) s ∈ Metric.eball x₀ r := fun s => by
      have := hvs s
      rw [mem_eball_zero_iff] at this
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using this
    have hsum : Summable fun n => postcompMultilinear K (p n) fun _ => v := by
      obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'p
      have hq : ‖v‖ / r' < 1 := (div_lt_one (by exact_mod_cast hr'0')).2 (by exact_mod_cast hvn)
      refine Summable.of_norm_bounded (g := fun n => C * (‖v‖ / r') ^ n)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left C) fun n => ?_
      have h1 := (postcompMultilinear K (p n)).le_opNorm fun _ => v
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have hr0 : (0 : ℝ) < r' := by exact_mod_cast hr'0'
      calc _ ≤ ‖p n‖ * ‖v‖ ^ n := h1.trans (by gcongr; exact norm_postcompMultilinear_le _)
        _ = (‖p n‖ * (r' : ℝ) ^ n) * (‖v‖ / r') ^ n := by
            rw [div_pow]; field_simp
        _ ≤ _ := by gcongr; exact hC n
    convert hsum.hasSum using 1
    ext s
    rw [postcomp_apply hc hmem]
    have h2 : HasSum (fun n => (postcompMultilinear K (p n) fun _ => v) s)
        ((∑' n, postcompMultilinear K (p n) fun _ => v) s) :=
      (ContinuousMap.evalCLM ℝ s).hasSum hsum.hasSum
    exact (hp.hasSum (hvs s)).unique h2

/-- The postcomposition is as smooth at a constant curve as `g` is at the point. -/
theorem contDiffAt_postcomp_const [CompleteSpace F] {n : ℕ∞ω} (hn : n ≠ (⊤ : ℕ∞)) {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ n g U) {x₀ : E} (hx : x₀ ∈ U) :
    ContDiffAt ℝ n (postcomp K g) (ContinuousMap.const K x₀) := by
  rcases eq_or_ne n ω with rfl | hω
  · exact (analyticAt_postcomp_const (hg.contDiffAt (hU.mem_nhds hx)).analyticAt).contDiffAt
  · obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hω
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 (fun h => hn (by rw [h]) : m ≠ ⊤)
    exact (contDiffOn_postcomp hU k hg).contDiffAt ((isOpen_curvesIn hU).mem_nhds fun _ => hx)

end Geomnum
