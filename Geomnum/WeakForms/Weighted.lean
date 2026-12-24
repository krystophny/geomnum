/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.DeRham

/-!
# Weighted graph spaces for degenerate coefficients

For weights `ρ`, `σ` that are continuous and positive on an open set `U ⊇ Ω`, but may vanish or blow
up on the boundary of `U`, consider the fields `u` on `Ω` with

  `∫ |u|² / ρ² < ∞` and `∫ |P u|² / σ² < ∞`.

They are stored as pairs `p = (u / ρ, P u / σ)` in `L² × L²`.

* `weightedGraph μ e P U Ω ρ σ`: `P u` is the weak derivative, tested with smooth functions with
  compact support in `U`. For `U = Ω` there is no boundary condition (`mem_weightedGraph_self`).
  For larger `U` the trace of `u` vanishes on the part of the boundary of `Ω` inside `U`.
* `weightedZero μ e P Ω ρ σ`: the closure of the smooth fields with compact support in `Ω`.
* Both are complete, so `exists_unique_weak` applies to them.
* `hardy`: with the weights `ρ = r^{3/2}`, `σ = r^{1/2}` for `r = x_k`, the inequality
  `∫ u² / r³ ≤ ∫ |grad u|² / r` holds on `weightedZero` for `Ω ⊆ {r > 0}`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Geomnum

section Weighted

variable {E F G κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [Fintype κ] {e : κ → E} {P : κ → F →L[ℝ] G} {U Ω : Set E} {ρ σ : E → ℝ}

local notation "𝓛" => WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))

/-- A test function times a weight that is continuous on `U` is bounded with compact support. -/
theorem IsTest.memLp_mul (hU : IsOpen U) (hρ : ContinuousOn ρ U) {φ : E → ℝ} (h : IsTest U φ) :
    MemLp (fun x => φ x * ρ x) 2 (μ.restrict Ω) := by
  have hc : Continuous fun x => φ x * ρ x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact h.smooth.continuous.continuousAt.mul (hρ.continuousAt (hU.mem_nhds hx))
    · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (h.support h')
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h0] with y hy
      rw [hy]; simp
  exact (hc.memLp_of_hasCompactSupport h.compact.mul_right).restrict Ω

/-- The defect `∫_Ω φ σ v + ∑ₖ Pₖ ∫_Ω (∂ₖφ) ρ u`, a bounded map on `L² × L²`. -/
noncomputable def weightedDefect (e : κ → E) (P : κ → F →L[ℝ] G) (φ ρ σ : E → ℝ)
    (h : MemLp (fun x => φ x * σ x) 2 (μ.restrict Ω))
    (h' : ∀ k, MemLp (fun x => fderiv ℝ φ x (e k) * ρ x) 2 (μ.restrict Ω)) : 𝓛 →L[ℝ] G :=
  (testInt _ h).comp (WithLp.sndL 2 ℝ _ _) +
    ∑ k, (P k).comp ((testInt _ (h' k)).comp (WithLp.fstL 2 ℝ _ _))

variable (μ e P U Ω ρ σ) in
/-- The weighted graph space, see the module description. -/
noncomputable def weightedGraph : Submodule ℝ 𝓛 :=
  ⨅ φ : {φ : E → ℝ // IsTest U φ ∧ MemLp (fun x => φ x * σ x) 2 (μ.restrict Ω) ∧
      ∀ k, MemLp (fun x => fderiv ℝ φ x (e k) * ρ x) 2 (μ.restrict Ω)},
    LinearMap.ker (weightedDefect e P φ.1 ρ σ φ.2.2.1 φ.2.2.2 : 𝓛 →ₗ[ℝ] G)

theorem isClosed_weightedGraph : IsClosed (weightedGraph μ e P U Ω ρ σ : Set 𝓛) := by
  simp only [weightedGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (weightedGraph μ e P U Ω ρ σ) := isClosed_weightedGraph.completeSpace_coe

theorem mem_weightedGraph (hU : IsOpen U) (hρ : ContinuousOn ρ U) (hσ : ContinuousOn σ U) {p : 𝓛} :
    p ∈ weightedGraph μ e P U Ω ρ σ ↔ ∀ φ, IsTest U φ →
      ∫ x in Ω, φ x • σ x • p.snd x ∂μ =
        -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • ρ x • p.fst x ∂μ) := by
  simp only [weightedGraph, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  have h1 : ∀ φ h h', weightedDefect e P φ ρ σ h h' p = 0 ↔
      ∫ x in Ω, φ x • σ x • p.snd x ∂μ =
        -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • ρ x • p.fst x ∂μ) := fun φ h h' => by
    simp [weightedDefect, testInt_apply, eq_neg_iff_add_eq_zero, smul_smul]
  exact ⟨fun h φ hφ => (h1 φ _ _).1 (h φ ⟨hφ, hφ.memLp_mul hU hσ,
    fun k => (hφ.deriv (e k)).memLp_mul hU hρ⟩), fun h φ hφ => (h1 φ _ _).2 (h φ hφ.1)⟩

/-- Without boundary condition: `P (ρ p₁) = σ p₂` weakly on `Ω`. -/
theorem mem_weightedGraph_self (hΩ : IsOpen Ω) (hρ : ContinuousOn ρ Ω) (hσ : ContinuousOn σ Ω)
    {p : 𝓛} : p ∈ weightedGraph μ e P Ω Ω ρ σ ↔
      IsWeak e P μ Ω (fun x => ρ x • p.fst x) fun x => σ x • p.snd x :=
  mem_weightedGraph hΩ hρ hσ

variable (μ e P Ω ρ σ) in
/-- The pairs `(w / ρ, P w / σ)` of smooth fields `w` with compact support in `Ω`. -/
def weightedTest : Set 𝓛 :=
  {p | ∃ w : E → F, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
    p.fst =ᵐ[μ.restrict Ω] (fun x => (ρ x)⁻¹ • w x) ∧
    p.snd =ᵐ[μ.restrict Ω] fun x => (σ x)⁻¹ • classical e P w x}

variable (μ e P Ω ρ σ) in
/-- The closure of the smooth fields with compact support in `Ω`. -/
noncomputable def weightedZero : Submodule ℝ 𝓛 :=
  (Submodule.span ℝ (weightedTest μ e P Ω ρ σ)).topologicalClosure

theorem isClosed_weightedZero : IsClosed (weightedZero μ e P Ω ρ σ : Set 𝓛) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (weightedZero μ e P Ω ρ σ) := isClosed_weightedZero.completeSpace_coe

theorem mem_weightedTest_of_mem_span {p : 𝓛}
    (hp : p ∈ Submodule.span ℝ (weightedTest μ e P Ω ρ σ)) : p ∈ weightedTest μ e P Ω ρ σ := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport],
      (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => by simp),
      (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => by simp [classical])⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := hx
    obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := hy
    refine ⟨u + v, hu1.add hv1, hu2.add hv2,
      (tsupport_add u v).trans (union_subset hu3 hv3), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.fst y.fst, hu4, hv4] with z h1 h2 h3
      rw [WithLp.add_fst, h1, Pi.add_apply, h2, h3, Pi.add_apply, smul_add]
    · filter_upwards [Lp.coeFn_add x.snd y.snd, hu5, hv5] with z h1 h2 h3
      rw [WithLp.add_snd, h1, Pi.add_apply, h2, h3, classical_add
        (hu1.differentiable (by simp) z) (hv1.differentiable (by simp) z), smul_add]
  | smul r x _ hx =>
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := hx
    refine ⟨r • u, contDiff_const.smul hu1, hu2.smul_left (f := fun _ => r),
      (closure_mono (Function.support_const_smul_subset r u)).trans hu3, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r x.fst, hu4] with z h1 h2
      rw [WithLp.smul_fst, h1, Pi.smul_apply, h2, Pi.smul_apply, smul_comm]
    · filter_upwards [Lp.coeFn_smul r x.snd, hu5] with z h1 h2
      rw [WithLp.smul_snd, h1, Pi.smul_apply, h2,
        classical_const_smul r (hu1.differentiable (by simp) z), smul_comm]

/-- Smooth fields with compact support in `Ω` lie in the weighted graph space, for every open
`U ⊇ Ω` on which the weights are continuous and do not vanish. -/
theorem weightedTest_subset (hU : IsOpen U) (hΩU : Ω ⊆ U) (hΩ : MeasurableSet Ω)
    (hρ : ContinuousOn ρ U) (hσ : ContinuousOn σ U) (hρ0 : ∀ x ∈ U, ρ x ≠ 0)
    (hσ0 : ∀ x ∈ U, σ x ≠ 0) :
    weightedTest μ e P Ω ρ σ ⊆ (weightedGraph μ e P U Ω ρ σ : Set 𝓛) := by
  rintro q ⟨w, hw1, hw2, hw3, hq1, hq2⟩
  refine (mem_weightedGraph hU hρ hσ).2 fun φ hφ => ?_
  have hw := isWeak_of_contDiffOn (μ := μ) (e := e) (P := P) isOpen_univ
    (hw1.of_le (by simp)).contDiffOn φ ⟨hφ.smooth, hφ.compact, subset_univ _⟩
  simp only [Measure.restrict_univ] at hw
  have hz : ∀ x ∉ Ω, w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hw3 h)
  have hz' : ∀ x ∉ Ω, classical e P w x = 0 := fun x hx => by
    have : fderiv ℝ w x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hw3 (tsupport_fderiv_subset ℝ h))
    simp [classical, this]
  have hmem := ae_restrict_mem (μ := μ) hΩ
  rw [integral_congr_ae (g := fun x => φ x • classical e P w x) (by
      filter_upwards [hq2, hmem] with x hx hxΩ
      rw [hx, smul_inv_smul₀ (hσ0 x (hΩU hxΩ))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz' x hx, smul_zero]), hw]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have e3 : ∫ x in Ω, fderiv ℝ φ x (e k) • ρ x • q.fst x ∂μ =
      ∫ x in Ω, fderiv ℝ φ x (e k) • w x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hq1, hmem] with x hx hxΩ
    rw [hx, smul_inv_smul₀ (hρ0 x (hΩU hxΩ))]
  rw [e3, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hz x hx, smul_zero])]

theorem weightedZero_le (hU : IsOpen U) (hΩU : Ω ⊆ U) (hΩ : MeasurableSet Ω)
    (hρ : ContinuousOn ρ U) (hσ : ContinuousOn σ U) (hρ0 : ∀ x ∈ U, ρ x ≠ 0)
    (hσ0 : ∀ x ∈ U, σ x ≠ 0) :
    weightedZero μ e P Ω ρ σ ≤ weightedGraph μ e P U Ω ρ σ :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (weightedTest_subset hU hΩU hΩ hρ hσ hρ0 hσ0)) isClosed_weightedGraph

end Weighted

section Hardy

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- **Hardy inequality.** On the closure of `C_c^∞(Ω)`, `Ω ⊆ {x_k > 0}`:
`∫ u² / x_k³ ≤ ∫ |grad u|² / x_k`. -/
theorem hardy (k : Fin d) (hΩ : IsOpen Ω) (hpos : ∀ x ∈ Ω, 0 < x k)
    {p : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp (Vec d) 2 (volume.restrict Ω))}
    (hp : p ∈ weightedZero volume dir gradS Ω (fun x => x k * √(x k)) fun x => √(x k)) :
    ‖p.fst‖ ≤ ‖p.snd‖ := by
  have hcl : IsClosed {p : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) ×
      Lp (Vec d) 2 (volume.restrict Ω)) | ‖p.fst‖ ≤ ‖p.snd‖} :=
    isClosed_le (WithLp.fstL 2 ℝ _ _).continuous.norm (WithLp.sndL 2 ℝ _ _).continuous.norm
  refine closure_minimal (fun q hq => ?_) hcl hp
  obtain ⟨w, hw1, hw2, hw3, hq1, hq2⟩ := mem_weightedTest_of_mem_span hq
  show ‖q.fst‖ ≤ ‖q.snd‖
  have ht : IsTest Ω w := ⟨hw1, hw2, hw3⟩
  have hd : ∀ x, DifferentiableAt ℝ w x := fun x => hw1.differentiable (by simp) x
  set D : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ w x (dir k) with hD
  have hck : Continuous fun x : Fin d → ℝ => x k := continuous_apply k
  have hsm : ContDiffOn ℝ 1 (fun x : Fin d → ℝ => (x k ^ 2)⁻¹) Ω := fun x hx =>
    (((contDiff_apply ℝ (fun _ : Fin d => ℝ) k).contDiffAt.pow 2).inv
      (pow_ne_zero 2 (hpos x hx).ne')).contDiffWithinAt
  -- integration by parts with the field `w / x_k²`
  have hibp := integral_smul_fderiv (μ := volume) hΩ (u := fun x => (x k ^ 2)⁻¹ * w x)
    (hsm.mul (hw1.of_le (by simp)).contDiffOn) ht (dir k)
  have hder : ∀ x ∈ Ω, fderiv ℝ (fun x => (x k ^ 2)⁻¹ * w x) x (dir k) =
      (x k ^ 2)⁻¹ * D x - 2 * (x k ^ 3)⁻¹ * w x := fun x hx => by
    have h1 : HasFDerivAt (fun x : Fin d → ℝ => x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * x k) / (x k ^ 2) ^ 2) (x k) :=
      HasDerivAt.congr_deriv ((hasDerivAt_pow 2 (x k)).inv (pow_ne_zero 2 (hpos x hx).ne'))
        (by simp)
    have h3 : HasFDerivAt (fun x : Fin d → ℝ => (x k ^ 2)⁻¹) _ x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => (r ^ 2)⁻¹) x h2 h1
    have h4 : HasFDerivAt (fun x => (x k ^ 2)⁻¹ * w x) _ x := h3.mul (hd x).hasFDerivAt
    rw [h4.fderiv]
    have := (hpos x hx).ne'
    simp [hD, dir]
    field_simp
    ring
  set f : (Fin d → ℝ) → ℝ := fun x => (x k * √(x k))⁻¹ * w x
  set g : (Fin d → ℝ) → ℝ := fun x => (√(x k))⁻¹ * D x
  have hf : MemLp f 2 (volume.restrict Ω) := (Lp.memLp q.fst).ae_eq hq1
  have hg : MemLp g 2 (volume.restrict Ω) := by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) k : Vec d →L[ℝ] ℝ).comp_memLp' (Lp.memLp q.snd))).ae_eq
      ?_
    filter_upwards [hq2] with x hx
    have : (classical dir gradS w x) k = D x := by
      simp only [classical, gradS, hD]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp only [Function.comp_apply, hx, map_smul, smul_eq_mul, g]
    rw [← this]; rfl
  have i1 : Integrable (fun x => f x * f x) (volume.restrict Ω) := hf.integrable_mul hf
  have i2 : Integrable (fun x => f x * g x) (volume.restrict Ω) := hf.integrable_mul hg
  have hfg : ∀ x ∈ Ω, f x * g x = w x * ((x k ^ 2)⁻¹ * D x) ∧
      f x * f x = (x k ^ 3)⁻¹ * w x * w x := fun x hx => by
    have h1 := Real.mul_self_sqrt (hpos x hx).le
    have h2 := (hpos x hx).ne'
    have h3 := (Real.sqrt_pos.2 (hpos x hx)).ne'
    have e1 : (√(x k))⁻¹ * (√(x k))⁻¹ = (x k)⁻¹ := by rw [← mul_inv, h1]
    constructor
    · simp only [f, g, mul_inv]
      calc _ = (x k)⁻¹ * ((√(x k))⁻¹ * (√(x k))⁻¹) * w x * D x := by ring
        _ = _ := by rw [e1]; field_simp
    · simp only [f, mul_inv]
      calc _ = (x k)⁻¹ * (x k)⁻¹ * ((√(x k))⁻¹ * (√(x k))⁻¹) * w x * w x := by ring
        _ = _ := by rw [e1]; field_simp
  have key : ∫ x in Ω, f x * f x = ∫ x in Ω, f x * g x := by
    have e1 : ∫ x in Ω, w x • fderiv ℝ (fun x => (x k ^ 2)⁻¹ * w x) x (dir k) =
        ∫ x in Ω, (f x * g x - 2 * (f x * f x)) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by
        simp only [smul_eq_mul]
        rw [hder x hx, (hfg x hx).1, (hfg x hx).2]; ring
    have e2 : ∫ x in Ω, fderiv ℝ w x (dir k) • ((x k ^ 2)⁻¹ * w x) = ∫ x in Ω, f x * g x :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx => by
        simp only [smul_eq_mul]
        rw [(hfg x hx).1]; ring
    rw [e1, e2, integral_sub i2 (i1.const_mul 2), integral_const_mul] at hibp
    linarith
  have n1 : ‖q.fst‖ ^ 2 = ∫ x in Ω, f x * f x := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq1] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
    rfl
  have n2 : ∫ x in Ω, f x * g x = ⟪q.fst, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hq1, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx']; simp [f, mul_comm]
  have n3 : ‖hg.toLp g‖ ≤ ‖q.snd‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg.coeFn_toLp, hq2] with x hx hx'
    have : (classical dir gradS w x) k = D x := by
      simp only [classical, gradS, hD]
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hx, hx']
    simp only [g]
    rw [norm_mul, norm_smul, ← this]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ k) (norm_nonneg _)
  have h2 : ‖q.fst‖ ^ 2 ≤ ‖q.snd‖ * ‖q.fst‖ := by
    rw [n1, key, n2]
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right n3 (norm_nonneg _)
  rcases (norm_nonneg q.fst).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h

end Hardy

end Geomnum
