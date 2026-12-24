/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak first-order differential operators and their graph spaces

A first-order operator with constant coefficients takes `F`-valued fields on an open set
`Ω` of a finite-dimensional space `E` to `G`-valued fields,

  `(P u)(x) = ∑ₖ Pₖ (∂ₖ u)(x)`,   `∂ₖ` the derivative along `eₖ`, `Pₖ : F →L[ℝ] G`.

`grad`, `curl` and `div` in two and three dimensions are instances. `v = P u` holds weakly
if `∫_Ω φ v = -∫_Ω ∑ₖ (∂ₖφ) Pₖ u` for every smooth `φ` with compact support in `Ω`
(`IsWeak`).

* `isWeak_of_contDiff`: a `C¹` field has its classical derivative as weak derivative.
* `IsWeak.ae_unique`: the weak derivative is unique almost everywhere.
* `graph`: the pairs `(u, P u)` in `L² × L²`, that is `H¹`, `H(curl)` or `H(div)` with the
  graph norm. It is a closed subspace (`isClosed_graph`), so it is a Hilbert space.
* `graphZero`: the closure of the smooth fields with compact support in `Ω`, the space
  with homogeneous boundary condition.
* `graphTrace`: the fields whose extension by zero has a weak derivative on the whole space,
  that is with zero trace. `graphZero ≤ graphTrace ≤ graph`.
* `IsWeak.comp_zero`: if `Q P = 0` as differential operators, then `Q (P u) = 0` weakly for
  every `u` with a weak derivative `P u`. So the graph spaces form a complex.
  `graphZero_comp_zero` is the same statement with homogeneous boundary conditions.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace Geomnum

section Defs

variable {E F G κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Fintype κ]

/-- Smooth scalar functions with compact support in `Ω`. -/
structure IsTest (Ω : Set E) (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

/-- The operator `u ↦ ∑ₖ Pₖ (∂ₖ u)` on differentiable fields. -/
noncomputable def classical (e : κ → E) (P : κ → F →L[ℝ] G) (u : E → F) (x : E) : G :=
  ∑ k, P k (fderiv ℝ u x (e k))

/-- `v = P u` weakly on `Ω`. -/
def IsWeak [MeasurableSpace E] (e : κ → E) (P : κ → F →L[ℝ] G) (μ : Measure E) (Ω : Set E)
    (u : E → F) (v : E → G) : Prop :=
  ∀ φ, IsTest Ω φ →
    ∫ x in Ω, φ x • v x ∂μ = -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • u x ∂μ)

theorem IsTest.deriv {Ω : Set E} {φ : E → ℝ} (h : IsTest Ω φ) (v : E) :
    IsTest Ω fun x => fderiv ℝ φ x v where
  smooth := (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  compact := h.compact.fderiv_apply (𝕜 := ℝ) v
  support := (tsupport_fderiv_apply_subset ℝ v).trans h.support

theorem IsTest.deriv_comm {Ω : Set E} {φ : E → ℝ} (h : IsTest Ω φ) (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((h.smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have hd : ∀ a b, fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a :=
    fun a b => by
      rw [fderiv_clm_apply h2 (differentiableAt_const a)]
      simp
  rw [hd, hd]
  exact ((h.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

end Defs

section L2

variable {E F G H κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype κ] {e : κ → E} {P : κ → F →L[ℝ] G} {Q : κ → G →L[ℝ] H} {Ω : Set E}

theorem IsTest.memLp {φ : E → ℝ} (h : IsTest Ω φ) (p : ℝ≥0∞) : MemLp φ p (μ.restrict Ω) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict Ω

theorem IsTest.memLp_restrict {φ : E → ℝ} (h : IsTest univ φ) (p : ℝ≥0∞) :
    MemLp φ p (μ.restrict Ω) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict Ω

theorem IsTest.integrable_smul {φ : E → ℝ} (h : IsTest Ω φ) {u : E → F}
    (hu : MemLp u 2 (μ.restrict Ω)) : Integrable (fun x => φ x • u x) (μ.restrict Ω) :=
  memLp_one_iff_integrable.1 (MemLp.smul (r := 1) (h.memLp 2) hu)

/-- Integration against a test function, a bounded map on `L²`. -/
noncomputable def testInt (φ : E → ℝ) (h : MemLp φ 2 (μ.restrict Ω)) :
    Lp F 2 (μ.restrict Ω) →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (μ.restrict Ω) 2 2 (h.toLp φ)

theorem testInt_apply {φ : E → ℝ} (h : MemLp φ 2 (μ.restrict Ω))
    (u : Lp F 2 (μ.restrict Ω)) : testInt φ h u = ∫ x in Ω, φ x • u x ∂μ := by
  rw [testInt, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx]

variable (e P) in
/-- The defect `∫_Ω φ v + ∑ₖ Pₖ ∫_Ω (∂ₖφ) u`, a bounded map on `L² × L²`. -/
noncomputable def defect (φ : E → ℝ) (h : MemLp φ 2 (μ.restrict Ω))
    (h' : ∀ k, MemLp (fun x => fderiv ℝ φ x (e k)) 2 (μ.restrict Ω)) :
    WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →L[ℝ] G :=
  (testInt φ h).comp (WithLp.sndL 2 ℝ _ _) +
    ∑ k, (P k).comp ((testInt _ (h' k)).comp (WithLp.fstL 2 ℝ _ _))

theorem defect_eq_zero_iff {φ : E → ℝ} (h : MemLp φ 2 (μ.restrict Ω))
    (h' : ∀ k, MemLp (fun x => fderiv ℝ φ x (e k)) 2 (μ.restrict Ω))
    {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))} :
    defect e P φ h h' p = 0 ↔ ∫ x in Ω, φ x • p.snd x ∂μ =
      -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • p.fst x ∂μ) := by
  simp [defect, testInt_apply, eq_neg_iff_add_eq_zero]

variable (μ e P Ω) in
/-- The graph space of `P` in `L²(Ω)`: pairs `(u, v)` with `v = P u` weakly. -/
noncomputable def graph :
    Submodule ℝ (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))) :=
  ⨅ φ : {φ : E → ℝ // IsTest Ω φ}, LinearMap.ker
    (defect (μ := μ) e P φ.1 (φ.2.memLp 2) fun k => (φ.2.deriv (e k)).memLp 2 :
      WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →ₗ[ℝ] G)

theorem mem_graph {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))} :
    p ∈ graph μ e P Ω ↔ IsWeak e P μ Ω p.fst p.snd := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, IsWeak]
  exact forall₂_congr fun φ hφ => defect_eq_zero_iff _ _

/-- The graph space is closed. -/
theorem isClosed_graph :
    IsClosed (graph μ e P Ω : Set (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)))) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (graph μ e P Ω) := isClosed_graph.completeSpace_coe

/-- The weak derivative is unique almost everywhere. -/
theorem IsWeak.ae_unique (hΩ : IsOpen Ω) {u : E → F} {v w : E → G}
    (hv : IsWeak e P μ Ω u v) (hw : IsWeak e P μ Ω u w)
    (h2v : MemLp v 2 (μ.restrict Ω)) (h2w : MemLp w 2 (μ.restrict Ω)) :
    v =ᵐ[μ.restrict Ω] w := by
  have hloc : LocallyIntegrableOn (v - w) Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((h2v.sub h2w).locallyIntegrable (by norm_num))
  have h0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ h1 h2 h3 => by
    have ht : IsTest Ω φ := ⟨h1, h2, h3⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
    · simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (ht.integrable_smul h2v) (ht.integrable_smul h2w), hv φ ht, hw φ ht,
        sub_self]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 h0] with x hx
  exact sub_eq_zero.1 hx

/-- A field with compact support in `Ω` and a smooth scalar: integration by parts. -/
theorem integral_smul_fderiv {u : E → F} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) {φ : E → ℝ}
    (h : IsTest Ω φ) (v : E) :
    ∫ x in Ω, φ x • fderiv ℝ u x v ∂μ = -∫ x in Ω, fderiv ℝ φ x v • u x ∂μ := by
  have hd : ∀ x ∈ tsupport φ, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (h.support hx))
  have hφd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have huc : ContinuousOn u (tsupport φ) := hu.continuousOn.mono h.support
  have hu'c : ContinuousOn (fun x => fderiv ℝ u x v) (tsupport φ) :=
    ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono h.support
  have hφ' : Continuous fun x => fderiv ℝ φ x v := (h.deriv v).smooth.continuous
  -- all integrands are continuous with compact support
  have hint : ∀ {g : E → ℝ} {w : E → F}, Continuous g → tsupport g ⊆ tsupport φ →
      ContinuousOn w (tsupport φ) → Integrable (fun x => g x • w x) μ := by
    intro g w hg hgs hw
    have h1 : IntegrableOn (fun x => g x • w x) (tsupport φ) μ :=
      (hg.continuousOn.smul hw).integrableOn_compact h.compact
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
    intro x hx
    refine hgs (subset_tsupport _ ?_)
    intro h0
    exact hx (by simp [h0])
  have hs' : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ v
  have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := φ) (f' := fderiv ℝ φ) (g := u)
    (g' := fderiv ℝ u) (v := v) (hint hφ' hs' huc) (hint h.smooth.continuous subset_rfl hu'c)
    (hint h.smooth.continuous subset_rfl huc) (fun x _ => (hφd x).hasFDerivAt)
    (fun x hx => (hd x hx).hasFDerivAt)
  simp only [ContinuousLinearMap.lsmul_apply] at key
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, key,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hh => hx (h.support (hs' hh)), zero_smul]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hh => hx (h.support hh), zero_smul]

/-- A `C¹` field has its classical derivative as weak derivative. -/
theorem isWeak_of_contDiffOn (hΩ : IsOpen Ω) {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) : IsWeak e P μ Ω u (classical e P u) := by
  intro φ h
  have hi : ∀ k, IntegrableOn (fun x => φ x • P k (fderiv ℝ u x (e k))) Ω μ := fun k => by
    have hc : ContinuousOn (fun x => φ x • P k (fderiv ℝ u x (e k))) Ω :=
      h.smooth.continuous.continuousOn.smul ((P k).continuous.comp_continuousOn
        ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const))
    have h1 := (hc.mono h.support).integrableOn_compact (μ := μ) h.compact
    refine ((integrableOn_iff_integrable_of_support_subset ?_).1 h1).integrableOn
    intro x hx
    refine subset_tsupport _ ?_
    intro h0
    exact hx (by simp [h0])
  simp only [classical, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ => hi k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : IntegrableOn (fun x => φ x • fderiv ℝ u x (e k)) Ω μ := by
    have hc : ContinuousOn (fun x => φ x • fderiv ℝ u x (e k)) Ω :=
      h.smooth.continuous.continuousOn.smul
        ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
    have h1 := (hc.mono h.support).integrableOn_compact (μ := μ) h.compact
    refine ((integrableOn_iff_integrable_of_support_subset ?_).1 h1).integrableOn
    intro x hx
    refine subset_tsupport _ ?_
    intro h0
    exact hx (by simp [h0])
  rw [← map_neg, ← integral_smul_fderiv hΩ hu h, ← (P k).integral_comp_comm h1]
  simp

theorem IsWeak.congr {u u' : E → F} {v v' : E → G} (h : IsWeak e P μ Ω u v)
    (hu : u =ᵐ[μ.restrict Ω] u') (hv : v =ᵐ[μ.restrict Ω] v') : IsWeak e P μ Ω u' v' := by
  intro φ hφ
  have h1 := h φ hφ
  rw [integral_congr_ae (hv.fun_comp (fun y => y) |>.mono fun x hx => by
    show φ x • v x = φ x • v' x
    rw [show v x = v' x from hx])] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact integral_congr_ae (hu.mono fun x hx => by
    show _ • u x = _ • u' x
    rw [show u x = u' x from hx])

/-- The symbol condition for `Q P = 0`: `∑ₖₗ Qₖ Pₗ ∂ₖ∂ₗ = 0` as a polynomial in `∂`. -/
def CompZero (Q : κ → G →L[ℝ] H) (P : κ → F →L[ℝ] G) : Prop :=
  ∀ k l, (Q k).comp (P l) + (Q l).comp (P k) = 0

theorem CompZero.sum_eq_zero (h : CompZero Q P) {t : κ → κ → F} (ht : ∀ k l, t k l = t l k) :
    ∑ k, ∑ l, Q k (P l (t k l)) = 0 := by
  have h1 : ∑ k, ∑ l, Q k (P l (t k l)) = -∑ k, ∑ l, Q k (P l (t k l)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have := DFunLike.congr_fun (h k l) (t k l)
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      _root_.zero_apply] at this
    rw [ht l k]
    exact eq_neg_of_add_eq_zero_right this
  have h2 : (2 : ℝ) • ∑ k, ∑ l, Q k (P l (t k l)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The graph spaces form a complex.** If `Q P = 0` as differential operators and `v = P u`
weakly, then `Q v = 0` weakly. -/
theorem IsWeak.comp_zero (hQP : CompZero Q P) {u : E → F} {v : E → G}
    (h : IsWeak e P μ Ω u v) :
    IsWeak e Q μ Ω v 0 := by
  intro φ hφ
  have h1 : ∀ k, ∫ x in Ω, fderiv ℝ φ x (e k) • v x ∂μ =
      -∑ l, P l (∫ x in Ω, fderiv ℝ (fun y => fderiv ℝ φ y (e k)) x (e l) • u x ∂μ) :=
    fun k => h _ (hφ.deriv (e k))
  simp only [h1, map_neg, map_sum, Finset.sum_neg_distrib, neg_neg, Pi.zero_apply, smul_zero,
    integral_zero]
  refine (hQP.sum_eq_zero fun k l => ?_).symm
  simp only [hφ.deriv_comm (e k) (e l)]

/-- The classical form of `Q P = 0` on smooth fields. -/
theorem classical_classical (hQP : CompZero Q P) {u : E → F} (hu : ContDiff ℝ 2 u) (x : E) :
    classical e Q (classical e P u) x = 0 := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hd : ∀ k, fderiv ℝ (classical e P u) x (e k) =
      ∑ l, P l (fderiv ℝ (fderiv ℝ u) x (e k) (e l)) := fun k => by
    have h3 : HasFDerivAt (classical e P u)
        (∑ l, (P l).comp ((fderiv ℝ (fderiv ℝ u) x).flip (e l))) x := by
      refine HasFDerivAt.fun_sum fun l _ => ?_
      refine (P l).hasFDerivAt.comp x ?_
      exact (h2.hasFDerivAt.clm_apply (hasFDerivAt_const (e l) x)).congr_fderiv (by ext; simp)
    rw [h3.fderiv]
    simp
  rw [classical]
  simp only [hd, map_sum]
  exact hQP.sum_eq_zero fun k l => ((hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

variable (μ e P Ω) in
/-- Smooth fields with compact support in `Ω`, as elements of the graph space. -/
def testFields : Set (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))) :=
  {p | ∃ w : E → F, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
    p.fst =ᵐ[μ.restrict Ω] w ∧ p.snd =ᵐ[μ.restrict Ω] classical e P w}

theorem classical_add {u v : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    classical e P (u + v) x = classical e P u x + classical e P v x := by
  simp [classical, fderiv_add hu hv, Finset.sum_add_distrib]

theorem classical_const_smul (r : ℝ) {u : E → F} {x : E} (hu : DifferentiableAt ℝ u x) :
    classical e P (r • u) x = r • classical e P u x := by
  simp [classical, fderiv_const_smul hu, Finset.smul_sum]

/-- The smooth fields with compact support form a subspace. -/
theorem mem_testFields_of_mem_span
    {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))}
    (hp : p ∈ Submodule.span ℝ (testFields μ e P Ω)) : p ∈ testFields μ e P Ω := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp [tsupport], Lp.coeFn_zero _ _ _,
      (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => ?_)⟩
    simp [classical]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := hx
    obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := hy
    refine ⟨u + v, hu1.add hv1, hu2.add hv2,
      (tsupport_add u v).trans (union_subset hu3 hv3), ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.fst y.fst, hu4, hv4] with z h1 h2 h3
      rw [WithLp.add_fst, h1, Pi.add_apply, h2, h3, Pi.add_apply]
    · filter_upwards [Lp.coeFn_add x.snd y.snd, hu5, hv5] with z h1 h2 h3
      rw [WithLp.add_snd, h1, Pi.add_apply, h2, h3,
        classical_add (hu1.differentiable (by simp) z) (hv1.differentiable (by simp) z)]
  | smul r x _ hx =>
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := hx
    refine ⟨r • u, contDiff_const.smul hu1, hu2.smul_left (f := fun _ => r),
      (closure_mono (Function.support_const_smul_subset r u)).trans hu3, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r x.fst, hu4] with z h1 h2
      rw [WithLp.smul_fst, h1, Pi.smul_apply, h2, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul r x.snd, hu5] with z h1 h2
      rw [WithLp.smul_snd, h1, Pi.smul_apply, h2,
        classical_const_smul r (hu1.differentiable (by simp) z)]

variable (μ e P Ω) in
/-- The graph space with homogeneous boundary condition: the closure of the smooth fields
with compact support in `Ω`. -/
noncomputable def graphZero :
    Submodule ℝ (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))) :=
  (Submodule.span ℝ (testFields μ e P Ω)).topologicalClosure

theorem isClosed_graphZero : IsClosed (graphZero μ e P Ω : Set (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)))) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (graphZero μ e P Ω) := isClosed_graphZero.completeSpace_coe

theorem graphZero_le_graph (hΩ : IsOpen Ω) : graphZero μ e P Ω ≤ graph μ e P Ω := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) isClosed_graph
  rintro p ⟨w, h1, -, -, hp1, hp2⟩
  exact mem_graph.2 ((isWeak_of_contDiffOn hΩ (h1.of_le (by simp)).contDiffOn).congr
    hp1.symm hp2.symm)

/-- **Vanishing boundary values.** For `(u, P u)` in `graphZero` the integration by parts holds
without boundary term also for smooth `φ` that do not vanish on the boundary of `Ω`. -/
theorem graphZero_green
    {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))}
    (hp : p ∈ graphZero μ e P Ω) {φ : E → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∫ x in Ω, φ x • p.snd x ∂μ =
      -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • p.fst x ∂μ) := by
  have ht : IsTest univ φ := ⟨h1, h2, subset_univ _⟩
  have m1 : MemLp φ 2 (μ.restrict Ω) := (h1.continuous.memLp_of_hasCompactSupport h2).restrict Ω
  have m2 : ∀ k, MemLp (fun x => fderiv ℝ φ x (e k)) 2 (μ.restrict Ω) := fun k =>
    ((ht.deriv (e k)).smooth.continuous.memLp_of_hasCompactSupport
      (ht.deriv (e k)).compact).restrict Ω
  rw [← defect_eq_zero_iff m1 m2]
  have hle : graphZero μ e P Ω ≤ LinearMap.ker (defect e P φ m1 m2 :
      WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →ₗ[ℝ] G) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro q ⟨w, hw1, hw2, hw3, hq1, hq2⟩
    refine (defect_eq_zero_iff m1 m2).2 ?_
    have hw := isWeak_of_contDiffOn (μ := μ) (e := e) (P := P) isOpen_univ
      (hw1.of_le (by simp)).contDiffOn φ ht
    simp only [Measure.restrict_univ] at hw
    have hz : ∀ x ∉ Ω, w x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hw3 h)
    have hz' : ∀ x ∉ Ω, classical e P w x = 0 := fun x hx => by
      have : fderiv ℝ w x = 0 := by
        have h0 : x ∉ tsupport (fderiv ℝ w) := fun h => hx (hw3 (tsupport_fderiv_subset ℝ h))
        exact image_eq_zero_of_notMem_tsupport h0
      simp [classical, this]
    rw [integral_congr_ae (g := fun x => φ x • classical e P w x)
        (hq2.mono fun x hx => by simp only [hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz' x hx, smul_zero]), hw]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [integral_congr_ae (g := fun x => fderiv ℝ φ x (e k) • w x)
        (hq1.mono fun x hx => by simp only [hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz x hx, smul_zero])]
  exact hle hp

variable (μ e P Ω) in
/-- The graph space with vanishing trace: integration by parts over `Ω` holds without boundary
term for every smooth `φ` with compact support in the whole space. Equivalently, the extension
of `(u, P u)` by zero is a weak derivative on the whole space. -/
noncomputable def graphTrace :
    Submodule ℝ (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))) :=
  ⨅ φ : {φ : E → ℝ // IsTest univ φ}, LinearMap.ker
    (defect (μ := μ) (Ω := Ω) e P φ.1 (φ.2.memLp_restrict 2)
      fun k => (φ.2.deriv (e k)).memLp_restrict 2 :
      WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →ₗ[ℝ] G)

theorem mem_graphTrace {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))} :
    p ∈ graphTrace μ e P Ω ↔ ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, φ x • p.snd x ∂μ = -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (e k) • p.fst x ∂μ) := by
  simp only [graphTrace, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  constructor
  · intro h φ h1 h2
    exact (defect_eq_zero_iff _ _).1 (h φ ⟨h1, h2, subset_univ _⟩)
  · intro h φ hφ
    exact (defect_eq_zero_iff _ _).2 (h φ hφ.smooth hφ.compact)

theorem isClosed_graphTrace : IsClosed
    (graphTrace μ e P Ω : Set (WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)))) := by
  simp only [graphTrace, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (graphTrace μ e P Ω) := isClosed_graphTrace.completeSpace_coe

theorem graphZero_le_graphTrace : graphZero μ e P Ω ≤ graphTrace μ e P Ω := fun _ hp =>
  mem_graphTrace.2 fun _ h1 h2 => graphZero_green hp h1 h2

theorem graphTrace_le_graph : graphTrace μ e P Ω ≤ graph μ e P Ω := fun _ hp =>
  mem_graph.2 fun φ hφ => mem_graphTrace.1 hp φ hφ.smooth hφ.compact

/-- **The complex with homogeneous boundary conditions.** `P` maps `graphZero P` into
`graphZero Q` when `Q P = 0`. -/
theorem graphZero_comp_zero (hQP : CompZero Q P)
    {p : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))}
    (hp : p ∈ graphZero μ e P Ω) :
    (WithLp.toLp 2 (p.snd, 0) : WithLp 2 (Lp G 2 (μ.restrict Ω) × Lp H 2 (μ.restrict Ω))) ∈
      graphZero μ e Q Ω := by
  let T : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →L[ℝ]
      WithLp 2 (Lp G 2 (μ.restrict Ω) × Lp H 2 (μ.restrict Ω)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp G 2 (μ.restrict Ω))
      (Lp H 2 (μ.restrict Ω))).symm.toContinuousLinearMap).comp
      ((WithLp.sndL 2 ℝ (Lp F 2 (μ.restrict Ω)) (Lp G 2 (μ.restrict Ω))).prod
        (0 : _ →L[ℝ] Lp H 2 (μ.restrict Ω)))
  have hle : graphZero μ e P Ω ≤ (graphZero μ e Q Ω).comap
      (T : WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω)) →ₗ[ℝ]
        WithLp 2 (Lp G 2 (μ.restrict Ω) × Lp H 2 (μ.restrict Ω))) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_graphZero.preimage T.continuous)
    rintro q ⟨w, hw1, hw2, hw3, -, hq2⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    have hs : tsupport (classical e P w) ⊆ tsupport w := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra h
      refine hx ?_
      have : fderiv ℝ w x = 0 := image_eq_zero_of_notMem_tsupport
        fun h' => h (tsupport_fderiv_subset ℝ h')
      simp [classical, this]
    refine ⟨classical e P w, ?_, hw2.of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans hw3, hq2, ?_⟩
    · exact ContDiff.sum fun k _ => (P k).contDiff.comp
        ((hw1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    · filter_upwards [Lp.coeFn_zero H 2 (μ.restrict Ω)] with x hx
      rw [classical_classical hQP (hw1.of_le (by simp))]
      exact hx
  exact hle hp

end L2

end Geomnum
