/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Uniform convergence of Birkhoff averages under unique ergodicity

Let `K` be a compact set that a map `T` takes into itself, `T` continuous on `K`, and let
`μ` be the only `T`-invariant probability measure carried by `K`. For every `g` continuous
on `K` the averages `(1/n) ∑_{k<n} g(T^k x)` converge to `∫ g dμ` uniformly in `x ∈ K`
(`UniquelyErgodicOn.tendstoUniformlyOn_birkhoffAverage`).

Proof: otherwise there are `ε > 0`, `n_j → ∞` and `x_j` with averages `ε` away from the
mean. The empirical measures of these orbit pieces have a cluster point, which is invariant
because `|∑_{k<n} (g ∘ T - g)(T^k x)| ≤ 2 ‖g‖`. By uniqueness it is `μ`, a contradiction.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace Geomnum

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [HasOuterApproxClosed X]
  [MeasurableSpace X] [BorelSpace X] {T : X → X}

omit [CompactSpace X] in
/-- A cluster point of empirical measures of orbit pieces of growing length is invariant. -/
lemma measurePreserving_of_mapClusterPt (hT : Continuous T) {x : ℕ → X} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {μ : ProbabilityMeasure X}
    (hμ : MapClusterPt μ atTop fun j => (⟨empiricalMeasure T (x j) (n j), inferInstance⟩ :
      ProbabilityMeasure X)) :
    MeasurePreserving T (μ : Measure X) μ := by
  refine ⟨hT.measurable, ?_⟩
  have : IsProbabilityMeasure (Measure.map T (μ : Measure X)) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hT hμ (g := g) ?_
  have hb : ∀ j, ‖(∫ y, (g ∘ T) y ∂(empiricalMeasure T (x j) (n j))) -
      ∫ y, g y ∂(empiricalMeasure T (x j) (n j))‖ ≤ 2 * ‖g‖ * (1 / ((n j : ℝ) + 1)) := by
    intro j
    rw [integral_empiricalMeasure_eq_birkhoffaverage, integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage_comp_apply, birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ),
      birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ),
      birkhoffAverage_apply_sub_birkhoffAverage, norm_smul]
    have h1 : ‖g (T^[n j + 1] (x j)) - g (x j)‖ ≤ 2 * ‖g‖ := by
      calc _ ≤ ‖g (T^[n j + 1] (x j))‖ + ‖g (x j)‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
        _ = _ := by ring
    have h2 : ‖((n j + 1 : ℕ) : ℝ)⁻¹‖ = 1 / ((n j : ℝ) + 1) := by
      rw [norm_inv, Real.norm_of_nonneg (by positivity)]; push_cast; rw [one_div]
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine squeeze_zero_norm hb ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
  simpa using this.const_mul (2 * ‖g‖)

/-- On a compact space with a single invariant probability measure the averages of a
continuous function converge uniformly to its mean. -/
theorem tendstoUniformly_birkhoffAverage (hT : Continuous T) {μ : Measure X}
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ)
    (g : X →ᵇ ℝ) :
    TendstoUniformly (fun n x => birkhoffAverage ℝ T g n x) (fun _ => ∫ y, g y ∂μ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  by_contra! hcon
  obtain ⟨ε, hε, hf⟩ := hcon
  have hf' : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∃ x,
      ε ≤ dist (∫ y, g y ∂μ) (birkhoffAverage ℝ T g (n + 1) x) := by
    intro j
    obtain ⟨n, hn, h⟩ := (frequently_atTop.1 hf) (j + 1)
    obtain ⟨x, hx⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨m, by omega, x, hx⟩
  choose n hjn x hx using hf'
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hjn tendsto_id
  let u : ℕ → ProbabilityMeasure X := fun j => ⟨empiricalMeasure T (x j) (n j), inferInstance⟩
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt (u := u) (f := atTop) (by simp)
  have hνμ := huniq ν inferInstance (measurePreserving_of_mapClusterPt hT hnt hν)
  obtain ⟨U, hUl, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUν) g
  rw [hνμ] at h1
  have h2 : ∀ᶠ j in (U : Filter ℕ), dist (∫ y, g y ∂(empiricalMeasure T (x j) (n j)))
      (∫ y, g y ∂μ) < ε := h1 (Metric.ball_mem_nhds _ hε)
  obtain ⟨j, hj⟩ := h2.exists
  rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ), dist_comm] at hj
  exact absurd hj (not_lt.2 (hx j))

end Compact

section Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `μ` is the only `T`-invariant probability measure carried by `K`. -/
structure UniquelyErgodicOn (T : X → X) (K : Set X) (μ : Measure X) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measure_compl : μ Kᶜ = 0
  measurePreserving : MeasurePreserving T μ μ
  unique : ∀ ν : Measure X, IsProbabilityMeasure ν → ν Kᶜ = 0 → MeasurePreserving T ν ν → ν = μ

variable [MetrizableSpace X] [BorelSpace X] {T : X → X} {K : Set X}
  {μ : Measure X}

/-- **Uniform convergence of Birkhoff averages under unique ergodicity**, on a compact
invariant set. -/
theorem UniquelyErgodicOn.tendstoUniformlyOn_birkhoffAverage (h : UniquelyErgodicOn T K μ)
    (hK : IsCompact K) (hT : ContinuousOn T K) (hTK : Set.MapsTo T K K) {g : X → ℝ}
    (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun n x => birkhoffAverage ℝ T g n x) (fun _ => ∫ y, g y ∂μ) atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := h.isProbabilityMeasure
  have hKm : MeasurableSet K := hK.measurableSet
  have hι : MeasurableEmbedding (Subtype.val : K → X) := MeasurableEmbedding.subtype_coe hKm
  set S : K → K := hTK.restrict
  have hS : Continuous S := hT.mapsToRestrict hTK
  -- the restriction of `μ` to `K`
  set μK : Measure K := μ.comap Subtype.val
  have hmap : μK.map Subtype.val = μ := by
    rw [hι.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h.measure_compl
      |>.mono fun x hx => by simpa using hx)
  have huniq : ∀ ν : Measure K, IsProbabilityMeasure ν → MeasurePreserving S ν ν → ν = μK := by
    intro ν hν hSν
    have hp : IsProbabilityMeasure (ν.map (Subtype.val : K → X)) :=
      (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).2 hν
    have he : ν.map (Subtype.val : K → X) = μ := by
      refine h.unique _ hp ?_ ?_
      · rw [hι.map_apply]
        have : (Subtype.val : K → X) ⁻¹' Kᶜ = ∅ := by ext x; simp
        rw [this, measure_empty]
      · refine ⟨h.measurePreserving.measurable, ?_⟩
        rw [Measure.map_map h.measurePreserving.measurable hι.measurable]
        conv_rhs => rw [← hSν.map_eq]
        rw [Measure.map_map hι.measurable hSν.measurable]
        rfl
    ext A hA
    have h1 := congrArg (fun m : Measure X => m (Subtype.val '' A)) (he.trans hmap.symm)
    simp only [hι.map_apply, Set.preimage_image_eq _ Subtype.val_injective] at h1
    exact h1
  set gK : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict g, hg.domRestrict⟩
  have hu := tendstoUniformly_birkhoffAverage hS huniq gK
  have hint : ∫ y, gK y ∂μK = ∫ y, g y ∂μ := by
    conv_rhs => rw [← hmap]
    rw [hι.integral_map]
    rfl
  rw [hint] at hu
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hit : ∀ (k : ℕ) (x : K), ((S^[k] x : K) : X) = T^[k] (x : X) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hfun : (fun n (x : K) => birkhoffAverage ℝ T g n (x : X)) =
      fun n x => birkhoffAverage ℝ S gK n x := by
    funext n x
    simp only [birkhoffAverage, birkhoffSum, ← hit]
    rfl
  exact hfun ▸ hu

end Set

end Geomnum
