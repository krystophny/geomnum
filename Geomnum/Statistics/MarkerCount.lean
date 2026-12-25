/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Confidence bounds from marker counts

Markers start at independent points `x i` with the common law `ν`. `K` of `n` markers hit a set `S`.
With `m = n ν(S)` and the deviance `g(m, k) = m - k + k log (k/m)`

* `P(K ≤ k) ≤ exp (-g(m, k))` for `k ≤ m` and `P(k ≤ K) ≤ exp (-g(m, k))` for `m ≤ k`
  (`count_le_bound`, `count_ge_bound`),
* `P(L ≤ g(m, K)) ≤ 2 exp (-L)` (`deviance_count_le`), so `{m | g(m, K) < L}` contains `n ν(S)` with
  probability at least `1 - 2 exp (-L)`.

`paired_difference_le` compares two numerical settings traced from the same starts. `C` and `F` are the starts
that each setting loses. The error of the counted difference of the losses depends on the number of changed
outcomes. `paired_certificate` takes that number from the same runs.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Geomnum

variable {Ω M ι : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [Fintype ι]

/-- Number of markers in `S`. -/
noncomputable def markerCount (x : ι → Ω → M) (S : Set M) (ω : Ω) : ℝ :=
  ∑ i, (x i ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω

/-- `m - k + k log (k/m)`. -/
noncomputable def deviance (m k : ℝ) : ℝ := m - k + k * log (k / m)

/-- `t s - m (e^t - 1 - t) ≤ g(m, m + s)`, with equality at `e^t = (m + s)/m`. -/
lemma le_deviance_add {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (t : ℝ) :
    t * s - m * (exp t - 1 - t) ≤ deviance m (m + s) := by
  have hq : 0 < (m + s) / m := by positivity
  have h1 := add_one_le_exp (t - log ((m + s) / m))
  rw [exp_sub, exp_log hq] at h1
  have h2 : (m + s) * (t - log ((m + s) / m) + 1) ≤ m * exp t := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  rw [deviance]; linarith

/-- `g(m, m + s)` decreases with `m` and increases with `s`. -/
lemma deviance_add_le {m U s s' : ℝ} (hm : 0 < m) (hU : m ≤ U) (hs : 0 ≤ s) (hs' : s ≤ s') :
    deviance U (U + s) ≤ deviance m (m + s') := by
  have hU0 := hm.trans_le hU
  have ht : 0 ≤ log ((U + s) / U) := log_nonneg ((one_le_div hU0).2 (by linarith))
  have ex : exp (log ((U + s) / U)) = (U + s) / U := exp_log (by positivity)
  have h1 := le_deviance_add hm (hs.trans hs') (log ((U + s) / U))
  have h2 := add_one_le_exp (log ((U + s) / U))
  have h3 : deviance U (U + s) =
      log ((U + s) / U) * s - U * (exp (log ((U + s) / U)) - 1 - log ((U + s) / U)) := by
    rw [ex, deviance]; field_simp; ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left hs' ht]

/-- `g(m, k)` increases with `m` for `k ≤ m`. -/
lemma deviance_mono_left {k U m : ℝ} (hk : 0 ≤ k) (hkU : k ≤ U) (hU0 : 0 < U) (hU : U ≤ m) :
    deviance U k ≤ deviance m k := by
  rcases hk.eq_or_lt with rfl | hk
  · simpa [deviance] using hU
  have hm := hU0.trans_le hU
  have h1 : log (m / U) ≤ m / U - 1 := log_le_sub_one_of_pos (by positivity)
  have h2 : log (k / U) = log (k / m) + log (m / U) := by
    rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have h3 : k * (m / U - 1) ≤ m - U := by
    rw [show k * (m / U - 1) = k / U * (m - U) by field_simp]
    exact mul_le_of_le_one_left (sub_nonneg.2 hU) ((div_le_one hU0).2 hkU)
  rw [deviance, deviance, h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]

/-- Independent starts with the law `ν`. -/
structure MarkerSample (x : ι → Ω → M) (μ : Measure Ω) (ν : Measure M) : Prop where
  meas : ∀ i, Measurable (x i)
  indep : iIndepFun x μ
  law : ∀ i, μ.map (x i) = ν

variable {x : ι → Ω → M} {μ : Measure Ω} {ν : Measure M} {S : Set M}

omit [MeasurableSpace Ω] [MeasurableSpace M] in
/-- The count is a natural number of at most `n`. -/
lemma markerCount_mem (ω : Ω) :
    ∃ k ∈ Finset.range (Fintype.card ι + 1), markerCount x S ω = (k : ℝ) := by
  classical
  refine ⟨(Finset.univ.filter fun i => x i ω ∈ S).card, ?_, ?_⟩
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _))
  · simp [markerCount, indicator_apply]

namespace MarkerSample

omit [Fintype ι] in
lemma mgf_indicator [IsProbabilityMeasure μ] (h : MarkerSample x μ ν) (hS : MeasurableSet S) (i : ι) (t : ℝ) :
    mgf ((x i ⁻¹' S).indicator fun _ => (1 : ℝ)) μ t = 1 + ν.real S * (exp t - 1) := by
  have hE : MeasurableSet (x i ⁻¹' S) := h.meas i hS
  have e : (fun ω => exp (t * (x i ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω)) =
      fun ω => 1 + (x i ⁻¹' S).indicator (fun _ => exp t - 1) ω := by
    funext ω; by_cases hω : ω ∈ x i ⁻¹' S <;> simp [hω]
  have hν : μ.real (x i ⁻¹' S) = ν.real S := by
    rw [← h.law i, map_measureReal_apply (h.meas i) hS]
  rw [mgf, e, integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_indicator_const _ hE, hν]
  simp

omit [Fintype ι] in
lemma integrable_exp [IsProbabilityMeasure μ] (h : MarkerSample x μ ν) (hS : MeasurableSet S) (i : ι) (t : ℝ) :
    Integrable (fun ω => exp (t * (x i ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω)) μ := by
  have e : (fun ω => exp (t * (x i ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω)) =
      fun ω => 1 + (x i ⁻¹' S).indicator (fun _ => exp t - 1) ω := by
    funext ω; by_cases hω : ω ∈ x i ⁻¹' S <;> simp [hω]
  rw [e]
  exact (integrable_const _).add ((integrable_const _).indicator (h.meas i hS))

omit [Fintype ι] in
lemma indep_indicator (h : MarkerSample x μ ν) (hS : MeasurableSet S) :
    iIndepFun (fun i => (x i ⁻¹' S).indicator fun _ => (1 : ℝ)) μ :=
  h.indep.comp (fun _ => S.indicator fun _ => (1 : ℝ)) fun _ => measurable_const.indicator hS

omit [Fintype ι] in
lemma measurable_indicator (h : MarkerSample x μ ν) (hS : MeasurableSet S) (i : ι) :
    Measurable ((x i ⁻¹' S).indicator fun _ => (1 : ℝ)) :=
  measurable_const.indicator (h.meas i hS)

/-- `E exp (t K) ≤ exp (n ν(S) (exp t - 1))`. -/
lemma mgf_count_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    (hS : MeasurableSet S) (t : ℝ) :
    mgf (markerCount x S) μ t ≤ exp (Fintype.card ι * ν.real S * (exp t - 1)) := by
  have e : markerCount x S = ∑ i, (x i ⁻¹' S).indicator fun _ => (1 : ℝ) := by
    funext ω; simp [markerCount]
  rw [e, (h.indep_indicator hS).mgf_sum (h.measurable_indicator hS)]
  simp_rw [h.mgf_indicator hS]
  rw [Finset.prod_const, Finset.card_univ, mul_assoc, exp_nat_mul]
  refine pow_le_pow_left₀ ?_ (by linarith [add_one_le_exp (ν.real S * (exp t - 1))]) _
  have h1 : ν.real S ≤ 1 := measureReal_le_one
  have h0 : 0 ≤ ν.real S := measureReal_nonneg
  nlinarith [exp_pos t]

lemma integrable_count [IsProbabilityMeasure μ] (h : MarkerSample x μ ν) (hS : MeasurableSet S) (t : ℝ) :
    Integrable (fun ω => exp (t * markerCount x S ω)) μ := by
  have := (h.indep_indicator hS).integrable_exp_mul_sum (h.measurable_indicator hS) (s := Finset.univ)
    fun i _ => h.integrable_exp hS i t
  simpa [markerCount] using this

/-- Few markers in `S`: `P(K ≤ k) ≤ exp (-g(n ν(S), k))` for `0 ≤ k ≤ n ν(S)`. -/
theorem count_le_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    (hS : MeasurableSet S) {k : ℝ} (hk : 0 ≤ k) (hkm : k ≤ Fintype.card ι * ν.real S) :
    μ.real {ω | markerCount x S ω ≤ k} ≤ exp (-deviance (Fintype.card ι * ν.real S) k) := by
  set m := Fintype.card ι * ν.real S with hm
  have key : ∀ t ≤ 0, μ.real {ω | markerCount x S ω ≤ k} ≤ exp (-t * k + m * (exp t - 1)) := fun t ht => by
    rw [exp_add]
    exact (measure_le_le_exp_mul_mgf k ht (h.integrable_count hS t)).trans
      (mul_le_mul_of_nonneg_left (h.mgf_count_le hS t) (exp_pos _).le)
  rcases hk.eq_or_lt with rfl | hk
  · -- the bound with `exp t` instead of `0` holds for every `t`
    have lim : Filter.Tendsto (fun t => exp (-t * 0 + m * (exp t - 1))) Filter.atBot (nhds (exp (-m))) := by
      have : Filter.Tendsto (fun t => -t * 0 + m * (exp t - 1)) Filter.atBot (nhds (0 + m * (0 - 1))) := by
        simp only [mul_zero]
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_exp_atBot.sub tendsto_const_nhds))
      simpa [Function.comp_def] using (continuous_exp.tendsto _).comp this
    simpa [deviance] using
      ge_of_tendsto lim ((Filter.eventually_le_atBot 0).mono fun t ht => key t ht)
  · have m0 : 0 < m := hk.trans_le hkm
    have := key (log (k / m)) (log_nonpos (by positivity) ((div_le_one m0).2 hkm))
    rw [exp_log (by positivity)] at this
    refine this.trans_eq ?_
    congr 1
    rw [deviance]; field_simp; ring

/-- Many markers in `S`: `P(k ≤ K) ≤ exp (-g(n ν(S), k))` for `n ν(S) ≤ k`. -/
theorem count_ge_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    (hS : MeasurableSet S) {k : ℝ} (hm : 0 < Fintype.card ι * ν.real S)
    (hkm : Fintype.card ι * ν.real S ≤ k) :
    μ.real {ω | k ≤ markerCount x S ω} ≤ exp (-deviance (Fintype.card ι * ν.real S) k) := by
  set m := Fintype.card ι * ν.real S
  have k0 : 0 < k := hm.trans_le hkm
  have ht : 0 ≤ log (k / m) := log_nonneg ((one_le_div hm).2 hkm)
  refine (measure_ge_le_exp_mul_mgf k ht (h.integrable_count hS _)).trans
    ((mul_le_mul_of_nonneg_left (h.mgf_count_le hS _) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add, exp_log (by positivity)]
  congr 1
  rw [deviance]; field_simp; ring

/-- One side of `deviance_count_le`. -/
theorem deviance_few_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    (hS : MeasurableSet S) (L : ℝ) :
    μ.real {ω | markerCount x S ω ≤ Fintype.card ι * ν.real S ∧
      L ≤ deviance (Fintype.card ι * ν.real S) (markerCount x S ω)} ≤ exp (-L) := by
  classical
  set m := Fintype.card ι * ν.real S
  let N := Finset.range (Fintype.card ι + 1)
  let A := N.filter fun j : ℕ => (j : ℝ) ≤ m ∧ L ≤ deviance m j
  rcases A.eq_empty_or_nonempty with hA | hA
  · have : {ω | markerCount x S ω ≤ m ∧ L ≤ deviance m (markerCount x S ω)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨j, hj, e⟩ := markerCount_mem (x := x) (S := S) ω
      have : j ∈ A := Finset.mem_filter.2 ⟨hj, by simpa [e] using hω⟩
      simp [hA] at this
    rw [this]; simpa using (exp_pos _).le
  · have hj := (Finset.mem_filter.1 (A.max'_mem hA)).2
    refine (measureReal_mono fun ω hω => ?_).trans ((h.count_le_bound hS (Nat.cast_nonneg _) hj.1).trans
      (exp_le_exp.2 (neg_le_neg hj.2)))
    obtain ⟨j, hjN, e⟩ := markerCount_mem (x := x) (S := S) ω
    have : j ∈ A := Finset.mem_filter.2 ⟨hjN, by simpa [e] using hω⟩
    simpa [e] using A.le_max' j this

/-- The deviance of the count exceeds `L` with probability at most `2 exp (-L)`. -/
theorem deviance_count_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    (hS : MeasurableSet S) (L : ℝ) :
    μ.real {ω | L ≤ deviance (Fintype.card ι * ν.real S) (markerCount x S ω)} ≤ 2 * exp (-L) := by
  classical
  rcases (by positivity : 0 ≤ Fintype.card ι * ν.real S).eq_or_lt with h0 | hm
  · -- without mass on `S` the count is zero almost surely
    rcases le_or_gt L 0 with hL | hL
    · linarith [measureReal_le_one (μ := μ) (s := {ω | L ≤ deviance (Fintype.card ι * ν.real S)
        (markerCount x S ω)}), one_le_exp (neg_nonneg.2 hL)]
    · have null : μ.real (⋃ i, x i ⁻¹' S) ≤ 0 := by
        refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_nonpos fun i _ => ?_)
        rw [← map_measureReal_apply (h.meas i) hS, h.law i]
        have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
        exact ((mul_eq_zero.1 h0.symm).resolve_left this.ne').le
      refine (measureReal_mono fun ω hω => ?_).trans (null.trans (by positivity))
      by_contra hn
      have hK : markerCount x S ω = 0 := by
        refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hn (mem_iUnion.2 ⟨i, hi⟩)) _
      simp only [mem_ofPred_eq, hK, ← h0, deviance] at hω
      norm_num at hω; linarith
  set m := Fintype.card ι * ν.real S with hmdef
  let N := Finset.range (Fintype.card ι + 1)
  have low := h.deviance_few_le hS L
  have high : μ.real {ω | m ≤ markerCount x S ω ∧ L ≤ deviance m (markerCount x S ω)} ≤ exp (-L) := by
    let A := N.filter fun j : ℕ => m ≤ (j : ℝ) ∧ L ≤ deviance m j
    rcases A.eq_empty_or_nonempty with hA | hA
    · have : {ω | m ≤ markerCount x S ω ∧ L ≤ deviance m (markerCount x S ω)} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨j, hj, e⟩ := markerCount_mem (x := x) (S := S) ω
        have : j ∈ A := Finset.mem_filter.2 ⟨hj, by simpa [e] using hω⟩
        simp [hA] at this
      rw [this]; simpa using (exp_pos _).le
    · have hj := (Finset.mem_filter.1 (A.min'_mem hA)).2
      refine (measureReal_mono fun ω hω => ?_).trans ((h.count_ge_bound hS hm hj.1).trans
        (exp_le_exp.2 (neg_le_neg hj.2)))
      obtain ⟨j, hjN, e⟩ := markerCount_mem (x := x) (S := S) ω
      have : j ∈ A := Finset.mem_filter.2 ⟨hjN, by simpa [e] using hω⟩
      simpa [e] using A.min'_le j this
  refine (measureReal_mono (s₂ := {ω | markerCount x S ω ≤ m ∧ L ≤ deviance m (markerCount x S ω)} ∪
    {ω | m ≤ markerCount x S ω ∧ L ≤ deviance m (markerCount x S ω)}) fun ω hω => ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
  exact (le_total (markerCount x S ω) m).imp (⟨·, hω⟩) (⟨·, hω⟩)

omit [MeasurableSpace M] in
/-- The indicator difference of `C` and `F` has the exponential `1 + 1_{C \ F} (e^t - 1) + 1_{F \ C} (e^{-t} - 1)`. -/
lemma exp_indicator_sub (C F : Set M) (t : ℝ) (y : M) :
    exp (t * (C.indicator (fun _ => (1 : ℝ)) y - F.indicator (fun _ => (1 : ℝ)) y)) =
      1 + (C \ F).indicator (fun _ => exp t - 1) y + (F \ C).indicator (fun _ => exp (-t) - 1) y := by
  by_cases h1 : y ∈ C <;> by_cases h2 : y ∈ F <;> simp [h1, h2]

/-- `E exp (t (K_C - K_F - n (ν(C) - ν(F)))) ≤ exp (U (exp |t| - 1 - |t|))` if `n ν(C ∆ F) ≤ U`. -/
lemma mgf_paired_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    {C F : Set M} (hC : MeasurableSet C) (hF : MeasurableSet F) {U : ℝ}
    (hU : Fintype.card ι * (ν.real (C \ F) + ν.real (F \ C)) ≤ U) (t : ℝ) :
    Integrable (fun ω => exp (t * (markerCount x C ω - markerCount x F ω))) μ ∧
    mgf (fun ω => markerCount x C ω - markerCount x F ω) μ t ≤
      exp (t * (Fintype.card ι * (ν.real C - ν.real F)) + U * (exp |t| - 1 - |t|)) := by
  let g : M → ℝ := fun y => C.indicator (fun _ => (1 : ℝ)) y - F.indicator (fun _ => (1 : ℝ)) y
  have hg : Measurable g := (measurable_const.indicator hC).sub (measurable_const.indicator hF)
  have ind : iIndepFun (fun i => g ∘ x i) μ := h.indep.comp (fun _ => g) fun _ => hg
  have e : (fun ω => markerCount x C ω - markerCount x F ω) = ∑ i, g ∘ x i := by
    funext ω
    rw [Finset.sum_apply, markerCount, markerCount, ← Finset.sum_sub_distrib]; rfl
  have int1 : ∀ i, Integrable (fun ω => (C \ F).indicator (fun _ => exp t - 1) (x i ω)) μ := fun i =>
    (integrable_const (exp t - 1)).indicator (h.meas i (hC.diff hF))
  have int2 : ∀ i, Integrable (fun ω => (F \ C).indicator (fun _ => exp (-t) - 1) (x i ω)) μ := fun i =>
    (integrable_const (exp (-t) - 1)).indicator (h.meas i (hF.diff hC))
  have ei : ∀ i, (fun ω => exp (t * (g ∘ x i) ω)) = fun ω => 1 + (C \ F).indicator (fun _ => exp t - 1) (x i ω) +
      (F \ C).indicator (fun _ => exp (-t) - 1) (x i ω) := fun i => by
    funext ω; exact exp_indicator_sub C F t (x i ω)
  have int : ∀ i, Integrable (fun ω => exp (t * (g ∘ x i) ω)) μ := fun i => by
    rw [ei i]; exact ((integrable_const _).add (int1 i)).add (int2 i)
  have real : ∀ i, ∀ S : Set M, MeasurableSet S → ∀ c : ℝ,
      ∫ ω, S.indicator (fun _ => c) (x i ω) ∂μ = ν.real S * c := fun i S hS c => by
    have : (fun ω => S.indicator (fun _ => c) (x i ω)) = (x i ⁻¹' S).indicator fun _ => c := by
      funext ω; rfl
    rw [this, integral_indicator_const _ (h.meas i hS), ← map_measureReal_apply (h.meas i) hS, h.law i,
      smul_eq_mul]
  have mg : ∀ i, mgf (g ∘ x i) μ t = 1 + (ν.real (C \ F) * (exp t - 1) + ν.real (F \ C) * (exp (-t) - 1)) := by
    intro i
    have e1 := integral_add (f := fun ω => 1 + (C \ F).indicator (fun _ => exp t - 1) (x i ω))
      ((integrable_const (1 : ℝ)).add (int1 i)) (int2 i)
    rw [mgf, ei i, e1, integral_add (integrable_const _) (int1 i), real i _ (hC.diff hF), real i _ (hF.diff hC)]
    simp [add_assoc]
  constructor
  · have := ind.integrable_exp_mul_sum (fun i => hg.comp (h.meas i)) (s := Finset.univ) fun i _ => int i
    rwa [← e] at this
  rw [e, ind.mgf_sum fun i => hg.comp (h.meas i)]
  simp_rw [mg]
  rw [Finset.prod_const, Finset.card_univ]
  set p := ν.real (C \ F)
  set q := ν.real (F \ C)
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : 0 ≤ q := measureReal_nonneg
  have hd : ν.real C - ν.real F = p - q := by
    have e1 := measureReal_inter_add_sdiff (μ := ν) (s := C) hF
    have e2 := measureReal_inter_add_sdiff (μ := ν) (s := F) hC
    rw [inter_comm] at e2
    linarith
  have nonneg : 0 ≤ 1 + (p * (exp t - 1) + q * (exp (-t) - 1)) := by
    have hpq : p + q ≤ 1 := by
      rw [← measureReal_union (disjoint_sdiff_sdiff) (hF.diff hC)]; exact measureReal_le_one
    nlinarith [exp_pos t, exp_pos (-t)]
  refine (pow_le_pow_left₀ nonneg (show _ ≤ exp (p * (exp t - 1) + q * (exp (-t) - 1)) by
    linarith [add_one_le_exp (p * (exp t - 1) + q * (exp (-t) - 1))]) _).trans ?_
  rw [← exp_nat_mul, exp_le_exp, hd]
  -- both exponentials are below the one of `|t|`
  have ha : exp t - 1 - t ≤ exp |t| - 1 - |t| := by
    rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1]
      have := self_le_sinh_iff.2 (neg_nonneg.2 h2.le)
      rw [sinh_eq, neg_neg] at this; linarith
  have hb : exp (-t) - 1 + t ≤ exp |t| - 1 - |t| := by
    rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [h1]
      have := self_le_sinh_iff.2 h2
      rw [sinh_eq] at this; linarith
    · rw [h1]; linarith
  have hG : 0 ≤ exp |t| - 1 - |t| := by linarith [add_one_le_exp |t|]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) * (p * (exp t - 1) + q * (exp (-t) - 1))
      = t * (Fintype.card ι * (p - q)) + Fintype.card ι * (p * (exp t - 1 - t) + q * (exp (-t) - 1 + t)) := by ring
    _ ≤ t * (Fintype.card ι * (p - q)) + Fintype.card ι * (p * (exp |t| - 1 - |t|) + q * (exp |t| - 1 - |t|)) := by
        gcongr
    _ = t * (Fintype.card ι * (p - q)) + Fintype.card ι * (p + q) * (exp |t| - 1 - |t|) := by ring
    _ ≤ _ := by gcongr

/-- Two settings trace the same starts and lose the sets `C` and `F`. If `U` bounds the expected number of
changed outcomes, the counted difference of the losses misses `n (ν(C) - ν(F))` by `s` or more with
probability at most `2 exp (-g(U, U + s))`. -/
theorem paired_difference_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    {C F : Set M} (hC : MeasurableSet C) (hF : MeasurableSet F) {U s : ℝ} (hU0 : 0 < U) (hs : 0 ≤ s)
    (hU : Fintype.card ι * (ν.real (C \ F) + ν.real (F \ C)) ≤ U) :
    μ.real {ω | s ≤ |markerCount x C ω - markerCount x F ω - Fintype.card ι * (ν.real C - ν.real F)|} ≤
      2 * exp (-deviance U (U + s)) := by
  set D := Fintype.card ι * (ν.real C - ν.real F) with hD
  let t := log ((U + s) / U)
  have ht : 0 ≤ t := log_nonneg ((one_le_div hU0).2 (by linarith))
  have ex : exp t = (U + s) / U := exp_log (by positivity)
  have val : -t * s + U * (exp t - 1 - t) = -deviance U (U + s) := by
    rw [ex, deviance]; field_simp; ring
  obtain ⟨i1, m1⟩ := h.mgf_paired_le hC hF hU t
  obtain ⟨i2, m2⟩ := h.mgf_paired_le hC hF hU (-t)
  rw [abs_of_nonneg ht] at m1
  rw [abs_neg, abs_of_nonneg ht] at m2
  have up := measure_ge_le_exp_mul_mgf (D + s) ht i1
  have lo := measure_le_le_exp_mul_mgf (D - s) (neg_nonpos.2 ht) i2
  have up' : μ.real {ω | D + s ≤ markerCount x C ω - markerCount x F ω} ≤ exp (-deviance U (U + s)) := by
    refine up.trans ((mul_le_mul_of_nonneg_left m1 (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, ← val]; congr 1; ring
  have lo' : μ.real {ω | markerCount x C ω - markerCount x F ω ≤ D - s} ≤ exp (-deviance U (U + s)) := by
    refine lo.trans ((mul_le_mul_of_nonneg_left m2 (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, ← val]; congr 1; ring
  have := measureReal_union_le (μ := μ) {ω | D + s ≤ markerCount x C ω - markerCount x F ω}
    {ω | markerCount x C ω - markerCount x F ω ≤ D - s}
  refine (measureReal_mono fun ω hω => ?_).trans (this.trans (by linarith))
  rcases le_abs.1 (show s ≤ |_| from hω) with h1 | h1
  · exact Or.inl (by simp only [mem_ofPred_eq]; linarith)
  · exact Or.inr (by simp only [mem_ofPred_eq]; linarith)

/-- The certificate of a paired comparison. From the count `K` of changed outcomes take any `U ≥ K` with
`L₁ ≤ g(U, K)` and any `s` with `L₂ ≤ g(U, U + s)`. The counted difference of the losses misses its
expectation by `s` or more with probability at most `exp (-L₁) + 2 exp (-L₂)`. -/
theorem paired_certificate [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : MarkerSample x μ ν)
    {C F : Set M} (hC : MeasurableSet C) (hF : MeasurableSet F)
    (hm : 0 < Fintype.card ι * ν.real ((C \ F) ∪ (F \ C))) (L₁ L₂ : ℝ) :
    μ.real {ω | ∃ U s : ℝ, 0 < U ∧ 0 ≤ s ∧ markerCount x ((C \ F) ∪ (F \ C)) ω ≤ U ∧
      L₁ ≤ deviance U (markerCount x ((C \ F) ∪ (F \ C)) ω) ∧ L₂ ≤ deviance U (U + s) ∧
      s ≤ |markerCount x C ω - markerCount x F ω - Fintype.card ι * (ν.real C - ν.real F)|} ≤
      exp (-L₁) + 2 * exp (-L₂) := by
  classical
  have hS : MeasurableSet ((C \ F) ∪ (F \ C)) := (hC.diff hF).union (hF.diff hC)
  set m := Fintype.card ι * ν.real ((C \ F) ∪ (F \ C)) with hmdef
  set D := Fintype.card ι * (ν.real C - ν.real F)
  have hU : Fintype.card ι * (ν.real (C \ F) + ν.real (F \ C)) ≤ m := by
    rw [hmdef, measureReal_union disjoint_sdiff_sdiff (hF.diff hC)]
  have diff : μ.real {ω | L₂ ≤ deviance m (m + |markerCount x C ω - markerCount x F ω - D|)} ≤
      2 * exp (-L₂) := by
    let N := Finset.range (Fintype.card ι + 1)
    let A := ((N ×ˢ N).image fun j : ℕ × ℕ => |(j.1 : ℝ) - j.2 - D|).filter fun a => L₂ ≤ deviance m (m + a)
    have mem : ∀ ω, L₂ ≤ deviance m (m + |markerCount x C ω - markerCount x F ω - D|) →
        |markerCount x C ω - markerCount x F ω - D| ∈ A := fun ω hω => by
      obtain ⟨j, hj, ej⟩ := markerCount_mem (x := x) (S := C) ω
      obtain ⟨k, hk, ek⟩ := markerCount_mem (x := x) (S := F) ω
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(j, k), Finset.mem_product.2 ⟨hj, hk⟩, ?_⟩, hω⟩
      simp [ej, ek]
    rcases A.eq_empty_or_nonempty with hA | hA
    · have : {ω | L₂ ≤ deviance m (m + |markerCount x C ω - markerCount x F ω - D|)} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => by simpa [hA] using mem ω hω
      rw [this]; simpa using (exp_pos _).le
    · have hj := Finset.mem_filter.1 (A.min'_mem hA)
      have h0 : 0 ≤ A.min' hA := by
        obtain ⟨j, _, ej⟩ := Finset.mem_image.1 hj.1
        rw [← ej]; positivity
      refine (measureReal_mono fun ω hω => ?_).trans ((h.paired_difference_le hC hF hm h0 hU).trans ?_)
      · exact A.min'_le _ (mem ω hω)
      · linarith [exp_le_exp.2 (neg_le_neg hj.2)]
  have few := h.deviance_few_le hS L₁
  have un := measureReal_union_le (μ := μ) {ω | markerCount x ((C \ F) ∪ (F \ C)) ω ≤ m ∧
    L₁ ≤ deviance m (markerCount x ((C \ F) ∪ (F \ C)) ω)}
    {ω | L₂ ≤ deviance m (m + |markerCount x C ω - markerCount x F ω - D|)}
  refine (measureReal_mono fun ω hω => ?_).trans (un.trans (add_le_add few diff))
  obtain ⟨U, s, hU0, hs, hK, h1, h2, h3⟩ := hω
  have K0 : 0 ≤ markerCount x ((C \ F) ∪ (F \ C)) ω := by
    obtain ⟨j, _, e⟩ := markerCount_mem (x := x) (S := (C \ F) ∪ (F \ C)) ω
    rw [e]; positivity
  rcases le_total m U with hmU | hmU
  · exact Or.inr (h2.trans (deviance_add_le hm hmU hs h3))
  · exact Or.inl ⟨hK.trans hmU, h1.trans (deviance_mono_left K0 hK hU0 hmU)⟩

end MarkerSample

end Geomnum
