/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Birkhoff's pointwise ergodic theorem

Let `T` preserve a finite measure `μ` and let `g` be integrable. The averages
`A_n g = (1/n) ∑_{k<n} g ∘ T^k` converge almost everywhere to the conditional expectation
of `g` given the `T`-invariant sets (`tendsto_birkhoffAverage_condExp`). If `T` is
ergodic, the limit is the mean `μ(X)⁻¹ ∫ g dμ` (`Ergodic.tendsto_birkhoffAverage`).

Proof: subtract the limit, so that `∫_E g dμ = 0` for every invariant `E`. For `ε > 0` the
set `E` where the sums of `g - ε` are unbounded above is invariant, and the maximal ergodic
theorem on `E` gives `0 ≤ ∫_E (g - ε) dμ = -ε μ(E)`, so `μ(E) = 0`. Hence
`limsup A_n g ≤ ε` almost everywhere, and the same holds for `-g`.
-/

open MeasureTheory Filter Topology

namespace Geomnum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- The set where the Birkhoff sums of `k` are unbounded above. -/
def unboundedSums (T : α → α) (k : α → ℝ) : Set α :=
  {x | ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < birkhoffSum T k n x}

lemma measurableSet_unboundedSums (hT : Measurable T) {k : α → ℝ} (hk : Measurable k) :
    MeasurableSet (unboundedSums T k) := by
  have : unboundedSums T k = ⋂ M : ℕ, ⋃ n : ℕ, {x | (M : ℝ) < birkhoffSum T k n x} := by
    ext x; simp [unboundedSums]
  rw [this]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (measurable_birkhoffSum hT hk)

omit [MeasurableSpace α] in
lemma preimage_unboundedSums (T : α → α) (k : α → ℝ) :
    T ⁻¹' unboundedSums T k = unboundedSums T k := by
  ext x
  simp only [unboundedSums, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h M
    obtain ⟨L, hL⟩ := exists_nat_gt ((M : ℝ) - k x)
    obtain ⟨n, hn⟩ := h L
    exact ⟨n + 1, by rw [birkhoffSum_succ_apply']; linarith⟩
  · intro h M
    obtain ⟨L, hL⟩ := exists_nat_gt ((M : ℝ) + k x)
    obtain ⟨n, hn⟩ := h (max L 0)
    cases n with
    | zero => simp at hn; exact absurd hn (not_lt.2 (Nat.cast_nonneg _))
    | succ n =>
      rw [birkhoffSum_succ_apply'] at hn
      simp only [zero_le, sup_of_le_left] at hn
      exact ⟨n, by linarith⟩

variable [IsFiniteMeasure μ]

/-- If `g` has zero integral over every invariant set, the sums of `g - ε` are bounded above
almost everywhere. -/
lemma measure_unboundedSums_eq_zero (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hgm : Measurable g) (hg : Integrable g μ)
    (h0 : ∀ E, MeasurableSet E → T ⁻¹' E = E → ∫ x in E, g x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    μ (unboundedSums T fun x => g x - ε) = 0 := by
  set k : α → ℝ := fun x => g x - ε
  set E := unboundedSums T k
  have hE : MeasurableSet E := measurableSet_unboundedSums hT.measurable (hgm.sub_const ε)
  have hinv : T ⁻¹' E = E := preimage_unboundedSums T k
  have hTE : MeasurePreserving T (μ.restrict E) (μ.restrict E) := by
    have := hT.restrict_preimage hE
    rwa [hinv] at this
  have hki : Integrable k μ := hg.sub (integrable_const ε)
  have hmax := setIntegral_birkhoffSumSup_nonneg (μ.restrict E) hTE hki.restrict
  have hsub : E ⊆ {x | 0 < birkhoffSumSup T k x} := by
    intro x hx
    obtain ⟨n, hn⟩ := hx 0
    have h1 : (0 : EReal) < ((birkhoffSum T k n x : ℝ) : EReal) := by exact_mod_cast hn
    exact h1.trans_le (le_iSup (fun n => ((birkhoffSum T k n x : ℝ) : EReal)) n)
  have hr : (μ.restrict E).restrict {x | 0 < birkhoffSumSup T k x} = μ.restrict E := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_restrict_mem hE] with x hx using hsub hx
  rw [hr, integral_sub hg.restrict (integrable_const ε), h0 E hE hinv, integral_const] at hmax
  simp only [measureReal_restrict_apply_univ, smul_eq_mul, zero_sub, Left.nonneg_neg_iff] at hmax
  have : μ.real E = 0 := by
    have h1 : 0 ≤ μ.real E := measureReal_nonneg
    nlinarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 this

lemma tendsto_zero_of_sums_bounded {S : ℕ → ℝ}
    (h1 : ∀ j : ℕ, ∃ M : ℝ, ∀ n : ℕ, S n - n * (1 / ((j : ℝ) + 1)) ≤ M)
    (h2 : ∀ j : ℕ, ∃ M : ℝ, ∀ n : ℕ, -S n - n * (1 / ((j : ℝ) + 1)) ≤ M) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * S n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨M1, hM1⟩ := h1 j
  obtain ⟨M2, hM2⟩ := h2 j
  obtain ⟨N, hN⟩ := exists_nat_gt (max M1 M2 / (ε / 2))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hM : max M1 M2 < n * (ε / 2) := by
    rw [div_lt_iff₀ (half_pos hε)] at hN
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hn0, inv_mul_lt_iff₀ hn0, abs_lt]
  have e1 := hM1 n
  have e2 := hM2 n
  have hj' : (n : ℝ) * (1 / ((j : ℝ) + 1)) ≤ n * (ε / 2) :=
    mul_le_mul_of_nonneg_left hj.le hn0.le
  constructor
  · linarith [le_max_right M1 M2]
  · linarith [le_max_left M1 M2]

/-- The averages of `g` tend to zero almost everywhere if `g` has zero integral over every
invariant set. -/
theorem tendsto_birkhoffAverage_zero (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hg : Integrable g μ)
    (h0 : ∀ E, MeasurableSet E → T ⁻¹' E = E → ∫ x in E, g x ∂μ = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 0) := by
  -- a measurable representative with the same sums almost everywhere
  set g' : α → ℝ := hg.1.mk g
  have hgg' : g =ᵐ[μ] g' := hg.1.ae_eq_mk
  have hg'm : Measurable g' := hg.1.stronglyMeasurable_mk.measurable
  have hg'i : Integrable g' μ := hg.congr hgg'
  have h0' : ∀ E, MeasurableSet E → T ⁻¹' E = E → ∫ x in E, g' x ∂μ = 0 := fun E hE hi => by
    rw [← h0 E hE hi]
    exact integral_congr_ae (ae_restrict_of_ae hgg'.symm)
  have h0'' : ∀ E, MeasurableSet E → T ⁻¹' E = E → ∫ x in E, -g' x ∂μ = 0 := fun E hE hi => by
    rw [integral_neg, h0' E hE hi, neg_zero]
  have hsum : ∀ᵐ x ∂μ, ∀ n, birkhoffSum T g n x = birkhoffSum T g' n x := by
    have : ∀ᵐ x ∂μ, ∀ n, g (T^[n] x) = g' (T^[n] x) :=
      ae_all_iff.2 fun n => (hT.iterate n).quasiMeasurePreserving.ae_eq_comp hgg'
    filter_upwards [this] with x hx n
    exact Finset.sum_congr rfl fun i _ => hx i
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have b1 : ∀ᵐ x ∂μ, ∀ j : ℕ, x ∉ unboundedSums T fun x => g' x - 1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 fun j =>
      measure_eq_zero_iff_ae_notMem.1 (measure_unboundedSums_eq_zero hT hg'm hg'i h0' (hpos j))
  have b2 : ∀ᵐ x ∂μ, ∀ j : ℕ, x ∉ unboundedSums T fun x => -g' x - 1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 fun j =>
      measure_eq_zero_iff_ae_notMem.1
        (measure_unboundedSums_eq_zero hT hg'm.neg hg'i.neg h0'' (hpos j))
  filter_upwards [hsum, b1, b2] with x hx h1 h2
  have key : ∀ (k : α → ℝ) (ε : ℝ), x ∉ unboundedSums T (fun x => k x - ε) →
      ∃ M : ℝ, ∀ n : ℕ, birkhoffSum T k n x - n * ε ≤ M := by
    intro k ε h
    simp only [unboundedSums, Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at h
    obtain ⟨M, hM⟩ := h
    refine ⟨M, fun n => le_trans (le_of_eq ?_) (hM n)⟩
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have := tendsto_zero_of_sums_bounded (S := fun n => birkhoffSum T g n x)
    (fun j => by simpa only [hx] using key _ _ (h1 j))
    (fun j => by
      obtain ⟨M, hM⟩ := key _ _ (h2 j)
      refine ⟨M, fun n => ?_⟩
      have e : birkhoffSum T (fun x => -g' x) n x = -birkhoffSum T g' n x := by
        simp [birkhoffSum, Finset.sum_neg_distrib]
      rw [hx, ← e]
      exact hM n)
  simpa [birkhoffAverage] using this

/-- **Birkhoff's pointwise ergodic theorem.** For a map preserving a finite measure, the
averages of an integrable function converge almost everywhere to its conditional expectation
given the invariant sets. -/
theorem tendsto_birkhoffAverage_condExp (hT : MeasurePreserving T μ μ) {g : α → ℝ}
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop
      (𝓝 ((μ[g | MeasurableSpace.invariants T]) x)) := by
  have hle : MeasurableSpace.invariants T ≤ ‹MeasurableSpace α› :=
    MeasurableSpace.invariants_le T
  set c := μ[g | MeasurableSpace.invariants T] with hc
  have hci : Integrable c μ := integrable_condExp
  have hcT : c ∘ T = c := by
    have hm : Measurable[MeasurableSpace.invariants T] c :=
      stronglyMeasurable_condExp.measurable
    exact MeasurableSpace.comp_eq_of_measurable_invariants hm
  have h := tendsto_birkhoffAverage_zero hT (hg.sub hci) (fun E hE hi => by
    have hE' : MeasurableSet[MeasurableSpace.invariants T] E :=
      MeasurableSpace.measurableSet_invariants.2 ⟨hE, hi⟩
    simp only [Pi.sub_apply]
    rw [integral_sub hg.integrableOn hci.integrableOn, hc, setIntegral_condExp hle hg hE',
      sub_self])
  filter_upwards [h] with x hx
  have h2 := hx.add_const (c x)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hcT (by positivity)]
  ring

/-- **Birkhoff's theorem for an ergodic map.** The averages converge almost everywhere to
the mean. -/
theorem _root_.Ergodic.tendsto_birkhoffAverage (hT : Ergodic T μ) {g : α → ℝ}
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop
      (𝓝 ((μ.real Set.univ)⁻¹ * ∫ y, g y ∂μ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hu : μ.real Set.univ ≠ 0 := by
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hμ
  set m : ℝ := (μ.real Set.univ)⁻¹ * ∫ y, g y ∂μ with hm
  have h := tendsto_birkhoffAverage_zero hT.toMeasurePreserving (hg.sub (integrable_const m))
    (fun E hE hi => by
      simp only [Pi.sub_apply]
      rcases hT.toPreErgodic.ae_empty_or_univ hE.nullMeasurableSet (by rw [hi]) with h | h
      · rw [setIntegral_congr_set h]; simp
      · rw [setIntegral_congr_set h, setIntegral_univ, integral_sub hg (integrable_const m),
          integral_const, smul_eq_mul, hm, ← mul_assoc, mul_inv_cancel₀ hu, one_mul, sub_self])
  filter_upwards [h] with x hx
  have h2 := hx.add_const m
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : birkhoffAverage ℝ T (fun _ => m) n x = m := by
    rw [birkhoffAverage_const ℝ T m (by positivity)]
  have := birkhoffAverage_sub_apply (R := ℝ) (f := T) (g := g) (g' := fun _ => m) n x
  rw [this, e]
  ring

end Geomnum
