/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.UniqueErgodicity

/-!
# Unique ergodicity of a periodic orbit

Let `T^n p = p` with `0 < n`. The orbit `{T^k p}` carries a single `T`-invariant probability
measure, the mean of the point masses at `p, T p, …, T^(n-1) p`
(`uniquelyErgodicOn_periodicOrbit`), and every observable has the average
`(1/n) ∑_{k<n} g(T^k p)` over `n` steps (`birkhoffSum_periodic_mul`).

For uniqueness let `ν` be invariant and concentrated on the orbit. For measurable `A` the number
of visits `∑_{k<n} 1_A(T^k z)` is the same for all `z` on the orbit, and its integral is
`n ν(A)`.
-/

open MeasureTheory Set

namespace Geomnum

variable {X : Type*} {T : X → X} {p : X} {n : ℕ}

/-- The orbit `{p, T p, …, T^(n-1) p}`. -/
def orbitSet (T : X → X) (p : X) (n : ℕ) : Set X := (fun k => T^[k] p) '' (Finset.range n : Set ℕ)

lemma iterate_mem_orbitSet (hp : T^[n] p = p) (hn : 0 < n) (k : ℕ) : T^[k] p ∈ orbitSet T p n := by
  refine ⟨k % n, by simpa using Nat.mod_lt k hn, ?_⟩
  have h : ∀ m, T^[n * m] p = p := fun m => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hp m
  show T^[k % n] p = T^[k] p
  conv_rhs => rw [← Nat.mod_add_div k n, Function.iterate_add_apply, h]

lemma mapsTo_orbitSet (hp : T^[n] p = p) (hn : 0 < n) :
    MapsTo T (orbitSet T p n) (orbitSet T p n) := by
  rintro _ ⟨k, -, rfl⟩
  have := iterate_mem_orbitSet hp hn (k + 1)
  rwa [Function.iterate_succ_apply'] at this

/-- The sum of `g` over one period is the same for every start on the orbit. -/
lemma birkhoffSum_periodic {M : Type*} [AddCommGroup M] (hp : T^[n] p = p) (g : X → M) {z : X}
    (hz : z ∈ orbitSet T p n) : birkhoffSum T g n z = birkhoffSum T g n p := by
  obtain ⟨k, -, rfl⟩ := hz
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : T^[n] (T^[k] p) = T^[k] p := by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
    have h1 := birkhoffSum_apply_sub_birkhoffSum T g n (T^[k] p)
    rw [hk, sub_self, sub_eq_zero] at h1
    show birkhoffSum T g n (T^[k + 1] p) = _
    rw [Function.iterate_succ_apply', h1]
    exact ih

/-- Over `m` periods the sum of `g` is `m` times the sum over one period. -/
lemma birkhoffSum_periodic_mul (hp : T^[n] p = p) (g : X → ℝ) (m : ℕ) :
    birkhoffSum T g (n * m) p = m * birkhoffSum T g n p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : T^[n * m] p = p := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed hp m
    rw [Nat.mul_succ, birkhoffSum_add_right_apply, h, ih]
    push_cast; ring

variable [MeasurableSpace X]

/-- Mean of the point masses on the orbit. -/
noncomputable def orbitMeasure (T : X → X) (p : X) (n : ℕ) : Measure X :=
  (n : ENNReal)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (T^[k] p)

lemma lintegral_visits [MeasurableSingletonClass X] {ν : Measure X} (hT : MeasurePreserving T ν ν)
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    ∫⁻ z, ∑ k ∈ Finset.range n, A.indicator 1 (T^[k] z) ∂ν = n * ν A := by
  rw [lintegral_finsetSum (f := fun k z => A.indicator 1 (T^[k] z)) _ fun k _ =>
    (measurable_one.indicator hA).comp (hT.iterate k).measurable]
  have h : ∀ k, ∫⁻ z, A.indicator 1 (T^[k] z) ∂ν = ν A := fun k => by
    rw [(hT.iterate k).lintegral_comp (measurable_one.indicator hA), lintegral_indicator_one hA]
  simp [h]

/-- **A periodic orbit is uniquely ergodic.** -/
theorem uniquelyErgodicOn_periodicOrbit [MeasurableSingletonClass X] (hT : Measurable T)
    (hp : T^[n] p = p) (hn : 0 < n) :
    UniquelyErgodicOn T (orbitSet T p n) (orbitMeasure T p n) := by
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hK : MeasurableSet (orbitSet T p n) := ((Finset.range n).finite_toSet.image _).measurableSet
  have happ : ∀ A, MeasurableSet A → orbitMeasure T p n A
      = (n : ENNReal)⁻¹ * ∑ k ∈ Finset.range n, A.indicator 1 (T^[k] p) := fun A hA => by
    simp [orbitMeasure, Measure.dirac_apply' _ hA]
  have hvis : ∀ A : Set X, ∀ z ∈ orbitSet T p n, ∑ k ∈ Finset.range n,
      A.indicator (1 : X → ENNReal) (T^[k] z)
        = ∑ k ∈ Finset.range n, A.indicator (1 : X → ENNReal) (T^[k] p) := fun A z hz => by
    have h := birkhoffSum_periodic hp (A.indicator (1 : X → ℝ)) hz
    have e : ∀ w, ∑ k ∈ Finset.range n, A.indicator (1 : X → ENNReal) (T^[k] w)
        = ENNReal.ofReal (birkhoffSum T (A.indicator (1 : X → ℝ)) n w) := fun w => by
      rw [birkhoffSum, ENNReal.ofReal_sum_of_nonneg (f := fun k => A.indicator (1 : X → ℝ) (T^[k] w))
        fun k _ => indicator_nonneg (fun _ _ => zero_le_one) _]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : T^[k] w ∈ A <;> simp [hk]
    rw [e, e, h]
  refine ⟨⟨?_⟩, ?_, ⟨hT, ?_⟩, fun ν hν hνK hνT => ?_⟩
  · rw [happ _ MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel hn0 hnt]
  · rw [happ _ hK.compl]
    have : ∀ k ∈ Finset.range n, (orbitSet T p n)ᶜ.indicator (1 : X → ENNReal) (T^[k] p) = 0 :=
      fun k _ => indicator_of_notMem (not_not.2 (iterate_mem_orbitSet hp hn k)) _
    rw [Finset.sum_eq_zero this, mul_zero]
  · ext A hA
    rw [Measure.map_apply hT hA, happ _ (hT hA), happ _ hA]
    congr 1
    rw [← hvis A (T p) (mapsTo_orbitSet hp hn (iterate_mem_orbitSet hp hn 0))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rfl
  · ext A hA
    have h1 := lintegral_visits hνT hA n
    have h2 : ∫⁻ z, ∑ k ∈ Finset.range n, A.indicator 1 (T^[k] z) ∂ν
        = ∑ k ∈ Finset.range n, A.indicator (1 : X → ENNReal) (T^[k] p) := by
      rw [lintegral_congr_ae (g := fun _ => ∑ k ∈ Finset.range n,
        A.indicator (1 : X → ENNReal) (T^[k] p))]
      · simp
      · have : ∀ᵐ z ∂ν, z ∈ orbitSet T p n := by rwa [ae_iff]
        filter_upwards [this] with z hz using hvis A z hz
    rw [happ A hA, ← h2, h1, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]

end Geomnum
