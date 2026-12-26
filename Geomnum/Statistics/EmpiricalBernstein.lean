/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sums of independent bounded variables with a measured variance

`X i` are independent with `|X i| ≤ w`. Their laws may differ. `S = ∑ X i`, `Q = ∑ (X i)²`, `m = E S` and `v = E Q`.

* `variance_sum_eq`: `Var S = v - ∑ (E X i)²`. The measured `Q` overestimates the variance of `S` in the mean
  by `∑ (E X i)²`.
* `bernstein`: `P(|S - m| ≥ s) ≤ 2 exp (-s²/(2 (V + w s/3)))` for `V ≥ v`.
* `empirical_bernstein`: `P(|S - m| ≥ √(2 L Q) + (8/3) w L) ≤ 3 exp (-L)`. Only measured numbers enter the bound.
* `studentized_le`: for `m = 0` and `0 < θ < 1`,
  `P(|S| > k √Q) ≤ 1/(k² θ) + exp (-(1 - θ)² v/(2 w²))`.
* `threshold_missed_le`: `|S|` stays below the threshold `max(T, k max(√Q, w))` with probability at most `3 exp (-L)`
  if `|m| ≥ max(T, k max(√v + w √(2L/3), w)) + √(2 v L) + (2/3) w L`.
-/

open MeasureTheory ProbabilityTheory Real Set Finset

namespace Geomnum

/-- `e^y ≤ 1 + y + y² (e^c - 1 - c)/c²` for `|y| ≤ c`. -/
lemma exp_le_quadratic {y c : ℝ} (hc : 0 < c) (hy : |y| ≤ c) :
    exp y ≤ 1 + y + y ^ 2 * ((exp c - 1 - c) / c ^ 2) := by
  have ser : ∀ z : ℝ, HasSum (fun k : ℕ => z ^ (k + 2) / (k + 2).factorial) (exp z - (1 + z)) := fun z => by
    have h := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [Finset.sum_range_succ] using h
  have h := hasSum_le (fun k => ?_) (ser y) ((ser c).mul_left (y ^ 2 / c ^ 2))
  · have e : y ^ 2 / c ^ 2 * (exp c - (1 + c)) = y ^ 2 * ((exp c - 1 - c) / c ^ 2) := by ring
    linarith
  · have h1 : y ^ k ≤ c ^ k := (le_abs_self _).trans (by rw [abs_pow]; gcongr)
    calc y ^ (k + 2) / (k + 2).factorial = y ^ 2 * y ^ k / (k + 2).factorial := by ring
      _ ≤ y ^ 2 * c ^ k / (k + 2).factorial := by gcongr
      _ = _ := by rw [pow_add]; field_simp

/-- `e^τ - 1 - τ ≤ τ²/(2 (1 - τ/3))` for `0 ≤ τ < 3`. -/
lemma exp_sub_le_div {τ : ℝ} (h0 : 0 ≤ τ) (h3 : τ < 3) : exp τ - 1 - τ ≤ τ ^ 2 / (2 * (1 - τ / 3)) := by
  have ser : HasSum (fun k : ℕ => τ ^ (k + 2) / (k + 2).factorial) (exp τ - (1 + τ)) := by
    have h := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) τ)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [Finset.sum_range_succ] using h
  have geo := (hasSum_geometric_of_lt_one (r := τ / 3) (by positivity) (by linarith)).mul_left (τ ^ 2 / 2)
  have fac : ∀ k : ℕ, (2 : ℝ) * 3 ^ k ≤ (k + 2).factorial := fun k => by
    have : 2 * 3 ^ k ≤ (k + 2).factorial := by
      induction k with
      | zero => simp [Nat.factorial]
      | succ k ih =>
        rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
        nlinarith
    exact_mod_cast this
  have h := hasSum_le (fun k => ?_) ser geo
  · have e : τ ^ 2 / 2 * (1 - τ / 3)⁻¹ = τ ^ 2 / (2 * (1 - τ / 3)) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv (τ ^ 2 / 2)]
    linarith
  · calc τ ^ (k + 2) / (k + 2).factorial ≤ τ ^ (k + 2) / (2 * 3 ^ k) := by gcongr; exact fac k
      _ = _ := by rw [div_pow, pow_add]; field_simp

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hx
  have hp : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ hp h).trans ?_
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [sq_nonneg (x ^ 2)]

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Independent variables with `|X i| ≤ w`. -/
structure BoundedFamily (X : ι → Ω → ℝ) (μ : Measure Ω) (w : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  bound : ∀ i ω, |X i ω| ≤ w

namespace BoundedFamily

variable {X : ι → Ω → ℝ} {μ : Measure Ω} {w : ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma neg (h : BoundedFamily X μ w) : BoundedFamily (fun i ω => -X i ω) μ w where
  meas i := (h.meas i).neg
  indep := h.indep.comp (fun _ x => -x) fun _ => measurable_neg
  bound i ω := by rw [abs_neg]; exact h.bound i ω

omit [IsProbabilityMeasure μ] in
lemma sq (h : BoundedFamily X μ w) : BoundedFamily (fun i ω => X i ω ^ 2) μ (w ^ 2) where
  meas i := (h.meas i).pow_const 2
  indep := h.indep.comp (fun _ x => x ^ 2) fun _ => measurable_id.pow_const 2
  bound i ω := by rw [abs_pow]; gcongr; exact h.bound i ω

lemma memLp (h : BoundedFamily X μ w) (i : ι) (p : ENNReal) : MemLp (X i) p μ :=
  MemLp.of_bound (h.meas i).aestronglyMeasurable w (.of_forall fun ω => h.bound i ω)

lemma integrable (h : BoundedFamily X μ w) (i : ι) : Integrable (X i) μ :=
  memLp_one_iff_integrable.1 (h.memLp i 1)

lemma integrable_sq (h : BoundedFamily X μ w) (i : ι) : Integrable (fun ω => X i ω ^ 2) μ :=
  h.sq.integrable i

lemma integrable_exp (h : BoundedFamily X μ w) (i : ι) (t : ℝ) : Integrable (fun ω => exp (t * X i ω)) μ :=
  Integrable.of_bound ((h.meas i).const_mul t).exp.aestronglyMeasurable (exp (|t| * w)) (.of_forall fun ω => by
    rw [norm_eq_abs, abs_exp, exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact h.bound i ω))

variable [Fintype ι]

/-- `Var S = E Q - ∑ (E X i)²`. -/
theorem variance_sum_eq (h : BoundedFamily X μ w) :
    variance (fun ω => ∑ i, X i ω) μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ - ∑ i, (∫ ω, X i ω ∂μ) ^ 2 := by
  have e : (fun ω => ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
  rw [e, IndepFun.variance_sum (fun i _ => h.memLp i 2) fun i _ j _ hij => h.indep.indepFun hij,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [variance_eq_sub (h.memLp i 2)]; rfl

lemma sum_sq_nonneg (X : ι → Ω → ℝ) (μ : Measure Ω) : 0 ≤ ∑ i, ∫ ω, X i ω ^ 2 ∂μ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- A quadratic bound of `e^{t X}` bounds the exponential moment of the sum. -/
lemma mgf_sum_le (h : BoundedFamily X μ w) {t κ : ℝ}
    (hκ : ∀ i ω, exp (t * X i ω) ≤ 1 + t * X i ω + κ * X i ω ^ 2) :
    Integrable (fun ω => exp (t * ∑ i, X i ω)) μ ∧
    mgf (fun ω => ∑ i, X i ω) μ t ≤ exp (t * ∑ i, ∫ ω, X i ω ∂μ + κ * ∑ i, ∫ ω, X i ω ^ 2 ∂μ) := by
  have e : (fun ω => ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
  constructor
  · have := h.indep.integrable_exp_mul_sum h.meas (s := Finset.univ) fun i _ => h.integrable_exp i t
    simpa using this
  rw [e, h.indep.mgf_sum h.meas, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => ?_
  have i1 := (h.integrable i).const_mul t
  have i2 := (h.integrable_sq i).const_mul κ
  calc mgf (X i) μ t ≤ ∫ ω, (1 + t * X i ω + κ * X i ω ^ 2) ∂μ :=
        integral_mono (h.integrable_exp i t) (((integrable_const 1).add i1).add i2) (hκ i)
    _ = 1 + (t * ∫ ω, X i ω ∂μ + κ * ∫ ω, X i ω ^ 2 ∂μ) := by
        rw [integral_add (f := fun ω => 1 + t * X i ω) ((integrable_const 1).add i1) i2,
          integral_add (integrable_const 1) i1, integral_const_mul, integral_const_mul]
        simp [add_assoc]
    _ ≤ _ := by linarith [add_one_le_exp (t * ∫ ω, X i ω ∂μ + κ * ∫ ω, X i ω ^ 2 ∂μ)]

/-- One side of `bernstein`. -/
theorem bernstein_one_sided (h : BoundedFamily X μ w) (hw : 0 < w) {V s : ℝ} (hV0 : 0 < V)
    (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ V) (hs : 0 ≤ s) :
    μ.real {ω | ∑ i, ∫ ω, X i ω ∂μ + s ≤ ∑ i, X i ω} ≤ exp (-(s ^ 2 / (2 * (V + w * s / 3)))) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  set R := V + w * s / 3 with hR
  have R0 : 0 < R := by positivity
  set t := s / R with ht
  have t0 : 0 < t := by positivity
  have tw : 0 < t * w := by positivity
  have t3 : 1 - t * w / 3 = V / R := by rw [ht, hR]; field_simp; ring
  have lt3 : t * w < 3 := by
    have : 0 < V / R := by positivity
    linarith
  obtain ⟨int, m⟩ := h.mgf_sum_le (t := t) (κ := (exp (t * w) - 1 - t * w) / w ^ 2) fun i ω => by
    have hb : |t * X i ω| ≤ t * w := by
      rw [abs_mul, abs_of_pos t0]; gcongr; exact h.bound i ω
    refine (exp_le_quadratic tw hb).trans_eq ?_
    field_simp
  refine (measure_ge_le_exp_mul_mgf _ t0.le int).trans
    ((mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  have g := exp_sub_le_div tw.le lt3
  rw [t3] at g
  have g0 : 0 ≤ exp (t * w) - 1 - t * w := by linarith [add_one_le_exp (t * w)]
  have k : (exp (t * w) - 1 - t * w) / w ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ t ^ 2 * R / 2 := by
    calc _ ≤ (t * w) ^ 2 / (2 * (V / R)) / w ^ 2 * V := by
          gcongr
      _ = _ := by field_simp
  have e : t ^ 2 * R / 2 - t * s = -(s ^ 2 / (2 * R)) := by rw [ht]; field_simp; ring
  linarith

/-- **Bernstein's inequality.** -/
theorem bernstein (h : BoundedFamily X μ w) (hw : 0 < w) {V s : ℝ} (hV0 : 0 < V)
    (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ V) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |∑ i, X i ω - ∑ i, ∫ ω, X i ω ∂μ|} ≤ 2 * exp (-(s ^ 2 / (2 * (V + w * s / 3)))) := by
  have up := h.bernstein_one_sided hw hV0 hV hs
  have lo := h.neg.bernstein_one_sided hw hV0 (by simpa using hV) hs
  refine (measureReal_mono (s₂ := _ ∪ _) fun ω hω => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add up lo).trans_eq (by ring)))
  simp only [Set.mem_union, mem_ofPred_eq, integral_neg, Finset.sum_neg_distrib] at hω ⊢
  rcases le_abs.1 hω with h1 | h1
  · left; linarith
  · right; linarith

/-- `s = √(2 V L) + (2/3) b L` solves `s²/(2 (V + b s/3)) ≥ L`. -/
lemma level_le {V b L : ℝ} (hV : 0 < V) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    L ≤ (√(2 * V * L) + 2 / 3 * b * L) ^ 2 / (2 * (V + b * (√(2 * V * L) + 2 / 3 * b * L) / 3)) := by
  have e := sq_sqrt (show 0 ≤ 2 * V * L by positivity)
  set r := √(2 * V * L)
  have r0 : 0 ≤ r := sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hb hL) r0]

/-- `P(S ≥ m + √(2 V L) + (2/3) w L) ≤ e^{-L}`. -/
lemma upper_level (h : BoundedFamily X μ w) (hw : 0 < w) {V L : ℝ} (hV0 : 0 < V)
    (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ V) (hL : 0 ≤ L) :
    μ.real {ω | ∑ i, ∫ ω, X i ω ∂μ + (√(2 * V * L) + 2 / 3 * w * L) ≤ ∑ i, X i ω} ≤ exp (-L) :=
  (h.bernstein_one_sided hw hV0 hV (by positivity)).trans
    (exp_le_exp.2 (neg_le_neg (level_le hV0 hw.le hL)))

/-- `P(|S - m| ≥ √(2 V L) + (2/3) w L) ≤ 2 e^{-L}`. -/
theorem bernstein_level (h : BoundedFamily X μ w) (hw : 0 < w) {V L : ℝ} (hV0 : 0 < V)
    (hV : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ V) (hL : 0 ≤ L) :
    μ.real {ω | √(2 * V * L) + 2 / 3 * w * L ≤ |∑ i, X i ω - ∑ i, ∫ ω, X i ω ∂μ|} ≤ 2 * exp (-L) :=
  (h.bernstein hw hV0 hV (by positivity)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (level_le hV0 hw.le hL))) two_pos.le)

/-- **Lower tail of the squares**: `P(Q ≤ v - r) ≤ exp (-r²/(2 w² v))`. -/
theorem sum_sq_lower (h : BoundedFamily X μ w) (hw : 0 < w) {r : ℝ}
    (hv : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂μ) (hr : 0 ≤ r) :
    μ.real {ω | ∑ i, X i ω ^ 2 ≤ ∑ i, ∫ ω, X i ω ^ 2 ∂μ - r} ≤
      exp (-(r ^ 2 / (2 * (w ^ 2 * ∑ i, ∫ ω, X i ω ^ 2 ∂μ)))) := by
  set v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hvdef
  set t := r / (w ^ 2 * v) with ht
  have t0 : 0 ≤ t := by positivity
  obtain ⟨int, m⟩ := h.sq.mgf_sum_le (t := -t) (κ := t ^ 2 / 2) fun i ω => by
    have := exp_neg_le_quadratic (x := t * X i ω ^ 2) (by positivity)
    rw [neg_mul]; refine this.trans_eq (by ring)
  refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 t0) int).trans
    ((mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  have four : ∑ i, ∫ ω, (X i ω ^ 2) ^ 2 ∂μ ≤ w ^ 2 * v := by
    rw [hvdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (h.sq.integrable_sq i) ((h.integrable_sq i).const_mul _) fun ω => ?_
    have : X i ω ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; gcongr; exact h.bound i ω
    simp only
    nlinarith [sq_nonneg (X i ω)]
  have k := mul_le_mul_of_nonneg_left four (show 0 ≤ t ^ 2 / 2 by positivity)
  have e : t ^ 2 / 2 * (w ^ 2 * v) - t * r = -(r ^ 2 / (2 * (w ^ 2 * v))) := by
    rw [ht]; field_simp; ring
  rw [← hvdef]
  linarith

/-- `P(Q ≥ v + w √(2 v L) + (2/3) w² L) ≤ e^{-L}`. -/
lemma sum_sq_upper (h : BoundedFamily X μ w) (hw : 0 < w) {L : ℝ}
    (hv : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂μ) (hL : 0 ≤ L) :
    μ.real {ω | (√(∑ i, ∫ ω, X i ω ^ 2 ∂μ) + w * √(2 * L / 3)) ^ 2 ≤ ∑ i, X i ω ^ 2} ≤ exp (-L) := by
  set v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hvdef
  have four : ∑ i, ∫ ω, (X i ω ^ 2) ^ 2 ∂μ ≤ w ^ 2 * v := by
    rw [hvdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (h.sq.integrable_sq i) ((h.integrable_sq i).const_mul _) fun ω => ?_
    have : X i ω ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; gcongr; exact h.bound i ω
    simp only
    nlinarith [sq_nonneg (X i ω)]
  refine (measureReal_mono fun ω hω => ?_).trans
    (h.sq.upper_level (pow_pos hw 2) (by positivity) four hL)
  simp only [mem_ofPred_eq] at hω ⊢
  refine le_trans ?_ hω
  rw [← hvdef]
  have r0 := sqrt_nonneg v
  have rr := sq_sqrt hv.le
  have l0 := sqrt_nonneg (2 * L / 3)
  have ll := sq_sqrt (show 0 ≤ 2 * L / 3 by positivity)
  have e : √(2 * (w ^ 2 * v) * L) ≤ 2 * √v * (w * √(2 * L / 3)) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc 2 * (w ^ 2 * v) * L ≤ 4 * v * (w ^ 2 * (2 * L / 3)) := by
          have : 0 ≤ w ^ 2 * v * L := by positivity
          nlinarith
      _ = _ := by rw [← ll, ← rr]; simp only [sqrt_sq r0, sqrt_sq l0]; ring
  calc _ ≤ v + (2 * √v * (w * √(2 * L / 3)) + 2 / 3 * w ^ 2 * L) := by gcongr
    _ = √v ^ 2 + 2 * √v * (w * √(2 * L / 3)) + w ^ 2 * √(2 * L / 3) ^ 2 := by rw [rr, ll]; ring
    _ = _ := by ring

/-- Without a second moment the sum vanishes. -/
lemma sum_eq_zero_of_sq (h : BoundedFamily X μ w) (hv : ∑ i, ∫ ω, X i ω ^ 2 ∂μ = 0) :
    (∀ᵐ ω ∂μ, ∑ i, X i ω = 0) ∧ ∑ i, ∫ ω, X i ω ∂μ = 0 := by
  have z : ∀ i, X i =ᵐ[μ] 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)).1 hv i
      (Finset.mem_univ i)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X i ω)) (h.integrable_sq i)).1 this]
      with ω hω
    simpa using hω
  refine ⟨?_, Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (z i)⟩
  filter_upwards [ae_all_iff.2 z] with ω hω
  exact Finset.sum_eq_zero fun i _ => hω i

/-- **Bernstein's inequality with the measured second moment.** -/
theorem empirical_bernstein (h : BoundedFamily X μ w) (hw : 0 < w) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | √(2 * L * ∑ i, X i ω ^ 2) + 8 / 3 * w * L ≤ |∑ i, X i ω - ∑ i, ∫ ω, X i ω ∂μ|} ≤
      3 * exp (-L) := by
  rcases (sum_sq_nonneg X μ).eq_or_lt with hv | hv
  · obtain ⟨a, b⟩ := h.sum_eq_zero_of_sq hv.symm
    have : μ.real {ω | √(2 * L * ∑ i, X i ω ^ 2) + 8 / 3 * w * L ≤
        |∑ i, X i ω - ∑ i, ∫ ω, X i ω ∂μ|} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      rw [← compl_compl {ω | _ ≤ _}, ← mem_ae_iff]
      filter_upwards [a] with ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, hω, b, sub_zero, abs_zero, not_le]
      positivity
    rw [this]; positivity
  set v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hvdef
  set m := ∑ i, ∫ ω, X i ω ∂μ
  have two := h.bernstein_level hw hv le_rfl hL.le
  have low : μ.real {ω | ∑ i, X i ω ^ 2 ≤ v - w * √(2 * v * L)} ≤ exp (-L) := by
    refine (h.sum_sq_lower hw hv (r := w * √(2 * v * L)) (by positivity)).trans_eq ?_
    rw [← hvdef, mul_pow, sq_sqrt (by positivity)]
    congr 1; field_simp
  refine (measureReal_mono (s₂ := {ω | √(2 * v * L) + 2 / 3 * w * L ≤ |∑ i, X i ω - m|} ∪
    {ω | ∑ i, X i ω ^ 2 ≤ v - w * √(2 * v * L)}) fun ω hω => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add two low).trans_eq (by ring)))
  by_contra hn
  simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le] at hn hω
  obtain ⟨n1, n2⟩ := hn
  set Q := ∑ i, X i ω ^ 2 with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set l := √(2 * L)
  have l0 : 0 < l := sqrt_pos.2 (by positivity)
  have ll : l ^ 2 = 2 * L := sq_sqrt (by positivity)
  have e1 : √(2 * v * L) = √v * l := by rw [← sqrt_mul hv.le]; congr 1; ring
  have e2 : √(2 * L * Q) = l * √Q := sqrt_mul (by positivity) _
  rw [e1] at n1 n2
  rw [e2] at hω
  have key : √v ≤ √Q + w * l := by
    by_contra hc
    have hc := not_le.1 hc
    have a1 : 0 ≤ √Q := sqrt_nonneg Q
    have a2 := sq_sqrt Q0
    have a3 := sq_sqrt hv.le
    have a4 : 0 < w * l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc.le (by linarith : 0 ≤ √v), mul_nonneg a1 (by linarith : 0 ≤ √v - √Q)]
  nlinarith [mul_le_mul_of_nonneg_left key l0.le]

/-- **Test with the measured variance.** For `m = 0` the sum exceeds `k √Q` with probability at most
`1/(k² θ) + exp (-(1 - θ)² v/(2 w²))` for every `0 < θ < 1`. -/
theorem studentized_le (h : BoundedFamily X μ w) (hw : 0 < w) (h0 : ∑ i, ∫ ω, X i ω ∂μ = 0) {k θ : ℝ}
    (hk : 0 < k) (hθ : 0 < θ) (hθ1 : θ < 1) (hv : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂μ) :
    μ.real {ω | k * √(∑ i, X i ω ^ 2) < |∑ i, X i ω|} ≤
      1 / (k ^ 2 * θ) + exp (-((1 - θ) ^ 2 * (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / (2 * w ^ 2))) := by
  set v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hvdef
  have low := h.sum_sq_lower hw hv (r := (1 - θ) * v) (mul_nonneg (by linarith) hv.le)
  have mem : MemLp (fun ω => ∑ i, X i ω) 2 μ := memLp_finsetSum _ fun i _ => h.memLp i 2
  have mean : ∫ ω, ∑ i, X i ω ∂μ = 0 := by rw [integral_finsetSum _ fun i _ => h.integrable i, h0]
  have c0 : 0 < k * √(θ * v) := by positivity
  have cheb : μ.real {ω | k * √(θ * v) ≤ |∑ i, X i ω|} ≤ 1 / (k ^ 2 * θ) := by
    have := meas_ge_le_variance_div_sq mem c0
    rw [mean] at this
    simp only [sub_zero] at this
    have hvar : variance (fun ω => ∑ i, X i ω) μ ≤ v := by
      rw [h.variance_sum_eq]
      linarith [Finset.sum_nonneg fun (i : ι) (_ : i ∈ Finset.univ) => sq_nonneg (∫ ω, X i ω ∂μ)]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), mul_pow,
      sq_sqrt (by positivity)]
    calc _ ≤ v / (k ^ 2 * (θ * v)) := by gcongr
      _ = _ := by field_simp
  refine (measureReal_mono (s₂ := {ω | k * √(θ * v) ≤ |∑ i, X i ω|} ∪
    {ω | ∑ i, X i ω ^ 2 ≤ v - (1 - θ) * v}) fun ω hω => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add cheb (low.trans_eq ?_)))
  · simp only [Set.mem_union, mem_ofPred_eq] at hω ⊢
    rcases le_total (∑ i, X i ω ^ 2) (v - (1 - θ) * v) with h1 | h1
    · exact Or.inr h1
    · refine Or.inl (le_trans ?_ hω.le)
      gcongr
      linarith
  · congr 2; rw [← hvdef]; field_simp

/-- **Power of a threshold with the measured variance.** -/
theorem threshold_missed_le (h : BoundedFamily X μ w) (hw : 0 < w) {k T L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hv : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂μ)
    (hm : max T (k * max (√(∑ i, ∫ ω, X i ω ^ 2 ∂μ) + w * √(2 * L / 3)) w) +
      (√(2 * (∑ i, ∫ ω, X i ω ^ 2 ∂μ) * L) + 2 / 3 * w * L) ≤ |∑ i, ∫ ω, X i ω ∂μ|) :
    μ.real {ω | |∑ i, X i ω| ≤ max T (k * max (√(∑ i, X i ω ^ 2)) w)} ≤ 3 * exp (-L) := by
  set v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ
  set m := ∑ i, ∫ ω, X i ω ∂μ
  have two := h.bernstein_level hw hv le_rfl hL
  have up := h.sum_sq_upper hw hv hL
  refine (measureReal_mono (s₂ := {ω | √(2 * v * L) + 2 / 3 * w * L ≤ |∑ i, X i ω - m|} ∪
    {ω | (√v + w * √(2 * L / 3)) ^ 2 ≤ ∑ i, X i ω ^ 2}) fun ω hω => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add two up).trans_eq (by ring)))
  by_contra hn
  simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le] at hn hω
  obtain ⟨n1, n2⟩ := hn
  have q : √(∑ i, X i ω ^ 2) ≤ √v + w * √(2 * L / 3) := sqrt_le_iff.2 ⟨by positivity, n2.le⟩
  have := max_le_max_left T (mul_le_mul_of_nonneg_left (max_le_max_right w q) hk)
  have tri := abs_sub_abs_le_abs_sub m (∑ i, X i ω)
  rw [abs_sub_comm] at tri
  linarith

end BoundedFamily

end Geomnum
