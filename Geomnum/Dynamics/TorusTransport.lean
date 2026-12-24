/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.NearReversible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Real.Irrational

/-!
# The transport equation of a constant direction on the torus

For `ω ∈ ℝ^d` and `u` with a `C¹` lift on `(ℝ/ℤ)^d` let `ω · ∇u = g` (`IsTransport`).

* `transport_coeff`: `ĝ(k) = 2πi (k · ω) û(k)`.
* `transport_unique`: if `k · ω ≠ 0` for all `k ≠ 0` and `g` is constant, then `u` is constant and
  `g = 0`.
* `transport_translate`: under the same condition `u` inherits every translation symmetry of `g`.
* `abs_transport_sub_mean_le`: if `|k · ω| ≥ γ |k|^(-ν)`, `g` is `C^n` with `n > ν + d` and `n`-th
  derivative at most `M`, then `|u - ⟨u⟩| ≤ M K / (2π γ)`, with `K` from `cohomologicalConst`.
* `transport_not_uniform`: no bound of `u` by `g` holds for all `ω` with `k · ω ≠ 0`.
* `transport_no_solution`: for `k · ω = 0` with `ĝ(k) ≠ 0` there is no solution.
-/

open MeasureTheory Filter Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : ι → ℝ} {u g : UnitAddTorus ι → ℝ}

/-- `ω · ∇u = g` for the lifts to `ℝ^d`, with `u` of class `C¹`. -/
structure IsTransport (ω : ι → ℝ) (u g : UnitAddTorus ι → ℝ) : Prop where
  smooth : ContDiff ℝ 1 fun x : ι → ℝ => u (toTorus x)
  eq : ∀ x, fderiv ℝ (fun x : ι → ℝ => u (toTorus x)) x ω = g (toTorus x)

/-- Fourier coefficient of a real function. -/
noncomputable def torusCoeff (g : UnitAddTorus ι → ℝ) (k : ι → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun y => (g y : ℂ)) k

omit [DecidableEq ι] in
lemma torusCoeff_zero (g : UnitAddTorus ι → ℝ) : torusCoeff g 0 = ((torusMean g : ℝ) : ℂ) := by
  rw [torusCoeff, mFourierCoeff_zero, torusMean, torusMean]
  exact integral_ofReal

/-- **Fourier form of the transport equation.** -/
theorem transport_coeff (h : IsTransport ω u g) (k : ι → ℤ) :
    torusCoeff g k = 2 * Real.pi * Complex.I * (∑ i, (k i : ℂ) * ω i) * torusCoeff u k := by
  set uc : UnitAddTorus ι → ℂ := fun y => (u y : ℂ) with huc
  have hc : ContDiff ℝ 1 fun x : ι → ℝ => uc (toTorus x) :=
    Complex.ofRealCLM.contDiff.comp h.smooth
  have hp := fun i : ι => exists_iterated_partial i 1 (g := uc) (by exact_mod_cast hc)
  choose D hDc hDx hDk using hp
  have hg : (fun y => (g y : ℂ)) = fun y => ∑ i, (ω i : ℂ) * D i y := by
    funext y
    obtain ⟨x, rfl⟩ := toTorus_surjective y
    have hd : HasFDerivAt (fun x : ι → ℝ => uc (toTorus x))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun x : ι → ℝ => u (toTorus x)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        ((h.smooth.differentiable (by norm_num)) x).hasFDerivAt
    have hω : ω = ∑ i, ω i • (Pi.single i 1 : ι → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    show ((g (toTorus x) : ℝ) : ℂ) = _
    rw [← h.eq x]
    conv_lhs => rw [hω]
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDx, iteratedFDeriv_one_apply, hd.fderiv]
    simp
  have hint : ∀ i, Integrable (fun y => UnitAddTorus.mFourier (-k) y * ((ω i : ℂ) * D i y))
      (Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := fun i =>
    ((UnitAddTorus.mFourier (-k)).continuous.mul
      (continuous_const.mul (hDc i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [torusCoeff, hg, mFourierCoeff_eq, torusMean]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := hDk i k
  rw [mFourierCoeff_eq, torusMean, pow_one] at h1
  have h2 : (fun y => UnitAddTorus.mFourier (-k) y * ((ω i : ℂ) * D i y))
      = fun y => (ω i : ℂ) * (UnitAddTorus.mFourier (-k) y * D i y) := by funext y; ring
  rw [h2, integral_const_mul, h1, torusCoeff]
  ring

omit [DecidableEq ι] in
/-- A continuous function whose coefficients vanish except for `k = 0` is constant. -/
lemma eq_mean_of_coeff (hu : Continuous u) (h : ∀ k, k ≠ 0 → torusCoeff u k = 0)
    (y : UnitAddTorus ι) : u y = torusMean u := by
  have hc : Continuous fun y => (u y : ℂ) := Complex.continuous_ofReal.comp hu
  have hs : HasSum (fun k => torusCoeff u k * UnitAddTorus.mFourier k y)
      (torusCoeff u 0 * UnitAddTorus.mFourier 0 y) :=
    hasSum_single 0 fun k hk => by rw [h k hk, zero_mul]
  have hsum : Summable (UnitAddTorus.mFourierCoeff fun y => (u y : ℂ)) :=
    (hasSum_single 0 fun k hk => h k hk).summable
  have h1 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨_, hc⟩) hsum y
  have h2 := h1.unique hs
  rw [torusCoeff_zero, UnitAddTorus.mFourier_zero] at h2
  simpa using h2

omit [DecidableEq ι] in
lemma IsTransport.continuous (h : IsTransport ω u g) : Continuous u :=
  continuous_of_lift h.smooth.continuous

omit [DecidableEq ι] in
lemma dot_cast (k : ι → ℤ) : (∑ i, (k i : ℂ) * ω i) = ((∑ i, (k i : ℝ) * ω i : ℝ) : ℂ) := by
  push_cast; rfl

/-- **Uniqueness.** -/
theorem transport_unique (hω : ∀ k : ι → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * ω i ≠ 0) {c : ℝ}
    (h : IsTransport ω u fun _ => c) : c = 0 ∧ ∀ y, u y = torusMean u := by
  have hc : c = 0 := by
    have h0 := transport_coeff h 0
    rw [torusCoeff_zero] at h0
    simpa [torusMean] using h0
  subst hc
  refine ⟨rfl, eq_mean_of_coeff h.continuous fun k hk => ?_⟩
  have h1 := transport_coeff h k
  have h2 : torusCoeff (fun _ : UnitAddTorus ι => (0 : ℝ)) k = 0 := by
    simp [torusCoeff, mFourierCoeff_eq, torusMean]
  rw [h2, dot_cast] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero Complex.two_pi_I_ne_zero ?_)
  exact_mod_cast hω k hk

omit [DecidableEq ι] in
lemma IsTransport.sub {u' g' : UnitAddTorus ι → ℝ} (h : IsTransport ω u g)
    (h' : IsTransport ω u' g') : IsTransport ω (fun y => u y - u' y) fun y => g y - g' y where
  smooth := h.smooth.sub h'.smooth
  eq x := by
    have h1 := ((h.smooth.differentiable (by norm_num) x).hasFDerivAt.sub
      (h'.smooth.differentiable (by norm_num) x).hasFDerivAt)
    have h2 : fderiv ℝ (fun x : ι → ℝ => u (toTorus x) - u' (toTorus x)) x = _ := h1.fderiv
    rw [h2, _root_.sub_apply, h.eq, h'.eq]

omit [DecidableEq ι] in
lemma IsTransport.translate (h : IsTransport ω u g) (a : UnitAddTorus ι) :
    IsTransport ω (fun y => u (y + a)) fun y => g (y + a) := by
  obtain ⟨b, rfl⟩ := toTorus_surjective a
  have e : (fun x : ι → ℝ => u (toTorus x + toTorus b))
      = fun x => (fun x : ι → ℝ => u (toTorus x)) (x + b) := by
    funext x; rw [← toTorus_add]
  refine ⟨?_, fun x => ?_⟩
  · rw [e]; exact h.smooth.comp (contDiff_id.add contDiff_const)
  · have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun x : ι → ℝ => u (toTorus x)) (x := x) b
    rw [e, h1, h.eq, toTorus_add]

omit [DecidableEq ι] in
lemma torusMean_translate (u : UnitAddTorus ι → ℝ) (a : UnitAddTorus ι) :
    torusMean (fun y => u (y + a)) = torusMean u := integral_add_right_eq_self u a

/-- **Inherited symmetry.** -/
theorem transport_translate (hω : ∀ k : ι → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * ω i ≠ 0)
    (h : IsTransport ω u g) {a : UnitAddTorus ι} (hg : ∀ y, g (y + a) = g y)
    (y : UnitAddTorus ι) : u (y + a) = u y := by
  have h1 := (h.translate a).sub h
  simp only [hg, sub_self] at h1
  have hi : ∀ {f : UnitAddTorus ι → ℝ}, Continuous f → Integrable f
      (Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 := (transport_unique hω h1).2 y
  have h3 : torusMean (fun y => u (y + a) - u y) = 0 := by
    have h4 : torusMean (fun y => u (y + a) - u y)
        = torusMean (fun y => u (y + a)) - torusMean u :=
      integral_sub (hi (h.translate a).continuous) (hi h.continuous)
    rw [h4, torusMean_translate, sub_self]
  linarith [h2.trans h3]

omit [DecidableEq ι] in
/-- An odd function has zero mean. -/
theorem torusMean_eq_zero_of_odd (hu : Continuous u) (h : ∀ y, u (-y) = -u y) :
    torusMean u = 0 := by
  have h1 := abs_torusMean_le_of_near_odd (ε := 0) hu 0 fun y => by simp [h]
  rw [zero_div] at h1
  exact abs_nonpos_iff.1 h1

/-- **Bound with small denominators.** -/
theorem abs_transport_sub_mean_le {γ ν M : ℝ} {n : ℕ} (hγ : 0 < γ)
    (hω : ∀ k : ι → ℤ, k ≠ 0 → γ * ‖k‖ ^ (-ν) ≤ |∑ i, (k i : ℝ) * ω i|)
    (h : IsTransport ω u g) (hn : ν + Fintype.card ι < n)
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x))
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M)
    (y : UnitAddTorus ι) :
    |u y - torusMean u| ≤ M / (2 * Real.pi * γ) * cohomologicalConst ι n ν := by
  have hpi := Real.pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgc : ContDiff ℝ n fun x : ι → ℝ => ((g (toTorus x) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hMc : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => ((g (toTorus x) : ℝ) : ℂ)) x‖ ≤ M :=
    fun x => (LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) Complex.ofRealLI
      (hg.contDiffAt (x := x)) (i := n) le_rfl).le.trans (hM x)
  set b : (ι → ℤ) → ℝ := fun k =>
    M / (2 * Real.pi * γ) * (((2 * Real.pi) ^ n)⁻¹ * ‖k‖ ^ (ν - n)) with hb
  have hbs : Summable b := ((summable_norm_int_rpow (by linarith)).mul_left _).mul_left _
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hcoef : ∀ k, k ≠ 0 → ‖torusCoeff u k‖ ≤ b k := fun k hk => by
    have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
    have h1 := norm_mFourierCoeff_le (g := fun y => (g y : ℂ)) hgc hMc hk
    have h2 : ‖torusCoeff g k‖ = 2 * Real.pi * |∑ i, (k i : ℝ) * ω i| * ‖torusCoeff u k‖ := by
      rw [transport_coeff h k, dot_cast, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      simp [abs_of_pos hpi]
    have h3 : 2 * Real.pi * (γ * ‖k‖ ^ (-ν)) * ‖torusCoeff u k‖ ≤ M / (2 * Real.pi * ‖k‖) ^ n := by
      refine le_trans ?_ (h2 ▸ h1)
      have := hω k hk
      gcongr
    have hlow : 0 < 2 * Real.pi * (γ * ‖k‖ ^ (-ν)) := by positivity
    rw [← le_div_iff₀' hlow] at h3
    refine h3.trans (le_of_eq ?_)
    simp only [hb]
    rw [Real.rpow_sub hk0, Real.rpow_neg hk0.le, Real.rpow_natCast, mul_pow]
    have : ‖k‖ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk0 ν).ne'
    field_simp
  have hc : Continuous fun y => (u y : ℂ) := Complex.continuous_ofReal.comp h.continuous
  have hsum : Summable (torusCoeff u) := by
    refine Summable.of_norm_bounded_eventually (g := b) hbs ?_
    filter_upwards [(Set.finite_singleton (0 : ι → ℤ)).compl_mem_cofinite] with k hk
    exact hcoef k hk
  have h1 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨_, hc⟩) hsum y
  have h2 := h1.sub (hasSum_ite_eq (0 : ι → ℤ) (torusCoeff u 0))
  have hle : ∀ k, ‖UnitAddTorus.mFourierCoeff (⇑(⟨fun y => (u y : ℂ), hc⟩ : C(UnitAddTorus ι, ℂ))) k
      • UnitAddTorus.mFourier k y - (if k = 0 then torusCoeff u 0 else 0)‖ ≤ b k := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · have : UnitAddTorus.mFourierCoeff (⇑(⟨fun y => (u y : ℂ), hc⟩ : C(UnitAddTorus ι, ℂ))) 0
          = torusCoeff u 0 := rfl
      rw [this, UnitAddTorus.mFourier_zero]
      simpa using hb0 0
    · rw [ite_eq_right hk, sub_zero, norm_smul, norm_mFourier_apply, mul_one]
      exact hcoef k hk
  have h3 := h2.tsum_eq ▸ tsum_of_norm_bounded hbs.hasSum hle
  rw [torusCoeff_zero] at h3
  have h4 : ‖((u y : ℝ) : ℂ) - ((torusMean u : ℝ) : ℂ)‖ = |u y - torusMean u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← h4]
  refine h3.trans (le_of_eq ?_)
  rw [hb, tsum_mul_left, tsum_mul_left, cohomologicalConst]

/-- **No solution at a resonance.** -/
theorem transport_no_solution {k : ι → ℤ} (hk : ∑ i, (k i : ℝ) * ω i = 0) (hg : torusCoeff g k ≠ 0) :
    ¬ IsTransport ω u g := fun h => hg (by
  rw [transport_coeff h k, dot_cast, hk]; simp)

/-- **No uniform bound.** With `g(x) = cos(2π(x₁ - x₂))` fixed there are, for every `C`, a
direction with `k · ω ≠ 0` for all `k ≠ 0` and an odd solution `u` with a value above `C`. -/
theorem transport_not_uniform (C : ℝ) :
    ∃ (ω : Fin 2 → ℝ) (u g : UnitAddTorus (Fin 2) → ℝ),
      (∀ k : Fin 2 → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * ω i ≠ 0) ∧
      (∀ x, g (toTorus x) = Real.cos (2 * Real.pi * (x 0 - x 1))) ∧
      IsTransport ω u g ∧ (∀ y, u (-y) = -u y) ∧ ∃ y, C < u y := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, h0, h1⟩ := exists_irrational_btwn
    (show (0 : ℝ) < 1 / (2 * Real.pi * (|C| + 1)) by positivity)
  set m : Fin 2 → ℤ := ![1, -1]
  have hm : ∀ x : Fin 2 → ℝ, UnitAddTorus.mFourier m (toTorus x)
      = Complex.exp ((2 * Real.pi * (x 0 - x 1) : ℝ) * Complex.I) := fun x => by
    rw [mFourier_toTorus]
    congr 1
    simp [m, Fin.sum_univ_two]
    ring
  set u : UnitAddTorus (Fin 2) → ℝ := fun y => (UnitAddTorus.mFourier m y).im / (2 * Real.pi * δ)
  set g : UnitAddTorus (Fin 2) → ℝ := fun y => (UnitAddTorus.mFourier m y).re
  have hu : ∀ x, u (toTorus x) = Real.sin (2 * Real.pi * (x 0 - x 1)) / (2 * Real.pi * δ) :=
    fun x => by simp only [u]; rw [hm, Complex.exp_ofReal_mul_I_im]
  have hg : ∀ x, g (toTorus x) = Real.cos (2 * Real.pi * (x 0 - x 1)) :=
    fun x => by simp only [g]; rw [hm, Complex.exp_ofReal_mul_I_re]
  refine ⟨![1 + δ, 1], u, g, fun k hk hs => ?_, hg, ⟨?_, fun x => ?_⟩, fun y => ?_,
    toTorus ![1 / 4, 0], ?_⟩
  · simp [Fin.sum_univ_two] at hs
    have hk0 : k 0 = 0 := by
      by_contra hne
      refine hδ ⟨-((k 0 + k 1 : ℤ) : ℚ) / (k 0 : ℚ), ?_⟩
      have : ((k 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      rw [div_eq_iff this]
      linarith
    rw [hk0] at hs
    have hk1 : k 1 = 0 := by simpa using hs
    exact hk (by ext i; fin_cases i <;> assumption)
  · have : (fun x : Fin 2 → ℝ => u (toTorus x))
        = fun x => Real.sin (2 * Real.pi * (x 0 - x 1)) / (2 * Real.pi * δ) := funext hu
    rw [this]; fun_prop
  · have : (fun x : Fin 2 → ℝ => u (toTorus x))
        = fun x => Real.sin (2 * Real.pi * (x 0 - x 1)) / (2 * Real.pi * δ) := funext hu
    have hd : HasFDerivAt (fun x : Fin 2 → ℝ => 2 * Real.pi * (x 0 - x 1))
        ((2 * Real.pi) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
          - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) x :=
      ((hasFDerivAt_apply 0 x).sub (hasFDerivAt_apply 1 x)).const_mul (2 * Real.pi)
    have h2 := (hd.sin).mul_const (2 * Real.pi * δ)⁻¹
    simp only [div_eq_mul_inv] at this
    rw [this, h2.fderiv, hg]
    simp
    field_simp
  · obtain ⟨x, rfl⟩ := toTorus_surjective y
    have : -(toTorus x : UnitAddTorus (Fin 2)) = toTorus (-x) := by
      funext i; simp [toTorus]
    rw [this, hu, hu, ← neg_div, ← Real.sin_neg]
    congr 2
    simp only [Pi.neg_apply]; ring
  · rw [hu]
    have : 2 * Real.pi * ((![1 / 4, 0] : Fin 2 → ℝ) 0 - (![1 / 4, 0] : Fin 2 → ℝ) 1)
        = Real.pi / 2 := by simp; ring
    rw [this, Real.sin_pi_div_two, lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : C * (2 * Real.pi * δ) ≤ |C| * (2 * Real.pi * δ) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h3 : 0 < 2 * Real.pi * δ := by positivity
    linarith

end Geomnum
