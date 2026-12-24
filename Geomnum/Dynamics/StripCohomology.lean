/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The cohomological equation on a strip

For `S_ρ = {z ∈ ℂ : |Im z| < ρ}` let `f` be holomorphic and 1-periodic on `S_ρ` with `|f| ≤ A` and
mean zero, and let the shift `τ ∈ ℝ` satisfy the small-divisor condition

  `|e^{2πikτ} - 1| ≥ σ |k|^{-ν}`,  `k ∈ ℤ`, `k ≠ 0`,  `σ > 0`.

`exists_strip_solution`: there is a holomorphic 1-periodic `g` on `S_ρ` with

  `g(z + τ) - g(z) = f(z)`,  `|g| ≤ 4 ν! A/(σ δ^(ν+1))` on `S_{ρ-δ}`,  `0 < δ ≤ 1`,

and `g` is real on `ℝ` if `f` is.

Proof: periodicity and Cauchy's theorem move the path of the Fourier integrals to
`Im z = ± r`, `r < ρ`, so `|f_k| ≤ A e^{-2π|k|ρ}`, and `g = ∑ f_k (e^{2πikτ} - 1)⁻¹ e^{2πikz}`.
-/

open Set Filter Topology MeasureTheory Complex

namespace Geomnum

/-- The strip `|Im z| < ρ`. -/
def strip (ρ : ℝ) : Set ℂ := {z | |z.im| < ρ}

theorem isOpen_strip (ρ : ℝ) : IsOpen (strip ρ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem convex_strip (ρ : ℝ) : Convex ℝ (strip ρ) := by
  have : strip ρ = Complex.imLm ⁻¹' Metric.ball (0 : ℝ) ρ := by
    ext z; simp [strip, Real.norm_eq_abs]
  rw [this]
  exact (convex_ball _ _).linear_preimage _

theorem strip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : strip ρ ⊆ strip ρ' := fun _ hz => lt_of_lt_of_le hz h

theorem ofReal_mem_strip {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : (x : ℂ) ∈ strip ρ := by
  simpa [strip] using hρ

theorem add_ofReal_mem_strip {ρ : ℝ} {z : ℂ} (x : ℝ) : z + x ∈ strip ρ ↔ z ∈ strip ρ := by
  simp [strip]

theorem closedBall_subset_strip {ρ δ : ℝ} {z : ℂ} (hz : z ∈ strip (ρ - δ)) :
    Metric.closedBall z δ ⊆ strip ρ := fun w hw => by
  have h1 : |(w - z).im| ≤ δ := (Complex.abs_im_le_norm _).trans (by
    rwa [← dist_eq_norm, ← Metric.mem_closedBall])
  have h2 : |w.im| ≤ |z.im| + |(w - z).im| := by
    have : w.im = z.im + (w - z).im := by simp
    rw [this]; exact abs_add_le _ _
  have h3 : |z.im| < ρ - δ := hz
  show |w.im| < ρ
  linarith

theorem abs_le_of_mem_uIcc {t y : ℝ} (h : t ∈ uIcc 0 y) : |t| ≤ |y| := by
  rcases Set.mem_uIcc.1 h with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

/-- Holomorphic 1-periodic functions on a strip. -/
structure PeriodicOn (ρ : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (strip ρ)
  per : ∀ z ∈ strip ρ, f (z + 1) = f z

/-- `⟨f⟩ = ∫₀¹ f`. -/
noncomputable def mean (f : ℂ → ℂ) : ℂ := ∫ x in (0 : ℝ)..1, f x

theorem continuous_line {ρ : ℝ} {f : ℂ → ℂ} (hf : ContinuousOn f (strip ρ)) {z : ℂ}
    (hz : z ∈ strip ρ) : Continuous fun x : ℝ => f (x + z) := by
  refine hf.comp_continuous (by fun_prop) fun x => ?_
  rw [add_comm]; exact (add_ofReal_mem_strip x).2 hz

namespace PeriodicOn

variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem mono (hf : PeriodicOn ρ f) {ρ' : ℝ} (h : ρ' ≤ ρ) : PeriodicOn ρ' f :=
  ⟨hf.diff.mono (strip_mono h), fun z hz => hf.per z (strip_mono h hz)⟩

theorem add (hf : PeriodicOn ρ f) (hg : PeriodicOn ρ g) : PeriodicOn ρ fun z => f z + g z :=
  ⟨hf.diff.add hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

theorem sub (hf : PeriodicOn ρ f) (hg : PeriodicOn ρ g) : PeriodicOn ρ fun z => f z - g z :=
  ⟨hf.diff.sub hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

theorem mul (hf : PeriodicOn ρ f) (hg : PeriodicOn ρ g) : PeriodicOn ρ fun z => f z * g z :=
  ⟨hf.diff.mul hg.diff, fun z hz => by rw [hf.per z hz, hg.per z hz]⟩

theorem neg (hf : PeriodicOn ρ f) : PeriodicOn ρ fun z => -f z :=
  ⟨hf.diff.neg, fun z hz => by rw [hf.per z hz]⟩

theorem const (c : ℂ) : PeriodicOn ρ fun _ => c := ⟨differentiableOn_const c, fun _ _ => rfl⟩

theorem inv (hf : PeriodicOn ρ f) (h0 : ∀ z ∈ strip ρ, f z ≠ 0) : PeriodicOn ρ fun z => (f z)⁻¹ :=
  ⟨hf.diff.fun_inv h0, fun z hz => by rw [hf.per z hz]⟩

/-- Real shifts. -/
theorem shift (hf : PeriodicOn ρ f) (τ : ℝ) : PeriodicOn ρ fun z => f (z + τ) :=
  ⟨hf.diff.comp (by fun_prop) fun _ hz => (add_ofReal_mem_strip τ).2 hz, fun z hz => by
    rw [show z + 1 + (τ : ℂ) = z + τ + 1 by ring, hf.per _ ((add_ofReal_mem_strip τ).2 hz)]⟩

theorem hasDerivAt (hf : PeriodicOn ρ f) {z : ℂ} (hz : z ∈ strip ρ) : HasDerivAt f (deriv f z) z :=
  (hf.diff.differentiableAt ((isOpen_strip ρ).mem_nhds hz)).hasDerivAt

theorem deriv (hf : PeriodicOn ρ f) : PeriodicOn ρ (deriv f) := by
  refine ⟨hf.diff.deriv (isOpen_strip ρ), fun z hz => ?_⟩
  have h1 : (fun w => f (w + 1)) =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_strip ρ).mem_nhds hz] with w hw using hf.per w hw
  rw [← deriv_comp_add_const, h1.deriv_eq]

/-- **Cauchy's estimate.** -/
theorem norm_deriv_le (hf : PeriodicOn ρ f) {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) :
    ∀ z ∈ strip (ρ - δ), ‖_root_.deriv f z‖ ≤ A / δ := fun z hz => by
  have hsub := closedBall_subset_strip hz
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    ((hf.diff.mono hsub).diffContOnCl_ball subset_rfl) fun w hw => ?_
  exact hA w (hsub (Metric.sphere_subset_closedBall hw))

theorem continuous (hf : PeriodicOn ρ f) (hρ : 0 < ρ) : Continuous fun x : ℝ => f x := by
  have := continuous_line hf.diff.continuousOn (z := 0) (by simpa [strip] using hρ)
  simpa using this

/-- The mean over a horizontal line does not depend on the line. -/
theorem integral_line (hf : PeriodicOn ρ f) {y : ℝ} (hy : |y| < ρ) :
    ∫ x in (0 : ℝ)..1, f (x + y * I) = mean f := by
  have hsub : (uIcc (0 : ℂ).re (1 + y * I : ℂ).re ×ℂ uIcc (0 : ℂ).im (1 + y * I : ℂ).im) ⊆ strip ρ := by
    intro z hz
    have h1 := (mem_reProdIm.1 hz).2
    simp only [zero_im, add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add] at h1
    exact lt_of_le_of_lt (abs_le_of_mem_uIcc h1) hy
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 (1 + y * I)
    (hf.diff.mono hsub)
  simp only [zero_im, zero_re, add_im, add_re, one_im, one_re, mul_im, mul_re, ofReal_re, I_im,
    mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add, sub_self, ofReal_zero, zero_mul,
    ofReal_one] at h
  have e : ∫ t in (0 : ℝ)..y, f (1 + t * I) = ∫ t in (0 : ℝ)..y, f (t * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    show f (1 + t * I) = f (t * I)
    rw [add_comm]
    refine hf.per _ ?_
    show |((t : ℂ) * I).im| < ρ
    have : ((t : ℂ) * I).im = t := by simp
    rw [this]
    exact lt_of_le_of_lt (abs_le_of_mem_uIcc ht) hy
  rw [e] at h
  rw [mean]
  linear_combination -h

theorem mean_shift (hf : PeriodicOn ρ f) (hρ : 0 < ρ) (τ : ℝ) : mean (fun z => f (z + τ)) = mean f := by
  have hp : Function.Periodic (fun x : ℝ => f x) 1 := fun x => by
    have := hf.per x (ofReal_mem_strip hρ x)
    simpa using this
  have h1 := hp.intervalIntegral_add_eq τ 0
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun x : ℝ => f x) τ
  rw [mean, mean]
  simp only [ofReal_add, zero_add] at h1 h2 ⊢
  rw [h2, add_comm 1 τ, h1]

end PeriodicOn

theorem norm_mean_le {f : ℂ → ℂ} {A : ℝ} (hA : ∀ x : ℝ, ‖f x‖ ≤ A) : ‖mean f‖ ≤ A := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => f x) (C := A) fun x _ => hA x
  rw [mean]; simpa using this

namespace PeriodicOn

variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem intervalIntegrable (hf : PeriodicOn ρ f) (hρ : 0 < ρ) :
    IntervalIntegrable (fun x : ℝ => f x) volume 0 1 := (hf.continuous hρ).intervalIntegrable _ _

theorem mean_add (hf : PeriodicOn ρ f) (hg : PeriodicOn ρ g) (hρ : 0 < ρ) :
    mean (fun z => f z + g z) = mean f + mean g :=
  intervalIntegral.integral_add (hf.intervalIntegrable hρ) (hg.intervalIntegrable hρ)

theorem mean_sub (hf : PeriodicOn ρ f) (hg : PeriodicOn ρ g) (hρ : 0 < ρ) :
    mean (fun z => f z - g z) = mean f - mean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable hρ) (hg.intervalIntegrable hρ)

theorem mean_deriv (hf : PeriodicOn ρ f) (hρ : 0 < ρ) : mean (_root_.deriv f) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x : ℝ => f x) (f' := fun x : ℝ => _root_.deriv f x)
    (fun x _ => (hf.hasDerivAt (ofReal_mem_strip hρ x)).comp_ofReal)
    (hf.deriv.intervalIntegrable hρ)
  rw [mean, h]
  have := hf.per 0 (by simpa [strip] using hρ)
  simpa [sub_eq_zero] using this

end PeriodicOn

theorem mean_const (c : ℂ) : mean (fun _ => c) = c := by simp [mean]

theorem mean_mul_const (f : ℂ → ℂ) (c : ℂ) : mean (fun z => f z * c) = mean f * c :=
  intervalIntegral.integral_mul_const _ _

/-- Functions that are real on `ℝ`. -/
def RealOn (f : ℂ → ℂ) : Prop := ∀ x : ℝ, (starRingEnd ℂ) (f x) = f x

theorem RealOn.mean {f : ℂ → ℂ} (hf : RealOn f) : (starRingEnd ℂ) (mean f) = Geomnum.mean f := by
  rw [Geomnum.mean, intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall hf)

theorem RealOn.deriv {ρ : ℝ} {f : ℂ → ℂ} (hf : RealOn f) (hp : PeriodicOn ρ f) (hρ : 0 < ρ) :
    RealOn (deriv f) := fun x => by
  have h1 := (hp.hasDerivAt (ofReal_mem_strip hρ x)).comp_ofReal
  have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x h1
  have e : (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun y : ℝ => f y) = fun y : ℝ => f y := funext hf
  rw [e] at h2
  exact h2.unique h1

/-! ### Fourier series -/

/-- `e_k(z) = e^{2πikz}`. -/
noncomputable def harmonic (k : ℤ) (z : ℂ) : ℂ := exp (2 * Real.pi * I * k * z)

/-- The Fourier coefficient. -/
noncomputable def coeff (f : ℂ → ℂ) (k : ℤ) : ℂ := mean fun z => f z * harmonic (-k) z

theorem harmonic_add (k : ℤ) (z w : ℂ) : harmonic k (z + w) = harmonic k z * harmonic k w := by
  rw [harmonic, harmonic, harmonic, ← exp_add]; congr 1; ring

theorem harmonic_mul_neg (k : ℤ) (z : ℂ) : harmonic k z * harmonic (-k) z = 1 := by
  rw [harmonic, harmonic, ← exp_add]; push_cast; ring_nf; exact exp_zero

theorem harmonic_periodic (ρ : ℝ) (k : ℤ) : PeriodicOn ρ (harmonic k) := by
  refine ⟨fun z _ => ?_, fun z _ => ?_⟩
  · unfold harmonic; exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · rw [harmonic_add]
    have : harmonic k 1 = 1 := by
      rw [harmonic, mul_one, mul_comm]; exact exp_int_mul_two_pi_mul_I k
    rw [this, mul_one]

theorem norm_harmonic (k : ℤ) (z : ℂ) : ‖harmonic k z‖ = Real.exp (-(2 * Real.pi * k * z.im)) := by
  rw [harmonic, Complex.norm_exp]
  congr 1
  simp

/-- Decay of the coefficients. -/
theorem PeriodicOn.norm_coeff_le {ρ A : ℝ} {f : ℂ → ℂ} (hf : PeriodicOn ρ f) (hρ : 0 < ρ)
    (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) (k : ℤ) :
    ‖coeff f k‖ ≤ A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * ρ)) := by
  have key : ∀ r ∈ Ioo 0 ρ, ‖coeff f k‖ ≤ A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * r)) := by
    intro r hr
    obtain ⟨y, hy, hky⟩ : ∃ y : ℝ, |y| = r ∧ (k : ℝ) * y = -(|(k : ℝ)| * r) := by
      rcases le_total 0 (k : ℝ) with h | h
      · exact ⟨-r, by rw [abs_neg, abs_of_pos hr.1], by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨r, abs_of_pos hr.1, by rw [abs_of_nonpos h]; ring⟩
    have hy' : |y| < ρ := hy ▸ hr.2
    rw [coeff, ← (hf.mul (harmonic_periodic ρ (-k))).integral_line hy']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => f (x + y * I) * harmonic (-k) (x + y * I))
      (C := A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * r))) fun x _ => by
        have him : ((x : ℂ) + y * I).im = y := by simp
        rw [norm_mul, norm_harmonic, him]
        have hm : (x : ℂ) + y * I ∈ strip ρ := by
          show |((x : ℂ) + y * I).im| < ρ; rw [him]; exact hy'
        have e : -(2 * Real.pi * ((-k : ℤ) : ℝ) * y) = -(2 * Real.pi * |(k : ℝ)| * r) := by
          push_cast; linear_combination (2 * Real.pi) * hky
        rw [e]
        gcongr
        exact hA _ hm
    simpa using this
  have hc : Continuous fun r : ℝ => A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * r)) := by fun_prop
  have ht := (hc.tendsto ρ).mono_left (nhdsWithin_le_nhds (s := Iio ρ))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r hr using key r hr

/-- `∑_{k ∈ ℤ} e^{-|k|δ} ≤ 4/δ`. -/
theorem summable_exp_abs {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun k : ℤ => Real.exp (-(|(k : ℝ)| * δ))) ∧
      ∑' k : ℤ, Real.exp (-(|(k : ℝ)| * δ)) ≤ 4 / δ := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-δ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ (Real.exp_pos _).le
  have hq1 : 1 - q ≥ δ / 2 := by
    have h1 : q ≤ 1 - δ / 2 := by
      have h2 : Real.exp (-δ) ≤ 1 / (1 + δ) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp δ])
      rw [hq]
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hqlt : q < 1 := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun k : ℤ => Real.exp (-(|(k : ℝ)| * δ)) := ⟨_, rfl⟩
  have hg := hasSum_geometric_of_lt_one hq0 hqlt
  have h1 : HasSum (fun n : ℕ => f n) (1 - q)⁻¹ := by
    refine hg.congr_fun fun n => ?_
    have : |((n : ℤ) : ℝ)| = n := by rw [Int.cast_natCast]; exact abs_of_nonneg n.cast_nonneg
    rw [hf, hq, ← Real.exp_nat_mul]
    show Real.exp (-(|((n : ℤ) : ℝ)| * δ)) = _
    rw [this]; congr 1; ring
  have h2 : HasSum (fun n : ℕ => f (-(n + 1))) (q * (1 - q)⁻¹) := by
    refine (hg.mul_left q).congr_fun fun n => ?_
    have : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = n + 1 := by
      push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
    rw [hf, hq, ← Real.exp_nat_mul, ← Real.exp_add]
    show Real.exp (-(|((-((n : ℤ) + 1) : ℤ) : ℝ)| * δ)) = _
    rw [this]; congr 1; ring
  have h3 := HasSum.of_nat_of_neg_add_one h1 h2
  rw [← hf]
  refine ⟨h3.summable, ?_⟩
  rw [h3.tsum_eq]
  have h4 : (1 - q)⁻¹ ≤ 2 / δ := by
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]; exact hq1
  have h5 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ (1 - q)⁻¹ + 1 * (1 - q)⁻¹ := by gcongr
    _ ≤ 2 / δ + 1 * (2 / δ) := by gcongr
    _ = _ := by ring

/-- `|k|^ν e^{-2π|k|δ} ≤ ν! δ^{-ν} e^{-|k|δ}`. -/
theorem pow_mul_exp_le {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (ν : ℕ) :
    x ^ ν * Real.exp (-(2 * Real.pi * x * δ)) ≤ ν.factorial / δ ^ ν * Real.exp (-(x * δ)) := by
  have h1 : (x * δ) ^ ν ≤ ν.factorial * Real.exp (x * δ) := by
    have := Real.pow_div_factorial_le_exp (x * δ) (by positivity) ν
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : Real.exp (-(2 * Real.pi * x * δ)) ≤ Real.exp (-(x * δ)) * Real.exp (-(x * δ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := Real.pi_gt_three
    have : 0 ≤ x * δ := by positivity
    nlinarith
  have h3 : Real.exp (x * δ) * Real.exp (-(x * δ)) = 1 := by rw [← Real.exp_add]; simp
  calc x ^ ν * Real.exp (-(2 * Real.pi * x * δ))
      = (x * δ) ^ ν / δ ^ ν * Real.exp (-(2 * Real.pi * x * δ)) := by
        rw [mul_pow, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ ν.factorial * Real.exp (x * δ) / δ ^ ν * (Real.exp (-(x * δ)) * Real.exp (-(x * δ))) := by
        gcongr
    _ = ν.factorial / δ ^ ν * Real.exp (-(x * δ)) * (Real.exp (x * δ) * Real.exp (-(x * δ))) := by
        ring
    _ = _ := by rw [h3, mul_one]

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- Fourier inversion on the real line. -/
theorem PeriodicOn.hasSum_real {ρ : ℝ} {f : ℂ → ℂ} (hf : PeriodicOn ρ f) (hρ : 0 < ρ)
    (hs : Summable (coeff f)) (x : ℝ) : HasSum (fun k => coeff f k * harmonic k x) (f x) := by
  have hp : Function.Periodic (fun x : ℝ => f x) 1 := fun x => by
    have := hf.per x (ofReal_mem_strip hρ x)
    simpa using this
  have hc : Continuous (hp.lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_coinduced_dom.2 (hf.continuous hρ)
  set F : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, hc⟩
  have he : ∀ (k : ℤ) (x : ℝ), (fourier k (x : AddCircle (1 : ℝ)) : ℂ) = harmonic k x := fun k x => by
    rw [fourier_coe_apply, harmonic]; congr 1; push_cast; ring
  have hco : fourierCoeff F = coeff f := by
    funext k
    rw [fourierCoeff_eq_intervalIntegral F k 0, coeff, mean]
    simp only [zero_add, one_div, inv_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show (fourier (-k) (t : AddCircle (1 : ℝ)) : ℂ) • F t = f t * harmonic (-k) t
    rw [he, smul_eq_mul, mul_comm]; rfl
  have h := has_pointwise_sum_fourier_series_of_summable (f := F) (by rw [hco]; exact hs) x
  rw [hco] at h
  refine (h.congr_fun fun k => ?_)
  rw [he, smul_eq_mul]

/-- Fourier inversion on the strip. -/
theorem PeriodicOn.hasSum {ρ A : ℝ} {f : ℂ → ℂ} (hf : PeriodicOn ρ f)
    (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) {z : ℂ} (hz : z ∈ strip ρ) :
    HasSum (fun k => coeff f k * harmonic k z) (f z) := by
  set y := z.im with hy
  have hy' : |y| < ρ := hz
  set fy : ℂ → ℂ := fun w => f (w + y * I) with hfy
  have hr : 0 < ρ - |y| := by linarith
  have hmem : ∀ w ∈ strip (ρ - |y|), w + y * I ∈ strip ρ := fun w hw => by
    show |(w + y * I).im| < ρ
    have h1 : (w + y * I).im = w.im + y := by simp
    have h2 : |w.im| < ρ - |y| := hw
    rw [h1]; linarith [abs_add_le w.im y]
  have hfyP : PeriodicOn (ρ - |y|) fy :=
    ⟨hf.diff.comp (by fun_prop) hmem, fun w hw => by
      show f (w + 1 + y * I) = _
      rw [show w + 1 + y * I = w + y * I + 1 by ring, hf.per _ (hmem w hw)]⟩
  have hco : ∀ k, coeff fy k = coeff f k * harmonic k (y * I) := fun k => by
    have h1 := (hf.mul (harmonic_periodic ρ (-k))).integral_line hy'
    rw [coeff, coeff, ← h1, mean, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show f (x + y * I) * harmonic (-k) x = f (x + y * I) * harmonic (-k) (x + y * I) * harmonic k (y * I)
    rw [harmonic_add]
    linear_combination (-f (x + y * I) * harmonic (-k) x) * harmonic_mul_neg k (y * I)
  have hs : Summable (coeff fy) := by
    obtain ⟨d, hd, hd1, hd2⟩ : ∃ d > 0, d ≤ 1 ∧ d ≤ ρ - |y| :=
      ⟨min 1 (ρ - |y|), lt_min one_pos hr, min_le_left _ _, min_le_right _ _⟩
    refine Summable.of_norm_bounded ((summable_exp_abs hd hd1).1.mul_left A) fun k => ?_
    refine (hfyP.norm_coeff_le hr (fun w hw => hA _ (hmem w hw)) k).trans ?_
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA z hz)
    gcongr
    have := Real.pi_gt_three
    have h0 := abs_nonneg (k : ℝ)
    exact le_mul_of_one_le_left h0 (by linarith)
  have h := hfyP.hasSum_real hr hs z.re
  have ez : (z.re : ℂ) + y * I = z := by rw [hy]; exact re_add_im z
  have e1 : fy z.re = f z := by simp only [hfy, ez]
  rw [e1] at h
  refine h.congr_fun fun k => ?_
  rw [hco, mul_assoc, ← harmonic_add, add_comm, ez]

/-- **The cohomological equation on a strip.** -/
theorem exists_strip_solution {ρ A σ τ : ℝ} {ν : ℕ} {f : ℂ → ℂ} (hf : PeriodicOn ρ f) (hρ : 0 < ρ)
    (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) (h0 : mean f = 0) (hσ : 0 < σ)
    (hτ : ∀ k : ℤ, k ≠ 0 → σ / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) :
    ∃ g, PeriodicOn ρ g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = f z) ∧
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ z ∈ strip (ρ - δ),
        ‖g z‖ ≤ 4 * ν.factorial * A / (σ * δ ^ (ν + 1))) ∧
      (RealOn f → RealOn g) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa [strip] using hρ))
  set a : ℤ → ℂ := fun k => coeff f k / (harmonic k τ - 1) with ha
  have hc0 : coeff f 0 = 0 := by
    rw [coeff, ← h0]; congr 1; funext z; simp [harmonic]
  have hne : ∀ k : ℤ, k ≠ 0 → harmonic k τ - 1 ≠ 0 := fun k hk => by
    refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (hτ k hk))
    have : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
    positivity
  have hak : ∀ k, a k * (harmonic k τ - 1) = coeff f k := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ha, hc0]
    · exact div_mul_cancel₀ _ (hne k hk)
  -- the terms on `S_{ρ-δ}`
  have hterm : ∀ δ, 0 < δ → ∀ z ∈ strip (ρ - δ), ∀ k, ‖a k * harmonic k z‖ ≤
      A * ν.factorial / (σ * δ ^ ν) * Real.exp (-(|(k : ℝ)| * δ)) := fun δ hδ z hz k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [ha, hc0, zero_div, zero_mul, norm_zero]; positivity
    have hk0 : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
    have h1 := hf.norm_coeff_le hρ hA k
    have h2 : ‖a k‖ ≤ A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * ρ)) / (σ / |(k : ℝ)| ^ ν) := by
      rw [ha, norm_div]
      exact div_le_div₀ (by positivity) h1 (by positivity) (hτ k hk)
    have h3 : ‖harmonic k z‖ ≤ Real.exp (2 * Real.pi * |(k : ℝ)| * (ρ - δ)) := by
      rw [norm_harmonic]
      refine Real.exp_le_exp.2 ?_
      have hz' : |z.im| < ρ - δ := hz
      calc -(2 * Real.pi * k * z.im) = 2 * Real.pi * (-(k * z.im)) := by ring
        _ ≤ 2 * Real.pi * |(k : ℝ) * z.im| := by
          gcongr; exact neg_le_abs _
        _ = 2 * Real.pi * |(k : ℝ)| * |z.im| := by rw [abs_mul]; ring
        _ ≤ _ := by gcongr
    rw [norm_mul]
    calc _ ≤ A * Real.exp (-(2 * Real.pi * |(k : ℝ)| * ρ)) / (σ / |(k : ℝ)| ^ ν) *
          Real.exp (2 * Real.pi * |(k : ℝ)| * (ρ - δ)) := by gcongr
      _ = A / σ * (|(k : ℝ)| ^ ν * (Real.exp (-(2 * Real.pi * |(k : ℝ)| * ρ)) *
          Real.exp (2 * Real.pi * |(k : ℝ)| * (ρ - δ)))) := by field_simp
      _ = A / σ * (|(k : ℝ)| ^ ν * Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ))) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ A / σ * (ν.factorial / δ ^ ν * Real.exp (-(|(k : ℝ)| * δ))) := by
          exact mul_le_mul_of_nonneg_left (pow_mul_exp_le hδ hk0.le ν) (by positivity)
      _ = _ := by field_simp
  have hex : ∀ z ∈ strip ρ, ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ z ∈ strip (ρ - δ) := fun z hz => by
    have hz' : |z.im| < ρ := hz
    refine ⟨min 1 ((ρ - |z.im|) / 2), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
    have h := min_le_right 1 ((ρ - |z.im|) / 2)
    show |z.im| < ρ - min 1 ((ρ - |z.im|) / 2)
    generalize min 1 ((ρ - |z.im|) / 2) = m at *
    generalize |z.im| = y at *
    linarith
  have hsum : ∀ z ∈ strip ρ, Summable fun k => a k * harmonic k z := fun z hz => by
    obtain ⟨δ, h1, h2, h3⟩ := hex z hz
    exact .of_norm_bounded ((summable_exp_abs h1 h2).1.mul_left _) (hterm δ h1 z h3)
  set g : ℂ → ℂ := fun z => ∑' k, a k * harmonic k z with hg
  refine ⟨g, ⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_, fun δ h1 h2 z hz => ?_, fun hreal x => ?_⟩
  · obtain ⟨δ, h1, h2, h3⟩ := hex z hz
    have := differentiableOn_tsum_of_summable_norm (u := fun k : ℤ =>
      A * ν.factorial / (σ * δ ^ ν) * Real.exp (-(|(k : ℝ)| * δ)))
      ((summable_exp_abs h1 h2).1.mul_left _) (fun k => ((harmonic_periodic (ρ - δ) k).diff.const_mul
        (a k))) (isOpen_strip (ρ - δ)) fun k w hw => hterm δ h1 w hw k
    exact (this.differentiableAt ((isOpen_strip _).mem_nhds h3)).differentiableWithinAt
  · refine tsum_congr fun k => ?_
    rw [(harmonic_periodic ρ k).per z hz]
  · have hz' : z + τ ∈ strip ρ := (add_ofReal_mem_strip τ).2 hz
    have h1 := (hsum _ hz').hasSum.sub (hsum z hz).hasSum
    refine h1.unique ((hf.hasSum hA hz).congr_fun fun k => ?_)
    rw [← hak, harmonic_add]; ring
  · have hS := (summable_exp_abs h1 h2)
    refine (tsum_of_norm_bounded (hS.1.mul_left _).hasSum (hterm δ h1 z hz)).trans ?_
    rw [tsum_mul_left]
    calc _ ≤ A * ν.factorial / (σ * δ ^ ν) * (4 / δ) := by gcongr; exact hS.2
      _ = _ := by rw [pow_succ]; field_simp
  · have hh : ∀ (k : ℤ) (t : ℝ), (starRingEnd ℂ) (harmonic k t) = harmonic (-k) t := fun k t => by
      have e : ∀ k : ℤ, 2 * Real.pi * I * k * (t : ℂ) = ((2 * Real.pi * k * t : ℝ) : ℂ) * I := fun k => by
        push_cast; ring
      rw [harmonic, harmonic, ← exp_conj, e, e, map_mul, conj_ofReal, conj_I]
      congr 1; push_cast; ring
    have hcc : ∀ k, (starRingEnd ℂ) (coeff f k) = coeff f (-k) := fun k => by
      rw [coeff, coeff, mean, mean, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (starRingEnd ℂ) (f t * harmonic (-k) t) = f t * harmonic (- -k) t
      rw [map_mul, hreal, hh]
    show (starRingEnd ℂ) (∑' k, a k * harmonic k x) = ∑' k, a k * harmonic k x
    rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    show (starRingEnd ℂ) (a (-k) * harmonic (-k) x) = _
    simp only [ha]
    rw [map_mul, map_div₀, map_sub, map_one, hcc, hh, hh, neg_neg]

end Geomnum
