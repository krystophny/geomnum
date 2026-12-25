/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularized simple poles (Sokhotski–Plemelj)

`ζ` has a simple zero `r₀` in `(a, b)` and no other zero in `[a, b]`. For `φ` differentiable at `r₀`
the principal value of `∫ φ / ζ` exists (`tendsto_principalValue`), and

  `∫ φ / (ζ + iε) → PV ∫ φ / ζ - iπ φ(r₀) / |ζ'(r₀)|`   as `ε → 0⁺`,

with the opposite sign for `ε → 0⁻` (`tendsto_integral_div_add_pos`, `tendsto_integral_div_add_neg`).
-/

open Complex MeasureTheory intervalIntegral Filter Topology Set

namespace Geomnum

variable {a b r₀ : ℝ} {φ : ℝ → ℂ} {ζ ζ' : ℝ → ℝ}

/-- `ζ` is continuously differentiable on `[a, b]` with one zero `r₀ ∈ (a, b)`, which is simple, and
`ζ'` is differentiable there. -/
structure SimpleZero (ζ ζ' : ℝ → ℝ) (a b r₀ : ℝ) : Prop where
  mem : r₀ ∈ Ioo a b
  deriv : ∀ r ∈ Icc a b, HasDerivAt ζ (ζ' r) r
  cont : ContinuousOn ζ' (Icc a b)
  zero : ζ r₀ = 0
  unique : ∀ r ∈ Icc a b, ζ r = 0 → r = r₀
  simple : ζ' r₀ ≠ 0
  diff : DifferentiableAt ℝ ζ' r₀

/-- The residue `φ(r₀) / ζ'(r₀)`. -/
noncomputable def residue (φ : ℝ → ℂ) (ζ' : ℝ → ℝ) (r₀ : ℝ) : ℂ := φ r₀ / ζ' r₀

/-- `(φ - c ζ') / ζ` with the residue `c`, extended continuously to `r₀`. -/
noncomputable def regularPart (φ : ℝ → ℂ) (ζ ζ' : ℝ → ℝ) (r₀ : ℝ) (r : ℝ) : ℂ :=
  dslope (fun r => φ r - residue φ ζ' r₀ * ζ' r) r₀ r / (dslope ζ r₀ r : ℝ)

/-- The principal value of `∫ₐᵇ φ / ζ`, see `tendsto_principalValue`. -/
noncomputable def principalValue (φ : ℝ → ℂ) (ζ ζ' : ℝ → ℝ) (r₀ a b : ℝ) : ℂ :=
  (∫ r in a..b, regularPart φ ζ ζ' r₀ r) +
    residue φ ζ' r₀ * ((Real.log |ζ b| - Real.log |ζ a| : ℝ) : ℂ)

variable (h : SimpleZero ζ ζ' a b r₀)
include h

theorem SimpleZero.lt : a < b := h.mem.1.trans h.mem.2

theorem SimpleZero.memIcc : r₀ ∈ Icc a b := ⟨h.mem.1.le, h.mem.2.le⟩

theorem SimpleZero.dslope_ne {r : ℝ} (hr : r ∈ Icc a b) : dslope ζ r₀ r ≠ 0 := by
  by_cases e : r = r₀
  · rw [e, dslope_same, (h.deriv r₀ h.memIcc).deriv]; exact h.simple
  · rw [dslope_of_ne _ e, slope_def_field, h.zero, sub_zero]
    exact div_ne_zero (fun h0 => e (h.unique r hr h0)) (sub_ne_zero.2 e)

/-- `φ = F ζ + c ζ'`. -/
theorem SimpleZero.decomp {r : ℝ} (hr : r ∈ Icc a b) :
    φ r = regularPart φ ζ ζ' r₀ r * ζ r + residue φ ζ' r₀ * ζ' r := by
  have h1 := sub_smul_dslope (fun r => φ r - residue φ ζ' r₀ * ζ' r) r₀ r
  have h2 := sub_smul_dslope ζ r₀ r
  have h3 : φ r₀ - residue φ ζ' r₀ * ζ' r₀ = 0 := by
    have : (ζ' r₀ : ℂ) ≠ 0 := by exact_mod_cast h.simple
    rw [residue]; field_simp; ring
  have h4 : ((dslope ζ r₀ r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.dslope_ne hr
  simp only [h3, sub_zero, real_smul, smul_eq_mul, h.zero] at h1 h2
  rw [regularPart, ← h2]
  push_cast at h1 ⊢
  field_simp
  linear_combination -h1

theorem SimpleZero.continuousOn_regularPart (hφ : ContinuousOn φ (Icc a b))
    (hφ' : DifferentiableAt ℝ φ r₀) : ContinuousOn (regularPart φ ζ ζ' r₀) (Icc a b) := by
  have hn : Icc a b ∈ 𝓝 r₀ := Icc_mem_nhds h.mem.1 h.mem.2
  have hζ' : DifferentiableAt ℝ (fun r => (ζ' r : ℂ)) r₀ := h.diff.hasDerivAt.ofReal_comp.differentiableAt
  have h1 : ContinuousOn (dslope (fun r => φ r - residue φ ζ' r₀ * ζ' r) r₀) (Icc a b) :=
    (continuousOn_dslope hn).2 ⟨hφ.sub (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn h.cont)), hφ'.sub (hζ'.const_mul _)⟩
  have h2 : ContinuousOn (dslope ζ r₀) (Icc a b) :=
    (continuousOn_dslope hn).2 ⟨fun r hr => (h.deriv r hr).continuousAt.continuousWithinAt,
      (h.deriv r₀ h.memIcc).differentiableAt⟩
  exact h1.div (continuous_ofReal.comp_continuousOn h2) fun r hr => by
    show ((dslope ζ r₀ r : ℝ) : ℂ) ≠ 0
    exact_mod_cast h.dslope_ne hr

theorem SimpleZero.continuousOn : ContinuousOn ζ (Icc a b) := fun r hr =>
  (h.deriv r hr).continuousAt.continuousWithinAt

/-- The regularized integral for `ε ≠ 0`. -/
theorem SimpleZero.integral_eq (hφ : ContinuousOn φ (Icc a b)) (hφ' : DifferentiableAt ℝ φ r₀)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∫ r in a..b, φ r / (ζ r + ε * I) =
      (∫ r in a..b, regularPart φ ζ ζ' r₀ r * (ζ r / (ζ r + ε * I))) +
        residue φ ζ' r₀ * (log (ζ b + ε * I) - log (ζ a + ε * I)) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le h.lt.le
  have him : ∀ x : ℝ, ((x : ℂ) + ε * I).im = ε := fun x => by simp
  have hne : ∀ x : ℝ, (x : ℂ) + ε * I ≠ 0 := fun x h0 => hε (by rw [← him x, h0, zero_im])
  have hd : ContinuousOn (fun r => (ζ r : ℂ) + ε * I) (Icc a b) :=
    (continuous_ofReal.comp_continuousOn h.continuousOn).add continuousOn_const
  have i1 : IntervalIntegrable (fun r => regularPart φ ζ ζ' r₀ r * (ζ r / (ζ r + ε * I)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [hu]
    exact (h.continuousOn_regularPart hφ hφ').mul
      ((continuous_ofReal.comp_continuousOn h.continuousOn).div hd fun r _ => hne _)
  have c2 : ContinuousOn (fun r => (ζ' r : ℂ) / (ζ r + ε * I)) (Icc a b) :=
    (continuous_ofReal.comp_continuousOn h.cont).div hd fun r _ => hne _
  have i2 : IntervalIntegrable (fun r => (ζ' r : ℂ) / (ζ r + ε * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [hu]
  have h1 : ∫ r in a..b, (ζ' r : ℂ) / (ζ r + ε * I) =
      log (ζ b + ε * I) - log (ζ a + ε * I) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun r => log ((ζ r : ℂ) + ε * I))
      (fun r hr => ?_) i2
    rw [hu] at hr
    exact ((h.deriv r hr).ofReal_comp.add_const _).clog_real (Or.inr (by rw [him]; exact hε))
  rw [← h1, ← intervalIntegral.integral_const_mul, ← integral_add i1 (i2.const_mul _)]
  refine integral_congr fun r hr => ?_
  rw [hu] at hr
  have h2 := h.decomp (φ := φ) hr
  have h3 := hne (ζ r)
  show φ r / _ = _
  conv_lhs => rw [h2]
  field_simp

theorem SimpleZero.tendsto_regular (hφ : ContinuousOn φ (Icc a b))
    (hφ' : DifferentiableAt ℝ φ r₀) :
    Tendsto (fun ε : ℝ => ∫ r in a..b, regularPart φ ζ ζ' r₀ r * (ζ r / (ζ r + ε * I)))
      (𝓝[≠] 0) (𝓝 (∫ r in a..b, regularPart φ ζ ζ' r₀ r)) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le h.lt.le
  have hsub : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le h.lt.le]; exact Ioc_subset_Icc_self
  have hc := h.continuousOn_regularPart hφ hφ'
  refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖regularPart φ ζ ζ' r₀ r‖)
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ∀ x : ℝ, (x : ℂ) + ε * I ≠ 0 := fun x h0 => hε (by
      have := congrArg im h0; simpa using this)
    exact ((hc.mul ((continuous_ofReal.comp_continuousOn h.continuousOn).div
      ((continuous_ofReal.comp_continuousOn h.continuousOn).add continuousOn_const)
        fun r _ => hne _)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with ε
    refine .of_forall fun r _ => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := abs_re_le_norm ((ζ r : ℂ) + ε * I)
    simpa using this
  · refine ContinuousOn.intervalIntegrable ?_
    rw [hu]; exact hc.norm
  · have h0 : ∀ᵐ r : ℝ, r ≠ r₀ := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0] with r hr hrI
    have hz : (ζ r : ℂ) ≠ 0 := by
      exact_mod_cast fun h' => hr (h.unique r (hsub hrI) h')
    have h1 : Tendsto (fun ε : ℝ => (ζ r : ℂ) + ε * I) (𝓝[≠] 0) (𝓝 (ζ r)) := by
      have : Continuous fun ε : ℝ => (ζ r : ℂ) + ε * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_const_nhds (x := (ζ r : ℂ))).div h1 hz
    rw [div_self hz] at h2
    simpa using h2.const_mul (regularPart φ ζ ζ' r₀ r)

omit h in
/-- `log (x + iε)` for `ε → 0⁺`: `log |x|`, plus `iπ` if `x < 0`. -/
theorem tendsto_log_add_pos {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => log (x + ε * I)) (𝓝[>] 0)
      (𝓝 (Real.log |x| + if x < 0 then Real.pi * I else 0)) := by
  have h1 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun ε : ℝ => (x : ℂ) + ε * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hx with h | h
  · have h2 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] x) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have : 0 < ε := hε
        simpa using this.le⟩
    have h3 := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ))
      (by simpa using h) (by simp)).comp h2
    rw [ite_eq_left h]
    simpa [Function.comp_def] using h3
  · have h3 := (continuousAt_clog (x := (x : ℂ)) (Or.inl (by simpa using h))).tendsto.comp h1
    rw [ite_eq_right h.not_gt, add_zero, abs_of_pos h, ofReal_log h.le]
    exact h3

omit h in
/-- `log (x + iε)` for `ε → 0⁻`: `log |x|`, minus `iπ` if `x < 0`. -/
theorem tendsto_log_add_neg {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => log (x + ε * I)) (𝓝[<] 0)
      (𝓝 (Real.log |x| - if x < 0 then Real.pi * I else 0)) := by
  have h1 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[<] 0) (𝓝 x) := by
    have : Continuous fun ε : ℝ => (x : ℂ) + ε * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hx with h | h
  · have h2 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[<] 0) (𝓝[{z : ℂ | z.im < 0}] x) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have : ε < 0 := hε
        simpa using this⟩
    have h3 := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (x : ℂ))
      (by simpa using h) (by simp)).comp h2
    rw [ite_eq_left h]
    simpa [Function.comp_def] using h3
  · have h3 := (continuousAt_clog (x := (x : ℂ)) (Or.inl (by simpa using h))).tendsto.comp h1
    rw [ite_eq_right h.not_gt, sub_zero, abs_of_pos h, ofReal_log h.le]
    exact h3

theorem SimpleZero.ne_left : ζ a ≠ 0 := fun h0 =>
  h.mem.1.ne (h.unique a (left_mem_Icc.2 h.lt.le) h0)

theorem SimpleZero.ne_right : ζ b ≠ 0 := fun h0 =>
  h.mem.2.ne' (h.unique b (right_mem_Icc.2 h.lt.le) h0)

/-- The sign of `ζ` at the ends is given by the sign of `ζ'(r₀)`. -/
theorem SimpleZero.sign : (0 < ζ' r₀ ∧ ζ a < 0 ∧ 0 < ζ b) ∨ (ζ' r₀ < 0 ∧ 0 < ζ a ∧ ζ b < 0) := by
  have key : ∀ s : ℝ, s * ζ' r₀ > 0 → s * ζ a < 0 ∧ 0 < s * ζ b := by
    intro s hs
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
    have hd : ∀ r ∈ Icc a b, 0 < s * dslope ζ r₀ r := by
      have hc : ContinuousOn (fun r => s * dslope ζ r₀ r) (Icc a b) :=
        continuousOn_const.mul ((continuousOn_dslope (Icc_mem_nhds h.mem.1 h.mem.2)).2
          ⟨h.continuousOn, (h.deriv r₀ h.memIcc).differentiableAt⟩)
      have h0 : 0 < s * dslope ζ r₀ r₀ := by
        rwa [dslope_same, (h.deriv r₀ h.memIcc).deriv]
      intro r hr
      by_contra hneg
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value hr h.memIcc hc
        ⟨not_lt.1 hneg, h0.le⟩
      exact mul_ne_zero hs0 (h.dslope_ne hy) hy0
    have e : ∀ r, (r - r₀) * (s * dslope ζ r₀ r) = s * ζ r := fun r => by
      have := sub_smul_dslope ζ r₀ r
      rw [smul_eq_mul, h.zero, sub_zero] at this
      rw [← this]; ring
    rw [← e a, ← e b]
    exact ⟨mul_neg_of_neg_of_pos (sub_neg.2 h.mem.1) (hd a (left_mem_Icc.2 h.lt.le)),
      mul_pos (sub_pos.2 h.mem.2) (hd b (right_mem_Icc.2 h.lt.le))⟩
  rcases lt_or_gt_of_ne h.simple with h1 | h1
  · right
    have := key (-1) (by linarith)
    exact ⟨h1, by linarith [this.1], by linarith [this.2]⟩
  · left
    have := key 1 (by linarith)
    exact ⟨h1, by linarith [this.1], by linarith [this.2]⟩

/-- **Sokhotski–Plemelj formula from above.** -/
theorem tendsto_integral_div_add_pos (hφ : ContinuousOn φ (Icc a b))
    (hφ' : DifferentiableAt ℝ φ r₀) :
    Tendsto (fun ε : ℝ => ∫ r in a..b, φ r / (ζ r + ε * I)) (𝓝[>] 0)
      (𝓝 (principalValue φ ζ ζ' r₀ a b - Real.pi * I * (φ r₀ / |ζ' r₀|))) := by
  have h1 := (h.tendsto_regular hφ hφ').mono_left (nhdsGT_le_nhdsNE 0)
  have h2 := h1.add (((tendsto_log_add_pos h.ne_right).sub
    (tendsto_log_add_pos h.ne_left)).const_mul (residue φ ζ' r₀))
  have h3 := h2.congr' (f₂ := fun ε : ℝ => ∫ r in a..b, φ r / (ζ r + ε * I)) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (h.integral_eq hφ hφ' (ne_of_gt hε)).symm)
  convert h3 using 2
  have hz : (ζ' r₀ : ℂ) ≠ 0 := by exact_mod_cast h.simple
  rcases h.sign with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · rw [ite_eq_right s3.not_gt, ite_eq_left s2, abs_of_pos s1, principalValue, residue]
    push_cast; ring
  · rw [ite_eq_left s3, ite_eq_right s2.not_gt, abs_of_neg s1, principalValue, residue]
    push_cast; field_simp; ring

/-- **Sokhotski–Plemelj formula from below.** -/
theorem tendsto_integral_div_add_neg (hφ : ContinuousOn φ (Icc a b))
    (hφ' : DifferentiableAt ℝ φ r₀) :
    Tendsto (fun ε : ℝ => ∫ r in a..b, φ r / (ζ r + ε * I)) (𝓝[<] 0)
      (𝓝 (principalValue φ ζ ζ' r₀ a b + Real.pi * I * (φ r₀ / |ζ' r₀|))) := by
  have h1 := (h.tendsto_regular hφ hφ').mono_left (nhdsLT_le_nhdsNE 0)
  have h2 := h1.add (((tendsto_log_add_neg h.ne_right).sub
    (tendsto_log_add_neg h.ne_left)).const_mul (residue φ ζ' r₀))
  have h3 := h2.congr' (f₂ := fun ε : ℝ => ∫ r in a..b, φ r / (ζ r + ε * I)) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (h.integral_eq hφ hφ' (ne_of_lt hε)).symm)
  convert h3 using 2
  have hz : (ζ' r₀ : ℂ) ≠ 0 := by exact_mod_cast h.simple
  rcases h.sign with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
  · rw [ite_eq_right s3.not_gt, ite_eq_left s2, abs_of_pos s1, principalValue, residue]
    push_cast; ring
  · rw [ite_eq_left s3, ite_eq_right s2.not_gt, abs_of_neg s1, principalValue, residue]
    push_cast; field_simp; ring

/-- On an interval without `r₀` the integral of `φ / ζ` is the regular part plus logarithms. -/
theorem SimpleZero.integral_away (hφ : ContinuousOn φ (Icc a b)) (hφ' : DifferentiableAt ℝ φ r₀)
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (h0 : r₀ ∉ Icc c d) :
    ∫ r in c..d, φ r / ζ r = (∫ r in c..d, regularPart φ ζ ζ' r₀ r) +
      residue φ ζ' r₀ * ((Real.log |ζ d| - Real.log |ζ c| : ℝ) : ℂ) := by
  have hu : uIcc c d = Icc c d := uIcc_of_le hcd
  have hz : ∀ r ∈ Icc c d, ζ r ≠ 0 := fun r hr h1 => h0 (h.unique r (hsub hr) h1 ▸ hr)
  have c1 : ContinuousOn (fun r => ζ' r / ζ r) (Icc c d) :=
    (h.cont.mono hsub).div (h.continuousOn.mono hsub) hz
  have i0 : IntervalIntegrable (fun r => ζ' r / ζ r) volume c d :=
    ContinuousOn.intervalIntegrable (by rwa [hu])
  have h1 : ∫ r in c..d, ζ' r / ζ r = Real.log |ζ d| - Real.log |ζ c| := by
    simp only [Real.log_abs]
    exact integral_eq_sub_of_hasDerivAt (f := fun r => Real.log (ζ r)) (fun r hr => by
      rw [hu] at hr
      exact (h.deriv r (hsub hr)).log (hz r hr)) i0
  have i1 : IntervalIntegrable (regularPart φ ζ ζ' r₀) volume c d :=
    ContinuousOn.intervalIntegrable (by
      rw [hu]; exact (h.continuousOn_regularPart hφ hφ').mono hsub)
  have i2 : IntervalIntegrable (fun r => ((ζ' r / ζ r : ℝ) : ℂ)) volume c d :=
    ContinuousOn.intervalIntegrable (by
      rw [hu]; exact continuous_ofReal.comp_continuousOn c1)
  rw [← h1, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← integral_add i1 (i2.const_mul _)]
  refine integral_congr fun r hr => ?_
  rw [hu] at hr
  have h2 := h.decomp (φ := φ) (hsub hr)
  have h3 : (ζ r : ℂ) ≠ 0 := by exact_mod_cast hz r hr
  show φ r / _ = _
  conv_lhs => rw [h2]
  push_cast
  field_simp

/-- **Principal value.** The integrals without the symmetric interval `(r₀ - η, r₀ + η)` converge to
`principalValue`. -/
theorem tendsto_principalValue (hφ : ContinuousOn φ (Icc a b)) (hφ' : DifferentiableAt ℝ φ r₀) :
    Tendsto (fun η : ℝ => (∫ r in a..(r₀ - η), φ r / ζ r) + ∫ r in (r₀ + η)..b, φ r / ζ r)
      (𝓝[>] 0) (𝓝 (principalValue φ ζ ζ' r₀ a b)) := by
  have hc := h.continuousOn_regularPart hφ hφ'
  have hu : uIcc a b = Icc a b := uIcc_of_le h.lt.le
  have hn : Icc a b ∈ 𝓝 r₀ := Icc_mem_nhds h.mem.1 h.mem.2
  have hi : IntervalIntegrable (regularPart φ ζ ζ' r₀) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [hu])
  have hP : ContinuousAt (fun x => ∫ r in a..x, regularPart φ ζ ζ' r₀ r) r₀ := by
    refine (intervalIntegral.continuousOn_primitive_interval ?_).continuousAt (by rwa [hu])
    rw [hu]; exact hc.integrableOn_compact isCompact_Icc
  have hD : ContinuousAt (fun r => Real.log |dslope ζ r₀ r|) r₀ :=
    ((continuousAt_dslope_same.2 (h.deriv r₀ h.memIcc).differentiableAt).abs).log
      (abs_ne_zero.2 (h.dslope_ne h.memIcc))
  have t1 : Tendsto (fun η : ℝ => r₀ - η) (𝓝[>] 0) (𝓝 r₀) := by
    have : Continuous fun η : ℝ => r₀ - η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun η : ℝ => r₀ + η) (𝓝[>] 0) (𝓝 r₀) := by
    have : Continuous fun η : ℝ => r₀ + η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have l1 := (((hP.tendsto.comp t1).add (tendsto_const_nhds
    (x := ∫ r in a..b, regularPart φ ζ ζ' r₀ r))).sub (hP.tendsto.comp t2)).add
      ((((continuous_ofReal.tendsto _).comp ((hD.tendsto.comp t1).sub (hD.tendsto.comp t2))).add
        (tendsto_const_nhds (x := ((Real.log |ζ b| - Real.log |ζ a| : ℝ) : ℂ)))).const_mul
          (residue φ ζ' r₀))
  have e0 : (∫ r in a..r₀, regularPart φ ζ ζ' r₀ r) + (∫ r in a..b, regularPart φ ζ ζ' r₀ r) -
      (∫ r in a..r₀, regularPart φ ζ ζ' r₀ r) + residue φ ζ' r₀ *
        (((Real.log |dslope ζ r₀ r₀| - Real.log |dslope ζ r₀ r₀| : ℝ) : ℂ) +
          ((Real.log |ζ b| - Real.log |ζ a| : ℝ) : ℂ)) = principalValue φ ζ ζ' r₀ a b := by
    rw [principalValue, sub_self, ofReal_zero, zero_add]; ring
  rw [e0] at l1
  refine l1.congr' ?_
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, a < r₀ - η ∧ r₀ + η < b :=
    (t1.eventually (lt_mem_nhds h.mem.1)).and (t2.eventually (gt_mem_nhds h.mem.2))
  filter_upwards [hsmall, self_mem_nhdsWithin] with η ⟨h1, h2⟩ hη0
  have hη : 0 < η := hη0
  have s1 : Icc a (r₀ - η) ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have s2 : Icc (r₀ + η) b ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
  rw [h.integral_away hφ hφ' h1.le s1 fun hr => by linarith [hr.2],
    h.integral_away hφ hφ' h2.le s2 fun hr => by linarith [hr.1]]
  have i1 : IntervalIntegrable (regularPart φ ζ ζ' r₀) volume a (r₀ + η) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (by linarith)]; exact hc.mono (Icc_subset_Icc_right h2.le))
  have e1 := integral_interval_sub_left hi i1
  have key : ∀ x, x - r₀ = η ∨ x - r₀ = -η → x ∈ Icc a b →
      Real.log |ζ x| = Real.log η + Real.log |dslope ζ r₀ x| := fun x hx hxI => by
    have e2 := sub_smul_dslope ζ r₀ x
    rw [smul_eq_mul, h.zero, sub_zero] at e2
    have e3 : |x - r₀| = η := by
      rcases hx with hx | hx
      · rw [hx, abs_of_pos hη]
      · rw [hx, abs_neg, abs_of_pos hη]
    rw [← e2, abs_mul, e3, Real.log_mul hη.ne' (abs_ne_zero.2 (h.dslope_ne hxI))]
  rw [key (r₀ - η) (Or.inr (by ring)) ⟨h1.le, by linarith⟩,
    key (r₀ + η) (Or.inl (by ring)) ⟨by linarith, h2.le⟩, ← e1]
  simp only [Function.comp_apply]
  push_cast
  ring

end Geomnum
