/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.TorusFourier
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# The cohomological equation over a Diophantine rotation

Let `ω` be a point of the torus `(ℝ/ℤ)^d` with

    |e^{2πi k·ω} - 1| ≥ γ |k|^(-ν)    for all k ∈ ℤ^d, k ≠ 0,    |k| = max_i |k_i|,

and let `g : (ℝ/ℤ)^d → ℝ` be `C^n` with `n > ν + d` and `n`-th derivative bounded by `M`. Then

    u(y + ω) - u(y) = g(y) - ⟨g⟩

has a continuous solution with `|u| ≤ M K / γ`, where
`K = (2π)^(-n) ∑_k |k|^(ν - n)` depends on `d`, `n` and `ν` only
(`Diophantine.exists_solution`). Hence the sums along the rotation stay bounded,

    |∑_{j<N} g(y + jω) - N ⟨g⟩| ≤ 2 M K / γ    for all N and y

(`Diophantine.abs_birkhoffSum_sub_le`).

Proof: `û(k) = ĝ(k) / (e^{2πi k·ω} - 1)`, and the decay of `ĝ` makes the series of `u`
absolutely convergent.
-/

open MeasureTheory Filter Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι]

/-- The Diophantine condition with constant `γ` and exponent `ν` for the rotation by `ω`. -/
structure Diophantine (ω : UnitAddTorus ι) (γ ν : ℝ) : Prop where
  pos : 0 < γ
  le_norm : ∀ k : ι → ℤ, k ≠ 0 → γ * ‖k‖ ^ (-ν) ≤ ‖UnitAddTorus.mFourier k ω - 1‖

/-- `K = (2π)^(-n) ∑_k |k|^(ν - n)`. -/
noncomputable def cohomologicalConst (ι : Type*) [Fintype ι] (n : ℕ) (ν : ℝ) : ℝ :=
  ((2 * Real.pi) ^ n)⁻¹ * ∑' k : ι → ℤ, ‖k‖ ^ (ν - n)

lemma cohomologicalConst_nonneg (n : ℕ) (ν : ℝ) : 0 ≤ cohomologicalConst ι n ν := by
  unfold cohomologicalConst
  have := Real.pi_pos
  have h : 0 ≤ ∑' k : ι → ℤ, ‖k‖ ^ (ν - n) := tsum_nonneg fun k => by positivity
  positivity

variable [DecidableEq ι] {ω : UnitAddTorus ι} {γ ν : ℝ}

lemma Diophantine.norm_div_le (hω : Diophantine ω γ ν) {n : ℕ}
    {g : UnitAddTorus ι → ℂ} (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M) (k : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g k / (UnitAddTorus.mFourier k ω - 1)‖ ≤
      M / γ * (((2 * Real.pi) ^ n)⁻¹ * ‖k‖ ^ (ν - n)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hγ := hω.pos
  have hpi := Real.pi_pos
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, sub_self, div_zero, norm_zero]
    positivity
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  have h1 := norm_mFourierCoeff_le hg hM hk
  have h2 := hω.le_norm k hk
  have hlow : 0 < γ * ‖k‖ ^ (-ν) := by positivity
  rw [norm_div]
  refine (div_le_div₀ (by positivity) h1 hlow h2).trans (le_of_eq ?_)
  rw [Real.rpow_sub hk0, Real.rpow_neg hk0.le, Real.rpow_natCast, mul_pow]
  have : ‖k‖ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hk0 ν).ne'
  field_simp

/-- **The cohomological equation.** -/
theorem Diophantine.exists_solution (hω : Diophantine ω γ ν) {n : ℕ}
    (hn : ν + Fintype.card ι < n) {g : UnitAddTorus ι → ℝ}
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M) :
    ∃ u : UnitAddTorus ι → ℝ, Continuous u ∧
      (∀ y, u (y + ω) - u y = g y - torusMean g) ∧
      ∀ y, |u y| ≤ M / γ * cohomologicalConst ι n ν := by
  -- pass to complex values
  set gc : UnitAddTorus ι → ℂ := fun y => (g y : ℂ) with hgc
  have hgc' : ContDiff ℝ n fun x : ι → ℝ => gc (toTorus x) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hMc : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => gc (toTorus x)) x‖ ≤ M := fun x => by
    have := LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) Complex.ofRealLI
      (hg.contDiffAt (x := x)) (i := n) le_rfl
    exact this.le.trans (hM x)
  have hgcont : Continuous gc := continuous_of_lift hgc'.continuous
  set c : (ι → ℤ) → ℂ := UnitAddTorus.mFourierCoeff gc
  set a : (ι → ℤ) → ℂ := fun k => c k / (UnitAddTorus.mFourier k ω - 1) with ha
  have hZ : Summable fun k : ι → ℤ => ‖k‖ ^ (ν - n) := summable_norm_int_rpow (by linarith)
  have hab := hω.norm_div_le hgc' hMc
  have hbs : Summable fun k : ι → ℤ => M / γ * (((2 * Real.pi) ^ n)⁻¹ * ‖k‖ ^ (ν - n)) :=
    (hZ.mul_left _).mul_left _
  have has : Summable a := .of_norm_bounded hbs hab
  have hak : ∀ k, k ≠ 0 → a k * (UnitAddTorus.mFourier k ω - 1) = c k := fun k hk => by
    refine div_mul_cancel₀ _ (norm_pos_iff.1 (lt_of_lt_of_le ?_ (hω.le_norm k hk)))
    have := norm_pos_iff.2 hk
    have := hω.pos
    positivity
  have hterm : ∀ (y : UnitAddTorus ι) k, ‖a k * UnitAddTorus.mFourier k y‖ ≤
      M / γ * (((2 * Real.pi) ^ n)⁻¹ * ‖k‖ ^ (ν - n)) := fun y k => by
    rw [norm_mul, norm_mFourier_apply, mul_one]; exact hab k
  have hsy : ∀ y : UnitAddTorus ι, Summable fun k => a k * UnitAddTorus.mFourier k y :=
    fun y => .of_norm_bounded hbs (hterm y)
  set u : UnitAddTorus ι → ℂ := fun y => ∑' k, a k * UnitAddTorus.mFourier k y with hu
  have hucont : Continuous u :=
    continuous_tsum (fun k => continuous_const.mul (UnitAddTorus.mFourier k).continuous) hbs
      fun k y => hterm y k
  -- the coefficients of `g` are summable
  have hcs : Summable c := by
    have h1 : Summable fun k => a k * (UnitAddTorus.mFourier k ω - 1) := by
      refine .of_norm_bounded (hbs.mul_right 2) fun k => ?_
      rw [norm_mul]
      refine mul_le_mul (hab k) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hab k))
      calc _ ≤ ‖UnitAddTorus.mFourier k ω‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_mFourier_apply, norm_one]; norm_num
    have h2 : Summable (Function.update (fun k => a k * (UnitAddTorus.mFourier k ω - 1)) 0 (c 0)) :=
      h1.update 0 (c 0)
    refine h2.congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [Function.update_of_ne hk, hak k hk]
  have hmean : c 0 = ((torusMean g : ℝ) : ℂ) := by
    simp only [c]
    rw [mFourierCoeff_zero, torusMean, torusMean]
    exact integral_ofReal
  have heq : ∀ y, u (y + ω) - u y = gc y - ((torusMean g : ℝ) : ℂ) := by
    intro y
    have h1 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨gc, hgcont⟩) hcs y
    have h2 : HasSum (fun k => a k * UnitAddTorus.mFourier k (y + ω) -
        a k * UnitAddTorus.mFourier k y) (u (y + ω) - u y) :=
      (hsy _).hasSum.sub (hsy _).hasSum
    have h3 : HasSum (fun k : ι → ℤ => if k = 0 then c 0 else 0) (c 0) := hasSum_ite_eq 0 (c 0)
    have h4 := h1.sub h3
    rw [← hmean]
    refine h2.unique (h4.congr_fun ?_)
    intro k
    simp only [smul_eq_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [UnitAddTorus.mFourier_zero, c]
    · rw [ite_eq_right hk, sub_zero, mFourier_add_apply]
      have := hak k hk
      simp only [c] at this ⊢
      rw [show (UnitAddTorus.mFourierCoeff (⇑(⟨gc, hgcont⟩ : C(UnitAddTorus ι, ℂ))) k) =
        UnitAddTorus.mFourierCoeff gc k from rfl, ← this]
      ring
  refine ⟨fun y => (u y).re, Complex.continuous_re.comp hucont, fun y => ?_, fun y => ?_⟩
  · have := congrArg Complex.re (heq y)
    simpa [hgc] using this
  · refine (Complex.abs_re_le_norm _).trans ?_
    refine (tsum_of_norm_bounded hbs.hasSum (hterm y)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, cohomologicalConst]

/-- **Bounded sums along a Diophantine rotation.** -/
theorem Diophantine.abs_birkhoffSum_sub_le (hω : Diophantine ω γ ν) {n : ℕ}
    (hn : ν + Fintype.card ι < n) {g : UnitAddTorus ι → ℝ}
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M) (N : ℕ)
    (y : UnitAddTorus ι) :
    |birkhoffSum (· + ω) g N y - N * torusMean g| ≤ 2 * (M / γ * cohomologicalConst ι n ν) := by
  obtain ⟨u, -, hu, hub⟩ := hω.exists_solution hn hg hM
  have h : birkhoffSum (· + ω) g N y - N * torusMean g = u ((· + ω)^[N] y) - u y := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [birkhoffSum_succ_apply, Function.iterate_succ_apply']
      have := hu ((· + ω)^[N] y)
      push_cast
      linarith
  rw [h]
  calc _ ≤ |u ((· + ω)^[N] y)| + |u y| := abs_sub _ _
    _ ≤ _ := by linarith [hub ((· + ω)^[N] y), hub y]

end Geomnum
