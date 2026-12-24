/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Decay of Fourier coefficients on the torus

A function `g` on the torus `(ℝ/ℤ)^d` is `C^n` if its periodic lift `G(x) = g(x mod 1)` is.
If the `n`-th derivative of `G` is bounded by `M` in the sup norm of `ℝ^d`, then for `k ≠ 0`

    |ĝ(k)| ≤ M (2π |k|)^(-n),    |k| = max_i |k_i|

(`norm_mFourierCoeff_le`). The lattice sum `∑_k |k|^r` converges for `r < -d`
(`summable_norm_int_rpow`).

Proof of the decay: `ĝ(k)` is unchanged when `g` is translated and `k` acts by a phase, so
differentiation of `∫ e^{-2πi k·y} g(y + s e_i) dy` with respect to `s` gives
`(∂_i g)^(k) = 2πi k_i ĝ(k)`. Take `i` with `|k_i| = |k|` and iterate.
-/

open MeasureTheory Filter Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι]

/-- The projection `ℝ^d → (ℝ/ℤ)^d`. -/
def toTorus (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

omit [Fintype ι] in
lemma toTorus_add (x y : ι → ℝ) : toTorus (x + y) = toTorus x + toTorus y := by
  funext i; simp [toTorus]

omit [Fintype ι] in
lemma toTorus_zero : toTorus (0 : ι → ℝ) = 0 := by
  funext i; simp [toTorus]

omit [Fintype ι] in
lemma isOpenQuotientMap_toTorus : IsOpenQuotientMap (toTorus : (ι → ℝ) → UnitAddTorus ι) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

omit [Fintype ι] in
lemma toTorus_surjective : Function.Surjective (toTorus : (ι → ℝ) → UnitAddTorus ι) :=
  isOpenQuotientMap_toTorus.surjective

omit [Fintype ι] in
lemma continuous_toTorus : Continuous (toTorus : (ι → ℝ) → UnitAddTorus ι) :=
  isOpenQuotientMap_toTorus.continuous

omit [Fintype ι] in
/-- A function on the torus is continuous if its lift is. -/
lemma continuous_of_lift {E : Type*} [TopologicalSpace E] {g : UnitAddTorus ι → E}
    (h : Continuous fun x => g (toTorus x)) : Continuous g :=
  isOpenQuotientMap_toTorus.isQuotientMap.continuous_iff.2 h

lemma mFourier_toTorus (k : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier k (toTorus x) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (k i : ℂ) * x i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma mFourier_add_apply (k : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier k (x + y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  obtain ⟨x, rfl⟩ := toTorus_surjective x
  obtain ⟨y, rfl⟩ := toTorus_surjective y
  rw [← toTorus_add, mFourier_toTorus, mFourier_toTorus, mFourier_toTorus, ← Complex.exp_add,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 3
  funext i
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The mean of a function on the torus. -/
noncomputable def torusMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus ι → E) : E :=
  ∫ y, g y ∂(Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))

lemma mFourierCoeff_eq (g : UnitAddTorus ι → ℂ) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff g k =
      torusMean fun y => UnitAddTorus.mFourier (-k) y * g y := rfl

lemma mFourierCoeff_zero (g : UnitAddTorus ι → ℂ) :
    UnitAddTorus.mFourierCoeff g 0 = torusMean g := by
  rw [mFourierCoeff_eq]
  simp [UnitAddTorus.mFourier_zero]

/-- The coefficient of a translate. -/
lemma mFourierCoeff_translate (g : UnitAddTorus ι → ℂ) (k : ι → ℤ) (a : UnitAddTorus ι) :
    (torusMean fun y => UnitAddTorus.mFourier (-k) y * g (y + a)) =
      UnitAddTorus.mFourier k a * UnitAddTorus.mFourierCoeff g k := by
  have h := integral_add_right_eq_self (μ := Measure.pi fun _ : ι =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (fun y => UnitAddTorus.mFourier (-k) (y - a) * g y) a
  simp only [add_sub_cancel_right] at h
  rw [torusMean, h, mFourierCoeff_eq, torusMean, ← integral_const_mul]
  congr 1
  funext y
  rw [sub_eq_add_neg, mFourier_add_apply]
  have : UnitAddTorus.mFourier (-k) (-a) = UnitAddTorus.mFourier k a := by
    simp [UnitAddTorus.mFourier]
  rw [this]
  ring

instance : IsProbabilityMeasure
    (Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := inferInstance

lemma norm_mFourier_apply (k : ι → ℤ) (y : UnitAddTorus ι) :
    ‖UnitAddTorus.mFourier k y‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

lemma norm_mFourierCoeff_le_of_bound {g : UnitAddTorus ι → ℂ} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (k : ι → ℤ) : ‖UnitAddTorus.mFourierCoeff g k‖ ≤ M := by
  rw [mFourierCoeff_eq, torusMean]
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun y => ?_)).trans ?_
  · rw [norm_mul, norm_mFourier_apply, one_mul]; exact hM y
  · simp

variable [DecidableEq ι]

/-- Differentiation in the direction `e_i` multiplies the coefficient by `2πi k_i`. -/
lemma mFourierCoeff_deriv {g g' : UnitAddTorus ι → ℂ} (hg : Continuous g) (hg' : Continuous g')
    (i : ι) (hd : ∀ x : ι → ℝ, HasDerivAt (fun s : ℝ => g (toTorus (x + s • Pi.single i 1)))
      (g' (toTorus x)) 0) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff g' k =
      2 * Real.pi * Complex.I * k i * UnitAddTorus.mFourierCoeff g k := by
  set e : ι → ℝ := Pi.single i 1
  set μ := Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg'.continuousOn
  have hdy : ∀ (y : UnitAddTorus ι) (s : ℝ),
      HasDerivAt (fun s : ℝ => g (y + toTorus (s • e))) (g' (y + toTorus (s • e))) s := by
    intro y s
    obtain ⟨x, rfl⟩ := toTorus_surjective y
    have h0 := hd (x + s • e)
    have h1 : HasDerivAt (fun t : ℝ => t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => g (toTorus (x + s • e + t • e)))
        (g' (toTorus (x + s • e))) (s - s) := by rwa [sub_self]
    have h2 := HasDerivAt.scomp (h := fun t : ℝ => t - s) s h0' h1
    rw [one_smul] at h2
    rw [← toTorus_add]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply]
    rw [← toTorus_add]
    congr 2
    module
  have hmF : Continuous fun y => UnitAddTorus.mFourier (-k) y :=
    (UnitAddTorus.mFourier (-k)).continuous
  have hF : ∀ s : ℝ, Continuous fun y => UnitAddTorus.mFourier (-k) y * g (y + toTorus (s • e)) :=
    fun s => hmF.mul (hg.comp (continuous_id.add continuous_const))
  have hF' : ∀ s : ℝ, Continuous fun y => UnitAddTorus.mFourier (-k) y * g' (y + toTorus (s • e)) :=
    fun s => hmF.mul (hg'.comp (continuous_id.add continuous_const))
  have hint : Integrable (fun y => UnitAddTorus.mFourier (-k) y * g (y + toTorus ((0 : ℝ) • e))) μ :=
    (hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Set.univ)
    (bound := fun _ => C) (x₀ := (0 : ℝ))
    (F := fun s y => UnitAddTorus.mFourier (-k) y * g (y + toTorus (s • e)))
    (F' := fun s y => UnitAddTorus.mFourier (-k) y * g' (y + toTorus (s • e)))
    univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hint
    (hF' 0).aestronglyMeasurable
    (ae_of_all _ fun y s _ => by
      rw [norm_mul, norm_mFourier_apply, one_mul]; exact hC _ (Set.mem_univ _))
    (integrable_const C)
    (ae_of_all _ fun y s _ => (hdy y s).const_mul _)).2
  -- the same function of `s` is a phase times the coefficient
  have hphase : (fun s : ℝ => ∫ y, UnitAddTorus.mFourier (-k) y * g (y + toTorus (s • e)) ∂μ) =
      fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * k i * s) *
        UnitAddTorus.mFourierCoeff g k := by
    funext s
    have := mFourierCoeff_translate g k (toTorus (s • e))
    rw [torusMean] at this
    rw [this, mFourier_toTorus]
    congr 2
    rw [Finset.sum_eq_single i]
    · simp [e]; ring
    · intro j _ hj; simp [e, hj]
    · simp
  rw [hphase] at h1
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * k i * s) *
      UnitAddTorus.mFourierCoeff g k)
      (2 * Real.pi * Complex.I * k i * UnitAddTorus.mFourierCoeff g k) 0 := by
    have a : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * k i * (s : ℂ))
        (2 * Real.pi * Complex.I * k i) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (2 * Real.pi * Complex.I * k i)
    simpa using a.cexp.mul_const (UnitAddTorus.mFourierCoeff g k)
  have h3 := h1.unique h2
  rw [← h3, mFourierCoeff_eq, torusMean]
  congr 1
  funext y
  rw [zero_smul, toTorus_zero, add_zero]

/-- The `n`-th derivative of the lift in the direction `e_i` descends to the torus, and its
coefficients are `(2πi k_i)^n ĝ(k)`. -/
lemma exists_iterated_partial (i : ι) (n : ℕ) {g : UnitAddTorus ι → ℂ}
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) :
    ∃ gn : UnitAddTorus ι → ℂ, Continuous gn ∧
      (∀ x, gn (toTorus x) = iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x
        fun _ => Pi.single i 1) ∧
      ∀ k, UnitAddTorus.mFourierCoeff gn k =
        (2 * Real.pi * Complex.I * k i) ^ n * UnitAddTorus.mFourierCoeff g k := by
  set G : (ι → ℝ) → ℂ := fun x => g (toTorus x) with hG
  set e : ι → ℝ := Pi.single i 1
  induction n with
  | zero =>
    exact ⟨g, continuous_of_lift hg.continuous, fun x => by simp [hG], fun k => by simp⟩
  | succ n ih =>
    obtain ⟨gn, hgn, hx, hk⟩ := ih (hg.of_le (by exact_mod_cast n.le_succ))
    set D : (ι → ℝ) → ℂ := fun x => iteratedFDeriv ℝ (n + 1) G x fun _ => e with hD
    have hDc : Continuous D :=
      (hg.continuous_iteratedFDeriv le_rfl).eval_const _
    -- periodicity of the derivative
    have hper : ∀ x y : ι → ℝ, toTorus x = toTorus y → D x = D y := by
      intro x y hxy
      have hGa : (fun z => G (z + (y - x))) = G := by
        funext z
        simp only [hG]
        rw [toTorus_add]
        have : toTorus (y - x) = 0 := by
          have h := toTorus_add (y - x) x
          rw [sub_add_cancel, hxy] at h
          exact left_eq_add.1 (h.trans (add_comm _ _))
        rw [this, add_zero]
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) (n + 1) (y - x) x
      rw [hGa, add_sub_cancel] at h1
      simp only [hD, h1]
    refine ⟨fun y => D (Function.surjInv toTorus_surjective y), ?_, ?_, ?_⟩
    · refine continuous_of_lift (hDc.congr fun x => ?_)
      exact hper _ _ (Function.surjInv_eq toTorus_surjective _).symm
    · intro x
      exact hper _ _ (Function.surjInv_eq toTorus_surjective _)
    · intro k
      have hcont : Continuous fun y => D (Function.surjInv toTorus_surjective y) :=
        continuous_of_lift (hDc.congr fun x =>
          hper _ _ (Function.surjInv_eq toTorus_surjective _).symm)
      rw [mFourierCoeff_deriv hgn hcont i (fun x => ?_) k, hk k]
      · ring
      · have hd : HasFDerivAt (iteratedFDeriv ℝ n G)
            (fderiv ℝ (iteratedFDeriv ℝ n G) x) x :=
          ((hg.differentiable_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)) x).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
        have hd0 : HasFDerivAt (iteratedFDeriv ℝ n G)
            (fderiv ℝ (iteratedFDeriv ℝ n G) x) (x + (0 : ℝ) • e) := by simpa using hd
        have h1 := hd0.comp_hasDerivAt (0 : ℝ) hl
        have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ι → ℝ) ℂ
          (fun _ => e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        rw [hper _ x (Function.surjInv_eq toTorus_surjective _)]
        simp only [hx]
        have h3 : D x = fderiv ℝ (iteratedFDeriv ℝ n G) x e fun _ => e := by
          simp only [hD, iteratedFDeriv_succ_apply_left]
          rfl
        rw [h3]
        exact h2

/-- **Decay of Fourier coefficients.** -/
theorem norm_mFourierCoeff_le {n : ℕ} {g : UnitAddTorus ι → ℂ}
    (hg : ContDiff ℝ n fun x : ι → ℝ => g (toTorus x)) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ n (fun x : ι → ℝ => g (toTorus x)) x‖ ≤ M) {k : ι → ℤ}
    (hk : k ≠ 0) : ‖UnitAddTorus.mFourierCoeff g k‖ ≤ M / (2 * Real.pi * ‖k‖) ^ n := by
  have : Nonempty ι := by
    by_contra h
    exact hk (funext fun i => absurd ⟨i⟩ h)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖k i‖
  have hki : ‖k‖ = ‖k i‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)
    (norm_le_pi_norm k i)
  obtain ⟨gn, -, hgx, hgk⟩ := exists_iterated_partial i n hg
  have hb : ∀ y, ‖gn y‖ ≤ M := by
    intro y
    obtain ⟨x, rfl⟩ := toTorus_surjective y
    rw [hgx]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa [Pi.norm_single] using hM x
  have h := norm_mFourierCoeff_le_of_bound hb k
  rw [hgk, norm_mul, norm_pow] at h
  have hn : ‖(2 * Real.pi * Complex.I * k i : ℂ)‖ = 2 * Real.pi * ‖k‖ := by
    rw [hki]
    simp [abs_of_pos Real.pi_pos, Int.norm_eq_abs]
  rw [hn] at h
  have hpos : 0 < 2 * Real.pi * ‖k‖ := by
    have := norm_pos_iff.2 hk
    positivity
  rw [le_div_iff₀ (pow_pos hpos n), mul_comm]
  exact h

omit [DecidableEq ι] in
/-- `∑_{k ∈ ℤ^d} |k|^r` converges for `r < -d`. -/
lemma summable_norm_int_rpow {r : ℝ} (hr : r < -(Fintype.card ι : ℝ)) :
    Summable fun k : ι → ℤ => ‖k‖ ^ r := by
  classical
  set L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have hrank : Module.finrank ℤ L = Fintype.card ι := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
  have hs := ZLattice.summable_norm_rpow L r (by rwa [hrank])
  have hmem : ∀ k : ι → ℤ, (fun i => (k i : ℝ)) ∈ L := by
    intro k
    rw [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ]
    intro i
    exact ⟨k i, by simp⟩
  let φ : (ι → ℤ) → L := fun k => ⟨fun i => (k i : ℝ), hmem k⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    funext i
    have := congrFun (congrArg Subtype.val hab) i
    simpa [φ] using this
  have h := hs.comp_injective hφ
  refine h.congr fun k => ?_
  have : ‖φ k‖ = ‖k‖ := by
    simp only [φ, Pi.norm_def]
    congr 1
  simp only [Function.comp_apply, this]

end Geomnum
