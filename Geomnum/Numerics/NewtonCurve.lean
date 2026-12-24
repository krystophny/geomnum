/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A modified energy from the interpolated orbit of a map

Let `Ψ` be a map with iterates `x, Ψ x, Ψ² x, …`. The polynomial curve `newtonCurve Ψ M x`
of degree `M` passes through them at the times `0, 1, …, M` (`newtonCurve_nat`). In Newton's form it
is `γ_x(t) = ∑ j ≤ M, C(t, j) Δʲ(x)` with the forward differences `Δʲ`.

Let `Ψ` be exact symplectic, `½ ω(Ψ y, DΨ(y) v) - ½ ω(y, v) = DS(y) v`. The modified energy is

  `modEnergyAt x = S(x) - ∫₀¹ ½ ω(γ_x, γ_x') dt`,

which for the time-`h` map of a Hamiltonian flow `ẋ = f(x)`, `ω(f, ·) = dH`, and the exact orbit in
place of `γ_x` equals `h H(x)`.

* `modEnergyAt_step`: `modEnergyAt (Ψ x) - modEnergyAt x` is at most
  `½ ‖ω‖ (ε (B + ε) + B ε)` if `R(t) = Ψ(γ_x(t)) - γ_{Ψ x}(t)` satisfies `‖R‖, ‖R'‖ ≤ ε` on
  `[0, 1]` and `B` bounds `γ_{Ψ x}` and its derivative.

The defect `R` vanishes at `t = 0, …, M` (`defect_nat`), so it is small to a high order for a map
near the identity. The construction uses no modified vector field.
-/

open Finset MeasureTheory

namespace Geomnum

/-- The binomial polynomial `C(t, j) = t (t - 1) ⋯ (t - j + 1)/j!`. -/
noncomputable def binom {𝕜 : Type*} [Field 𝕜] (j : ℕ) (t : 𝕜) : 𝕜 :=
  (∏ l ∈ range j, (t - l)) / (j.factorial : 𝕜)

theorem binom_nat {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (j n : ℕ) :
    binom j (n : 𝕜) = (n.choose j : 𝕜) := by
  have hj : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [binom, div_eq_iff hj, ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih (Nat.cast_ne_zero.2 j.factorial_ne_zero), Nat.descFactorial_succ]
    rcases le_or_gt j n with h | h
    · push_cast [Nat.cast_sub h]; ring
    · simp [Nat.descFactorial_of_lt h]

theorem binom_zero {𝕜 : Type*} [Field 𝕜] (t : 𝕜) : binom 0 t = 1 := by simp [binom]

theorem binom_one {𝕜 : Type*} [Field 𝕜] (t : 𝕜) : binom 1 t = t := by simp [binom]

section Curve

variable {E : Type*} [AddCommGroup E]

/-- Forward differences along the orbit: `Δ⁰ x = x`, `Δʲ⁺¹ x = Δʲ(Ψ x) - Δʲ x`. -/
def orbitDiff (Ψ : E → E) : ℕ → E → E
  | 0 => id
  | j + 1 => fun x => orbitDiff Ψ j (Ψ x) - orbitDiff Ψ j x

theorem orbitDiff_apply_map (Ψ : E → E) (j : ℕ) (x : E) :
    orbitDiff Ψ j (Ψ x) = orbitDiff Ψ j x + orbitDiff Ψ (j + 1) x := by
  simp [orbitDiff]

/-- The Newton series over the orbit reproduces the iterates. -/
theorem sum_choose_orbitDiff (Ψ : E → E) (l : ℕ) :
    ∀ x, ∑ j ∈ range (l + 1), l.choose j • orbitDiff Ψ j x = Ψ^[l] x := by
  induction l with
  | zero => intro x; simp [orbitDiff]
  | succ l ih =>
    intro x
    rw [Function.iterate_succ_apply, ← ih (Ψ x)]
    simp only [orbitDiff_apply_map, smul_add, sum_add_distrib]
    rw [sum_range_succ', sum_range_succ (fun j => l.choose j • orbitDiff Ψ (j + 1) x)]
    simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib]
    rw [sum_range_succ, sum_range_succ (fun j => l.choose (j + 1) • orbitDiff Ψ (j + 1) x),
      sum_range_succ' (fun j => l.choose j • orbitDiff Ψ j x)]
    simp
    abel

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Module 𝕜 E]

/-- The polynomial curve through `x, Ψ x, …, Ψᴹ x`. -/
noncomputable def newtonCurve (𝕜 : Type*) [Field 𝕜] [Module 𝕜 E] (Ψ : E → E) (M : ℕ) (x : E)
    (t : 𝕜) : E := ∑ j ∈ range (M + 1), binom j t • orbitDiff Ψ j x

theorem newtonCurve_nat (Ψ : E → E) {M l : ℕ} (hl : l ≤ M) (x : E) :
    newtonCurve 𝕜 Ψ M x (l : 𝕜) = Ψ^[l] x := by
  rw [← sum_choose_orbitDiff Ψ l x, newtonCurve]
  have hsub : range (l + 1) ⊆ range (M + 1) := range_mono (by omega)
  rw [← sum_subset hsub fun j _ hj => ?_]
  · exact sum_congr rfl fun j _ => by rw [binom_nat, Nat.cast_smul_eq_nsmul]
  · rw [binom_nat, Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_smul]

/-- The defect `Ψ(γ_x(t)) - γ_{Ψ x}(t)` vanishes at `t = 0, …, M`. -/
theorem defect_nat (Ψ : E → E) {M l : ℕ} (hl : l ≤ M) (x : E) :
    Ψ (newtonCurve 𝕜 Ψ M x (l : 𝕜)) - newtonCurve 𝕜 Ψ M (Ψ x) (l : 𝕜) = 0 := by
  rw [newtonCurve_nat Ψ hl, newtonCurve_nat Ψ hl, ← Function.iterate_succ_apply' Ψ,
    Function.iterate_succ_apply, sub_self]

end Curve

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_binom {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (binom j : 𝕜 → 𝕜) := by
  unfold binom
  exact (contDiff_prod fun l _ => contDiff_id.sub contDiff_const).div_const _

theorem contDiff_newtonCurve {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (Ψ : F → F) (M : ℕ) (x : F) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (newtonCurve 𝕜 Ψ M x) := by
  unfold newtonCurve
  exact ContDiff.sum fun j _ => (contDiff_binom j).smul contDiff_const

/-- `S(x) - ∫₀¹ ½ ω(γ_x, γ_x') dt`. -/
noncomputable def modEnergyAt (ω : E →L[ℝ] E →L[ℝ] ℝ) (Ψ : E → E) (S : E → ℝ) (M : ℕ) (x : E) : ℝ :=
  S x - ∫ t in (0 : ℝ)..1,
    1 / 2 * ω (newtonCurve ℝ Ψ M x t) (deriv (newtonCurve ℝ Ψ M x) t)

/-- **Near conservation of the modified energy.** -/
theorem modEnergyAt_step {ω : E →L[ℝ] E →L[ℝ] ℝ} {Ψ : E → E} {S : E → ℝ} {S' : E → E →L[ℝ] ℝ}
    {V : Set E} (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V) (hS : ∀ y ∈ V, HasFDerivAt S (S' y) y)
    (hexact : ∀ y ∈ V, ∀ v,
      1 / 2 * ω (Ψ y) (fderiv ℝ Ψ y v) - 1 / 2 * ω y v = S' y v)
    {M : ℕ} (hM : 1 ≤ M) {x : E} (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, newtonCurve ℝ Ψ M x t ∈ V)
    {ε B : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Ψ (newtonCurve ℝ Ψ M x t) - newtonCurve ℝ Ψ M (Ψ x) t‖ ≤ ε)
    (hR' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (fun t => Ψ (newtonCurve ℝ Ψ M x t) - newtonCurve ℝ Ψ M (Ψ x) t) t‖ ≤ ε)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖newtonCurve ℝ Ψ M (Ψ x) t‖ ≤ B)
    (hB' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv (newtonCurve ℝ Ψ M (Ψ x)) t‖ ≤ B) :
    |modEnergyAt ω Ψ S M (Ψ x) - modEnergyAt ω Ψ S M x| ≤
      1 / 2 * ‖ω‖ * (ε * (B + ε) + B * ε) := by
  set γ := newtonCurve ℝ Ψ M x with hγdef
  set η := newtonCurve ℝ Ψ M (Ψ x) with hη
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hR 0 h0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  have cγ : ContDiff ℝ 1 γ := contDiff_newtonCurve Ψ M x
  have cη : ContDiff ℝ 1 η := contDiff_newtonCurve Ψ M (Ψ x)
  have dγ : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (cγ.differentiable one_ne_zero t).hasDerivAt
  have dη : ∀ t, HasDerivAt η (deriv η t) t := fun t =>
    (cη.differentiable one_ne_zero t).hasDerivAt
  -- the image curve `W = Ψ ∘ γ`
  set W' : ℝ → E := fun t => fderiv ℝ Ψ (γ t) (deriv γ t) with hW'
  have dW : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => Ψ (γ t)) (W' t) t := fun t ht =>
    ((hΨ.contDiffAt (hV.mem_nhds (hγ t ht))).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt t (dγ t)
  have u01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have cγ' : Continuous (deriv γ) := cγ.continuous_deriv le_rfl
  have cη' : Continuous (deriv η) := cη.continuous_deriv le_rfl
  have cW' : ContinuousOn W' (Set.Icc 0 1) :=
    ((hΨ.continuousOn_fderiv_of_isOpen hV le_rfl).comp cγ.continuous.continuousOn hγ).clm_apply
      cγ'.continuousOn
  have cW : ContinuousOn (fun t => Ψ (γ t)) (Set.Icc 0 1) :=
    hΨ.continuousOn.comp cγ.continuous.continuousOn hγ
  have cf : ∀ {a c : ℝ → E}, ContinuousOn a (Set.Icc 0 1) → ContinuousOn c (Set.Icc 0 1) →
      IntervalIntegrable (fun t => 1 / 2 * ω (a t) (c t)) volume 0 1 := fun {a c} ha hc => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [u01]
    exact continuousOn_const.mul ((ω.continuous.comp_continuousOn ha).clm_apply hc)
  have iγ := cf cγ.continuous.continuousOn cγ'.continuousOn
  have iη := cf cη.continuous.continuousOn cη'.continuousOn
  have iW := cf cW cW'
  -- exactness along `γ`
  have hγ0 : γ 0 = x := by
    have := newtonCurve_nat (𝕜 := ℝ) Ψ (Nat.zero_le M) x
    simpa using this
  have hγ1 : γ 1 = Ψ x := by
    have := newtonCurve_nat (𝕜 := ℝ) Ψ hM x
    simpa using this
  have hSint : ∫ t in (0 : ℝ)..1, S' (γ t) (deriv γ t) = S (Ψ x) - S x := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => S (γ t)) (S' (γ t) (deriv γ t)) t := fun t ht => by
      rw [u01] at ht
      exact (hS _ (hγ t ht)).comp_hasDerivAt t (dγ t)
    have hint : IntervalIntegrable (fun t => S' (γ t) (deriv γ t)) volume 0 1 := by
      refine (iW.sub iγ).congr fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hexact _ (hγ t (Set.Ioc_subset_Icc_self ht)) _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hγ0, hγ1]
  have hW : ∫ t in (0 : ℝ)..1, 1 / 2 * ω (Ψ (γ t)) (W' t) =
      (∫ t in (0 : ℝ)..1, 1 / 2 * ω (γ t) (deriv γ t)) + (S (Ψ x) - S x) := by
    rw [← hSint, ← sub_eq_iff_eq_add', ← intervalIntegral.integral_sub iW iγ]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [u01] at ht
    exact hexact _ (hγ t ht) _
  have key : modEnergyAt ω Ψ S M (Ψ x) - modEnergyAt ω Ψ S M x =
      ∫ t in (0 : ℝ)..1, (1 / 2 * ω (Ψ (γ t)) (W' t) - 1 / 2 * ω (η t) (deriv η t)) := by
    rw [intervalIntegral.integral_sub iW iη, hW]
    simp only [modEnergyAt, ← hγdef, ← hη]
    ring
  rw [key, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖1 / 2 * ω (Ψ (γ t)) (W' t) - 1 / 2 * ω (η t) (deriv η t)‖ ≤
        1 / 2 * ‖ω‖ * (ε * (B + ε) + B * ε) := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    have hRd : deriv (fun t => Ψ (γ t) - η t) t = W' t - deriv η t :=
      ((dW t ht').fun_sub (dη t)).deriv
    have r1 := hR t ht'
    have r2 := hR' t ht'
    rw [hRd] at r2
    have r3 : ‖W' t‖ ≤ B + ε := by
      calc ‖W' t‖ = ‖deriv η t + (W' t - deriv η t)‖ := by rw [add_sub_cancel]
        _ ≤ B + ε := (norm_add_le _ _).trans (add_le_add (hB' t ht') r2)
    have e : 1 / 2 * ω (Ψ (γ t)) (W' t) - 1 / 2 * ω (η t) (deriv η t) =
        1 / 2 * (ω (Ψ (γ t) - η t) (W' t) + ω (η t) (W' t - deriv η t)) := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; ring
    rw [e, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    gcongr
    calc _ ≤ ‖ω‖ * ‖Ψ (γ t) - η t‖ * ‖W' t‖ + ‖ω‖ * ‖η t‖ * ‖W' t - deriv η t‖ :=
          (norm_add_le _ _).trans (add_le_add (ω.le_opNorm₂ _ _) (ω.le_opNorm₂ _ _))
      _ ≤ ‖ω‖ * ε * (B + ε) + ‖ω‖ * B * ε := by
          gcongr
          exact hB t ht'
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this

end Energy

end Geomnum
