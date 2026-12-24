/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Holomorphic extension of real-analytic functions

A real-analytic `f : ℝ^ι → ℝ^κ` extends near every point to a holomorphic function on `ℂ^ι`
(`exists_complex_extension`): the coefficients of the monomials of the power series are kept. A
linear map extends by its matrix (`complexify`).
-/

open Finset Filter Metric Topology

open scoped ENNReal NNReal

namespace Geomnum

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The inclusion `ℝ^ι → ℂ^ι`. -/
noncomputable def toC : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

omit [Fintype ι] in
@[simp] theorem toC_apply (x : ι → ℝ) (i : ι) : toC x i = (x i : ℂ) := rfl

@[simp] theorem norm_toC (x : ι → ℝ) : ‖toC x‖ = ‖x‖ := by
  simp only [Pi.norm_def]
  congr 2
  ext i
  simp

theorem toC_injective : Function.Injective (toC : (ι → ℝ) → ι → ℂ) := fun x y h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_toC, map_sub, h, sub_self, norm_zero]

theorem dist_toC (x y : ι → ℝ) : dist (toC x) (toC y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toC]

theorem toC_mem_ball {x y : ι → ℝ} {r : ℝ} : toC x ∈ ball (toC y) r ↔ x ∈ ball y r := by
  rw [mem_ball, mem_ball, dist_toC]

section Series

variable [DecidableEq ι]

/-- The complex series with the same coefficients. -/
noncomputable def complexSeries (p : FormalMultilinearSeries ℝ (ι → ℝ) (κ → ℝ)) :
    FormalMultilinearSeries ℂ (ι → ℂ) (κ → ℂ) := fun n =>
  ∑ i : Fin n → ι, ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
    fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (i k)).smulRight
      (toC (p n fun k => Pi.single (i k) 1))

omit [Fintype κ] in
theorem complexSeries_apply (p : FormalMultilinearSeries ℝ (ι → ℝ) (κ → ℝ)) (n : ℕ)
    (z : Fin n → ι → ℂ) : complexSeries p n z =
      ∑ i : Fin n → ι, (∏ k, z k (i k)) • toC (p n fun k => Pi.single (i k) 1) := by
  simp [complexSeries, List.prod_ofFn]

omit [Fintype κ] in
theorem complexSeries_real (p : FormalMultilinearSeries ℝ (ι → ℝ) (κ → ℝ)) (n : ℕ) (y : ι → ℝ) :
    complexSeries p n (fun _ => toC y) = toC (p n fun _ => y) := by
  rw [complexSeries_apply]
  have hy : (fun _ : Fin n => y) = fun _ => ∑ j, y j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
    funext _; exact pi_eq_sum_univ' y |>.trans (by simp)
  conv_rhs => rw [hy, ContinuousMultilinearMap.map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, map_smul]
  funext k
  simp

theorem norm_complexSeries_le (p : FormalMultilinearSeries ℝ (ι → ℝ) (κ → ℝ)) (n : ℕ) :
    ‖complexSeries p n‖ ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun z => ?_
  rw [complexSeries_apply]
  calc _ ≤ ∑ _i : Fin n → ι, (∏ k, ‖z k‖) * ‖p n‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_smul, norm_prod, norm_toC]
        gcongr with k
        · exact norm_le_pi_norm (z k) (i k)
        · refine ((p n).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
          exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => by simp [Pi.norm_single]
    _ = _ := by simp; ring

end Series

/-- **Holomorphic extension.** -/
theorem exists_complex_extension {f : (ι → ℝ) → κ → ℝ} {x₀ : ι → ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ R > 0, ∃ F : (ι → ℂ) → κ → ℂ, AnalyticOnNhd ℂ F (ball (toC x₀) R) ∧
      ∀ y ∈ ball x₀ R, F (toC y) = toC (f y) := by
  classical
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr'0' : 0 < r' := by exact_mod_cast hr'0
  obtain ⟨C, hC, hpC⟩ := p.norm_mul_pow_le_of_lt_radius (hr'.trans_le hp.r_le)
  set c : ℝ≥0 := Fintype.card ι + 1 with hc
  have hc0 : 0 < c := by positivity
  set R : ℝ≥0 := r' / c with hR
  have hR0 : 0 < R := div_pos hr'0' hc0
  have hRr : R ≤ r' := by
    rw [hR]; exact div_le_self hr'0'.le (by rw [hc]; exact le_add_of_nonneg_left zero_le)
  set q := complexSeries p with hq
  have hqr : (R : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n => ?_
    have h1 : ((Fintype.card ι : ℝ) ^ n) * (R : ℝ) ^ n ≤ (r' : ℝ) ^ n := by
      rw [← mul_pow]
      gcongr
      rw [hR, NNReal.coe_div, mul_div_assoc', div_le_iff₀ (by exact_mod_cast hc0), mul_comm]
      gcongr
      rw [hc]; push_cast; linarith
    calc ‖q n‖ * (R : ℝ) ^ n ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ * (R : ℝ) ^ n := by
          gcongr; exact norm_complexSeries_le p n
      _ = ‖p n‖ * ((Fintype.card ι : ℝ) ^ n * (R : ℝ) ^ n) := by ring
      _ ≤ ‖p n‖ * (r' : ℝ) ^ n := by gcongr
      _ ≤ C := hpC n
  have hq0 : 0 < q.radius := (ENNReal.coe_pos.2 hR0).trans_le hqr
  have hqs := (q.hasFPowerSeriesOnBall hq0).comp_sub (toC x₀)
  rw [zero_add] at hqs
  have hball : ball (toC x₀) (R : ℝ) ⊆ Metric.eball (toC x₀) q.radius := by
    rw [← Metric.eball_coe]; exact Metric.eball_subset_eball hqr
  refine ⟨R, by exact_mod_cast hR0, fun z => q.sum (z - toC x₀),
    hqs.analyticOnNhd.mono hball, fun y hy => ?_⟩
  have hy' : y - x₀ ∈ Metric.eball (0 : ι → ℝ) r := by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le ?_ (((ENNReal.coe_le_coe.2 hRr).trans hr'.le))
    rw [mem_ball, dist_eq_norm] at hy
    rw [eNorm_eq_nnNorm]; exact_mod_cast hy
  have h1 := toC.hasSum (hp.hasSum hy')
  have h2 : q.sum (toC y - toC x₀) = ∑' n, toC (p n fun _ => y - x₀) := by
    rw [FormalMultilinearSeries.sum]
    exact tsum_congr fun n => by rw [← map_sub, complexSeries_real]
  show q.sum (toC y - toC x₀) = _
  rw [h2]
  simpa using h1.tsum_eq

section Linear

variable [DecidableEq ι]

/-- The complex-linear extension of a real linear map. -/
noncomputable def complexify (T : (ι → ℝ) →L[ℝ] κ → ℝ) : (ι → ℂ) →L[ℂ] κ → ℂ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.toMatrix' (T : (ι → ℝ) →ₗ[ℝ] κ → ℝ)).map Complex.ofReal).mulVecLin)

omit [Fintype κ] in
@[simp] theorem complexify_toC (T : (ι → ℝ) →L[ℝ] κ → ℝ) (v : ι → ℝ) :
    complexify T (toC v) = toC (T v) := by
  have h : T v = (LinearMap.toMatrix' (T : (ι → ℝ) →ₗ[ℝ] κ → ℝ)).mulVec v := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  funext k
  rw [toC_apply, h]
  simp [complexify, Matrix.mulVec, dotProduct]

end Linear

end Geomnum
