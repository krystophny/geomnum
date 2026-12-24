/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Interpolation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Convergence orders of conforming finite elements

* `Mesh.norm_sub_nedelecPair_le`: for `a` of class `C²` the distance of `(a, curl a)` to its Nédélec
  interpolant in `H(curl)` is at most `K h`.
* `Mesh.lagrangeSpace`: the Lagrange functions with their gradients, a finite-dimensional
  subspace of `H¹`, with zero trace if the boundary values vanish.
* `Mesh.norm_sub_lagrangePair_le`: the same estimate in `H¹` for `u` of class `C²`.
* `poincare_trace`: the Poincaré inequality for functions with zero trace.
* `cea_of_poincare`: Céa's estimate for `∫ ⟨N P u, P w⟩ = ℓ(w)` on spaces with a Poincaré
  inequality.

Together with Céa's estimate the Galerkin error is of order `h` if the solution is of class `C²`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

universe u

namespace Geomnum

section Norm

variable {E F G : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedAddCommGroup G] [InnerProductSpace ℝ F] [InnerProductSpace ℝ G]

/-- Uniform bounds control the norm of a pair in `L² × L²`. -/
theorem norm_pair_sub_le {p q : WithLp 2 (Lp F 2 μ × Lp G 2 μ)} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h1 : ∀ᵐ x ∂μ, ‖p.fst x - q.fst x‖ ≤ A)
    (h2 : ∀ᵐ x ∂μ, ‖p.snd x - q.snd x‖ ≤ B) :
    ‖p - q‖ ≤ Real.sqrt (μ.real univ) * (A + B) := by
  have hμ : (measureUnivNNReal μ : ℝ) = μ.real univ := rfl
  have e1 : ‖(p - q).fst‖ ≤ Real.sqrt (μ.real univ) * A := by
    have := Lp.norm_le_of_ae_bound (f := (p - q).fst) hA (by
      filter_upwards [h1, Lp.coeFn_sub p.fst q.fst] with x hx hx'
      rw [WithLp.sub_fst, hx']; exact hx)
    simpa [Real.sqrt_eq_rpow, hμ] using this
  have e2 : ‖(p - q).snd‖ ≤ Real.sqrt (μ.real univ) * B := by
    have := Lp.norm_le_of_ae_bound (f := (p - q).snd) hB (by
      filter_upwards [h2, Lp.coeFn_sub p.snd q.snd] with x hx hx'
      rw [WithLp.sub_snd, hx']; exact hx)
    simpa [Real.sqrt_eq_rpow, hμ] using this
  have e3 : ‖p - q‖ ≤ ‖(p - q).fst‖ + ‖(p - q).snd‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (p - q).fst, norm_nonneg (p - q).snd]
  linarith

end Norm

section Cea

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {Ω : Set E}

local notation "𝓛" => WithLp 2 (Lp F 2 (μ.restrict Ω) × Lp G 2 (μ.restrict Ω))

/-- **Céa's estimate** for `∫ ⟨N P u, P w⟩ = ℓ(w)` on a space with a Poincaré inequality. The
constant depends only on `N` and the Poincaré constant. -/
theorem cea_of_poincare {N : E → G →L[ℝ] G} {cN : ℝ} (hN : IsElliptic μ Ω N cN) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (V Vh : Submodule ℝ 𝓛), (∀ p ∈ V, ‖p.fst‖ ≤ C * ‖p.snd‖) → Vh ≤ V →
      ∀ (ℓ : 𝓛 →L[ℝ] ℝ), ∀ p ∈ V, ∀ ph ∈ Vh,
      (∀ q ∈ V, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ ∂μ = ℓ q) →
      (∀ q ∈ Vh, ∫ x in Ω, ⟪N x (ph.snd x), q.snd x⟫_ℝ ∂μ = ℓ q) →
      ∀ v ∈ Vh, ‖p - ph‖ ≤ K * ‖p - v‖ := by
  set A := coefOp N hN.bounded
  refine ⟨(|C| + 1) * (‖A‖ / cN), by have := hN.pos; positivity,
    fun V Vh hV hle ℓ p hp ph hph h1 h2 v hv => ?_⟩
  simp only [← inner_coefOp hN.bounded] at h1 h2
  have hsnd : ∀ q : 𝓛, ‖q.snd‖ ≤ ‖q‖ := fun q => by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖q.fst‖]
  have horth : ⟪A (p - ph).snd, (v - ph).snd⟫_ℝ = 0 := by
    have hm := Vh.sub_mem hv hph
    rw [WithLp.sub_snd p, map_sub, inner_sub_left, h1 _ (hle hm), h2 _ hm, sub_self]
  have h3 : cN * ‖(p - ph).snd‖ ^ 2 ≤ ‖A‖ * ‖(p - ph).snd‖ * ‖p - v‖ := by
    calc cN * ‖(p - ph).snd‖ ^ 2 ≤ ⟪A (p - ph).snd, (p - ph).snd⟫_ℝ := hN.coercive _
      _ = ⟪A (p - ph).snd, (p - v).snd⟫_ℝ + ⟪A (p - ph).snd, (v - ph).snd⟫_ℝ := by
        rw [← inner_add_right, ← WithLp.add_snd]; congr 2; abel
      _ ≤ ‖A (p - ph).snd‖ * ‖(p - v).snd‖ := by
        rw [horth, add_zero]; exact real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul (A.le_opNorm _) (hsnd (p - v)) (norm_nonneg _)
        (by positivity)
  have h4 : ‖(p - ph).snd‖ ≤ ‖A‖ / cN * ‖p - v‖ := by
    rcases (norm_nonneg (p - ph).snd).eq_or_lt with h | h
    · rw [← h]; have := hN.pos; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hN.pos]
      refine le_of_mul_le_mul_right ?_ h
      linarith
  have h5 : ‖(p - ph).fst‖ ≤ |C| * ‖(p - ph).snd‖ :=
    (hV _ (V.sub_mem hp (hle hph))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have h6 : ‖p - ph‖ ≤ ‖(p - ph).fst‖ + ‖(p - ph).snd‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (p - ph).fst, norm_nonneg (p - ph).snd]
  calc ‖p - ph‖ ≤ (|C| + 1) * ‖(p - ph).snd‖ := by linarith
    _ ≤ (|C| + 1) * (‖A‖ / cN * ‖p - v‖) := by gcongr
    _ = _ := by ring

end Cea

section PoincareTrace

variable {d : ℕ} {Ω : Set (Fin (d + 1) → ℝ)} {L : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Poincaré inequality** for functions with zero trace, on `Ω` in the slab `|x₀| < L`. -/
theorem poincare_trace (hΩ : MeasurableSet Ω) (hL0 : 0 < L) (hL : ∀ x ∈ Ω, |x 0| < L)
    {p : WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp (Vec (d + 1)) 2 (volume.restrict Ω))}
    (hp : p ∈ graphTrace volume dir gradS Ω) : ‖p.fst‖ ≤ 2 * L * ‖p.snd‖ := by
  set e : Fin (d + 1) → ℝ := dir 0 with he
  set H : ℝ := 2 * L
  -- the function and the derivative along `e`, extended by zero
  set U : (Fin (d + 1) → ℝ) → ℝ := Ω.indicator p.fst
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (Lp.memLp p.fst)
  have hUn : ‖hU.toLp U‖ = ‖p.fst‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  -- the estimate against a test function
  have key : ∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ hφ : MemLp φ 2 volume,
      ⟪hU.toLp U, hφ.toLp φ⟫_ℝ ≤ ‖p.fst‖ * ‖hφ.toLp φ - hU.toLp U‖ +
        H * ‖p.snd‖ * ‖hφ.toLp φ‖ := by
    intro φ h1 h2 hφ
    have hH : 0 ≤ H := by positivity
    have hcont : Continuous fun z : (Fin (d + 1) → ℝ) × ℝ => φ (z.1 - z.2 • e) :=
      h1.continuous.comp (by fun_prop)
    set ψ : (Fin (d + 1) → ℝ) → ℝ := fun x => ∫ s in (0 : ℝ)..H, φ (x - s • e) with hψ
    have hψs : ContDiff ℝ ∞ ψ :=
      ContDiff.parametric_intervalIntegral (n := ⊤)
        (f := fun z : (Fin (d + 1) → ℝ) × ℝ => φ (z.1 - z.2 • e)) (h1.comp (by fun_prop))
    -- the translates of the support stay in a compact set
    set K : Set (Fin (d + 1) → ℝ) :=
      (fun z : (Fin (d + 1) → ℝ) × ℝ => z.1 + z.2 • e) '' (tsupport φ ×ˢ Icc 0 H)
    have hK : IsCompact K := (h2.isCompact.prod isCompact_Icc).image (by fun_prop)
    have hK0 : ∀ x ∉ K, ∀ s ∈ Icc 0 H, φ (x - s • e) = 0 := fun x hx s hs => by
      by_contra h
      exact hx ⟨(x - s • e, s), ⟨subset_tsupport _ h, hs⟩, by simp⟩
    have hψc : HasCompactSupport ψ := HasCompactSupport.intro hK fun x hx => by
      rw [hψ]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
        (by simp)
      rw [uIcc_of_le hH] at hs
      exact hK0 x hx s hs
    have hder : ∀ x, fderiv ℝ ψ x e = φ x - φ (x - H • e) := fun x => by
      have hg : Continuous fun s : ℝ => φ (x - s • e) := h1.continuous.comp (by fun_prop)
      have h3 : HasDerivAt (fun τ : ℝ => ψ (x + τ • e)) (fderiv ℝ ψ x e) 0 := by
        have h4 : HasDerivAt (fun τ : ℝ => x + τ • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
        have h5 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • e) := by
          rw [zero_smul, add_zero]; exact (hψs.differentiable (by simp) x).hasFDerivAt
        exact h5.comp_hasDerivAt 0 h4
      have h6 : (fun τ : ℝ => ψ (x + τ • e)) = fun τ : ℝ =>
          (∫ s in (0 : ℝ)..(H - τ), φ (x - s • e)) - ∫ s in (0 : ℝ)..(0 - τ), φ (x - s • e) := by
        funext τ
        have := intervalIntegral.integral_comp_sub_right (a := 0) (b := H)
          (fun s : ℝ => φ (x - s • e)) τ
        rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _), ← this]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show φ _ = φ _
        congr 1; module
      have h7 : ∀ b : ℝ, HasDerivAt (fun τ : ℝ => ∫ s in (0 : ℝ)..(b - τ), φ (x - s • e))
          (φ (x - b • e) * -1) 0 := fun b => by
        have h8 := (hg.integral_hasStrictDerivAt 0 (b - 0)).hasDerivAt
        rw [sub_zero] at h8
        have h9 : HasDerivAt (fun τ : ℝ => b - τ) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub b
        exact HasDerivAt.comp (h₂ := fun u : ℝ => ∫ s in (0 : ℝ)..u, φ (x - s • e)) 0
          (by simpa using h8) h9
      rw [h6] at h3
      rw [h3.unique (HasDerivAt.sub (h7 H) (h7 0))]
      simp; ring
    -- weak formulation, component along `e`
    have hw := congrArg (fun v : Vec (d + 1) => v 0) (mem_graphTrace.1 hp ψ hψs hψc)
    have hψt : IsTest univ ψ := ⟨hψs, hψc, subset_univ _⟩
    have i1 : Integrable (fun x => ψ x • p.snd x) (volume.restrict Ω) :=
      memLp_one_iff_integrable.1 (MemLp.smul (r := 1) (hψt.memLp_restrict 2) (Lp.memLp p.snd))
    have hproj : ∀ {f : (Fin (d + 1) → ℝ) → Vec (d + 1)}, Integrable f (volume.restrict Ω) →
        (∫ x in Ω, f x) 0 = ∫ x in Ω, f x 0 := fun hf =>
      ((EuclideanSpace.proj (𝕜 := ℝ) 0 : Vec (d + 1) →L[ℝ] ℝ).integral_comp_comm hf).symm
    have hw' : ∫ x in Ω, ψ x * p.snd x 0 = -∫ x in Ω, (φ x - φ (x - H • e)) * p.fst x := by
      have e1 : (∫ x in Ω, ψ x • p.snd x) 0 = ∫ x in Ω, ψ x * p.snd x 0 := by
        rw [hproj i1]; rfl
      rw [← e1]
      refine hw.trans ?_
      have e2 : ∀ I : Fin (d + 1) → ℝ, (-∑ k, gradS k (I k) : Vec (d + 1)) 0 = -I 0 := fun I => by
        rw [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single 0]
        · simp [gradS]
        · intro b _ hb
          simp [gradS, Ne.symm hb]
        · simp
      rw [e2 fun k => ∫ x in Ω, fderiv ℝ ψ x (dir k) • p.fst x]
      simp only [← he, hder, smul_eq_mul]
    have mφ : MemLp φ 2 (volume.restrict Ω) := hφ.restrict Ω
    have mφH : MemLp (fun x => φ (x - H • e)) 2 volume :=
      hφ.comp_measurePreserving (measurePreserving_sub_right volume (H • e))
    have i2 : Integrable (fun x => φ x * p.fst x) (volume.restrict Ω) :=
      mφ.integrable_mul (Lp.memLp p.fst)
    have i3 : Integrable (fun x => φ (x - H • e) * p.fst x) (volume.restrict Ω) :=
      (mφH.restrict Ω).integrable_mul (Lp.memLp p.fst)
    have e0 : ⟪hU.toLp U, hφ.toLp φ⟫_ℝ = ∫ x in Ω, φ x * p.fst x := by
      rw [L2.inner_def, ← integral_indicator hΩ]
      refine integral_congr_ae ?_
      filter_upwards [hU.coeFn_toLp, hφ.coeFn_toLp] with x hx hx'
      rw [hx, hx']
      by_cases h : x ∈ Ω <;> simp [U, h]
    -- the translate of `φ` is small on `Ω`, because `Ω` and its translate are disjoint
    have t1 : ∫ x in Ω, φ (x - H • e) * p.fst x ≤ ‖p.fst‖ * ‖hφ.toLp φ - hU.toLp U‖ := by
      have mD : MemLp (fun x => φ x - U x) 2 volume := hφ.sub hU
      have mDH : MemLp (fun x => φ (x - H • e) - U (x - H • e)) 2 volume :=
        mD.comp_measurePreserving (measurePreserving_sub_right volume (H • e))
      have e3 : ∫ x in Ω, φ (x - H • e) * p.fst x = ⟪hU.toLp U, mDH.toLp _⟫_ℝ := by
        rw [L2.inner_def, ← integral_indicator hΩ]
        refine integral_congr_ae ?_
        filter_upwards [hU.coeFn_toLp, mDH.coeFn_toLp] with x hx hx'
        rw [hx, hx']
        by_cases h : x ∈ Ω
        · have h3 : x - H • e ∉ Ω := fun h' => by
            have a1 := abs_lt.1 (hL x h)
            have a2 := abs_lt.1 (hL _ h')
            simp [he, dir, H] at a2
            linarith
          simp [U, h, h3]
        · simp [U, h]
      have e4 : ‖mDH.toLp _‖ = ‖hφ.toLp φ - hU.toLp U‖ := by
        rw [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp]
        congr 1
        exact eLpNorm_comp_measurePreserving mD.aestronglyMeasurable
          (measurePreserving_sub_right volume (H • e))
      rw [e3, ← hUn, ← e4]
      exact real_inner_le_norm _ _
    -- the average of the translates
    have mg : MemLp (fun x => p.snd x 0) 2 (volume.restrict Ω) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : Vec (d + 1) →L[ℝ] ℝ).comp_memLp' (Lp.memLp p.snd)
    have hgn : ‖mg.toLp _‖ ≤ ‖p.snd‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [mg.coeFn_toLp] with x hx
      rw [hx]; exact PiLp.norm_apply_le _ 0
    have t2 : -∫ x in Ω, ψ x * p.snd x 0 ≤ H * ‖p.snd‖ * ‖hφ.toLp φ‖ := by
      obtain ⟨B, hB⟩ := h1.continuous.bounded_above_of_compact_support h2
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      have hIoc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) H)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hint : Integrable (Function.uncurry fun (x : Fin (d + 1) → ℝ) (s : ℝ) =>
          φ (x - s • e) * p.snd x 0)
          ((volume.restrict Ω).prod (volume.restrict (Ioc (0 : ℝ) H))) := by
        have hKi : Integrable (K.indicator fun x => B * ‖p.snd x 0‖) (volume.restrict Ω) := by
          have mK : MemLp (K.indicator fun _ => B) 2 (volume.restrict Ω) :=
            (memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet B (Or.inr hK.measure_lt_top.ne)).restrict Ω
          refine (mK.integrable_mul mg.norm).congr (Eventually.of_forall fun x => ?_)
          by_cases h : x ∈ K <;> simp [h]
        refine Integrable.mono' (hKi.comp_fst (volume.restrict (Ioc (0 : ℝ) H))) ?_ ?_
        · exact hcont.aestronglyMeasurable.mul mg.aestronglyMeasurable.comp_fst
        · have hs : ∀ᵐ z ∂(volume.restrict Ω).prod (volume.restrict (Ioc (0 : ℝ) H)),
              z.2 ∈ Ioc (0 : ℝ) H :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
          filter_upwards [hs] with z hz
          by_cases h : z.1 ∈ K
          · simp only [Function.uncurry, indicator_of_mem h, norm_mul]
            exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
          · simp only [Function.uncurry, indicator_of_notMem h,
              hK0 z.1 h z.2 ⟨hz.1.le, hz.2⟩, zero_mul, norm_zero, le_refl]
      have e5 : ∫ x in Ω, ψ x * p.snd x 0 =
          ∫ s in Ioc (0 : ℝ) H, ∫ x in Ω, φ (x - s • e) * p.snd x 0 := by
        rw [← integral_integral_swap hint]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hψ]
        rw [intervalIntegral.integral_of_le hH, integral_mul_const]
      have e6 : ∀ s : ℝ, ‖∫ x in Ω, φ (x - s • e) * p.snd x 0‖ ≤ ‖p.snd‖ * ‖hφ.toLp φ‖ := by
        intro s
        have ms : MemLp (fun x => φ (x - s • e)) 2 volume :=
          hφ.comp_measurePreserving (measurePreserving_sub_right volume (s • e))
        have e7 : ∫ x in Ω, φ (x - s • e) * p.snd x 0 =
            ⟪mg.toLp _, (ms.restrict Ω).toLp _⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [mg.coeFn_toLp, (ms.restrict Ω).coeFn_toLp] with x hx hx'
          rw [hx, hx']; simp
        have e8 : ‖(ms.restrict Ω).toLp _‖ ≤ ‖hφ.toLp φ‖ := by
          rw [Lp.norm_toLp, Lp.norm_toLp]
          refine ENNReal.toReal_mono hφ.eLpNorm_lt_top.ne ?_
          refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
          exact eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable
            (measurePreserving_sub_right volume (s • e))
        rw [e7]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgn e8 (norm_nonneg _) (norm_nonneg _))
      have e9 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) H)
        measure_Ioc_lt_top fun s _ => e6 s
      rw [← e5, Real.volume_real_Ioc_of_le hH, sub_zero] at e9
      have := neg_le_of_abs_le e9
      linarith
    have e10 : ∫ x in Ω, (φ x - φ (x - H • e)) * p.fst x =
        (∫ x in Ω, φ x * p.fst x) - ∫ x in Ω, φ (x - H • e) * p.fst x := by
      simp only [sub_mul]
      exact integral_sub i2 i3
    rw [e0]
    linarith
  have hcl : ∀ w : Lp ℝ 2 (volume : Measure (Fin (d + 1) → ℝ)),
      ⟪hU.toLp U, w⟫_ℝ ≤ ‖p.fst‖ * ‖w - hU.toLp U‖ + H * ‖p.snd‖ * ‖w‖ := by
    intro w
    have hc : IsClosed {w : Lp ℝ 2 (volume : Measure (Fin (d + 1) → ℝ)) |
        ⟪hU.toLp U, w⟫_ℝ ≤ ‖p.fst‖ * ‖w - hU.toLp U‖ + H * ‖p.snd‖ * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hd := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (p := 2)
      (μ := (volume : Measure (Fin (d + 1) → ℝ))) (by simp)
    refine hc.closure_subset_iff.2 ?_ (hd w)
    rintro v ⟨g, hg, hgc, hgs⟩
    have hgm : MemLp g 2 volume := hgs.continuous.memLp_of_hasCompactSupport hgc
    have : v = hgm.toLp g := Lp.ext (hg.trans hgm.coeFn_toLp.symm)
    rw [this]
    exact key g hgs hgc hgm
  have h1 := hcl (hU.toLp U)
  rw [real_inner_self_eq_norm_sq, sub_self, norm_zero, mul_zero, zero_add, hUn] at h1
  rcases (norm_nonneg p.fst).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h

end PoincareTrace

namespace Mesh

variable {ι : Type*} [Fintype ι] {Ω : Set Plane} (m : Mesh ι Ω)

local notation "𝓗" => WithLp 2 (Lp ℝ 2 (volume.restrict Ω) × Lp (Vec 2) 2 (volume.restrict Ω))

/-! ### The Lagrange space as a finite-dimensional subspace of `H¹` -/

theorem lagrange_memLp (w : ι × Fin 3 → ℝ) :
    MemLp (m.glue fun t => lagrange (m.vert t) fun i => w (t, i)) 2 (volume.restrict Ω) :=
  m.glue_memLp (fun _ => (contDiff_lagrange (n := 0) _ _).continuous.continuousOn) 2

/-- The function with vertex values `w` on every triangle, and its gradient. -/
noncomputable def lagrangePair (w : ι × Fin 3 → ℝ) : 𝓗 :=
  WithLp.toLp 2 ((m.lagrange_memLp w).toLp _,
    (m.nedelec_memLp (fun h => w (h.1, h.2 + 1) - w h) 2).toLp _)

theorem lagrange_add (p : Fin 3 → Plane) (v v' : Fin 3 → ℝ) (x : Plane) :
    lagrange p (fun i => v i + v' i) x = lagrange p v x + lagrange p v' x := by
  simp [lagrange, add_mul, Finset.sum_add_distrib]

theorem lagrange_smul (p : Fin 3 → Plane) (r : ℝ) (v : Fin 3 → ℝ) (x : Plane) :
    lagrange p (fun i => r * v i) x = r * lagrange p v x := by
  simp [lagrange, mul_assoc, Finset.mul_sum]

/-- `w ↦ (u, grad u)` as a linear map. -/
noncomputable def lagrangeMap : (ι × Fin 3 → ℝ) →ₗ[ℝ] 𝓗 where
  toFun := m.lagrangePair
  map_add' w w' := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · refine (MemLp.toLp_congr (m.lagrange_memLp (w + w'))
        ((m.lagrange_memLp w).add (m.lagrange_memLp w')) ?_).trans
        (MemLp.toLp_add (m.lagrange_memLp w) (m.lagrange_memLp w'))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [m.glue_ae (fun t => lagrange (m.vert t) fun i => (w + w') (t, i)) t,
        m.glue_ae (fun t => lagrange (m.vert t) fun i => w (t, i)) t,
        m.glue_ae (fun t => lagrange (m.vert t) fun i => w' (t, i)) t] with x h1 h2 h3
      rw [Pi.add_apply, h1, h2, h3]
      exact lagrange_add _ _ _ _
    · have e : (fun h : ι × Fin 3 => (w + w') (h.1, h.2 + 1) - (w + w') h) =
          (fun h => w (h.1, h.2 + 1) - w h) + fun h => w' (h.1, h.2 + 1) - w' h := by
        funext h; simp only [Pi.add_apply]; ring
      have := congrArg WithLp.fst (m.nedelecMap.map_add (fun h => w (h.1, h.2 + 1) - w h)
        fun h => w' (h.1, h.2 + 1) - w' h)
      rw [← e] at this
      exact this
  map_smul' r w := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · refine (MemLp.toLp_congr (m.lagrange_memLp (r • w))
        ((m.lagrange_memLp w).const_smul r) ?_).trans
        (MemLp.toLp_const_smul r (m.lagrange_memLp w))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [m.glue_ae (fun t => lagrange (m.vert t) fun i => (r • w) (t, i)) t,
        m.glue_ae (fun t => lagrange (m.vert t) fun i => w (t, i)) t] with x h1 h2
      rw [Pi.smul_apply, h1, h2]
      exact lagrange_smul _ _ _ _
    · have e : (fun h : ι × Fin 3 => (r • w) (h.1, h.2 + 1) - (r • w) h) =
          r • fun h => w (h.1, h.2 + 1) - w h := by
        funext h; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have := congrArg WithLp.fst (m.nedelecMap.map_smul r fun h => w (h.1, h.2 + 1) - w h)
      rw [← e] at this
      exact this

/-- Values on the triangles that come from one function on the vertices, optionally zero at the
ends of the boundary edges. -/
def nodal (zeroBoundary : Prop) : Submodule ℝ (ι × Fin 3 → ℝ) where
  carrier := {w | ∃ v : Plane → ℝ, (∀ h, w h = v (m.start h)) ∧
    (zeroBoundary → ∀ h, m.twin h = h → v (m.start h) = 0 ∧ v (m.stop h) = 0)}
  add_mem' := by
    rintro _ _ ⟨v, h1, h2⟩ ⟨v', h1', h2'⟩
    refine ⟨v + v', fun h => by simp [h1, h1'], fun hz h hh => ?_⟩
    simp [h2 hz h hh, h2' hz h hh]
  zero_mem' := ⟨0, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  smul_mem' := by
    rintro r _ ⟨v, h1, h2⟩
    refine ⟨r • v, fun h => by simp [h1], fun hz h hh => ?_⟩
    simp [h2 hz h hh]

/-- The lowest-order Lagrange space with its gradients. For `zeroBoundary` the functions vanish on
the boundary. -/
noncomputable def lagrangeSpace (zeroBoundary : Prop) : Submodule ℝ 𝓗 :=
  (m.nodal zeroBoundary).map m.lagrangeMap

instance (b : Prop) : FiniteDimensional ℝ (m.lagrangeSpace b) := by
  unfold lagrangeSpace; infer_instance

/-- The Lagrange space is a subspace of `H¹`. -/
theorem lagrangeSpace_le_graph (b : Prop) : m.lagrangeSpace b ≤ graph volume dir gradS Ω := by
  rintro _ ⟨w, ⟨v, h1, -⟩, rfl⟩
  obtain rfl : w = fun h => v (m.start h) := funext h1
  have a1 : (m.lagrangePair fun h => v (m.start h)).fst =ᵐ[volume.restrict Ω]
      m.glue fun t => lagrange (m.vert t) fun i => v (m.vert t i) :=
    (m.lagrange_memLp fun h => v (m.start h)).coeFn_toLp
  have a2 : (m.lagrangePair fun h => v (m.start h)).snd =ᵐ[volume.restrict Ω]
      m.glue fun t => nedelec (m.vert t) fun i => m.diff v (t, i) :=
    (m.nedelec_memLp (m.diff v) 2).coeFn_toLp
  exact mem_graph.2 ((m.lagrange_isWeak v).congr a1.symm a2.symm)

/-- With zero boundary values it is a subspace of `H¹` with zero trace. -/
theorem lagrangeSpace_le_graphTrace : m.lagrangeSpace True ≤ graphTrace volume dir gradS Ω := by
  rintro _ ⟨w, ⟨v, h1, h0⟩, rfl⟩
  obtain rfl : w = fun h => v (m.start h) := funext h1
  refine mem_graphTrace.2 fun φ h2 h3 => ?_
  have hval : ∀ h s, lagrange (m.vert h.1) (fun i => v (m.vert h.1 i)) (m.pt h s) =
      (1 - s) * v (m.start h) + s * v (m.stop h) := fun h s =>
    lagrange_edge (m.pos h.1).ne' _ h.2 s
  have h := m.glue_green gradS (u := fun t => lagrange (m.vert t) fun i => v (m.vert t i))
    (fun t x _ => (contDiff_lagrange _ _).contDiffAt) (fun h hh s _ => by
      congr 1
      rw [hval, m.pt_twin hh, hval, m.start_twin hh, m.stop_twin hh]
      ring) h2 h3 fun h hh s _ => by
        rw [hval, (h0 trivial h hh).1, (h0 trivial h hh).2]
        simp [trace]
  have e : (fun t => classical dir gradS (lagrange (m.vert t) fun i => v (m.vert t i))) =
      fun t => nedelec (m.vert t) fun i => m.diff v (t, i) := by
    funext t x
    exact grad_lagrange (m.pos t).ne' _ x
  rw [e] at h
  have a1 := (m.lagrange_memLp fun h => v (m.start h)).coeFn_toLp
  have a2 := (m.nedelec_memLp (m.diff v) 2).coeFn_toLp
  refine (integral_congr_ae (a2.mono fun x hx => congrArg (φ x • ·) hx)).trans (h.trans ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  exact integral_congr_ae (a1.mono fun x hx => (congrArg (fderiv ℝ φ x (dir k) • ·) hx).symm)

section Order

variable {U : Set Plane}

/-- **First-order approximation in `H(curl)`.** Let `p = (a, curl a)` with `a` of class `C²` on a
neighbourhood of `closure Ω`. On every mesh with shape constant `σ` and edges of length at most
`h`, the Nédélec interpolant is at distance at most `K h` from `p`. -/
theorem norm_sub_nedelecPair_le (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {a : Plane → Vec 2} (ha : ContDiffOn ℝ 2 a U) {σ : ℝ} (hσ : 0 ≤ σ)
    {p : WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω))}
    (h1 : p.fst =ᵐ[volume.restrict Ω] a)
    (h2 : p.snd =ᵐ[volume.restrict Ω] classical dir curl2S a) :
    ∃ K, 0 ≤ K ∧ ∀ {ι : Type u} [Fintype ι] (m : Mesh ι Ω) (h : ℝ), 0 ≤ h → m.IsRegular σ h →
      ‖p - m.nedelecPair (m.circ a)‖ ≤ K * h := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := nedelec_interp hb hU hΩU ha hσ
  refine ⟨Real.sqrt ((volume.restrict Ω).real univ) * (K + K), by positivity,
    fun m h hh hm => ?_⟩
  have hKh : 0 ≤ K * h := by positivity
  refine (norm_pair_sub_le hKh hKh ?_ ?_).trans (le_of_eq (by ring))
  · filter_upwards [hK m h hh hm, h1, (m.nedelec_memLp (m.circ a) 2).coeFn_toLp] with x e1 e2 e3
    rw [e2]; refine (le_of_eq ?_).trans e1.1
    congr 2
  · filter_upwards [hK m h hh hm, h2, (m.curl_memLp (m.circ a) 2).coeFn_toLp] with x e1 e2 e3
    rw [e2]; refine (le_of_eq ?_).trans e1.2
    rw [← Real.norm_eq_abs]
    congr 2

/-- The Nédélec interpolant lies in the Nédélec space. It lies in the space with zero boundary
values if the tangential component of `a` vanishes on the boundary edges. -/
theorem nedelecPair_circ_mem (m : Mesh ι Ω) {b : Prop} {a : Plane → Vec 2}
    (h0 : b → ∀ h, m.twin h = h → ∀ s ∈ Icc (0 : ℝ) 1, m.trace curl2S h (a (m.pt h s)) = 0)
    (ha : ∀ t, ContinuousOn a (m.cell t)) :
    m.nedelecPair (m.circ a) ∈ m.nedelecSpace b := by
  refine ⟨m.circ a, ⟨m.isCochain_circ a, fun hb h hh => ?_⟩, rfl⟩
  have hi : ∀ k, IntervalIntegrable
      (fun s : ℝ => a (m.start h + s • (m.stop h - m.start h)) k) volume 0 1 := fun k => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k : Vec 2 →L[ℝ] ℝ).continuous.comp_continuousOn
      ((ha h.1).comp (by fun_prop) fun s hs => m.pt_mem_cell h hs)
  rw [circ, edgeMean, edgeMean, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp)
  rw [uIcc_of_le zero_le_one] at hs
  have := h0 hb h hh s hs
  rw [m.trace_curl2, pt] at this
  show _ * _ + _ * _ = (0 : ℝ)
  linarith

/-- **First-order approximation in `H¹`** by Lagrange functions, for `p = (u, grad u)` with `u` of
class `C²` on a neighbourhood of `closure Ω`. -/
theorem norm_sub_lagrangePair_le (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U) {σ : ℝ} (hσ : 0 ≤ σ)
    {p : 𝓗} (h1 : p.fst =ᵐ[volume.restrict Ω] u)
    (h2 : p.snd =ᵐ[volume.restrict Ω] classical dir gradS u) :
    ∃ K, 0 ≤ K ∧ ∀ {ι : Type u} [Fintype ι] (m : Mesh ι Ω) (h : ℝ), 0 ≤ h → h ≤ 1 →
      m.IsRegular σ h → ‖p - m.lagrangePair fun e => u (m.start e)‖ ≤ K * h := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := lagrange_interp hb hU hΩU hu hσ
  refine ⟨Real.sqrt ((volume.restrict Ω).real univ) * (K + K), by positivity,
    fun m h hh hh1 hm => ?_⟩
  have hKh : 0 ≤ K * h := by positivity
  refine (norm_pair_sub_le hKh hKh ?_ ?_).trans (le_of_eq (by ring))
  · filter_upwards [hK m h hh hm, h1, (m.lagrange_memLp fun e => u (m.start e)).coeFn_toLp]
      with x e1 e2 e3
    have e4 : K * h ^ 2 ≤ K * h := by nlinarith
    rw [e2]; refine (le_of_eq ?_).trans (e1.1.trans e4)
    rw [← Real.norm_eq_abs]
    congr 2
  · filter_upwards [hK m h hh hm, h2, (m.nedelec_memLp (m.diff u) 2).coeFn_toLp] with x e1 e2 e3
    rw [e2]; refine (le_of_eq ?_).trans e1.2
    congr 2

/-- The Lagrange interpolant lies in the Lagrange space, and in the space with zero boundary values
if `u` vanishes at the ends of the boundary edges. -/
theorem lagrangePair_mem (m : Mesh ι Ω) {b : Prop} {u : Plane → ℝ}
    (h0 : b → ∀ h, m.twin h = h → u (m.start h) = 0 ∧ u (m.stop h) = 0) :
    (m.lagrangePair fun e => u (m.start e)) ∈ m.lagrangeSpace b :=
  ⟨_, ⟨u, fun _ => rfl, h0⟩, rfl⟩

end Order

end Mesh

end Geomnum
