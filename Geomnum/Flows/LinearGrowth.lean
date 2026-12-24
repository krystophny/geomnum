/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Scalar ODEs of linear growth on a compact interval

Let `F : ℝ → ℝ → ℝ` be continuous in `t ∈ [a, b]`, Lipschitz in `y` on every bounded
interval uniformly in `t`, and of linear growth, `|F t y| ≤ β |y| + α`. Then

  `y'(t) = F t (y t)`

has exactly one solution on the whole interval `[a, b]` for every value prescribed at `a`
(`exists_solution_of_linearGrowth`, `solution_unique`) or at `b`
(`exists_solution_of_linearGrowth_right`). The solution map `y(a) ↦ y(b)` is a strictly
increasing bijection of `ℝ` (`exists_flow_strictMono_bijective`).

The proof cuts `F` off outside `|y| ≤ M`, where `M` is the Grönwall bound. The cut-off
field is bounded and Lipschitz, so Picard–Lindelöf applies on all of `[a, b]`, and the
solution never reaches the cut-off.
-/

open Set Metric
open scoped NNReal

namespace Geomnum

/-- The hypotheses on the right-hand side: continuous in time, Lipschitz on bounded sets
uniformly in time, and of linear growth. -/
structure LinearGrowth (F : ℝ → ℝ → ℝ) (a b α β : ℝ) : Prop where
  cont : ∀ y, ContinuousOn (fun t => F t y) (Icc a b)
  lip : ∀ M : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (F t) (Icc (-M) M)
  alpha_nonneg : 0 ≤ α
  beta_nonneg : 0 ≤ β
  growth : ∀ t ∈ Icc a b, ∀ y, |F t y| ≤ β * |y| + α

/-- `y` solves `y' = F t y` on `[a, b]`, with one-sided derivatives at the ends. -/
def IsSolution (F : ℝ → ℝ → ℝ) (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt y (F t (y t)) (Icc a b) t

variable {F : ℝ → ℝ → ℝ} {a b α β : ℝ}

theorem IsSolution.continuousOn {y : ℝ → ℝ} (h : IsSolution F a b y) :
    ContinuousOn y (Icc a b) := fun t ht => (h t ht).continuousWithinAt

/-- Two solutions that agree at `a` agree on `[a, b]`. -/
theorem solution_unique (hF : LinearGrowth F a b α β) {y z : ℝ → ℝ} (hy : IsSolution F a b y)
    (hz : IsSolution F a b z) (h0 : y a = z a) : EqOn y z (Icc a b) := by
  obtain ⟨M₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  obtain ⟨M₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨K, hK⟩ := hF.lip (max M₁ M₂)
  have right : ∀ {w : ℝ → ℝ}, IsSolution F a b w → ∀ t ∈ Ico a b,
      HasDerivWithinAt w (F t (w t)) (Ici t) t := fun hw t ht =>
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => Icc (-max M₁ M₂) (max M₁ M₂))
    (fun t ht => hK t (Ico_subset_Icc_self ht)) hy.continuousOn (right hy)
    (fun t ht => abs_le.1 ((h₁ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    hz.continuousOn (right hz)
    (fun t ht => abs_le.1 ((h₂ t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))) h0

/-- Global existence on `[a, b]` with the value prescribed at `a`. -/
theorem exists_solution_of_linearGrowth (hab : a ≤ b) (hF : LinearGrowth F a b α β) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, y a = y₀ ∧ IsSolution F a b y := by
  have hα := hF.alpha_nonneg
  have hβ := hF.beta_nonneg
  set M : ℝ := gronwallBound |y₀| β α (b - a) with hM
  have hmono := gronwallBound_mono (abs_nonneg y₀) hα hβ
  have hM0 : 0 ≤ M := by
    have h := hmono (sub_nonneg.2 hab)
    rw [gronwallBound_x0] at h
    exact (abs_nonneg y₀).trans h
  have hMM : -M ≤ M := by linarith
  -- the cut-off
  set c : ℝ → ℝ := fun y => projIcc (-M) M hMM y with hc
  have hcmem : ∀ y, c y ∈ Icc (-M) M := fun y => (projIcc (-M) M hMM y).2
  have hcabs : ∀ y, |c y| ≤ |y| := fun y => by
    have hl : dist (c y) (c 0) ≤ dist y 0 := by
      have := (LipschitzWith.projIcc hMM).dist_le_mul y 0
      simpa [hc, Subtype.dist_eq] using this
    have h0 : c 0 = 0 := by simp [hc, projIcc_of_mem hMM (show (0 : ℝ) ∈ Icc (-M) M by simp [hM0])]
    simpa [h0, Real.dist_eq] using hl
  obtain ⟨K, hK⟩ := hF.lip M
  set L : ℝ≥0 := ⟨β * M + α, by positivity⟩ with hL
  have hcL : LipschitzWith 1 c := by
    have := (LipschitzWith.subtype_val (Icc (-M) M)).comp (LipschitzWith.projIcc hMM)
    simpa [hc, Function.comp_def] using this
  have hpl : IsPicardLindelof (fun t y => F t (c y)) (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) y₀
      (L * ⟨b - a, sub_nonneg.2 hab⟩) 0 L K :=
    { lipschitzOnWith := fun t ht => by
        have := (hK t ht).comp (hcL.lipschitzOnWith (s := univ)) (fun y _ => hcmem y)
        simpa [Function.comp_def] using this.mono (subset_univ _)
      continuousOn := fun y _ => hF.cont (c y)
      norm_le := fun t ht y _ => by
        have h1 := hF.growth t ht (c y)
        have h2 : |c y| ≤ M := abs_le.2 (hcmem y)
        show |F t (c y)| ≤ β * M + α
        have := mul_le_mul_of_nonneg_left h2 hβ
        linarith
      mul_max_le := by
        have h : max (b - a) (a - a) = b - a := by simp [hab]
        show (L : ℝ) * max (b - a) (a - a) ≤ (L : ℝ) * (b - a) - 0
        rw [h, sub_zero] }
  obtain ⟨y, hy0, hy⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hbound : ∀ t ∈ Icc a b, |y t| ≤ M := fun t ht => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := |y₀|) (K := β) (ε := α) hyc
      (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
      (by simpa using le_of_eq (congrArg abs hy0))
      (fun t ht => by
        have h1 := hF.growth t (Ico_subset_Icc_self ht) (c (y t))
        have := mul_le_mul_of_nonneg_left (hcabs (y t)) hβ
        simp only [Real.norm_eq_abs]
        linarith) t ht
    exact h.trans (hmono (by linarith [ht.2]))
  refine ⟨y, hy0, fun t ht => ?_⟩
  have hcy : c (y t) = y t := by
    simp [hc, projIcc_of_mem hMM (abs_le.1 (hbound t ht))]
  simpa [hcy] using hy t ht

/-- Time reversal `t ↦ a + b - t` of the hypotheses. -/
theorem LinearGrowth.reverse (hF : LinearGrowth F a b α β) :
    LinearGrowth (fun t y => -F (a + b - t) y) a b α β := by
  have hmaps : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun y => ?_, fun M => ?_, hF.alpha_nonneg, hF.beta_nonneg, fun t ht y => ?_⟩
  · exact ((hF.cont y).comp (by fun_prop) hmaps).neg
  · obtain ⟨K, hK⟩ := hF.lip M
    exact ⟨K, fun t ht => (hK _ (hmaps ht)).neg⟩
  · simpa using hF.growth _ (hmaps ht) y

/-- Time reversal of a solution. -/
theorem IsSolution.reverse {y : ℝ → ℝ} (hy : IsSolution F a b y) :
    IsSolution (fun t y => -F (a + b - t) y) a b (fun t => y (a + b - t)) := fun t ht => by
  have hmaps : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := (hy _ (hmaps ht)).scomp t
    (((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt (s := Icc a b)) hmaps
  simpa [Function.comp_def] using h

/-- Global existence on `[a, b]` with the value prescribed at `b`. -/
theorem exists_solution_of_linearGrowth_right (hab : a ≤ b) (hF : LinearGrowth F a b α β)
    (y₁ : ℝ) : ∃ y : ℝ → ℝ, y b = y₁ ∧ IsSolution F a b y := by
  obtain ⟨z, hz0, hz⟩ := exists_solution_of_linearGrowth hab hF.reverse y₁
  refine ⟨fun t => z (a + b - t), by simpa using hz0, ?_⟩
  simpa using hz.reverse

/-- Two solutions that agree at `b` agree on `[a, b]`. -/
theorem solution_unique_right (hF : LinearGrowth F a b α β) {y z : ℝ → ℝ}
    (hy : IsSolution F a b y) (hz : IsSolution F a b z) (h1 : y b = z b) :
    EqOn y z (Icc a b) := fun t ht => by
  have h := solution_unique hF.reverse hy.reverse hz.reverse (by simpa using h1)
    (show a + b - t ∈ Icc a b from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simpa using h

/-- The solution family `φ y₀` with `φ y₀ a = y₀`: for every `t ∈ [a, b]` the map
`y₀ ↦ φ y₀ t` is a strictly increasing bijection of `ℝ`. -/
theorem exists_flow_strictMono_bijective (hab : a ≤ b) (hF : LinearGrowth F a b α β) :
    ∃ φ : ℝ → ℝ → ℝ, (∀ y₀, φ y₀ a = y₀ ∧ IsSolution F a b (φ y₀)) ∧
      ∀ t ∈ Icc a b, StrictMono (fun y₀ => φ y₀ t) ∧ Function.Bijective (fun y₀ => φ y₀ t) := by
  choose φ hφ using exists_solution_of_linearGrowth hab hF
  have hsub : ∀ {t}, t ∈ Icc a b → LinearGrowth F a t α β := fun {t} ht =>
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    ⟨fun y => (hF.cont y).mono hs, fun M => (hF.lip M).imp fun K hK s h => hK s (hs h),
      hF.alpha_nonneg, hF.beta_nonneg, fun s h => hF.growth s (hs h)⟩
  have hres : ∀ {t} (_ : t ∈ Icc a b) {y : ℝ → ℝ}, IsSolution F a b y → IsSolution F a t y :=
    fun {t} ht {y} hy s hs =>
      (hy s (Icc_subset_Icc_right ht.2 hs)).mono (Icc_subset_Icc_right ht.2)
  refine ⟨φ, hφ, fun t ht => ?_⟩
  have hmono : StrictMono (fun y₀ => φ y₀ t) := by
    intro u v huv
    by_contra hle
    have hle : φ v t ≤ φ u t := not_lt.1 hle
    -- the difference changes sign, so the two solutions meet
    have hcont : ContinuousOn (fun s => φ v s - φ u s) (Icc a t) :=
      ((hφ v).2.continuousOn.sub (hφ u).2.continuousOn).mono (Icc_subset_Icc_right ht.2)
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' ht.1 hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hle, by
        simp only [(hφ v).1, (hφ u).1]; linarith⟩)
    have hs' : s ∈ Icc a b := Icc_subset_Icc_right ht.2 hs
    have heq := solution_unique_right (hsub hs') (hres hs' (hφ v).2) (hres hs' (hφ u).2)
      (sub_eq_zero.1 hzero) (left_mem_Icc.2 hs.1)
    rw [(hφ v).1, (hφ u).1] at heq
    exact huv.ne' heq
  refine ⟨hmono, hmono.injective, fun y₁ => ?_⟩
  obtain ⟨z, hz1, hz⟩ := exists_solution_of_linearGrowth_right ht.1 (hsub ht) y₁
  refine ⟨z a, ?_⟩
  have := solution_unique (hsub ht) (hres ht (hφ (z a)).2) hz (hφ (z a)).1
    (right_mem_Icc.2 ht.1)
  simpa [hz1] using this

end Geomnum
