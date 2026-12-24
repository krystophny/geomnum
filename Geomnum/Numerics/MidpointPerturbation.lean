/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ImplicitMidpoint
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Midpoint equations near a singular limit

A family of midpoint equations

  `m + E_ε(m) = z + E_ε(z) + (h/2) (f(m) + G_ε(m))`,  `ε > 0`,                            (1)

has a unique solution in a closed ball for small `ε`, with a step bound that contains the limit field `f`
only, if `E_ε` and `G_ε` vanish for `ε → 0` together with their Lipschitz constants
(`VanishingOn`, `exists_unique_midpoint_perturbed`).

* `VanishingOn.of_contDiffOn`: `G(ε, y) - G(0, y)` vanishes on compact convex sets for a jointly `C¹`
  function `G`.
* `VanishingOn.of_quotient`: so does `(a(b + ε ρ(y)) - a(b))/ε - a'(b) ρ(y)` for a function `a` that is `C¹`
  at `b` and Lipschitz `ρ`.
-/

open Set Metric Filter Topology

namespace Geomnum

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `F_ε → 0` for `ε → 0⁺`, uniformly on `K` and together with the Lipschitz constant on `K`. -/
def VanishingOn (K : Set X) (F : ℝ → X → Y) : Prop :=
  ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ y ∈ K, ‖F ε y‖ ≤ η) ∧
    ∀ y ∈ K, ∀ y' ∈ K, ‖F ε y - F ε y'‖ ≤ η * ‖y - y'‖

namespace VanishingOn

variable {K : Set X}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem add {F G : ℝ → X → Y} (hF : VanishingOn K F) (hG : VanishingOn K G) :
    VanishingOn K fun ε y => F ε y + G ε y := fun η hη => by
  filter_upwards [hF (η / 2) (by positivity), hG (η / 2) (by positivity)] with ε h1 h2
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · linarith [norm_add_le (F ε y) (G ε y), h1.1 y hy, h2.1 y hy]
  · have e : F ε y + G ε y - (F ε y' + G ε y') = (F ε y - F ε y') + (G ε y - G ε y') := by abel
    rw [e]
    linarith [norm_add_le (F ε y - F ε y') (G ε y - G ε y'), h1.2 y hy y' hy', h2.2 y hy y' hy']

omit [NormedSpace ℝ X] in
theorem clm {F : ℝ → X → Y} (hF : VanishingOn K F) (A : Y →L[ℝ] Z) :
    VanishingOn K fun ε y => A (F ε y) := fun η hη => by
  have hA : 0 < ‖A‖ + 1 := by positivity
  filter_upwards [hF (η / (‖A‖ + 1)) (by positivity)] with ε h
  have key : ∀ v : Y, ∀ t : ℝ, 0 ≤ t → ‖v‖ ≤ η / (‖A‖ + 1) * t → ‖A v‖ ≤ η * t := fun v t ht hv => by
    calc ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ (‖A‖ + 1) * (η / (‖A‖ + 1) * t) := by gcongr; linarith
      _ = η * t := by field_simp
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · simpa using key (F ε y) 1 zero_le_one (by simpa using h.1 y hy)
  · rw [← map_sub]; exact key _ _ (norm_nonneg _) (h.2 y hy y' hy')

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem prodMk {F : ℝ → X → Y} {G : ℝ → X → Z} (hF : VanishingOn K F) (hG : VanishingOn K G) :
    VanishingOn K fun ε y => (F ε y, G ε y) := fun η hη => by
  filter_upwards [hF η hη, hG η hη] with ε h1 h2
  exact ⟨fun y hy => max_le (h1.1 y hy) (h2.1 y hy),
    fun y hy y' hy' => max_le (h1.2 y hy y' hy') (h2.2 y hy y' hy')⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem zero : VanishingOn K fun _ _ => (0 : Y) := fun η hη =>
  Eventually.of_forall fun ε => ⟨fun y _ => by simpa using hη.le, fun y _ y' _ => by
    simp only [sub_self, norm_zero]; positivity⟩

/-- **Jointly `C¹` families.** -/
theorem of_contDiffOn (hK : IsCompact K) (hKc : Convex ℝ K) {O : Set (ℝ × X)} (hO : IsOpen O)
    {G : ℝ × X → Y} (hG : ContDiffOn ℝ 1 G O) (hKO : ∀ y ∈ K, ((0 : ℝ), y) ∈ O) :
    VanishingOn K fun ε y => G (ε, y) - G (0, y) := fun η hη => by
  set D : ℝ × X → X →L[ℝ] Y := fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ X)
    with hD
  have hDc : ContinuousOn D O := (hG.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp
    continuousOn_const
  have h0 : Continuous fun p : ℝ × X => ((0 : ℝ), p.2) := by fun_prop
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K, (ε, y) ∈ O ∧ ‖D (ε, y) - D (0, y)‖ < η ∧
      ‖G (ε, y) - G (0, y)‖ < η := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hn : O ∈ 𝓝 ((0 : ℝ), y) := hO.mem_nhds (hKO y hy)
    have c1 := hDc.continuousAt hn
    have c2 := hG.continuousOn.continuousAt hn
    have t1 : Tendsto (fun p : ℝ × X => ‖D p - D (0, p.2)‖) (𝓝 (0, y)) (𝓝 0) := by
      have := (c1.tendsto.sub (ContinuousAt.tendsto (ContinuousAt.comp (g := D)
        (f := fun p : ℝ × X => ((0 : ℝ), p.2)) (x := (0, y)) c1 h0.continuousAt))).norm
      simpa using this
    have t2 : Tendsto (fun p : ℝ × X => ‖G p - G (0, p.2)‖) (𝓝 (0, y)) (𝓝 0) := by
      have := (c2.tendsto.sub (ContinuousAt.tendsto (ContinuousAt.comp (g := G)
        (f := fun p : ℝ × X => ((0 : ℝ), p.2)) (x := (0, y)) c2 h0.continuousAt))).norm
      simpa using this
    filter_upwards [hn, t1.eventually (gt_mem_nhds hη), t2.eventually (gt_mem_nhds hη)]
      with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [nhdsWithin_le_nhds key] with ε hε
  refine ⟨fun y hy => (hε y hy).2.2.le, fun y hy y' hy' => ?_⟩
  have hd : ∀ (t : ℝ) (y : X), (t, y) ∈ O → HasFDerivAt (fun y => G (t, y)) (D (t, y)) y :=
    fun t y hy => ((hG.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right t y)
  exact hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => G (ε, y) - G (0, y)) (f' := fun y => D (ε, y) - D (0, y))
    (fun y hy => (HasFDerivAt.sub (hd ε y (hε y hy).1) (hd 0 y (hKO y hy))).hasFDerivWithinAt)
    (fun y hy => (hε y hy).2.1.le) hy' hy

/-- **Difference quotients.** -/
theorem of_quotient {a : ℝ → ℝ} {a' b : ℝ} (ha : HasStrictDerivAt a a' b) {ρ : X → ℝ} {R C : ℝ}
    (hR : ∀ y ∈ K, |ρ y| ≤ R) (hC : ∀ y ∈ K, ∀ y' ∈ K, |ρ y - ρ y'| ≤ C * ‖y - y'‖) :
    VanishingOn K fun ε y => (a (b + ε * ρ y) - a b) / ε - a' * ρ y := fun η hη => by
  set c : ℝ := η / (|R| + |C| + 1) with hc
  have hc0 : 0 < c := by positivity
  have h1 := ha.hasStrictFDerivAt.isLittleO.def hc0
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h1
  obtain ⟨s, hs, hs'⟩ := h1
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.1 hs
  have hd' : 0 < d / (|R| + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hd'] with ε hε
  have hε0 := hε.1
  have hin : ∀ t, |t| ≤ |R| → b + ε * t ∈ s := fun t ht => hds (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε0]
    calc ε * |t| ≤ ε * (|R| + 1) := by gcongr; linarith
      _ < d := (lt_div_iff₀ (by positivity)).1 hε.2)
  have key : ∀ t t', |t| ≤ |R| → |t'| ≤ |R| →
      |((a (b + ε * t) - a b) / ε - a' * t) - ((a (b + ε * t') - a b) / ε - a' * t')| ≤
        c * |t - t'| := fun t t' ht ht' => by
    have h2 := hs' (b + ε * t) (hin t ht) (b + ε * t') (hin t' ht')
    simp only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    have e1 : b + ε * t - (b + ε * t') = ε * (t - t') := by ring
    rw [e1, abs_mul ε, abs_of_pos hε0] at h2
    have e2 : ((a (b + ε * t) - a b) / ε - a' * t) - ((a (b + ε * t') - a b) / ε - a' * t') =
        (a (b + ε * t) - a (b + ε * t') - ε * (t - t') * a') / ε := by field_simp; ring
    rw [e2, abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
    linarith
  have hR' : ∀ y ∈ K, |ρ y| ≤ |R| := fun y hy => (hR y hy).trans (le_abs_self R)
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · have := key (ρ y) 0 (hR' y hy) (by simp)
    simp only [mul_zero, add_zero, sub_self, zero_div, sub_zero] at this
    calc _ ≤ c * |ρ y| := this
      _ ≤ c * (|R| + |C| + 1) := by gcongr; linarith [hR' y hy, abs_nonneg C]
      _ = η := by rw [hc]; field_simp
  · calc _ ≤ c * |ρ y - ρ y'| := key _ _ (hR' y hy) (hR' y' hy')
      _ ≤ c * ((|R| + |C| + 1) * ‖y - y'‖) := by
        gcongr
        exact (hC y hy y' hy').trans (by gcongr; linarith [le_abs_self C, abs_nonneg R])
      _ = η * ‖y - y'‖ := by rw [hc]; field_simp

end VanishingOn

/-- **Step bound from the limit field.** Let `‖f‖ ≤ M` and let `f` be `L`-Lipschitz on the ball of radius
`r` about `z`, `h M < 2 r` and `h L < 2`. For small `ε > 0` equation (1) has exactly one solution
in the ball. -/
theorem exists_unique_midpoint_perturbed [CompleteSpace X] {f : X → X} {E G : ℝ → X → X}
    {h r M L : ℝ} {z : X} (hr : 0 < r) (hh : 0 < h) (hM : ∀ y ∈ closedBall z r, ‖f y‖ ≤ M)
    (hL : ∀ y ∈ closedBall z r, ∀ y' ∈ closedBall z r, ‖f y - f y'‖ ≤ L * ‖y - y'‖) (hL0 : 0 ≤ L)
    (hhM : h * M < 2 * r) (hhL : h * L < 2) (hE : VanishingOn (closedBall z r) E)
    (hG : VanishingOn (closedBall z r) G) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃! m, m ∈ closedBall z r ∧
      m + E ε m = z + E ε z + (h / 2) • (f m + G ε m) := by
  -- `η` with `h η + 4 η < 2 r - h M` and `h η + 2 η < 2 - h L`
  obtain ⟨η, hη, h1, h2⟩ : ∃ η > 0, h * (M + η) + 4 * η ≤ 2 * r ∧ h * (L + η) + 2 * η < 2 := by
    refine ⟨min ((2 * r - h * M) / (h + 4)) ((2 - h * L) / (h + 4)), lt_min (div_pos (by linarith)
      (by linarith)) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
    · have := (le_div_iff₀ (by linarith)).1 (min_le_left ((2 * r - h * M) / (h + 4))
        ((2 - h * L) / (h + 4)))
      linarith
    · have := (le_div_iff₀ (by linarith)).1 (min_le_right ((2 * r - h * M) / (h + 4))
        ((2 - h * L) / (h + 4)))
      have h3 : 0 < min ((2 * r - h * M) / (h + 4)) ((2 - h * L) / (h + 4)) :=
        lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
      linarith
  filter_upwards [hE η hη, hG η hη] with ε hEε hGε
  have hz := mem_closedBall_self (x := z) hr.le
  have h2h : ‖(2 / h : ℝ)‖ = 2 / h := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key := exists_unique_midpoint (f := fun m => f m + G ε m + (2 / h) • (E ε z - E ε m))
    (h := h) (r := r) (M := M + η + 2 / h * (2 * η)) (L := L + η + 2 / h * η) (z := z) hr.le
    (fun y hy => by
      have e1 : ‖(2 / h) • (E ε z - E ε y)‖ ≤ 2 / h * (2 * η) := by
        rw [norm_smul, h2h]
        gcongr
        linarith [norm_sub_le (E ε z) (E ε y), hEε.1 z hz, hEε.1 y hy]
      linarith [norm_add_le (f y + G ε y) ((2 / h) • (E ε z - E ε y)), norm_add_le (f y) (G ε y),
        hM y hy, hGε.1 y hy])
    (fun y hy y' hy' => by
      have e : f y + G ε y + (2 / h) • (E ε z - E ε y) - (f y' + G ε y' + (2 / h) • (E ε z - E ε y')) =
          (f y - f y') + (G ε y - G ε y') + (2 / h) • (E ε y' - E ε y) := by
        simp only [smul_sub]; abel
      have e1 : ‖(2 / h) • (E ε y' - E ε y)‖ ≤ 2 / h * (η * ‖y - y'‖) := by
        rw [norm_smul, h2h, norm_sub_rev]
        gcongr
        exact hEε.2 y hy y' hy'
      rw [e]
      have := norm_add_le (f y - f y' + (G ε y - G ε y')) ((2 / h) • (E ε y' - E ε y))
      have := norm_add_le (f y - f y') (G ε y - G ε y')
      have := hL y hy y' hy'
      have := hGε.2 y hy y' hy'
      calc _ ≤ L * ‖y - y'‖ + η * ‖y - y'‖ + 2 / h * (η * ‖y - y'‖) := by linarith
        _ = _ := by ring)
    (by positivity) (by
      rw [abs_of_pos hh]
      have : h * (M + η + 2 / h * (2 * η)) = h * (M + η) + 4 * η := by field_simp; ring
      linarith) (by
      rw [abs_of_pos hh]
      have : h * (L + η + 2 / h * η) = h * (L + η) + 2 * η := by field_simp
      linarith)
  have eqv : ∀ m, m = z + (h / 2) • (f m + G ε m + (2 / h) • (E ε z - E ε m)) ↔
      m + E ε m = z + E ε z + (h / 2) • (f m + G ε m) := fun m => by
    have : (h / 2) • (2 / h) • (E ε z - E ε m) = E ε z - E ε m := by
      rw [smul_smul, show h / 2 * (2 / h) = 1 by field_simp, one_smul]
    rw [smul_add _ (f m + G ε m), this]
    constructor
    · intro e
      nth_rewrite 1 [e]; abel
    · intro e
      rw [← sub_eq_zero] at e ⊢
      rw [← e]; abel
  simpa only [eqv] using key

end Geomnum
