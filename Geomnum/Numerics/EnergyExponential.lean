/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.ComplexStep
import Geomnum.Numerics.EnergyDrift

/-!
# Energy of symplectic methods over exponentially long times

Let `dH = ω(f, ·)` for a constant antisymmetric `ω`, `f` real-analytic on the open set `U`, and
let the coefficients satisfy `SymplecticCoef ω A b`. For numerical orbits `u 0, …, u N` in a
compact `K ⊆ U`

  `|H(u n) - H(u 0)| ≤ C |h|^p + C n exp(-κ / |h|)`

(`energy_exponential_one`, `energy_exponential_two`) with `p = 1` for `∑ b i = 1`, and `p = 2` if
also `∑ b i ∑ A i j = 1/2`. The energy error is `O(h^p)` for `n ≤ |h|^p exp(κ / |h|)`. This is
Theorem IX.8.1 of Hairer, Lubich and Wanner, *Geometric Numerical Integration*, for these methods.

The modified energy is that of `EnergyDrift` with `M ≈ κ / |h|` interpolation points. On a complex
disk of radius `4M + 6` the interpolation defect is bounded, and its `M + 1` zeros make it
`O(3^(-M))` on the unit disk.
-/

open Finset Filter Metric Topology

namespace Geomnum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- Local bounds that hold for `M |h| ≤ κ` are uniform on compact sets. -/
theorem uniform_of_local_nat {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {G : X → ℝ → ℕ → ℝ} {g : ℝ → ℕ → ℝ} (hg : ∀ h M, 0 ≤ g h M)
    (hloc : ∀ x ∈ K, ∃ S ∈ 𝓝 x, ∃ κ > 0, ∃ C ≥ 0, ∃ h₀ > 0, ∀ y ∈ S, ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∀ M : ℕ, 1 ≤ M → M * |h| ≤ κ → G y h M ≤ C * g h M) :
    ∃ κ > 0, ∃ C ≥ 0, ∃ h₀ > 0, ∀ y ∈ K, ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∀ M : ℕ, 1 ≤ M → M * |h| ≤ κ → G y h M ≤ C * g h M := by
  refine hK.induction_on (p := fun S => ∃ κ > 0, ∃ C ≥ 0, ∃ h₀ > 0, ∀ y ∈ S, ∀ h : ℝ, h ≠ 0 →
    |h| < h₀ → ∀ M : ℕ, 1 ≤ M → M * |h| ≤ κ → G y h M ≤ C * g h M)
    ⟨1, one_pos, 0, le_rfl, 1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨κ, hκ, C, hC, h₀, hh₀, h⟩
    exact ⟨κ, hκ, C, hC, h₀, hh₀, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨κ, hκ, C, hC, h₀, hh₀, h⟩ ⟨κ', hκ', C', hC', h₀', hh₀', h'⟩
    refine ⟨min κ κ', lt_min hκ hκ', max C C', hC.trans (le_max_left _ _), min h₀ h₀',
      lt_min hh₀ hh₀', ?_⟩
    rintro x (hx | hx) t ht0 ht M hM hMt
    · exact (h x hx t ht0 (ht.trans_le (min_le_left _ _)) M hM (hMt.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _ _))
    · exact (h' x hx t ht0 (ht.trans_le (min_le_right _ _)) M hM
        (hMt.trans (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg _ _))
  · intro x hx
    obtain ⟨S, hS, h⟩ := hloc x hx
    exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, h⟩

/-- `3^(-M) / |h|` is exponentially small for `M = ⌊κ / |h|⌋`. -/
theorem pow_floor_le {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) :
    (1 / 3 : ℝ) ^ ⌊κ / h⌋₊ ≤ 6 / κ * Real.exp (-(κ / 2) / h) * h := by
  set M := ⌊κ / h⌋₊ with hM
  have h1 : κ / h < M + 1 := Nat.lt_floor_add_one _
  have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
  have h3 : (1 / 3 : ℝ) ^ (M + 1) ≤ Real.exp (-(κ / h)) := by
    calc _ ≤ Real.exp (-1) ^ (M + 1) := by gcongr
      _ = Real.exp (-(M + 1)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : κ / 2 / h ≤ Real.exp (κ / 2 / h) := by linarith [Real.add_one_le_exp (κ / 2 / h)]
  have h5 : Real.exp (-(κ / h)) = Real.exp (-(κ / 2) / h) * Real.exp (-(κ / 2) / h) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : κ / 2 / h * Real.exp (-(κ / 2) / h) ≤ 1 := by
    calc _ ≤ Real.exp (κ / 2 / h) * Real.exp (-(κ / 2) / h) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp [neg_div]
  have h7 : Real.exp (-(κ / 2) / h) ≤ 2 / κ * h := by
    have e : Real.exp (-(κ / 2) / h) =
        κ / 2 / h * Real.exp (-(κ / 2) / h) * (2 / κ * h) := by field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) h6
  calc (1 / 3 : ℝ) ^ M = 3 * (1 / 3) ^ (M + 1) := by rw [pow_succ]; ring
    _ ≤ 3 * (Real.exp (-(κ / 2) / h) * Real.exp (-(κ / 2) / h)) := by rw [← h5]; gcongr
    _ ≤ 3 * (Real.exp (-(κ / 2) / h) * (2 / κ * h)) := by gcongr
    _ = _ := by ring

variable {ω : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {A : Fin s → Fin s → (ι → ℝ) →L[ℝ] ι → ℝ}
  {b : Fin s → ℝ} {f : (ι → ℝ) → ι → ℝ} {H : (ι → ℝ) → ℝ} {U K : Set (ι → ℝ)}

theorem energy_exponential_aux (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hU : IsOpen U) (hK : IsCompact K) (hf : AnalyticOnNhd ℝ f U)
    (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) {V : Set (ι → ℝ)}
    (hKV : K ⊆ V) {δ h₀ m L : ℝ} (hδ : 0 < δ) (hh₀ : 0 < h₀) (hm0 : 0 ≤ m)
    (R : IsStepRegion A f 1 U V δ h₀ m L) {p : ℕ} (hp : p ≤ 2) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hE : ∀ x ∈ V, ∀ h, |h| < h₀ →
      |∑ i, b i * (1 / 2 * ω (ballStages A f δ h x i) (f (ballStages A f δ h x i)) +
        H (ballStages A f δ h x i)) - 1 / 2 * ω x (∑ i, b i • f (ballStages A f δ h x i)) - H x| ≤
          C₁ * |h| ^ p) :
    ∃ C, ∃ κ > 0, ∃ h₁ > 0, ∀ h, h ≠ 0 → |h| < h₁ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| ^ p + C * n * Real.exp (-κ / |h|) := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.contDiffOn hU.uniqueDiffOn
  -- the local estimates for the interpolation
  have hlocal : ∀ x₀ ∈ K, ∃ r > 0, ∃ G > 0, ∃ h₁ > 0, ∀ x ∈ ball x₀ (r / 2), ∀ h : ℝ, h ≠ 0 →
      |h| < h₁ → |h| < h₀ ∧ ∀ M : ℕ, 1 ≤ M → M * |h| ≤ r / (234 * G) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, newtonCurve ℝ (stepMap A b f δ h) M x t ∈ V ∧
        ‖orbitDefect (stepMap A b f δ) M (x, h) t‖ ≤ r * (1 / 3) ^ (M + 1) ∧
        ‖deriv (orbitDefect (stepMap A b f δ) M (x, h)) t‖ ≤ r * (1 / 3) ^ (M + 1) ∧
        ‖newtonCurve ℝ (stepMap A b f δ h) M (stepMap A b f δ h x) t‖ ≤ ‖x₀‖ + 2 * r ∧
        ‖deriv (newtonCurve ℝ (stepMap A b f δ h) M (stepMap A b f δ h x)) t‖ ≤ ‖x₀‖ + 2 * r ∧
        ‖newtonCurve ℝ (stepMap A b f δ h) M x t - x - t • (stepMap A b f δ h x - x)‖ ≤
          32 * G ^ 2 / r * |h| ^ 2 ∧
        ‖deriv (newtonCurve ℝ (stepMap A b f δ h) M x) t - (stepMap A b f δ h x - x)‖ ≤
          32 * G ^ 2 / r * |h| ^ 2 := fun x₀ hx₀ => by
    obtain ⟨r, hr, G, hG, h₁, hh₁, hrV, hstep⟩ :=
      exists_complex_step b hf R hδ.le hh₀ hm0 (hKV hx₀)
    refine ⟨r, hr, G, hG, h₁, hh₁, fun x hx h hne hh => ?_⟩
    obtain ⟨hh0, Φ, hΦd, hΦb, hΦ⟩ := hstep h hh
    refine ⟨hh0, fun M hM hMh t ht => ?_⟩
    have hη : 0 < |h| * G := mul_pos (abs_pos.2 hne) hG
    have hMr : 234 * M * (|h| * G) ≤ r := by
      rw [le_div_iff₀ (by positivity)] at hMh; linarith
    have hb : 32 * (|h| * G) ^ 2 / r = 32 * G ^ 2 / r * |h| ^ 2 := by ring
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := defect_real hη hΦd hΦb hΦ
      (fun y hy => (R.contDiffAt_stepMap_left hU hf1 b (hrV hy) hh0).differentiableAt one_ne_zero)
      hM hMr hx ht
    exact ⟨hrV a1, a2, a3, a4, a5, hb ▸ a6, hb ▸ a7⟩
  obtain ⟨κ₁, hκ₁, D₁, hD₁0, r₁, hr₁, hD₁⟩ := uniform_of_local_nat hK
    (g := fun _ M => (1 / 3 : ℝ) ^ M)
    (G := fun x h M => |modAction ω A b f H δ M h (stepMap A b f δ h x) -
      modAction ω A b f H δ M h x|) (fun _ _ => by positivity) fun x₀ hx₀ => by
    obtain ⟨r, hr, G, hG, h₁, hh₁, hloc⟩ := hlocal x₀ hx₀
    set B := ‖x₀‖ + 2 * r with hB
    refine ⟨ball x₀ (r / 2), ball_mem_nhds _ (by positivity), r / (234 * G), by positivity,
      1 / 2 * ‖ω‖ * (2 * r * B + r ^ 2), by positivity, h₁, hh₁, fun x hx h hne hh M hM hMh => ?_⟩
    obtain ⟨hh0, hloc⟩ := hloc x hx h hne hh
    have hq := hloc M hM hMh
    have hw0 : (0 : ℝ) ≤ (1 / 3) ^ M := by positivity
    have hw1 : (1 / 3 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hww : r * (1 / 3 : ℝ) ^ (M + 1) ≤ r * (1 / 3) ^ M := by
      rw [pow_succ]; nlinarith [mul_nonneg hr.le hw0]
    have hB0 : 0 ≤ B := by positivity
    have := modAction_step (H := H) hω hA hU le_rfl hf1 hH R hM hh0 (x := x)
      (fun t ht => (hq t ht).1) (fun t ht => ((hq t ht).2.1).trans hww)
      (fun t ht => ((hq t ht).2.2.1).trans hww) (fun t ht => (hq t ht).2.2.2.1)
      (fun t ht => (hq t ht).2.2.2.2.1)
    refine this.trans ?_
    rw [mul_assoc (1 / 2 * ‖ω‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : r ^ 2 * (1 / 3 : ℝ) ^ M * (1 / 3) ^ M ≤ r ^ 2 * (1 / 3) ^ M :=
      mul_le_of_le_one_right (by positivity) hw1
    nlinarith
  obtain ⟨κ₂, hκ₂, D₂, hD₂0, r₂, hr₂, hD₂⟩ := uniform_of_local_nat hK
    (g := fun h _ => |h| ^ (p + 1))
    (G := fun x h M => |modAction ω A b f H δ M h x - h * H x|) (fun _ _ => by positivity)
    fun x₀ hx₀ => by
    obtain ⟨r, hr, G, hG, h₁, hh₁, hloc⟩ := hlocal x₀ hx₀
    have hβ : (0 : ℝ) ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
    obtain ⟨S, hS, hSV⟩ : ∃ S ∈ 𝓝 x₀, S ⊆ V := ⟨V, R.isOpen.mem_nhds (hKV hx₀), subset_rfl⟩
    refine ⟨ball x₀ (r / 2) ∩ S, inter_mem (ball_mem_nhds _ (by positivity)) hS,
      r / (234 * G), by positivity,
      C₁ + ‖ω‖ * (2 * (32 * G ^ 2 / r) * ((∑ i, |b i|) * m) + (32 * G ^ 2 / r) ^ 2),
      by positivity, min h₁ 1, lt_min hh₁ one_pos, fun x hx h hne hh M hM hMh => ?_⟩
    obtain ⟨hh0, hloc⟩ := hloc x hx.1 h hne (hh.trans_le (min_le_left _ _))
    have hq := hloc M hM hMh
    exact modAction_sub hω R hm0 le_rfl hM hh0 (hh.trans_le (min_le_right _ _)).le (hSV hx.2) hp
      (by positivity) (hE x (hSV hx.2) h hh0) (fun t ht => (hq t ht).2.2.2.2.2.1)
      (fun t ht => (hq t ht).2.2.2.2.2.2)
  have hβ : (0 : ℝ) ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
  set κ := min κ₁ κ₂ with hκ
  have hκ0 : 0 < κ := lt_min hκ₁ hκ₂
  refine ⟨max (2 * D₂) (D₁ * (6 / κ)), κ / 2, by positivity, min (min h₀ (min κ (δ / ((∑ i, |b i|) * m + 1))))
    (min r₁ r₂), lt_min (lt_min hh₀ (lt_min hκ0 (div_pos hδ (by positivity)))) (lt_min hr₁ hr₂), fun h hne hh => ?_⟩
  have hh0 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hhκ := hh.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhs := hh.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh1 := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpos : 0 < |h| := abs_pos.2 hne
  refine ⟨fun x hx => ⟨R.ball x (hKV hx), _,
    R.ball x (hKV hx) (R.stepMap_mem b hm0 hδ (hKV hx) hh0 hhs), R.isStep (hKV hx) hh0⟩, fun N u hu n hn => ?_⟩
  set M := ⌊κ / |h|⌋₊ with hM
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff _).2 ((one_le_div hpos).2 hhκ.le)
  have hMκ : M * |h| ≤ κ := by
    rw [← le_div_iff₀ hpos]; exact Nat.floor_le (by positivity)
  have := energy_of_modified (H := H) (Hm := modAction ω A b f H δ M h) (a := D₂ * |h| ^ p)
    (ε := D₁ * (6 / κ) * Real.exp (-(κ / 2) / |h|)) hne
    (fun x hx => (hD₂ x hx h hne hh2 M hM1 (hMκ.trans (min_le_right _ _))).trans (by
      rw [pow_succ, mul_assoc]))
    (fun x hx => (hD₁ x hx h hne hh1 M hM1 (hMκ.trans (min_le_left _ _))).trans (by
      calc _ ≤ D₁ * (6 / κ * Real.exp (-(κ / 2) / |h|) * |h|) := by
            gcongr; exact pow_floor_le hκ0 hpos
        _ = _ := by ring))
    hu.1 (fun n hn => R.eq_stepMap (hKV (hu.1 n hn.le)) hh0 (hu.2 n hn)) hn
  refine this.trans ?_
  have g1 : 2 * (D₂ * |h| ^ p) ≤ max (2 * D₂) (D₁ * (6 / κ)) * |h| ^ p := by
    rw [← mul_assoc]; gcongr; exact le_max_left _ _
  have g2 : (n : ℝ) * (D₁ * (6 / κ) * Real.exp (-(κ / 2) / |h|)) ≤
      max (2 * D₂) (D₁ * (6 / κ)) * n * Real.exp (-(κ / 2) / |h|) := by
    have := mul_le_mul_of_nonneg_right (le_max_right (2 * D₂) (D₁ * (6 / κ)))
      (show 0 ≤ (n : ℝ) * Real.exp (-(κ / 2) / |h|) by positivity)
    linarith
  exact add_le_add g1 g2

/-- **Energy over exponentially long times, order one.** -/
theorem energy_exponential_one (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hb : ∑ i, b i = 1) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : AnalyticOnNhd ℝ f U) (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) :
    ∃ δ > 0, ∃ C, ∃ κ > 0, ∃ h₀ > 0, ∀ h, h ≠ 0 → |h| < h₀ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| + C * n * Real.exp (-κ / |h|) := by
  obtain ⟨V, hKV, δ, hδ, h₀, hh₀, m, hm0, L, hL0, R⟩ :=
    exists_stepMap A hU hK hKU le_rfl (hf.contDiffOn hU.uniqueDiffOn)
  have hα : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  have hβ : (0 : ℝ) ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨δ, hδ, ?_⟩
  simpa only [pow_one] using energy_exponential_aux (p := 1)
    (C₁ := (∑ i, |b i|) * (2 * ‖ω‖ * (∑ i, ∑ j, ‖A i j‖) * m ^ 2)) hω hA hU hK hf hH hKV hδ hh₀
    hm0 R (by norm_num) (by positivity) fun x hx h hh =>
    (stage_energy_one hδ.le (fun y hy => hH y (R.ball x hx hy)) hm0 (R.bound x hx) hα0 hα le_rfl hb
      (R.mem x hx h hh) (R.eqn x hx h hh)).trans (le_of_eq (by ring))

/-- **Energy over exponentially long times, order two.** -/
theorem energy_exponential_two (hω : ∀ u v, ω u v = -ω v u) (hA : SymplecticCoef ω A b)
    (hb : ∑ i, b i = 1) (hbA : ∀ v, ∑ i, b i • ∑ j, A i j v = (1 / 2 : ℝ) • v) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : AnalyticOnNhd ℝ f U)
    (hH : ∀ y ∈ U, HasFDerivAt H (ω (f y)) y) :
    ∃ δ > 0, ∃ C, ∃ κ > 0, ∃ h₀ > 0, ∀ h, h ≠ 0 → |h| < h₀ →
      (∀ x ∈ K, closedBall x δ ⊆ U ∧ ∃ y ∈ U, IsStep A b f (closedBall x δ) h x y) ∧
      ∀ N u, IsOrbit A b f K δ h N u → ∀ n ≤ N,
        |H (u n) - H (u 0)| ≤ C * |h| ^ 2 + C * n * Real.exp (-κ / |h|) := by
  obtain ⟨V, hKV, δ, hδ, h₀, hh₀, m, hm0, L, hL0, R⟩ :=
    exists_stepMap A hU hK hKU le_rfl (hf.contDiffOn hU.uniqueDiffOn)
  have hα : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  have hβ : (0 : ℝ) ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨δ, hδ, ?_⟩
  exact energy_exponential_aux (p := 2)
    (C₁ := (∑ i, |b i|) * (3 * ‖ω‖ * L * (∑ i, ∑ j, ‖A i j‖) ^ 2 * m ^ 2)) hω hA hU hK hf hH hKV
    hδ hh₀ hm0 R le_rfl (by positivity) fun x hx h hh =>
    (stage_energy_two hω hδ.le (fun y hy => hH y (R.ball x hx hy)) hm0 (R.bound x hx) hL0
      (R.lipschitz x hx) hα0 hα le_rfl hb hbA (R.mem x hx h hh) (R.eqn x hx h hh)).trans
      (le_of_eq (by ring))

end Geomnum
