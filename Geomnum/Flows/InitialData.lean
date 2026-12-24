/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Geomnum.Flows.LinearODE

/-!
# Differentiable dependence of ODE solutions on the initial point

Let `E` be finite-dimensional, `U ⊆ E` open, and `f : U → E` with derivative `f'`
continuous on `U`. Let `φ x : ℝ → E` solve `ẏ = f(y)` on `[a, b]` with `φ x a = x`
for every `x` near `x₀`, and let `φ x₀` stay in `U`. Let `M` solve the variational
equation

  `Ṁ(t) = f'(φ x₀ t) M(t)`,  `M(a) = 1`.

* `norm_sub_sub_le_of_variational`: for every `ε > 0` and `x` near `x₀`,
  `‖φ x t - φ x₀ t - M t (x - x₀)‖ ≤ ε ‖x - x₀‖`, uniformly in `t ∈ [a, b]`.
* `hasFDerivAt_of_variational`: `x ↦ φ x t` has derivative `M t` at `x₀`.
* `hasFDerivAt_uncurry_of_variational`: for `a < t < b`, `(s, x) ↦ φ x s` has
  derivative `(σ, w) ↦ σ f(φ x₀ t) + M t w` at `(t, x₀)`.

* `variational_apply_field`: `M t (f (φ x₀ a)) = f (φ x₀ t)`, the flow carries its own
  field.
* `contDiffAt_uncurry_of_flow`: for `a < t < b`, `(s, x) ↦ φ x s` is `C¹` at `(t, x₀)`.
  Its derivative is continuous because nearby trajectories and solutions of the
  variational equation stay uniformly close (`eventually_norm_sub_le`,
  `eventually_norm_variational_sub_le`).
* `exists_flow_family`: if `ψ` solves `ẏ = f(y)` on `[a, b]` inside `U`, solutions from
  every `x` near `ψ a` exist on all of `[a, b]`, so the hypotheses above hold.
* `exists_variational`: `M` exists on `[a, b]` (from `exists_linearODE_solution`).

The proof bounds the distance of
two trajectories by Grönwall's inequality as long as both stay in a tube around
`φ x₀` where `f` is Lipschitz (`dist_le_of_tube`), and shows by a first-exit
argument that nearby trajectories never leave the tube.
-/

open Set Filter Metric Asymptotics
open scoped NNReal Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `gronwallBound 0 K ε x` is linear in `ε`. -/
theorem gronwallBound_zero_eq_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound; split_ifs <;> ring

/-- Two trajectories that start `η` apart, with `η e^{C(b-a)} < r`, stay within the tube
of radius `r` around the first, where `f t` is `C`-Lipschitz on each ball, and their
distance grows at most like `η e^{C(t-a)}`. -/
theorem dist_le_of_tube {f : ℝ → E → E} {φ ψ : ℝ → E} {a b r : ℝ} {C : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith C (f t) (closedBall (φ t) r))
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (f t (φ t)) (Icc a b) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (f t (ψ t)) (Icc a b) t)
    (hsmall : dist (ψ a) (φ a) * Real.exp (C * (b - a)) < r) :
    ∀ t ∈ Icc a b, dist (ψ t) (φ t) ≤ dist (ψ a) (φ a) * Real.exp (C * (t - a)) := by
  set η := dist (ψ a) (φ a)
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousWithinAt
  have hψc : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  have hexp : ∀ t ∈ Icc a b, η * Real.exp (C * (t - a)) ≤ η * Real.exp (C * (b - a)) :=
    fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith [ht.2]) C.2)) dist_nonneg
  -- Grönwall on `[a, τ]` while `ψ` stays in the tube
  have hgr : ∀ τ ∈ Icc a b, (∀ t ∈ Ico a τ, dist (ψ t) (φ t) ≤ r) →
      dist (ψ τ) (φ τ) ≤ η * Real.exp (C * (τ - a)) := by
    intro τ hτ hin
    have hsub : Icc a τ ⊆ Icc a b := Icc_subset_Icc le_rfl hτ.2
    have hsub' : ∀ t ∈ Ico a τ, t ∈ Ico a b := fun t ht => ⟨ht.1, ht.2.trans_le hτ.2⟩
    exact dist_le_of_trajectories_ODE_of_mem (v := f)
      (s := fun t => closedBall (φ t) r)
      (fun t ht => hlip t (Ico_subset_Icc_self (hsub' t ht))) (hψc.mono hsub)
      (fun t ht => (hψ t (Ico_subset_Icc_self (hsub' t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub' t ht)))
      (fun t ht => mem_closedBall.2 (hin t ht)) (hφc.mono hsub)
      (fun t ht => (hφ t (Ico_subset_Icc_self (hsub' t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub' t ht)))
      (fun t ht => mem_closedBall_self (by
        have := hin a ⟨le_rfl, ht.1.trans_lt ht.2⟩
        exact dist_nonneg.trans this))
      le_rfl τ ⟨hτ.1, le_rfl⟩
  -- first exit from the open tube
  have hin : ∀ t ∈ Icc a b, dist (ψ t) (φ t) < r := by
    by_contra hcon
    push Not at hcon
    set S := Icc a b ∩ {t | r ≤ dist (ψ t) (φ t)}
    have hSne : S.Nonempty := let ⟨t, ht, h⟩ := hcon; ⟨t, ht, h⟩
    have hS : IsClosed S :=
      (continuous_dist.comp_continuousOn (hψc.prodMk hφc)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hτ : sInf S ∈ S := hS.csInf_mem hSne ⟨a, fun t ht => ht.1.1⟩
    have hbelow : ∀ t ∈ Ico a (sInf S), dist (ψ t) (φ t) ≤ r := fun t ht => by
      by_contra h
      push Not at h
      exact (not_le.2 ht.2) (csInf_le (⟨a, fun t (ht : t ∈ S) => ht.1.1⟩ : BddBelow S)
        (⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, h.le⟩ : t ∈ S))
    have h2 : r ≤ dist (ψ (sInf S)) (φ (sInf S)) := hτ.2
    have := hgr _ hτ.1 hbelow
    linarith [hexp _ hτ.1]
  exact fun t ht => hgr t ht fun s hs => (hin s ⟨hs.1, hs.2.le.trans ht.2⟩).le

variable [FiniteDimensional ℝ E]

/-- Near a compact set `K ⊆ U` where `f'` is continuous, the balls of some radius `r`
lie in `U`, `f` is uniformly Lipschitz on them, and `f'` is bounded and uniformly
continuous, so `f` is uniformly differentiable. -/
theorem exists_tube_bounds {f : E → E} {f' : E → E →L[ℝ] E} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U) :
    ∃ r > 0, ∃ C : ℝ≥0, (∀ p ∈ K, closedBall p r ⊆ U) ∧
      (∀ p ∈ K, LipschitzOnWith C f (closedBall p r)) ∧
      (∀ p ∈ K, ∀ y ∈ closedBall p r, ‖f' y‖ ≤ C) ∧
      ∀ ε > 0, ∃ δ > 0, δ ≤ r ∧ ∀ p ∈ K, ∀ y ∈ closedBall p δ,
        ‖f' y - f' p‖ ≤ ε ∧ ‖f y - f p - f' p (y - p)‖ ≤ ε * ‖y - p‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKr : IsCompact (cthickening r K) := hK.cthickening
  have hball : ∀ p ∈ K, ∀ ρ ≤ r, closedBall p ρ ⊆ cthickening r K := fun p hp ρ hρ =>
    (closedBall_subset_closedBall hρ).trans (closedBall_subset_cthickening hp r)
  obtain ⟨C₀, hC₀⟩ := hKr.exists_bound_of_continuousOn (hf'.mono hrU)
  set C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  have hC : ∀ y ∈ cthickening r K, ‖f' y‖ ≤ C := fun y hy =>
    (hC₀ y hy).trans (le_max_left _ _)
  have hderiv : ∀ s ⊆ cthickening r K, ∀ y ∈ s, HasFDerivWithinAt f (f' y) s y :=
    fun s hs y hy => (hf y (hrU (hs hy))).hasFDerivWithinAt
  refine ⟨r, hr, C, fun p hp => (hball p hp r le_rfl).trans hrU, fun p hp => ?_,
    fun p hp y hy => hC y (hball p hp r le_rfl hy), fun ε hε => ?_⟩
  · exact (convex_closedBall p r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (hderiv _ (hball p hp r le_rfl)) (fun y hy => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC y (hball p hp r le_rfl hy))
  · obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff_le.1
      (hKr.uniformContinuousOn_of_continuous (hf'.mono hrU)) ε hε
    have hs : ∀ p ∈ K, closedBall p (min δ r) ⊆ cthickening r K := fun p hp =>
      hball p hp (min δ r) (min_le_right _ _)
    have hcl : ∀ p ∈ K, ∀ z ∈ closedBall p (min δ r), ‖f' z - f' p‖ ≤ ε := fun p hp z hz => by
      rw [← dist_eq_norm]
      exact hδU z (hs p hp hz) p (self_subset_cthickening K hp)
        ((mem_closedBall.1 hz).trans (min_le_left _ _))
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun p hp y hy => ⟨hcl p hp y hy, ?_⟩⟩
    exact (convex_closedBall p (min δ r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (hderiv _ (hs p hp)) (hcl p hp) (mem_closedBall_self (lt_min hδ hr).le) hy

variable {f : E → E} {f' : E → E →L[ℝ] E} {U : Set E} {φ : E → ℝ → E} {x₀ : E} {a b : ℝ}
  {M : ℝ → E →L[ℝ] E}

/-- **Uniform first-order estimate.** Solutions from `x` near `x₀` satisfy
`‖φ x t - φ x₀ t - M t (x - x₀)‖ ≤ ε ‖x - x₀‖` for all `t ∈ [a, b]`. -/
theorem norm_sub_sub_le_of_variational (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) (hM0 : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (φ x₀ t)).comp (M t)) (Icc a b) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, ‖φ x t - φ x₀ t - M t (x - x₀)‖ ≤ ε * ‖x - x₀‖ := by
  obtain ⟨h0, hφ0⟩ := hφ.self_of_nhds
  have hφc : ContinuousOn (φ x₀) (Icc a b) := fun t ht => (hφ0 t ht).continuousWithinAt
  have hK : IsCompact (φ x₀ '' Icc a b) := isCompact_Icc.image_of_continuousOn hφc
  obtain ⟨r, hr, C, -, hlip, hCb, hdiff⟩ :=
    exists_tube_bounds hU hK (fun _ ⟨t, ht, e⟩ => e ▸ hφU t ht) hf hf'
  set E₁ := Real.exp (C * (b - a))
  have hE₁ : 0 < E₁ := Real.exp_pos _
  set G := gronwallBound 0 C 1 (b - a)
  have hG : 0 ≤ G := by
    have := gronwallBound_mono le_rfl zero_le_one C.2 (sub_nonneg.2 hab)
    simpa [G, gronwallBound_x0] using this
  set ε' := ε / (E₁ * G + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδr, hδf⟩ := hdiff ε' hε'
  filter_upwards [hφ, ball_mem_nhds x₀ (div_pos hδ hE₁)] with x ⟨hxa, hx⟩ hxb
  set η := ‖x - x₀‖
  have hηE : η * E₁ < δ := by
    rw [mem_ball, dist_eq_norm] at hxb; exact (lt_div_iff₀ hE₁).1 hxb
  have hmem : ∀ t ∈ Icc a b, φ x₀ t ∈ φ x₀ '' Icc a b := fun t ht => ⟨t, ht, rfl⟩
  have htube := dist_le_of_tube (f := fun _ => f) (fun t ht => (hlip _ (hmem t ht)).mono
      (closedBall_subset_closedBall hδr)) hφ0 hx
    (by rw [hxa, h0, dist_eq_norm]; exact hηE)
  rw [hxa, h0, dist_eq_norm] at htube
  have hdist : ∀ t ∈ Icc a b, ‖φ x t - φ x₀ t‖ ≤ η * E₁ := fun t ht => by
    rw [← dist_eq_norm]
    refine (htube t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) C.2
  -- the remainder `ρ t = φ x t - φ x₀ t - M t (x - x₀)`
  set ρ : ℝ → E := fun t => φ x t - φ x₀ t - M t (x - x₀)
  have hρ : ∀ t ∈ Icc a b, HasDerivWithinAt ρ
      (f (φ x t) - f (φ x₀ t) - f' (φ x₀ t) (M t (x - x₀))) (Icc a b) t := fun t ht => by
    have := ((hx t ht).sub (hφ0 t ht)).sub ((hM t ht).clm_apply (hasDerivWithinAt_const t _
      (x - x₀)))
    convert this using 1
    simp
  have hρb : ∀ t ∈ Ico a b, ‖f (φ x t) - f (φ x₀ t) - f' (φ x₀ t) (M t (x - x₀))‖ ≤
      C * ‖ρ t‖ + ε' * (η * E₁) := fun t ht => by
    have ht' := Ico_subset_Icc_self ht
    have hsplit : f (φ x t) - f (φ x₀ t) - f' (φ x₀ t) (M t (x - x₀)) =
        (f (φ x t) - f (φ x₀ t) - f' (φ x₀ t) (φ x t - φ x₀ t)) + f' (φ x₀ t) (ρ t) := by
      simp only [ρ, map_sub]; abel
    rw [hsplit]
    have h1 := (hδf _ (hmem t ht') (φ x t)
      (mem_closedBall.2 (by rw [dist_eq_norm]; exact (hdist t ht').trans hηE.le))).2
    have h2 : ‖f' (φ x₀ t) (ρ t)‖ ≤ C * ‖ρ t‖ :=
      ((f' _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCb _ (hmem t ht') _ (mem_closedBall_self hr.le))
        (norm_nonneg _))
    calc _ ≤ ‖f (φ x t) - f (φ x₀ t) - f' (φ x₀ t) (φ x t - φ x₀ t)‖ +
          ‖f' (φ x₀ t) (ρ t)‖ := norm_add_le _ _
      _ ≤ ε' * (η * E₁) + C * ‖ρ t‖ := add_le_add
          (h1.trans (mul_le_mul_of_nonneg_left (hdist t ht') hε'.le)) h2
      _ = _ := add_comm _ _
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    (fun t ht => (hρ t ht).continuousWithinAt)
    (fun t ht => (hρ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [ρ, hxa, h0, hM0]) hρb
  intro t ht
  calc ‖ρ t‖ ≤ gronwallBound 0 C (ε' * (η * E₁)) (t - a) := hgr t ht
    _ ≤ gronwallBound 0 C (ε' * (η * E₁)) (b - a) :=
        gronwallBound_mono (ε := ε' * (η * E₁)) le_rfl (by positivity) C.2
          (by linarith [ht.2])
    _ = ε' * (η * E₁) * G := gronwallBound_zero_eq_mul _ _ _
    _ ≤ ε * η := by
        have hεG : ε' * (E₁ * G) ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hE₁.le hG]
        nlinarith [norm_nonneg (x - x₀)]

/-- **Derivative with respect to the initial point.** The time-`t` solution map
`x ↦ φ x t` has derivative `M t` at `x₀`, where `M` solves the variational equation. -/
theorem hasFDerivAt_of_variational (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) (hM0 : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (φ x₀ t)).comp (M t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivAt (fun x => φ x t) (M t) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [norm_sub_sub_le_of_variational hab hU hf hf' hφ hφU hM0 hM hε] with x hx
  exact hx t ht

/-- **Joint derivative.** For `a < t < b`, `(s, x) ↦ φ x s` has derivative
`(σ, w) ↦ σ f(φ x₀ t) + M t w` at `(t, x₀)`. -/
theorem hasFDerivAt_uncurry_of_variational (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) (hM0 : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (φ x₀ t)).comp (M t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasFDerivAt (fun p : ℝ × E => φ p.2 p.1)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (f (φ x₀ t)) +
        (M t).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x₀) := by
  have hIcc : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hφt : HasDerivAt (φ x₀) (f (φ x₀ t)) t :=
    ((hφ.self_of_nhds).2 t (Ioo_subset_Icc_self ht)).hasDerivAt hIcc
  have hMc : ContinuousAt M t :=
    ((hM t (Ioo_subset_Icc_self ht)).hasDerivAt hIcc).continuousAt
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have h1 := norm_sub_sub_le_of_variational hab hU hf hf' hφ hφU hM0 hM hε3
  have h2 := (hasDerivAt_iff_isLittleO.1 hφt).def hε3
  have h3 : ∀ᶠ s in 𝓝 t, ‖M s - M t‖ ≤ ε / 3 := by
    have := hMc.tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero] at this
    filter_upwards [this.eventually (ge_mem_nhds hε3)] with s hs
    simpa using hs
  have hfst : Tendsto (fun p : ℝ × E => p.1) (𝓝 (t, x₀)) (𝓝 t) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun p : ℝ × E => p.2) (𝓝 (t, x₀)) (𝓝 x₀) := continuous_snd.tendsto _
  filter_upwards [hsnd.eventually h1, hfst.eventually h2, hfst.eventually h3,
    hfst.eventually hIcc] with p hp1 hp2 hp3 hp4
  obtain ⟨s, x⟩ := p
  simp only at hp1 hp2 hp3 hp4 ⊢
  have hs : ‖s - t‖ ≤ ‖(s, x) - (t, x₀)‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have hx : ‖x - x₀‖ ≤ ‖(s, x) - (t, x₀)‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have hsplit : φ x s - φ x₀ t -
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (f (φ x₀ t)) +
        (M t).comp (ContinuousLinearMap.snd ℝ ℝ E)) ((s, x) - (t, x₀)) =
      (φ x s - φ x₀ s - M s (x - x₀)) + (M s - M t) (x - x₀) +
        (φ x₀ s - φ x₀ t - (s - t) • f (φ x₀ t)) := by
    simp only [Prod.mk_sub_mk, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      sub_apply]
    abel
  rw [hsplit]
  calc _ ≤ ‖φ x s - φ x₀ s - M s (x - x₀)‖ + ‖(M s - M t) (x - x₀)‖ +
        ‖φ x₀ s - φ x₀ t - (s - t) • f (φ x₀ t)‖ := norm_add₃_le
    _ ≤ ε / 3 * ‖x - x₀‖ + ε / 3 * ‖x - x₀‖ + ε / 3 * ‖s - t‖ := by
        gcongr
        · exact hp1 s hp4
        · exact ((M s - M t).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hp3 (norm_nonneg _))
    _ ≤ ε * ‖(s, x) - (t, x₀)‖ := by nlinarith

/-- The variational equation along `φ x₀` has a solution on `[a, b]` with `M a = 1`. -/
theorem exists_variational (hab : a ≤ b) (hf' : ContinuousOn f' U)
    (hφc : ContinuousOn (φ x₀) (Icc a b)) (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) :
    ∃ M : ℝ → E →L[ℝ] E, M a = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (φ x₀ t)).comp (M t)) (Icc a b) t := by
  have hA : ContinuousOn (fun t => ContinuousLinearMap.compL ℝ E E E (f' (φ x₀ t)))
      (Icc a b) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn
      (hf'.comp hφc hφU)
  obtain ⟨M, h0, hM⟩ := exists_linearODE_solution hab hA 1
  exact ⟨M, h0, hM⟩

/-- Trajectories from `x` near `x₀` stay uniformly close to `φ x₀` on `[a, b]`. -/
theorem eventually_norm_sub_le (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, ‖φ x t - φ x₀ t‖ ≤ ρ := by
  obtain ⟨h0, hφ0⟩ := hφ.self_of_nhds
  have hφc : ContinuousOn (φ x₀) (Icc a b) := fun t ht => (hφ0 t ht).continuousWithinAt
  have hK : IsCompact (φ x₀ '' Icc a b) := isCompact_Icc.image_of_continuousOn hφc
  obtain ⟨r, hr, C, -, hlip, -, -⟩ :=
    exists_tube_bounds hU hK (fun _ ⟨t, ht, e⟩ => e ▸ hφU t ht) hf hf'
  set E₁ := Real.exp (C * (b - a))
  have hE₁ : 0 < E₁ := Real.exp_pos _
  set r' := min ρ r
  have hr' : 0 < r' := lt_min hρ hr
  filter_upwards [hφ, ball_mem_nhds x₀ (div_pos hr' hE₁)] with x ⟨hxa, hx⟩ hxb
  have hηE : ‖x - x₀‖ * E₁ < r' := by
    rw [mem_ball, dist_eq_norm] at hxb; exact (lt_div_iff₀ hE₁).1 hxb
  have htube := dist_le_of_tube (f := fun _ => f) (fun t ht => (hlip _ ⟨t, ht, rfl⟩).mono
      (closedBall_subset_closedBall (min_le_right ρ r))) hφ0 hx
    (by rw [hxa, h0, dist_eq_norm]; exact hηE)
  intro t ht
  rw [← dist_eq_norm]
  refine (htube t ht).trans ?_
  rw [hxa, h0, dist_eq_norm]
  refine le_trans ?_ (hηE.le.trans (min_le_left ρ r))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) C.2

/-- Trajectories from `x` near `x₀` stay in `U` on `[a, b]`. -/
theorem eventually_mem_of_flow (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, φ x t ∈ U := by
  have hφc : ContinuousOn (φ x₀) (Icc a b) := fun t ht =>
    ((hφ.self_of_nhds).2 t ht).continuousWithinAt
  have hK : IsCompact (φ x₀ '' Icc a b) := isCompact_Icc.image_of_continuousOn hφc
  obtain ⟨r, hr, C, hball, -⟩ :=
    exists_tube_bounds hU hK (fun _ ⟨t, ht, e⟩ => e ▸ hφU t ht) hf hf'
  filter_upwards [eventually_norm_sub_le hU hf hf' hφ hφU hr] with x hx t ht
  exact hball _ ⟨t, ht, rfl⟩ (mem_closedBall.2 (by rw [dist_eq_norm]; exact hx t ht))

/-- Solutions of the variational equation along `φ x` stay uniformly close to the one
along `φ x₀` for `x` near `x₀`. -/
theorem eventually_norm_variational_sub_le (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) {Mx : E → ℝ → E →L[ℝ] E}
    (hMx : ∀ᶠ x in 𝓝 x₀, Mx x a = 1 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (Mx x) ((f' (φ x t)).comp (Mx x t)) (Icc a b) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, ‖Mx x t - Mx x₀ t‖ ≤ ε := by
  obtain ⟨-, hφ0⟩ := hφ.self_of_nhds
  obtain ⟨hM0a, hM0⟩ := hMx.self_of_nhds
  have hφc : ContinuousOn (φ x₀) (Icc a b) := fun t ht => (hφ0 t ht).continuousWithinAt
  have hK : IsCompact (φ x₀ '' Icc a b) := isCompact_Icc.image_of_continuousOn hφc
  obtain ⟨r, hr, C, -, -, hCb, hdiff⟩ :=
    exists_tube_bounds hU hK (fun _ ⟨t, ht, e⟩ => e ▸ hφU t ht) hf hf'
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun t ht => (hM0 t ht).continuousWithinAt : ContinuousOn (Mx x₀) (Icc a b))
  set B := max B₀ 0
  have hB : ∀ t ∈ Icc a b, ‖Mx x₀ t‖ ≤ B := fun t ht => (hB₀ t ht).trans (le_max_left _ _)
  set G := gronwallBound 0 C 1 (b - a)
  have hG : 0 ≤ G := by
    have := gronwallBound_mono le_rfl zero_le_one C.2 (sub_nonneg.2 hab)
    simpa [G, gronwallBound_x0] using this
  set ε' := ε / (B * G + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδr, hδf⟩ := hdiff ε' hε'
  filter_upwards [hMx, eventually_norm_sub_le hU hf hf' hφ hφU hδ] with x ⟨hxa, hx⟩ hxd
  have hmem : ∀ t ∈ Icc a b, φ x₀ t ∈ φ x₀ '' Icc a b := fun t ht => ⟨t, ht, rfl⟩
  have hball : ∀ t ∈ Icc a b, φ x t ∈ closedBall (φ x₀ t) δ := fun t ht =>
    mem_closedBall.2 (by rw [dist_eq_norm]; exact hxd t ht)
  set N : ℝ → E →L[ℝ] E := fun t => Mx x t - Mx x₀ t
  have hN : ∀ t ∈ Icc a b, HasDerivWithinAt N
      ((f' (φ x t)).comp (Mx x t) - (f' (φ x₀ t)).comp (Mx x₀ t)) (Icc a b) t :=
    fun t ht => (hx t ht).sub (hM0 t ht)
  have hNb : ∀ t ∈ Ico a b,
      ‖(f' (φ x t)).comp (Mx x t) - (f' (φ x₀ t)).comp (Mx x₀ t)‖ ≤ C * ‖N t‖ + ε' * B :=
    fun t ht => by
    have ht' := Ico_subset_Icc_self ht
    have hsplit : (f' (φ x t)).comp (Mx x t) - (f' (φ x₀ t)).comp (Mx x₀ t) =
        (f' (φ x t)).comp (N t) + (f' (φ x t) - f' (φ x₀ t)).comp (Mx x₀ t) := by
      ext v; simp [N]
    rw [hsplit]
    have h1 : ‖f' (φ x t)‖ ≤ C :=
      hCb _ (hmem t ht') _ (closedBall_subset_closedBall hδr (hball t ht'))
    have h2 : ‖f' (φ x t) - f' (φ x₀ t)‖ ≤ ε' := (hδf _ (hmem t ht') _ (hball t ht')).1
    calc _ ≤ ‖(f' (φ x t)).comp (N t)‖ + ‖(f' (φ x t) - f' (φ x₀ t)).comp (Mx x₀ t)‖ :=
          norm_add_le _ _
      _ ≤ ‖f' (φ x t)‖ * ‖N t‖ + ‖f' (φ x t) - f' (φ x₀ t)‖ * ‖Mx x₀ t‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ C * ‖N t‖ + ε' * B := add_le_add
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (mul_le_mul h2 (hB t ht') (norm_nonneg _) hε'.le)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    (fun t ht => (hN t ht).continuousWithinAt)
    (fun t ht => (hN t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [N, hxa, hM0a]) hNb
  intro t ht
  calc ‖Mx x t - Mx x₀ t‖ ≤ gronwallBound 0 C (ε' * B) (t - a) := hgr t ht
    _ ≤ gronwallBound 0 C (ε' * B) (b - a) :=
        gronwallBound_mono (ε := ε' * B) le_rfl (by positivity) C.2 (by linarith [ht.2])
    _ = ε' * B * G := gronwallBound_zero_eq_mul _ _ _
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (le_max_right B₀ 0) hG]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A family `F x` of curves that converges uniformly near `s` as `x → x₀`, with `F x₀`
continuous at `s`, is jointly continuous at `(s, x₀)`. -/
theorem continuousAt_uncurry_of_uniform {G : Type*} [NormedAddCommGroup G] {F : E → ℝ → G}
    {s : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 s)
    (hu : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ τ ∈ S, ‖F x τ - F x₀ τ‖ ≤ ε)
    (hc : ContinuousAt (F x₀) s) :
    ContinuousAt (fun p : ℝ × E => F p.2 p.1) (s, x₀) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hfst : Tendsto (fun p : ℝ × E => p.1) (𝓝 (s, x₀)) (𝓝 s) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun p : ℝ × E => p.2) (𝓝 (s, x₀)) (𝓝 x₀) := continuous_snd.tendsto _
  filter_upwards [hsnd.eventually (hu (ε / 2) (half_pos hε)), hfst.eventually hS,
    hfst.eventually (Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε))] with p h1 h2 h3
  calc dist (F p.2 p.1) (F x₀ s) ≤ dist (F p.2 p.1) (F x₀ p.1) + dist (F x₀ p.1) (F x₀ s) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_eq_norm]
        exact add_lt_add_of_le_of_lt (h1 p.1 h2) h3
    _ = ε := add_halves ε

/-- **`C¹` dependence on time and initial point.** For `a < t < b`, `(s, x) ↦ φ x s` is
`C¹` at `(t, x₀)`. -/
theorem contDiffAt_uncurry_of_flow (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U)
    (hφ : ∀ᶠ x in 𝓝 x₀, φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t)
    (hφU : ∀ t ∈ Icc a b, φ x₀ t ∈ U) {t : ℝ} (ht : t ∈ Ioo a b) :
    ContDiffAt ℝ 1 (fun p : ℝ × E => φ p.2 p.1) (t, x₀) := by
  -- `H x`: the hypotheses hold at `x`; they hold near every such `x`
  set H : E → Prop := fun x => (∀ᶠ y in 𝓝 x, φ y a = y ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (f (φ y t)) (Icc a b) t) ∧
    ∀ t ∈ Icc a b, φ x t ∈ U
  have hopen : ∀ x, H x → ∀ᶠ y in 𝓝 x, H y := fun x hx =>
    hx.1.eventually_nhds.and (eventually_mem_of_flow hU hf hf' hx.1 hx.2)
  set V : E → (ℝ → E →L[ℝ] E) → Prop := fun x M => M a = 1 ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (φ x t)).comp (M t)) (Icc a b) t
  have hex : ∀ x, H x → ∃ M, V x M := fun x hx => exists_variational hab hf'
    (fun t ht => ((hx.1.self_of_nhds).2 t ht).continuousWithinAt) hx.2
  classical
  set Mx : E → ℝ → E →L[ℝ] E := fun x => if h : ∃ M, V x M then h.choose else 0
  have hMx : ∀ x, H x → V x (Mx x) := fun x hx => by
    simp only [Mx, hex x hx, ↓reduceDIte]; exact (hex x hx).choose_spec
  set D : ℝ × E → ℝ × E →L[ℝ] E := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (f (φ p.2 p.1)) +
      (Mx p.2 p.1).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have H0 : H x₀ := ⟨hφ, hφU⟩
  refine contDiffAt_one_iff.2 ⟨D, Ioo a b ×ˢ {x | H x},
    prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (hopen x₀ H0), fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨s, x⟩ := p
    obtain ⟨hs, hx⟩ := hp
    have hIcc : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hMy : ∀ᶠ y in 𝓝 x, V y (Mx y) := (hopen x hx).mono fun y hy => hMx y hy
    have hφs : ContinuousAt (φ x) s :=
      (((hx.1.self_of_nhds).2 s (Ioo_subset_Icc_self hs)).hasDerivAt hIcc).continuousAt
    have hMs : ContinuousAt (Mx x) s :=
      (((hMx x hx).2 s (Ioo_subset_Icc_self hs)).hasDerivAt hIcc).continuousAt
    have c1 : ContinuousAt (fun p : ℝ × E => φ p.2 p.1) (s, x) :=
      continuousAt_uncurry_of_uniform hIcc
        (fun ε hε => eventually_norm_sub_le hU hf hf' hx.1 hx.2 hε) hφs
    have c2 : ContinuousAt (fun p : ℝ × E => Mx p.2 p.1) (s, x) :=
      continuousAt_uncurry_of_uniform hIcc
        (fun ε hε => eventually_norm_variational_sub_le hab hU hf hf' hx.1 hx.2 hMy hε) hMs
    have c3 : ContinuousAt (fun p : ℝ × E => f (φ p.2 p.1)) (s, x) :=
      ContinuousAt.comp (f := fun p : ℝ × E => φ p.2 p.1)
        (hf _ (hx.2 s (Ioo_subset_Icc_self hs))).continuousAt c1
    have c4 : ContinuousAt (fun p : ℝ × E =>
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (f (φ p.2 p.1))) (s, x) := by
      have := ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E)
        (ContinuousLinearMap.fst ℝ ℝ E)).continuous.continuousAt.comp c3
      convert this using 1
      funext p
      exact ContinuousLinearMap.ext fun q => by simp
    exact (c4.add (c2.clm_comp continuousAt_const)).continuousWithinAt
  · obtain ⟨s, x⟩ := p
    obtain ⟨hs, hx⟩ := hp
    exact hasFDerivAt_uncurry_of_variational hab hU hf hf' hx.1 hx.2 (hMx x hx).1
      (hMx x hx).2 hs

omit [FiniteDimensional ℝ E] in
/-- One Picard–Lindelöf step inside a ball where `f` is `C`-Lipschitz and bounded by `L`. -/
theorem exists_solution_step [CompleteSpace E] {p y : E} {r : ℝ} {C L : ℝ≥0} {s c : ℝ}
    (hsc : s ≤ c) (hr : 0 ≤ r) (hlip : LipschitzOnWith C f (closedBall p r))
    (hL : ∀ z ∈ closedBall p r, ‖f z‖ ≤ L) (hy : dist y p ≤ r / 2) (hlen : L * (c - s) ≤ r / 2) :
    ∃ β : ℝ → E, β s = y ∧ ∀ t ∈ Icc s c, HasDerivWithinAt β (f (β t)) (Icc s c) t := by
  have hsub : closedBall y (r / 2) ⊆ closedBall p r := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z y p]
  have hpl : IsPicardLindelof (fun _ => f) (⟨s, le_rfl, hsc⟩ : Icc s c) y ⟨r / 2, by positivity⟩ 0
      L C := by
    refine ⟨fun _ _ => hlip.mono hsub, fun _ _ => continuousOn_const,
      fun _ _ z hz => hL z (hsub hz), ?_⟩
    simp only [NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.2 hsc)]
    exact hlen
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Solutions near an orbit.** If `ψ` solves `ẏ = f(y)` on `[a, b]` inside `U`, then
solutions from every `x` near `ψ a` exist on all of `[a, b]`. -/
theorem eventually_exists_solution (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U) {ψ : ℝ → E}
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (f (ψ t)) (Icc a b) t)
    (hψU : ∀ t ∈ Icc a b, ψ t ∈ U) :
    ∀ᶠ x in 𝓝 (ψ a), ∃ γ : ℝ → E, γ a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t := by
  have hψc : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  have hK : IsCompact (ψ '' Icc a b) := isCompact_Icc.image_of_continuousOn hψc
  obtain ⟨r, hr, C, -, hlip, -, -⟩ :=
    exists_tube_bounds hU hK (fun _ ⟨t, ht, e⟩ => e ▸ hψU t ht) hf hf'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun t ht => ((hf _ (hψU t ht)).continuousAt.comp_continuousWithinAt (hψc t ht)) :
      ContinuousOn (fun t => f (ψ t)) (Icc a b))
  set L : ℝ≥0 := ⟨max B 0 + C * r + 1, by positivity⟩
  have hLpos : (0 : ℝ) < L := by show (0 : ℝ) < max B 0 + C * r + 1; positivity
  have hmem : ∀ t ∈ Icc a b, ψ t ∈ ψ '' Icc a b := fun t ht => ⟨t, ht, rfl⟩
  have hL : ∀ t ∈ Icc a b, ∀ z ∈ closedBall (ψ t) r, ‖f z‖ ≤ L := fun t ht z hz => by
    have h1 := (hlip _ (hmem t ht)).norm_sub_le hz (mem_closedBall_self hr.le)
    have h2 : ‖z - ψ t‖ ≤ r := by rw [← dist_eq_norm]; exact hz
    show ‖f z‖ ≤ max B 0 + C * r + 1
    have hb : ‖f (ψ t)‖ ≤ B := hB t ht
    calc ‖f z‖ ≤ ‖f (ψ t)‖ + ‖f z - f (ψ t)‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ max B 0 + C * r :=
          add_le_add (hb.trans (le_max_left _ _)) (h1.trans (mul_le_mul_of_nonneg_left h2 C.2))
      _ ≤ max B 0 + C * r + 1 := by linarith
  set E₁ := Real.exp (C * (b - a))
  have hE₁ : 0 < E₁ := Real.exp_pos _
  filter_upwards [ball_mem_nhds (ψ a) (div_pos (half_pos hr) hE₁)] with x hx
  have hηE : dist x (ψ a) * E₁ < r / 2 := by
    rw [mem_ball] at hx; exact (lt_div_iff₀ hE₁).1 hx
  -- steps of length `h` with `L h = r / 2`
  set h : ℝ := r / (2 * L)
  have hh : 0 < h := by positivity
  have hLh : (L : ℝ) * h = r / 2 := by simp only [h]; field_simp
  set e : ℕ → ℝ := fun n => min b (a + n * h)
  have he0 : e 0 = a := by simp [e, hab]
  have hae : ∀ n, a ≤ e n := fun n => le_min hab (by nlinarith [n.cast_nonneg (α := ℝ)])
  have heb : ∀ n, e n ≤ b := fun n => min_le_left _ _
  have hmono : ∀ n, e n ≤ e (n + 1) := fun n => min_le_min le_rfl (by push_cast; nlinarith)
  have hstep : ∀ n, (L : ℝ) * (e (n + 1) - e n) ≤ r / 2 := fun n => by
    have h2 : e (n + 1) - e n ≤ h := by
      have h1 : e (n + 1) ≤ a + (n + 1) * h := by push_cast [e]; exact min_le_right _ _
      rcases le_total b (a + n * h) with hb | hb
      · have : e n = b := min_eq_left hb
        linarith [heb (n + 1)]
      · have : e n = a + n * h := min_eq_right hb
        linarith
    nlinarith [L.2]
  -- a solution on `[a, s]` stays in the half tube
  have htube : ∀ s ∈ Icc a b, ∀ γ : ℝ → E, γ a = x →
      (∀ t ∈ Icc a s, HasDerivWithinAt γ (f (γ t)) (Icc a s) t) →
      dist (γ s) (ψ s) ≤ r / 2 := fun s hs γ h0 hγ => by
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have hexp : Real.exp (C * (s - a)) ≤ E₁ :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) C.2)
    have hd := dist_le_of_tube (f := fun _ => f) (a := a) (b := s) (r := r) (C := C)
      (fun t ht => hlip _ (hmem t (hsub ht))) (fun t ht => (hψ t (hsub ht)).mono hsub) hγ
      (by rw [h0]; nlinarith [dist_nonneg (x := x) (y := ψ a)]) s ⟨hs.1, le_rfl⟩
    rw [h0] at hd
    nlinarith [dist_nonneg (x := x) (y := ψ a)]
  have hP : ∀ n : ℕ, ∃ γ : ℝ → E, γ a = x ∧
      ∀ t ∈ Icc a (e n), HasDerivWithinAt γ (f (γ t)) (Icc a (e n)) t := by
    intro n
    induction n with
    | zero =>
      have hE1 : 1 ≤ E₁ := Real.one_le_exp (mul_nonneg C.2 (sub_nonneg.2 hab))
      obtain ⟨γ, h0, hγ⟩ := exists_solution_step (y := x) (le_refl a) hr.le
        (hlip _ (hmem a ⟨le_rfl, hab⟩)) (hL a ⟨le_rfl, hab⟩)
        (by nlinarith [dist_nonneg (x := x) (y := ψ a)]) (by simp; positivity)
      exact ⟨γ, h0, by rw [he0]; exact hγ⟩
    | succ n ih =>
      obtain ⟨γ, h0, hγ⟩ := ih
      have hen : e n ∈ Icc a b := ⟨hae n, heb n⟩
      obtain ⟨β, hβ0, hβ⟩ := exists_solution_step (hmono n) hr.le (hlip _ (hmem _ hen))
        (hL _ hen) (htube _ hen γ h0 hγ) (hstep n)
      refine ⟨fun t => if t ≤ e n then γ t else β t, by simp [hae n, h0], ?_⟩
      exact glue_hasDerivWithinAt hγ hβ hβ0
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / h)
  have heN : e N = b := min_eq_left (by
    have := (div_lt_iff₀ hh).1 hN
    linarith)
  obtain ⟨γ, h0, hγ⟩ := hP N
  exact ⟨γ, h0, by rw [← heN]; exact hγ⟩

/-- A family of solutions through the points near `ψ a` that contains `ψ` itself. -/
theorem exists_flow_family (hab : a ≤ b) (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y) (hf' : ContinuousOn f' U) {ψ : ℝ → E}
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (f (ψ t)) (Icc a b) t)
    (hψU : ∀ t ∈ Icc a b, ψ t ∈ U) :
    ∃ φ : E → ℝ → E, φ (ψ a) = ψ ∧ ∀ᶠ x in 𝓝 (ψ a), φ x a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (f (φ x t)) (Icc a b) t := by
  classical
  set P : E → (ℝ → E) → Prop := fun x γ => γ a = x ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t
  set φ : E → ℝ → E := fun x =>
    if x = ψ a then ψ else if h : ∃ γ, P x γ then h.choose else ψ
  refine ⟨φ, by simp [φ], ?_⟩
  filter_upwards [eventually_exists_solution hab hU hf hf' hψ hψU] with x hx
  by_cases hxa : x = ψ a
  · subst hxa
    have hφψ : φ (ψ a) = ψ := by simp [φ]
    rw [hφψ]; exact ⟨rfl, hψ⟩
  · have hx' : ∃ γ, P x γ := hx
    simp only [φ, hxa, ite_false, hx', ↓reduceDIte]; exact hx'.choose_spec

omit [FiniteDimensional ℝ E] in
/-- A solution of the variational equation carries the field along the orbit:
`M t (f (ψ a)) = f (ψ t)`. -/
theorem variational_apply_field {ψ : ℝ → E} (hf : ∀ y ∈ U, HasFDerivAt f (f' y) y)
    (hf' : ContinuousOn f' U)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (f (ψ t)) (Icc a b) t)
    (hψU : ∀ t ∈ Icc a b, ψ t ∈ U) (hM0 : M a = 1)
    (hM : ∀ t ∈ Icc a b, HasDerivWithinAt M ((f' (ψ t)).comp (M t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, M t (f (ψ a)) = f (ψ t) := by
  have hψc : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.comp hψc hψU)
  set K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => M t (f (ψ a)))
      (f' (ψ t) (M t (f (ψ a)))) (Icc a b) t := fun t ht => by
    simpa using (hM t ht).clm_apply (hasDerivWithinAt_const t _ (f (ψ a)))
  have h2 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => f (ψ t)) (f' (ψ t) (f (ψ t)))
      (Icc a b) t := fun t ht => (hf _ (hψU t ht)).comp_hasDerivWithinAt t (hψ t ht)
  have hmono : ∀ {g g' : ℝ → E},
      (∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t) →
      ∀ t ∈ Ico a b, HasDerivWithinAt g (g' t) (Ici t) t := fun hg t ht =>
    (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  refine fun t ht => ODE_solution_unique_of_mem_Icc_right (v := fun t => f' (ψ t))
    (s := fun _ => univ) (K := K)
    (fun t ht => ((f' (ψ t)).lipschitzWith.weaken (by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))).lipschitzOnWith)
    (fun t ht => (h1 t ht).continuousWithinAt) (hmono h1) (fun _ _ => mem_univ _)
    (fun t ht => (h2 t ht).continuousWithinAt) (hmono h2) (fun _ _ => mem_univ _)
    (by simp [hM0]) ht

end Geomnum
