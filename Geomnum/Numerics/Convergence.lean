/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.OneStep
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Convergence of one-step methods of order one and two

Let `y` solve `ẏ = f(y)` on `[0, T]` inside an open set `U`, and let `u n` be the iterates of a
method with coefficient operators `A i j` and weights `b i`.

* `global_error`: a local error `C h^(p+1)` and the stability factor `1 + κ h` in a tube around `y`
  give the global error `C T exp(κ T) h^p`, and the iterates stay in the tube.
* `local_error_one`: for `∑ b i = 1` the local error is `O(h²)`.
* `local_error_two`: for `∑ b i = 1` and `∑ i, ∑ j, b i A i j = 1/2` it is `O(h³)`. For a
  partitioned method the second condition is `∑ b i a i j = 1/2` and `∑ b i â i j = 1/2`.
* `convergence_order_one` for `f ∈ C¹(U)` and `convergence_order_two` for `f ∈ C²(U)`: for small
  `h` the stage equations have exactly one solution near each iterate, and
  `‖u n - y (n h)‖ ≤ C h^p` for `n h ≤ T`.
-/

open Finset Metric

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

omit [NormedSpace ℝ E] in
/-- **From local to global error.** -/
theorem global_error {p : ℕ} {y : ℝ → E} {u : ℕ → E} {T κ C δ h : ℝ} (hh : 0 < h) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (h0 : u 0 = y 0) (hδ : C * T * Real.exp (κ * T) * h ^ p ≤ δ)
    (hstep : ∀ n : ℕ, (n + 1) * h ≤ T → ‖u n - y (n * h)‖ ≤ δ →
      ‖u (n + 1) - y ((n + 1) * h)‖ ≤ (1 + κ * h) * ‖u n - y (n * h)‖ + C * h ^ (p + 1))
    (n : ℕ) (hn : n * h ≤ T) : ‖u n - y (n * h)‖ ≤ C * T * Real.exp (κ * T) * h ^ p := by
  have key : ∀ n : ℕ, n * h ≤ T →
      ‖u n - y (n * h)‖ ≤ C * (n * h) * Real.exp (κ * (n * h)) * h ^ p := by
    intro n
    induction n with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have hnh : (n : ℝ) * h ≤ T := by nlinarith
      have hn0 : (0 : ℝ) ≤ n * h := by positivity
      have e := ih hnh
      have hle : C * (n * h) * Real.exp (κ * (n * h)) * h ^ p ≤ δ := by
        refine le_trans ?_ hδ
        have hT : 0 ≤ T := hn0.trans hnh
        gcongr
      refine (hstep n hn (e.trans hle)).trans ?_
      have h1 : 1 + κ * h ≤ Real.exp (κ * h) := by linarith [Real.add_one_le_exp (κ * h)]
      have h2 : Real.exp (κ * ((n + 1) * h)) = Real.exp (κ * h) * Real.exp (κ * (n * h)) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : 1 ≤ Real.exp (κ * ((n + 1) * h)) := Real.one_le_exp (by positivity)
      calc (1 + κ * h) * ‖u n - y (n * h)‖ + C * h ^ (p + 1)
          ≤ Real.exp (κ * h) * (C * (n * h) * Real.exp (κ * (n * h)) * h ^ p) +
              C * h ^ (p + 1) * Real.exp (κ * ((n + 1) * h)) := by
            refine add_le_add (by gcongr) ?_
            exact le_mul_of_one_le_right (by positivity) h3
        _ = _ := by rw [h2]; ring
  refine (key n hn).trans ?_
  have hn0 : (0 : ℝ) ≤ n * h := by positivity
  have hT : 0 ≤ T := hn0.trans hn
  gcongr

section Local

variable {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E} {M L N : ℝ}

/-- The solution moves at most `M t`. -/
theorem norm_solution_sub_le {y : ℝ → E} {h : ℝ}
    (hy : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hS : ∀ t ∈ Set.Icc 0 h, y t ∈ S) (hM : ∀ u ∈ S, ‖f u‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖y t - y 0‖ ≤ M * t := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' hy
    (fun s hs => hM _ (hS s (Set.Ico_subset_Icc_self hs))) t ht
  simpa using this

/-- If `r' = g` on `[0, h]`, `r 0 = 0` and `‖g‖ ≤ c`, then `‖r h‖ ≤ c h`. -/
theorem norm_le_of_deriv_bound {r g : ℝ → E} {h c : ℝ} (hh : 0 ≤ h)
    (hr : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt r (g t) (Set.Icc 0 h) t) (h0 : r 0 = 0)
    (hg : ∀ t ∈ Set.Icc 0 h, ‖g t‖ ≤ c) : ‖r h‖ ≤ c * h := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' hr
    (fun s hs => hg s (Set.Ico_subset_Icc_self hs)) h ⟨hh, le_rfl⟩
  simpa [h0] using this

theorem lipschitz_of_deriv (hS : Convex ℝ S) (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u)
    (hL : ∀ u ∈ S, ‖f' u‖ ≤ L) {u v : E} (hu : u ∈ S) (hv : v ∈ S) :
    ‖f v - f u‖ ≤ L * ‖v - u‖ :=
  hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun w hw => (hf w hw).hasFDerivWithinAt) hL
    hu hv

theorem taylor_of_deriv (hS : Convex ℝ S) (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u)
    (hN0 : 0 ≤ N) (hN : ∀ u ∈ S, ∀ v ∈ S, ‖f' u - f' v‖ ≤ N * ‖u - v‖) {u v : E} (hu : u ∈ S)
    (hv : v ∈ S) : ‖f v - f u - f' u (v - u)‖ ≤ N * ‖v - u‖ ^ 2 := by
  -- on the segment every derivative is within `N ‖v - u‖` of `f' u`
  have hseg : segment ℝ u v ⊆ S := hS.segment_subset hu hv
  have := (convex_segment (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := f' u)
    (f := f) (f' := f') (C := N * ‖v - u‖)
    (fun w hw => (hf w (hseg hw)).hasFDerivWithinAt) (fun w hw => (hN w (hseg hw) u hu).trans <| by
      gcongr
      exact norm_sub_le_of_mem_segment hw) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  calc _ ≤ N * ‖v - u‖ * ‖v - u‖ := this
    _ = _ := by ring

variable {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} {α β h : ℝ} {Y : Fin s → E}

theorem norm_weighted_le (hβ : ∑ i, |b i| ≤ β) {c : ℝ} (hc : 0 ≤ c) {v : Fin s → E}
    (hv : ∀ i, ‖v i‖ ≤ c) : ‖∑ i, b i • v i‖ ≤ β * c :=
  calc ‖∑ i, b i • v i‖ ≤ ∑ i, |b i| * c := (norm_sum_le _ _).trans <| sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hv i
    _ = (∑ i, |b i|) * c := by rw [sum_mul]
    _ ≤ β * c := by gcongr

theorem norm_stage_sub_le (hh : 0 ≤ h) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ S, ‖f u‖ ≤ M) {x : E} (hYS : ∀ i, Y i ∈ S)
    (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) (i : Fin s) : ‖Y i - x‖ ≤ α * M * h := by
  have e : Y i - x = h • ∑ j, A i j (f (Y j)) := by
    conv_lhs => rw [hY i]
    abel
  rw [e, norm_smul, Real.norm_of_nonneg hh]
  calc h * _ ≤ h * (α * M) := by
        gcongr; exact norm_sum_apply_le (hA i) hM0 fun j => hM _ (hYS j)
    _ = _ := by ring

/-- **Local error of order one**: `(1 + α β) L M h²`. -/
theorem local_error_one (hS : Convex ℝ S) (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u)
    (hM0 : 0 ≤ M) (hM : ∀ u ∈ S, ‖f u‖ ≤ M) (hL0 : 0 ≤ L) (hL : ∀ u ∈ S, ‖f' u‖ ≤ L)
    (hα : 0 ≤ α) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hb : ∑ i, b i = 1)
    {y : ℝ → E} (hh : 0 ≤ h) (hy : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hyS : ∀ t ∈ Set.Icc 0 h, y t ∈ S) (hYS : ∀ i, Y i ∈ S)
    (hY : ∀ i, Y i = y 0 + h • ∑ j, A i j (f (Y j))) :
    ‖y 0 + h • ∑ i, b i • f (Y i) - y h‖ ≤ (1 + α * β) * L * M * h ^ 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh⟩
  have hβ0 : 0 ≤ β := (sum_nonneg fun i _ => abs_nonneg _).trans hβ
  have e1 : ‖y h - y 0 - h • f (y 0)‖ ≤ L * M * h * h := by
    refine norm_le_of_deriv_bound (r := fun t => y t - y 0 - t • f (y 0))
      (g := fun t => f (y t) - f (y 0)) hh (fun t ht => ?_) (by simp) fun t ht => ?_
    · have := ((hy t ht).sub_const (y 0)).fun_sub
        (((hasDerivAt_id t).smul_const (f (y 0))).hasDerivWithinAt (s := Set.Icc 0 h))
      simpa using this
    · calc _ ≤ L * ‖y t - y 0‖ := lipschitz_of_deriv hS hf hL (hyS 0 h0) (hyS t ht)
        _ ≤ L * (M * h) := by
          gcongr
          exact (norm_solution_sub_le hy hyS hM ht).trans (by gcongr; exact ht.2)
        _ = _ := by ring
  have e2 : ‖∑ i, b i • (f (Y i) - f (y 0))‖ ≤ β * (L * (α * M * h)) :=
    norm_weighted_le hβ (by positivity) fun i =>
      (lipschitz_of_deriv hS hf hL (hyS 0 h0) (hYS i)).trans <| by
        gcongr; exact norm_stage_sub_le hh hA hM0 hM hYS hY i
  have e : y 0 + h • ∑ i, b i • f (Y i) - y h =
      h • ∑ i, b i • (f (Y i) - f (y 0)) - (y h - y 0 - h • f (y 0)) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hb, one_smul]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hh]
  calc _ ≤ h * (β * (L * (α * M * h))) + L * M * h * h := by gcongr
    _ = _ := by ring

/-- **Local error of order two.** -/
theorem local_error_two (hS : Convex ℝ S) (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u)
    (hM0 : 0 ≤ M) (hM : ∀ u ∈ S, ‖f u‖ ≤ M) (hL0 : 0 ≤ L) (hL : ∀ u ∈ S, ‖f' u‖ ≤ L)
    (hN0 : 0 ≤ N) (hN : ∀ u ∈ S, ∀ v ∈ S, ‖f' u - f' v‖ ≤ N * ‖u - v‖)
    (hα : 0 ≤ α) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hb : ∑ i, b i = 1)
    (hbA : ∀ v, ∑ i, b i • ∑ j, A i j v = (1 / 2 : ℝ) • v)
    {y : ℝ → E} (hh : 0 ≤ h) (hy : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hyS : ∀ t ∈ Set.Icc 0 h, y t ∈ S) (hYS : ∀ i, Y i ∈ S)
    (hY : ∀ i, Y i = y 0 + h • ∑ j, A i j (f (Y j))) :
    ‖y 0 + h • ∑ i, b i • f (Y i) - y h‖ ≤
      (1 + α ^ 2 * β) * (N * M ^ 2 + L ^ 2 * M) * h ^ 3 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh⟩
  have hβ0 : 0 ≤ β := (sum_nonneg fun i _ => abs_nonneg _).trans hβ
  set F := f (y 0) with hF
  set D := f' (y 0) with hD
  have hDL : ‖D‖ ≤ L := hL _ (hyS 0 h0)
  -- the exact solution
  have a1 : ∀ t ∈ Set.Icc 0 h, ‖y t - y 0 - t • F‖ ≤ L * M * h * h := fun t ht => by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht.2
    have : ‖y t - y 0 - t • F‖ ≤ L * M * h * t := by
      refine norm_le_of_deriv_bound (r := fun t => y t - y 0 - t • F)
        (g := fun t => f (y t) - F) ht.1 (fun τ hτ => ?_) (by simp) fun τ hτ => ?_
      · have := (((hy τ (hsub hτ)).mono hsub).sub_const (y 0)).fun_sub
          (((hasDerivAt_id τ).smul_const F).hasDerivWithinAt (s := Set.Icc 0 t))
        simpa using this
      · calc _ ≤ L * ‖y τ - y 0‖ := lipschitz_of_deriv hS hf hL (hyS 0 h0) (hyS τ (hsub hτ))
          _ ≤ L * (M * h) := by
            gcongr
            exact (norm_solution_sub_le hy hyS hM (hsub hτ)).trans (by gcongr; exact (hsub hτ).2)
          _ = _ := by ring
    exact this.trans (by gcongr; exact ht.2)
  have a2 : ‖y h - y 0 - h • F - (h ^ 2 / 2) • D F‖ ≤ (N * M ^ 2 + L ^ 2 * M) * h ^ 2 * h := by
    refine norm_le_of_deriv_bound (r := fun t => y t - y 0 - t • F - (t ^ 2 / 2) • D F)
      (g := fun t => f (y t) - F - t • D F) hh (fun t ht => ?_) (by simp) fun t ht => ?_
    · have h1 := ((hy t ht).sub_const (y 0)).fun_sub
        (((hasDerivAt_id t).smul_const F).hasDerivWithinAt (s := Set.Icc 0 h))
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        refine HasDerivAt.congr_deriv ((hasDerivAt_pow 2 t).div_const 2) ?_
        simp
      have := h1.fun_sub ((h2.smul_const (D F)).hasDerivWithinAt (s := Set.Icc 0 h))
      simpa using this
    · have e : f (y t) - F - t • D F =
          (f (y t) - F - D (y t - y 0)) + D (y t - y 0 - t • F) := by
        simp only [map_sub, map_smul]; abel
      have h1 := taylor_of_deriv hS hf hN0 hN (hyS 0 h0) (hyS t ht)
      have h2 : ‖y t - y 0‖ ≤ M * h :=
        (norm_solution_sub_le hy hyS hM ht).trans (by gcongr; exact ht.2)
      rw [e]
      calc _ ≤ N * ‖y t - y 0‖ ^ 2 + ‖D‖ * ‖y t - y 0 - t • F‖ :=
            (norm_add_le _ _).trans (add_le_add h1 (D.le_opNorm _))
        _ ≤ N * (M * h) ^ 2 + L * (L * M * h * h) := by gcongr; exact a1 t ht
        _ = _ := by ring
  -- the numerical step
  have b1 : ∀ i, ‖Y i - y 0‖ ≤ α * M * h := norm_stage_sub_le hh hA hM0 hM hYS hY
  have b2 : ∀ i, ‖Y i - y 0 - h • ∑ j, A i j F‖ ≤ h * (α * (L * (α * M * h))) := fun i => by
    have e : Y i - y 0 - h • ∑ j, A i j F = h • ∑ j, A i j (f (Y j) - F) := by
      conv_lhs => rw [hY i]
      simp only [map_sub, sum_sub_distrib, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg hh]
    gcongr
    exact norm_sum_apply_le (hA i) (by positivity) fun j =>
      (lipschitz_of_deriv hS hf hL (hyS 0 h0) (hYS j)).trans (by gcongr; exact b1 j)
  have b3 : ∀ i, ‖f (Y i) - F - h • D (∑ j, A i j F)‖ ≤
      N * (α * M * h) ^ 2 + L * (h * (α * (L * (α * M * h)))) := fun i => by
    have e : f (Y i) - F - h • D (∑ j, A i j F) =
        (f (Y i) - F - D (Y i - y 0)) + D (Y i - y 0 - h • ∑ j, A i j F) := by
      simp only [map_sub, map_smul]; abel
    rw [e]
    calc _ ≤ N * ‖Y i - y 0‖ ^ 2 + ‖D‖ * ‖Y i - y 0 - h • ∑ j, A i j F‖ :=
          (norm_add_le _ _).trans (add_le_add
            (taylor_of_deriv hS hf hN0 hN (hyS 0 h0) (hYS i)) (D.le_opNorm _))
      _ ≤ _ := by
        gcongr
        · exact b1 i
        · exact b2 i
  have hsum : ∑ i, b i • (h • D (∑ j, A i j F)) = (h / 2) • D F := by
    have := congrArg D (hbA F)
    simp only [map_sum, map_smul] at this ⊢
    have e : ∀ i, b i • h • ∑ j, D (A i j F) = h • b i • ∑ j, D (A i j F) := fun i =>
      smul_comm _ _ _
    simp only [e, ← smul_sum, this]
    rw [smul_smul]; congr 1; ring
  have b4 : ‖∑ i, b i • (f (Y i) - F - h • D (∑ j, A i j F))‖ ≤
      β * (N * (α * M * h) ^ 2 + L * (h * (α * (L * (α * M * h))))) :=
    norm_weighted_le hβ (by positivity) b3
  have e : y 0 + h • ∑ i, b i • f (Y i) - y h =
      h • ∑ i, b i • (f (Y i) - F - h • D (∑ j, A i j F)) -
        (y h - y 0 - h • F - (h ^ 2 / 2) • D F) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hb, one_smul] at hsum ⊢
    rw [hsum, smul_smul, show h * (h / 2) = h ^ 2 / 2 by ring]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hh]
  calc _ ≤ h * (β * (N * (α * M * h) ^ 2 + L * (h * (α * (L * (α * M * h)))))) +
        (N * M ^ 2 + L ^ 2 * M) * h ^ 2 * h := by gcongr
    _ = _ := by ring

/-- The increments of two steps with stages where `f` is `L`-Lipschitz. -/
theorem step_increment {K : Set E} (hL0 : 0 ≤ L)
    (hL : ∀ u ∈ K, ∀ v ∈ K, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hh : 0 ≤ h) (hsmall : h * α * L ≤ 1 / 2)
    {x x' : E} {Y' : Fin s → E} (hYK : ∀ i, Y i ∈ K) (hYK' : ∀ i, Y' i ∈ K)
    (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)))
    (hY' : ∀ i, Y' i = x' + h • ∑ j, A i j (f (Y' j))) :
    ‖(x + h • ∑ i, b i • f (Y i)) - (x' + h • ∑ i, b i • f (Y' i)) - (x - x')‖ ≤
      2 * β * L * h * ‖x - x'‖ := by
  have hβ0 : 0 ≤ β := (sum_nonneg fun i _ => abs_nonneg _).trans hβ
  have hf : ∀ j, ‖f (Y j) - f (Y' j)‖ ≤ L * ‖Y - Y'‖ := fun j =>
    (hL _ (hYK j) _ (hYK' j)).trans (by gcongr; exact norm_le_pi_norm (Y - Y') j)
  have h1 : ‖Y - Y'‖ ≤ 2 * ‖x - x'‖ := by
    have : ‖Y - Y'‖ ≤ ‖x - x'‖ + h * (α * (L * ‖Y - Y'‖)) := by
      refine (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_
      · rcases isEmpty_or_nonempty (Fin s) with he | ⟨⟨i⟩⟩
        · have : ‖Y - Y'‖ = 0 := by rw [Subsingleton.elim (Y - Y') 0, norm_zero]
          rw [this]; simp
        · have : 0 ≤ α := (sum_nonneg fun j _ => norm_nonneg (A i j)).trans (hA i)
          positivity
      · have e : (Y - Y') i = (x - x') + h • ∑ j, A i j (f (Y j) - f (Y' j)) := by
          simp only [Pi.sub_apply, map_sub, sum_sub_distrib, smul_sub]
          conv_lhs => rw [hY i, hY' i]
          abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hh]
        gcongr
        exact norm_sum_apply_le (hA i) (by positivity) hf
    nlinarith [norm_nonneg (Y - Y'), mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y - Y'))]
  have e : (x + h • ∑ i, b i • f (Y i)) - (x' + h • ∑ i, b i • f (Y' i)) - (x - x') =
      h • ∑ i, b i • (f (Y i) - f (Y' i)) := by
    simp only [smul_sub, sum_sub_distrib]; abel
  rw [e, norm_smul, Real.norm_of_nonneg hh]
  calc _ ≤ h * (β * (L * (2 * ‖x - x'‖))) := by
        gcongr
        exact norm_weighted_le hβ (by positivity) fun i => (hf i).trans (by gcongr)
    _ = _ := by ring

/-- **Stability**: two steps with stages where `f` is `L`-Lipschitz. -/
theorem step_stability {K : Set E} (hL0 : 0 ≤ L)
    (hL : ∀ u ∈ K, ∀ v ∈ K, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hβ : ∑ i, |b i| ≤ β) (hh : 0 ≤ h) (hsmall : h * α * L ≤ 1 / 2)
    {x x' : E} {Y' : Fin s → E} (hYK : ∀ i, Y i ∈ K) (hYK' : ∀ i, Y' i ∈ K)
    (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)))
    (hY' : ∀ i, Y' i = x' + h • ∑ j, A i j (f (Y' j))) :
    ‖(x + h • ∑ i, b i • f (Y i)) - (x' + h • ∑ i, b i • f (Y' i))‖ ≤
      (1 + 2 * β * L * h) * ‖x - x'‖ := by
  have h1 := step_increment (b := b) hL0 hL hA hβ hh hsmall hYK hYK' hY hY'
  have h2 := norm_le_norm_sub_add ((x + h • ∑ i, b i • f (Y i)) - (x' + h • ∑ i, b i • f (Y' i))) (x - x')
  linarith

end Local

section Global

open Set in
/-- The bounds on a tube around a compact set on which the proofs rest. -/
theorem exists_tube [FiniteDimensional ℝ E] {f : E → E} {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ δ > 0, ∃ M ≥ 0, ∃ L ≥ 0, IsCompact (cthickening (2 * δ) K) ∧ cthickening (2 * δ) K ⊆ U ∧
      (∀ u ∈ cthickening (2 * δ) K, ‖f u‖ ≤ M ∧ ‖fderiv ℝ f u‖ ≤ L) ∧
      ∀ u ∈ cthickening (2 * δ) K, ∀ v ∈ cthickening (2 * δ) K, ‖f u - f v‖ ≤ L * ‖u - v‖ := by
  have := FiniteDimensional.proper_real E
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have e : 2 * (ε / 2) = ε := by ring
  have hc : IsCompact (cthickening ε K) := hK.cthickening
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨L₁, hL₁⟩ := hc.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  have hloc : LocallyLipschitzOn (cthickening ε K) f := fun u hu => by
    obtain ⟨C, t, ht, hC⟩ :=
      (hf.contDiffAt (hU.mem_nhds (hsub hu))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨L₂, hL₂⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  refine ⟨ε / 2, by positivity, max M 0, le_max_right _ _, max L₁ L₂, le_max_of_le_right L₂.2, ?_⟩
  rw [e]
  refine ⟨hc, hsub, fun u hu => ⟨(hM u hu).trans (le_max_left _ _),
    (hL₁ u hu).trans (le_max_left _ _)⟩, fun u hu v hv => ?_⟩
  have := hL₂.dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at this
  exact this.trans (by gcongr; exact le_max_right _ _)

variable {f : E → E} {U : Set E} {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} {y : ℝ → E}
  {T : ℝ}

/-- The statement of convergence of order `p` along `y` on `[0, T]`: for small `δ` and step sizes
`h ≤ h₀(δ)` every sequence of steps with stages within `δ` of the current point satisfies the error
bound, and such a sequence exists. -/
def ConvergesWithOrder (p : ℕ) (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E)
    (y : ℝ → E) (T : ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ h₀ > 0, ∃ C, ∀ h, 0 < h → h ≤ h₀ →
    (∀ u : ℕ → E, u 0 = y 0 →
      (∀ n : ℕ, (n + 1) * h ≤ T → IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1))) →
      ∀ n : ℕ, n * h ≤ T → ‖u n - y (n * h)‖ ≤ C * h ^ p) ∧
    ∃ u : ℕ → E, u 0 = y 0 ∧
      ∀ n : ℕ, (n + 1) * h ≤ T → IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1))

/-- Convergence from a local error bound, for one tube radius `δ`. -/
theorem convergence_of_local [CompleteSpace E] {p : ℕ} (hp : p ≠ 0) (hT : 0 ≤ T)
    {δ M L : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u‖ ≤ M)
    (hL : ∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T),
      ∀ v ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u - f v‖ ≤ L * ‖u - v‖)
    {C : ℝ} (hC : 0 ≤ C)
    (hloc : ∀ t h, 0 ≤ t → 0 < h → t + h ≤ T → M * h ≤ δ → ∀ Y : Fin s → E,
      (∀ i, Y i ∈ closedBall (y t) δ) → (∀ i, Y i = y t + h • ∑ j, A i j (f (Y j))) →
      ‖y t + h • ∑ i, b i • f (Y i) - y (t + h)‖ ≤ C * h ^ (p + 1)) :
    ∃ h₀ > 0, ∃ C, ∀ h, 0 < h → h ≤ h₀ →
    (∀ u : ℕ → E, u 0 = y 0 →
      (∀ n : ℕ, (n + 1) * h ≤ T → IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1))) →
      ∀ n : ℕ, n * h ≤ T → ‖u n - y (n * h)‖ ≤ C * h ^ p) ∧
    ∃ u : ℕ → E, u 0 = y 0 ∧
      ∀ n : ℕ, (n + 1) * h ≤ T → IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1)) := by
  classical
  set α : ℝ := ∑ i, ∑ j, ‖A i j‖ with hα
  have hα0 : 0 ≤ α := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ α := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  set β : ℝ := ∑ i, |b i|
  have hβ0 : 0 ≤ β := sum_nonneg fun i _ => abs_nonneg _
  set κ : ℝ := 2 * β * L
  have hκ : 0 ≤ κ := by positivity
  set B : ℝ := C * T * Real.exp (κ * T) with hB
  have hB0 : 0 ≤ B := by positivity
  set q : ℝ := M / δ + α * M / δ + 2 * α * L + B / δ + 1 with hq
  have hq1 : 1 ≤ q := by
    have : 0 ≤ M / δ + α * M / δ + 2 * α * L + B / δ := by positivity
    linarith
  have hq0 : 0 < q := by linarith
  have small : ∀ {h c : ℝ}, 0 < h → h ≤ q⁻¹ → c ≤ q → h * c ≤ 1 := fun {h c} hh hle hc => by
    calc h * c ≤ h * q := by gcongr
      _ ≤ q⁻¹ * q := by gcongr
      _ = 1 := inv_mul_cancel₀ hq0.ne'
  have p1 : 0 ≤ M / δ := by positivity
  have p2 : 0 ≤ α * M / δ := by positivity
  have p3 : 0 ≤ 2 * α * L := by positivity
  have p4 : 0 ≤ B / δ := by positivity
  have scale : ∀ {h c : ℝ}, h * (c / δ) ≤ 1 → h * c ≤ δ := fun {h c} hle => by
    have : h * c = h * (c / δ) * δ := by field_simp
    rw [this]; nlinarith
  refine ⟨q⁻¹, by positivity, B, fun h hh hle => ?_⟩
  have hMh : M * h ≤ δ := by
    rw [mul_comm]; exact scale (small hh hle (by linarith))
  have hAM : h * (α * M) ≤ δ := scale (small hh hle (by linarith))
  have hAL : h * (2 * α * L) ≤ 1 := small hh hle (by linarith)
  have hAL' : h * α * L ≤ 1 / 2 := by linarith
  have hh1 : h ≤ 1 := by simpa using small hh hle hq1
  have hBh : B * h ^ p ≤ δ := by
    have h1 : h ^ p ≤ h := pow_le_of_le_one hh.le hh1 hp
    calc B * h ^ p ≤ B * h := by gcongr
      _ = h * B := mul_comm _ _
      _ ≤ δ := scale (small hh hle (by linarith))
  have tube : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {w : E}, ‖w - y t‖ ≤ δ →
      closedBall w δ ⊆ cthickening (2 * δ) (y '' Set.Icc 0 T) := fun {t} ht {w} hw v hv => by
    refine mem_cthickening_of_dist_le v (y t) _ _ ⟨t, ht, rfl⟩ ?_
    rw [mem_closedBall, dist_eq_norm] at hv
    calc dist v (y t) ≤ ‖v - w‖ + ‖w - y t‖ := by
          rw [dist_eq_norm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ := by linarith
  have ex : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ {w : E}, ‖w - y t‖ ≤ δ →
      ∃ Y : Fin s → E, (∀ i, Y i ∈ closedBall w δ) ∧ ∀ i, Y i = w + h • ∑ j, A i j (f (Y j)) :=
    fun {t} ht {w} hw => by
      have hs := tube ht hw
      refine exists_stages_ball hδ.le (fun u hu => hM u (hs hu))
        (fun u hu v hv => hL u (hs hu) v (hs hv)) hL0 hα0 hA ?_ ?_
      · rwa [abs_of_pos hh, mul_assoc]
      · rw [abs_of_pos hh]; linarith
  have stepb : ∀ {n : ℕ}, (n + 1) * h ≤ T → ∀ {w w' : E}, ‖w - y (n * h)‖ ≤ δ →
      IsStep A b f (closedBall w δ) h w w' →
      ‖w' - y ((n + 1) * h)‖ ≤ (1 + κ * h) * ‖w - y (n * h)‖ + C * h ^ (p + 1) := by
    intro n hn w w' hw ⟨Y, hYb, hY, hy'⟩
    have ht0 : (0 : ℝ) ≤ n * h := by positivity
    have ht : (n * h : ℝ) ∈ Set.Icc 0 T := ⟨ht0, by nlinarith⟩
    have hself : ‖y (n * h) - y (n * h)‖ ≤ δ := by simpa using hδ.le
    obtain ⟨Z, hZb, hZ⟩ := ex ht hself
    have h1 := step_stability (b := b) hL0 hL hA le_rfl hh.le hAL'
      (fun i => tube ht hw (hYb i)) (fun i => tube ht hself (hZb i)) hY hZ
    have h2 := hloc (n * h) h ht0 hh (by linarith) hMh Z hZb hZ
    have e : (n : ℝ) * h + h = (n + 1) * h := by ring
    rw [e] at h2
    rw [hy']
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2
  constructor
  · intro u h0 hu n hn
    exact global_error hh hκ hC h0 hBh (fun n hn hle => stepb hn hle (hu n hn)) n hn
  · set st : E → E := fun x => if hx : ∃ z, IsStep A b f (closedBall x δ) h x z then hx.choose
      else x with hst
    set u : ℕ → E := fun n => st^[n] (y 0) with hu
    have hsucc : ∀ n, u (n + 1) = st (u n) := fun n => Function.iterate_succ_apply' _ _ _
    have good : ∀ n : ℕ, (n + 1) * h ≤ T → ‖u n - y (n * h)‖ ≤ δ →
        IsStep A b f (closedBall (u n) δ) h (u n) (u (n + 1)) := fun n hn hle => by
      have ht : (n * h : ℝ) ∈ Set.Icc 0 T := ⟨by positivity, by nlinarith⟩
      obtain ⟨Y, hYb, hY⟩ := ex ht hle
      have hx : ∃ z, IsStep A b f (closedBall (u n) δ) h (u n) z := ⟨_, Y, hYb, hY, rfl⟩
      rw [hsucc]
      simp only [hst, hx, ↓reduceDIte]
      exact hx.choose_spec
    refine ⟨u, rfl, fun n hn => good n hn ?_⟩
    exact (global_error hh hκ hC rfl hBh (fun n hn hle => stepb hn hle (good n hn hle)) n
      (by nlinarith)).trans hBh

/-- Convergence from a local error bound for the steps that start on the solution. -/
theorem convergesWithOrder_of_local [CompleteSpace E] {p : ℕ} (hp : p ≠ 0) (hT : 0 ≤ T)
    {δ M L : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u‖ ≤ M)
    (hL : ∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T),
      ∀ v ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u - f v‖ ≤ L * ‖u - v‖)
    {C : ℝ} (hC : 0 ≤ C)
    (hloc : ∀ t h, 0 ≤ t → 0 < h → t + h ≤ T → M * h ≤ δ → ∀ Y : Fin s → E,
      (∀ i, Y i ∈ closedBall (y t) δ) → (∀ i, Y i = y t + h • ∑ j, A i j (f (Y j))) →
      ‖y t + h • ∑ i, b i • f (Y i) - y (t + h)‖ ≤ C * h ^ (p + 1)) :
    ConvergesWithOrder p A b f y T := by
  refine ⟨δ, hδ, fun δ' hδ' hle => ?_⟩
  have hsub : cthickening (2 * δ') (y '' Set.Icc 0 T) ⊆ cthickening (2 * δ) (y '' Set.Icc 0 T) :=
    cthickening_mono (by linarith) _
  exact convergence_of_local hp hT hδ' hM0 hL0 (fun u hu => hM u (hsub hu))
    (fun u hu v hv => hL u (hsub hu) v (hsub hv)) hC fun t h ht hh hth hMh Y hYb hY =>
      hloc t h ht hh hth (hMh.trans hle) Y (fun i => closedBall_subset_closedBall hle (hYb i)) hY

/-- Local error `O(hᵖ⁺¹)` of the steps that start on `y`, with the bounds of `f` on a tube of radius `2 δ`. -/
def LocalOrder (p : ℕ) (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (y : ℝ → E) (T : ℝ) :
    Prop :=
  ∃ δ > 0, ∃ M ≥ 0, ∃ L ≥ 0, ∃ C ≥ 0, (∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u‖ ≤ M) ∧
    (∀ u ∈ cthickening (2 * δ) (y '' Set.Icc 0 T),
      ∀ v ∈ cthickening (2 * δ) (y '' Set.Icc 0 T), ‖f u - f v‖ ≤ L * ‖u - v‖) ∧
    ∀ t h, 0 ≤ t → 0 < h → t + h ≤ T → M * h ≤ δ → ∀ Y : Fin s → E,
      (∀ i, Y i ∈ closedBall (y t) δ) → (∀ i, Y i = y t + h • ∑ j, A i j (f (Y j))) →
      ‖y t + h • ∑ i, b i • f (Y i) - y (t + h)‖ ≤ C * h ^ (p + 1)

theorem LocalOrder.converges [CompleteSpace E] {p : ℕ} (hp : p ≠ 0) (hT : 0 ≤ T)
    (H : LocalOrder p A b f y T) : ConvergesWithOrder p A b f y T := by
  obtain ⟨δ, hδ, M, hM0, L, hL0, C, hC, hM, hL, hloc⟩ := H
  exact convergesWithOrder_of_local hp hT hδ hM0 hL0 hM hL hC hloc

/-- Restriction of the solution to one step, shifted to start at `0`. -/
theorem solution_shift {t h : ℝ} (ht : 0 ≤ t) (hth : t + h ≤ T)
    (hy : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y τ)) (Set.Icc 0 T) τ) :
    ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt (fun τ => y (t + τ)) (f (y (t + τ))) (Set.Icc 0 h) τ := by
  intro τ hτ
  have hmaps : Set.MapsTo (fun τ => t + τ) (Set.Icc 0 h) (Set.Icc 0 T) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have := (hy _ (hmaps hτ)).scomp τ (((hasDerivAt_id τ).const_add t).hasDerivWithinAt
    (s := Set.Icc 0 h)) hmaps
  simpa [Function.comp_def] using this

variable [FiniteDimensional ℝ E]

/-- **Order one** for `f ∈ C¹(U)` and `∑ b i = 1`. -/
theorem convergence_order_one (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hb : ∑ i, b i = 1)
    (hT : 0 ≤ T) (hy : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t)
    (hyU : ∀ t ∈ Set.Icc 0 T, y t ∈ U) : ConvergesWithOrder 1 A b f y T := by
  have := FiniteDimensional.completeSpace ℝ E
  have hK : IsCompact (y '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨δ, hδ, M, hM0, L, hL0, -, hsub, hML, hL⟩ :=
    exists_tube hU hK (by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht) hf
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  refine convergesWithOrder_of_local (C := (1 + (∑ i, ∑ j, ‖A i j‖) * ∑ i, |b i|) * L * M)
    one_ne_zero hT hδ hM0 hL0 (fun u hu => (hML u hu).1) hL (by positivity) ?_
  intro t h ht hh hth hMh Y hYb hY
  have htT : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
  have hball : closedBall (y t) δ ⊆ cthickening (2 * δ) (y '' Set.Icc 0 T) := fun v hv =>
    mem_cthickening_of_dist_le v (y t) _ _ ⟨t, htT, rfl⟩ (hv.trans (by linarith))
  have hsol := solution_shift ht hth hy
  have hyb : ∀ τ ∈ Set.Icc 0 h, y (t + τ) ∈ closedBall (y t) δ := fun τ hτ => by
    have := norm_solution_sub_le (S := cthickening (2 * δ) (y '' Set.Icc 0 T)) hsol
      (fun σ hσ => self_subset_cthickening _
        ⟨t + σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, rfl⟩) (fun u hu => (hML u hu).1) hτ
    rw [add_zero] at this
    rw [mem_closedBall, dist_eq_norm]
    exact this.trans ((mul_le_mul_of_nonneg_left hτ.2 hM0).trans hMh)
  have := local_error_one (S := closedBall (y t) δ) (convex_closedBall _ _)
    (fun u hu => ((hf.contDiffAt (hU.mem_nhds (hsub (hball hu)))).differentiableAt
      one_ne_zero).hasFDerivAt) hM0 (fun u hu => (hML u (hball hu)).1) hL0
    (fun u hu => (hML u (hball hu)).2) hα0 hA le_rfl hb hh.le hsol hyb hYb (by simpa using hY)
  simpa using this

/-- **Order two** for `f ∈ C²(U)`, `∑ b i = 1` and `∑ i, ∑ j, b i A i j = 1/2`. -/
theorem convergence_order_two (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hb : ∑ i, b i = 1)
    (hbA : ∀ v, ∑ i, b i • ∑ j, A i j v = (1 / 2 : ℝ) • v) (hT : 0 ≤ T)
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t)
    (hyU : ∀ t ∈ Set.Icc 0 T, y t ∈ U) : ConvergesWithOrder 2 A b f y T := by
  have := FiniteDimensional.completeSpace ℝ E
  have hK : IsCompact (y '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn fun t ht => (hy t ht).continuousWithinAt
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  obtain ⟨δ, hδ, M, hM0, L, hL0, hc, hsub, hML, hL⟩ :=
    exists_tube hU hK (by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht) hf1
  -- the derivative is Lipschitz on the tube
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hloc : LocallyLipschitzOn (cthickening (2 * δ) (y '' Set.Icc 0 T)) (fderiv ℝ f) :=
    fun u hu => by
      obtain ⟨C, t, ht, hC⟩ := (hf'.contDiffAt (hU.mem_nhds (hsub hu))).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨N, hN⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hα0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  refine convergesWithOrder_of_local
    (C := (1 + (∑ i, ∑ j, ‖A i j‖) ^ 2 * ∑ i, |b i|) * (N * M ^ 2 + L ^ 2 * M))
    two_ne_zero hT hδ hM0 hL0 (fun u hu => (hML u hu).1) hL (by positivity) ?_
  intro t h ht hh hth hMh Y hYb hY
  have htT : t ∈ Set.Icc 0 T := ⟨ht, by linarith⟩
  have hball : closedBall (y t) δ ⊆ cthickening (2 * δ) (y '' Set.Icc 0 T) := fun v hv =>
    mem_cthickening_of_dist_le v (y t) _ _ ⟨t, htT, rfl⟩ (hv.trans (by linarith))
  have hsol := solution_shift ht hth hy
  have hyb : ∀ τ ∈ Set.Icc 0 h, y (t + τ) ∈ closedBall (y t) δ := fun τ hτ => by
    have := norm_solution_sub_le (S := cthickening (2 * δ) (y '' Set.Icc 0 T)) hsol
      (fun σ hσ => self_subset_cthickening _
        ⟨t + σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, rfl⟩) (fun u hu => (hML u hu).1) hτ
    rw [add_zero] at this
    rw [mem_closedBall, dist_eq_norm]
    exact this.trans ((mul_le_mul_of_nonneg_left hτ.2 hM0).trans hMh)
  have := local_error_two (S := closedBall (y t) δ) (convex_closedBall _ _)
    (fun u hu => ((hf.contDiffAt (hU.mem_nhds (hsub (hball hu)))).differentiableAt
      two_ne_zero).hasFDerivAt) hM0 (fun u hu => (hML u (hball hu)).1) hL0
    (fun u hu => (hML u (hball hu)).2) N.2
    (fun u hu v hv => by
      have := hN.dist_le_mul u (hball hu) v (hball hv)
      rwa [dist_eq_norm, dist_eq_norm] at this)
    hα0 hA le_rfl hb hbA hh.le hsol hyb hYb (by simpa using hY)
  simpa using this

end Global

end Geomnum
