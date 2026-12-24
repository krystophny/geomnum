/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Remainder estimates with explicit or uniform constants

* `norm_central_difference_le`: `‖f y + f y' - 2 f z‖ ≤ K ‖y + y' - 2z‖ + K (‖y-z‖² + ‖y'-z‖²)` for
  `f` with derivative bounded and Lipschitz with constant `K`.
* `norm_symm_sub_le`, `norm_symm_add_le`: the central difference `Y(t+s) - Y(t-s) - 2s Y'(t)` and
  the second difference `Y(t+s) + Y(t-s) - 2 Y(t)` of a curve on a closed interval, bounded through
  the oscillation of `Y'`.
* `implicit_gronwall`: `a (k+1) ≤ a k + λ (a (k+1) + a k) + η` with `λ ≤ 1/2` gives
  `a n ≤ exp (4 λ n) (a 0 + 2 n η)`.
* `exists_iteratedFDeriv_comp_bound`: the derivatives of `g ∘ f` are bounded by a constant that
  depends on `g`, a compact set containing the values of `f`, and the bounds of the derivatives of
  `f`, but not on `f`.
-/

open Set

namespace Geomnum

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First-order Taylor remainder for a function with Lipschitz derivative. -/
theorem norm_taylor_one_le {f : E → F} {K : ℝ} (hd : Differentiable ℝ f)
    (hL : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖) (y z : E) :
    ‖f y - f z - fderiv ℝ f z (y - z)‖ ≤ K * ‖y - z‖ ^ 2 := by
  have hK : 0 ≤ K * ‖y - z‖ := (norm_nonneg _).trans (hL y z)
  have h := (convex_segment z y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f z) (C := K * ‖y - z‖)
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
    (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
  · calc _ ≤ K * ‖y - z‖ * ‖y - z‖ := h
      _ = _ := by ring
  · obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := (segment_eq_image' ℝ z y ▸ hx)
    refine (hL _ z).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    nlinarith [norm_nonneg (y - z)]

/-- **Second central difference.** -/
theorem norm_central_difference_le {f : E → F} {K : ℝ} (hd : Differentiable ℝ f)
    (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K)
    (hL : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖) (y y' z : E) :
    ‖f y + f y' - (2 : ℝ) • f z‖
      ≤ K * ‖y + y' - (2 : ℝ) • z‖ + K * (‖y - z‖ ^ 2 + ‖y' - z‖ ^ 2) := by
  have e : f y + f y' - (2 : ℝ) • f z = fderiv ℝ f z (y + y' - (2 : ℝ) • z)
      + ((f y - f z - fderiv ℝ f z (y - z)) + (f y' - f z - fderiv ℝ f z (y' - z))) := by
    have : fderiv ℝ f z (y + y' - (2 : ℝ) • z)
        = fderiv ℝ f z (y - z) + fderiv ℝ f z (y' - z) := by
      rw [← map_add]; congr 1; module
    rw [this]; module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hK z) (norm_nonneg _))
  · linarith [norm_taylor_one_le hd hL y z, norm_taylor_one_le hd hL y' z]

/-- The derivative of a `C²` function with second derivative bounded by `K` is Lipschitz. -/
theorem fderiv_lipschitz_of_bound {f : E → F} {K : ℝ} (hf : ContDiff ℝ 2 f)
    (h2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ K) (x y : E) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hd z) (fun z _ => ?_)
    (mem_univ y) (mem_univ x)
  have := h2 z
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this

section Curves

variable {Y Y' : ℝ → E} {t s : ℝ}

/-- The two half branches of a curve about the midpoint of its interval. -/
lemma hasDerivWithinAt_branches
    (hY : ∀ τ ∈ Icc (t - s) (t + s), HasDerivWithinAt Y (Y' τ) (Icc (t - s) (t + s)) τ)
    {σ : ℝ} (hσ : σ ∈ Icc 0 s) :
    HasDerivWithinAt (fun σ => Y (t + σ)) (Y' (t + σ)) (Icc 0 s) σ ∧
      HasDerivWithinAt (fun σ => Y (t - σ)) (-Y' (t - σ)) (Icc 0 s) σ := by
  obtain ⟨h0, h1⟩ := hσ
  constructor
  · have h := (hY (t + σ) ⟨by linarith, by linarith⟩).scomp σ
      ((hasDerivWithinAt_id σ (Icc 0 s)).const_add t)
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    rw [one_smul] at h
    exact h
  · have h := (hY (t - σ) ⟨by linarith, by linarith⟩).scomp σ
      ((hasDerivWithinAt_id σ (Icc 0 s)).const_sub t)
      (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    rw [neg_smul, one_smul] at h
    exact h

/-- **Central difference of a curve.** -/
theorem norm_symm_sub_le {c : ℝ} (hs : 0 ≤ s)
    (hY : ∀ τ ∈ Icc (t - s) (t + s), HasDerivWithinAt Y (Y' τ) (Icc (t - s) (t + s)) τ)
    (hc : ∀ σ ∈ Icc 0 s, ‖Y' (t + σ) + Y' (t - σ) - (2 : ℝ) • Y' t‖ ≤ c) :
    ‖Y (t + s) - Y (t - s) - (2 * s) • Y' t‖ ≤ c * s := by
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => Y (t + σ) - Y (t - σ) - (2 * σ) • Y' t)
    (f' := fun σ => Y' (t + σ) + Y' (t - σ) - (2 : ℝ) • Y' t) (C := c)
    (fun σ hσ => ?_) hc (left_mem_Icc.2 hs) (right_mem_Icc.2 hs)
  · simpa [abs_of_nonneg hs] using h
  · obtain ⟨h1, h2⟩ := hasDerivWithinAt_branches hY hσ
    have h3 : HasDerivWithinAt (fun σ : ℝ => (2 * σ) • Y' t) ((2 : ℝ) • Y' t) (Icc 0 s) σ := by
      have := ((hasDerivWithinAt_id σ (Icc 0 s)).const_mul (2 : ℝ)).smul_const (Y' t)
      simpa using this
    refine HasDerivWithinAt.congr_deriv (HasDerivWithinAt.sub (HasDerivWithinAt.sub h1 h2) h3) ?_
    module

/-- **Second difference of a curve.** -/
theorem norm_symm_add_le {c : ℝ} (hs : 0 ≤ s)
    (hY : ∀ τ ∈ Icc (t - s) (t + s), HasDerivWithinAt Y (Y' τ) (Icc (t - s) (t + s)) τ)
    (hc : ∀ σ ∈ Icc 0 s, ‖Y' (t + σ) - Y' (t - σ)‖ ≤ c) :
    ‖Y (t + s) + Y (t - s) - (2 : ℝ) • Y t‖ ≤ c * s := by
  have h := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => Y (t + σ) + Y (t - σ)) (f' := fun σ => Y' (t + σ) - Y' (t - σ)) (C := c)
    (fun σ hσ => ?_) hc (left_mem_Icc.2 hs) (right_mem_Icc.2 hs)
  · simpa [abs_of_nonneg hs, two_smul] using h
  · obtain ⟨h1, h2⟩ := hasDerivWithinAt_branches hY hσ
    exact HasDerivWithinAt.congr_deriv (HasDerivWithinAt.add h1 h2) (by abel)

end Curves

/-- **Implicit discrete Gronwall inequality.** -/
theorem implicit_gronwall {a : ℕ → ℝ} {lam η : ℝ} {N : ℕ} (hl : 0 ≤ lam) (hl2 : lam ≤ 1 / 2)
    (hη : 0 ≤ η) (ha : ∀ k ≤ N, 0 ≤ a k)
    (h : ∀ k < N, a (k + 1) ≤ a k + lam * (a (k + 1) + a k) + η) :
    a N ≤ Real.exp (4 * lam * N) * (a 0 + 2 * N * η) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e := ih (fun k hk => ha k (by omega)) (fun k hk => h k (by omega))
    have h1 := h N (by omega)
    have h2 : a (N + 1) ≤ (1 + 4 * lam) * a N + 2 * η := by
      have h0 := ha N (by omega)
      have hq : 0 ≤ 1 - lam := by linarith
      have : (1 - lam) * a (N + 1) ≤ (1 - lam) * ((1 + 4 * lam) * a N + 2 * η) := by
        nlinarith [mul_nonneg hl h0, mul_nonneg (mul_nonneg hl h0) (by linarith : 0 ≤ 1 - 2 * lam),
          mul_nonneg hη (by linarith : 0 ≤ 1 - 2 * lam)]
      exact le_of_mul_le_mul_left this (by linarith)
    have h3 : 1 + 4 * lam ≤ Real.exp (4 * lam) := by linarith [Real.add_one_le_exp (4 * lam)]
    have h4 : Real.exp (4 * lam * (N + 1 : ℕ)) = Real.exp (4 * lam) * Real.exp (4 * lam * N) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h5 : 1 ≤ Real.exp (4 * lam * (N + 1 : ℕ)) := Real.one_le_exp (by positivity)
    have h6 : 0 ≤ a 0 + 2 * N * η := by have := ha 0 (by omega); positivity
    calc a (N + 1) ≤ (1 + 4 * lam) * a N + 2 * η := h2
      _ ≤ Real.exp (4 * lam) * (Real.exp (4 * lam * N) * (a 0 + 2 * N * η)) + 2 * η := by
        have := ha N (by omega)
        gcongr
      _ ≤ Real.exp (4 * lam * (N + 1 : ℕ)) * (a 0 + 2 * N * η)
          + Real.exp (4 * lam * (N + 1 : ℕ)) * (2 * η) := by
        have : 1 * (2 * η) ≤ Real.exp (4 * lam * (N + 1 : ℕ)) * (2 * η) := by gcongr
        rw [← mul_assoc, ← h4]
        linarith
      _ = _ := by push_cast; ring

/-- **Uniform bounds of the derivatives of a composition.** -/
theorem exists_iteratedFDeriv_comp_bound {g : F → G} {U Q : Set F} {n : ℕ} (hU : IsOpen U)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (hg : ContDiffOn ℝ n g U) (D : ℝ) :
    ∃ C, ∀ f : E → F, ContDiff ℝ n f → (∀ x, f x ∈ Q) →
      (∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ D) →
      ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ C := by
  have hb : ∀ i : ℕ, ∃ C, i ≤ n → ∀ y ∈ Q, ‖iteratedFDerivWithin ℝ i g U y‖ ≤ C := fun i => by
    by_cases hi : i ≤ n
    · obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
        ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hU.uniqueDiffOn).mono hQU)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hb
  set C' := ∑ i ∈ Finset.range (n + 1), |C i|
  have hC' : ∀ i ≤ n, ∀ y ∈ Q, ‖iteratedFDerivWithin ℝ i g U y‖ ≤ C' := fun i hi y hy =>
    (hC i hi y hy).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))))
  have hC0 : 0 ≤ C' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set D' := max 1 D
  have hD' : 1 ≤ D' := le_max_left _ _
  refine ⟨n.factorial * C' * D' ^ n, fun f hf hfQ hfD i hi x => ?_⟩
  refine (norm_iteratedFDeriv_comp_le' (N := n) (t := U) (C := C') (D := D')
    (range_subset_iff.2 fun x => hQU (hfQ x)) hU.uniqueDiffOn hg hf (by exact_mod_cast hi) x
    (fun j hj => hC' j (hj.trans hi) _ (hfQ x)) fun j h1 hj => ?_).trans ?_
  · exact (hfD j h1 (hj.trans hi) x).trans ((le_max_right 1 D).trans
      (le_self_pow₀ hD' (by omega)))
  · have h1 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    have h2 : D' ^ i ≤ D' ^ n := pow_le_pow_right₀ hD' hi
    gcongr

end Geomnum
