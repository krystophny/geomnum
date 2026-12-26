/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.Convergence

/-!
# The classical Runge–Kutta method of order four

  `k₁ = f(y)`, `k₂ = f(y + h k₁/2)`, `k₃ = f(y + h k₂/2)`, `k₄ = f(y + h k₃)`,
  `y₁ = y + h (k₁ + 2k₂ + 2k₃ + k₄)/6`.

* `rk4_local_error`: the local error is at most `C h⁵`. The errors of the stages are `O(h²)`, so that their squares
  enter only at `O(h⁵)`, and their linear parts cancel.
* `rk4_convergence`: order four on `[0, T]` for `f ∈ C⁴(U)`.
* `rk4_oscillator`: for `q' = ω p`, `p' = -ω q` one step multiplies `q² + p²` by `1 - x⁶/72 + x⁸/576`, `x = h ω`.
  `rk4_oscillator_iterate`: after `n` steps with `x² ≤ 8` the relative loss is between `0` and `n x⁶/72`.
* `restored_order`: moving a step along `e` until an invariant `I` has its exact value again multiplies the local error
  by at most `1 + (K/m) ‖e‖`, with the Lipschitz constant `K` of `I` and `m ≤ |∂I/∂e|`. The order stays four.
-/

open Set Metric Finset

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor remainder of a chain `d₀, d₁ = d₀', …` with `‖d₅‖ ≤ D`. -/
theorem chain_step {g g' : ℝ → E} {h R : ℝ} (hg : ∀ τ ∈ Icc 0 h, HasDerivWithinAt g (g' τ) (Icc 0 h) τ)
    (h0 : g 0 = 0) (hR : ∀ τ ∈ Icc 0 h, ‖g' τ‖ ≤ R) (hR0 : 0 ≤ R) {τ : ℝ} (hτ : τ ∈ Icc 0 h) :
    ‖g τ‖ ≤ R * h := by
  have := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le hg hR
    (left_mem_Icc.2 (hτ.1.trans hτ.2)) hτ
  rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hτ.1] at this
  exact this.trans (mul_le_mul_of_nonneg_left hτ.2 hR0)

variable {d : ℕ → ℝ → E} {h D : ℝ}

theorem taylor_four (hd : ∀ k < 5, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) τ) (Icc 0 h) τ)
    (hD : ∀ τ ∈ Icc 0 h, ‖d 5 τ‖ ≤ D) (hh : 0 ≤ h) {τ : ℝ} (hτ : τ ∈ Icc 0 h) :
    ‖d 1 τ - (d 1 0 + τ • d 2 0 + (τ ^ 2 / 2) • d 3 0 + (τ ^ 3 / 6) • d 4 0)‖ ≤ D * h ^ 4 ∧
    ‖d 0 τ - (d 0 0 + τ • d 1 0 + (τ ^ 2 / 2) • d 2 0 + (τ ^ 3 / 6) • d 3 0 + (τ ^ 4 / 24) • d 4 0)‖ ≤
      D * h ^ 5 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (left_mem_Icc.2 hh))
  have p : ∀ (n : ℕ) (c : ℝ) (v : E) (τ : ℝ), HasDerivWithinAt (fun τ : ℝ => (τ ^ (n + 1) / ((n + 1) * c)) • v)
      ((τ ^ n / c) • v) (Icc 0 h) τ := fun n c v τ => by
    have := (((hasDerivAt_pow (n + 1) τ).div_const ((n + 1) * c)).smul_const v).hasDerivWithinAt (s := Icc 0 h)
    refine this.congr_deriv ?_
    congr 1
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast [Nat.add_sub_cancel]
    exact mul_div_mul_left _ _ this
  have p1 : ∀ (v : E) (τ : ℝ), HasDerivWithinAt (fun τ : ℝ => τ • v) v (Icc 0 h) τ := fun v τ => by
    simpa using ((hasDerivAt_id τ).smul_const v).hasDerivWithinAt (s := Icc 0 h)
  have r4 : ∀ τ ∈ Icc 0 h, ‖d 4 τ - d 4 0‖ ≤ D * h := fun τ hτ =>
    chain_step (g := fun τ => d 4 τ - d 4 0) (g' := d 5) (fun σ hσ => (hd 4 (by norm_num) σ hσ).sub_const _)
      (sub_self _) hD hD0 hτ
  have r3 : ∀ τ ∈ Icc 0 h, ‖d 3 τ - (d 3 0 + τ • d 4 0)‖ ≤ D * h * h := fun τ hτ =>
    chain_step (g := fun τ => d 3 τ - (d 3 0 + τ • d 4 0)) (g' := fun τ => d 4 τ - d 4 0)
      (fun σ hσ => (hd 3 (by norm_num) σ hσ).sub ((p1 _ σ).const_add _)) (by simp) r4 (by positivity) hτ
  have r2 : ∀ τ ∈ Icc 0 h, ‖d 2 τ - (d 2 0 + τ • d 3 0 + (τ ^ 2 / 2) • d 4 0)‖ ≤ D * h * h * h := fun τ hτ =>
    chain_step (g := fun τ => d 2 τ - (d 2 0 + τ • d 3 0 + (τ ^ 2 / 2) • d 4 0))
      (g' := fun τ => d 3 τ - (d 3 0 + τ • d 4 0))
      (fun σ hσ => (hd 2 (by norm_num) σ hσ).sub (((p1 _ σ).const_add _).add (by
        have := p 1 1 (d 4 0) σ; norm_num at this; exact this))) (by simp) r3 (by positivity) hτ
  have r1 : ∀ τ ∈ Icc 0 h, ‖d 1 τ - (d 1 0 + τ • d 2 0 + (τ ^ 2 / 2) • d 3 0 + (τ ^ 3 / 6) • d 4 0)‖ ≤
      D * h * h * h * h := fun τ hτ =>
    chain_step (g := fun τ => d 1 τ - (d 1 0 + τ • d 2 0 + (τ ^ 2 / 2) • d 3 0 + (τ ^ 3 / 6) • d 4 0))
      (g' := fun τ => d 2 τ - (d 2 0 + τ • d 3 0 + (τ ^ 2 / 2) • d 4 0))
      (fun σ hσ => (hd 1 (by norm_num) σ hσ).sub ((((p1 _ σ).const_add _).add (by
        have := p 1 1 (d 3 0) σ; norm_num at this; exact this)).add (by
        have := p 2 2 (d 4 0) σ; norm_num at this; exact this))) (by simp) r2 (by positivity) hτ
  have r0 : ‖d 0 τ - (d 0 0 + τ • d 1 0 + (τ ^ 2 / 2) • d 2 0 + (τ ^ 3 / 6) • d 3 0 + (τ ^ 4 / 24) • d 4 0)‖ ≤
      D * h * h * h * h * h :=
    chain_step (g := fun τ => d 0 τ - (d 0 0 + τ • d 1 0 + (τ ^ 2 / 2) • d 2 0 + (τ ^ 3 / 6) • d 3 0 +
        (τ ^ 4 / 24) • d 4 0))
      (g' := fun τ => d 1 τ - (d 1 0 + τ • d 2 0 + (τ ^ 2 / 2) • d 3 0 + (τ ^ 3 / 6) • d 4 0))
      (fun σ hσ => (hd 0 (by norm_num) σ hσ).sub (((((p1 _ σ).const_add _).add (by
        have := p 1 1 (d 2 0) σ; norm_num at this; exact this)).add (by
        have := p 2 2 (d 3 0) σ; norm_num at this; exact this)).add (by
        have := p 3 6 (d 4 0) σ; norm_num at this; exact this))) (by simp) r1 (by positivity) hτ
  exact ⟨(r1 τ hτ).trans (le_of_eq (by ring)), r0.trans (le_of_eq (by ring))⟩

/-- `‖f(v) - f(u) - f'(u)(v - u)‖ ≤ N ‖v - u‖²`. -/
theorem norm_linearisation_le {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E} {N : ℝ} (hS : Convex ℝ S)
    (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u) (hN0 : 0 ≤ N) (hN : ∀ u ∈ S, ∀ v ∈ S, ‖f' u - f' v‖ ≤ N * ‖u - v‖)
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) : ‖f v - f u - f' u (v - u)‖ ≤ N * ‖v - u‖ ^ 2 := by
  have seg : segment ℝ u v ⊆ S := hS.segment_subset hu hv
  have := (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := f') (φ := f' u)
    (C := N * ‖v - u‖) (fun x hx => (hf x (seg hx)).hasFDerivWithinAt) (fun x hx => by
      refine (hN x (seg hx) u hu).trans (mul_le_mul_of_nonneg_left ?_ hN0)
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  simpa [pow_two, mul_assoc] using this

/-- **Local error of order five.** `d₀` is the solution with the derivatives `d₁, …, d₅`. -/
theorem rk4_local_error {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E} {L N M : ℝ} (hS : Convex ℝ S)
    (hf : ∀ u ∈ S, HasFDerivAt f (f' u) u) (hL0 : 0 ≤ L) (hL : ∀ u ∈ S, ‖f' u‖ ≤ L) (hN0 : 0 ≤ N)
    (hN : ∀ u ∈ S, ∀ v ∈ S, ‖f' u - f' v‖ ≤ N * ‖u - v‖) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hd : ∀ k < 5, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) τ) (Icc 0 h) τ)
    (hD : ∀ τ ∈ Icc 0 h, ‖d 5 τ‖ ≤ D) (hM : ∀ k ∈ Finset.Icc 1 4, ‖d k 0‖ ≤ M)
    (h1 : ∀ τ ∈ Icc 0 h, d 1 τ = f (d 0 τ)) (hdS : ∀ τ ∈ Icc 0 h, d 0 τ ∈ S) {Y₂ Y₃ Y₄ : E}
    (m₂ : Y₂ ∈ S) (m₃ : Y₃ ∈ S) (m₄ : Y₄ ∈ S) (e₂ : Y₂ = d 0 0 + (h / 2) • f (d 0 0))
    (e₃ : Y₃ = d 0 0 + (h / 2) • f Y₂) (e₄ : Y₄ = d 0 0 + h • f Y₃) :
    ‖d 0 0 + (h / 6) • (f (d 0 0) + (2 : ℝ) • f Y₂ + (2 : ℝ) • f Y₃ + f Y₄) - d 0 h‖ ≤
      ((M + D) * (2 + L * (7 + L * (3 + L)) + N * (M + D) * ((1 + (2 + L) ^ 2) * (2 + L) +
        (2 + 2 * L + L ^ 2) + (2 + 2 * L + L ^ 2) ^ 2))) * h ^ 5 := by
  have i0 : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.2 hh
  have i1 : h ∈ Icc 0 h := right_mem_Icc.2 hh
  have i2 : h / 2 ∈ Icc 0 h := ⟨by linarith, by linarith⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 i0)
  have b1 : ‖d 1 0‖ ≤ M := hM 1 (by simp)
  have b2 : ‖d 2 0‖ ≤ M := hM 2 (by simp)
  have b3 : ‖d 3 0‖ ≤ M := hM 3 (by simp)
  have b4 : ‖d 4 0‖ ≤ M := hM 4 (by simp)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans b1
  obtain ⟨B, hB⟩ : ∃ B, B = M + D := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hMB : M ≤ B := by rw [hB]; linarith
  have hDB : D ≤ B := by rw [hB]; linarith
  -- powers of the step
  have p2 : 0 ≤ h ^ 2 := by positivity
  have p32 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one hh hh1 (by norm_num)
  have p43 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh hh1 (by norm_num)
  have p54 : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one hh hh1 (by norm_num)
  have p21 : h ^ 2 ≤ h := by nlinarith
  have p5 : 0 ≤ h ^ 5 := by positivity
  -- Taylor remainders
  obtain ⟨rb, hrb⟩ : ∃ r, r = d 1 (h / 2) - (d 1 0 + (h / 2) • d 2 0 + ((h / 2) ^ 2 / 2) • d 3 0 +
    ((h / 2) ^ 3 / 6) • d 4 0) := ⟨_, rfl⟩
  obtain ⟨ra, hra⟩ : ∃ r, r = d 0 (h / 2) - (d 0 0 + (h / 2) • d 1 0 + ((h / 2) ^ 2 / 2) • d 2 0 +
    ((h / 2) ^ 3 / 6) • d 3 0 + ((h / 2) ^ 4 / 24) • d 4 0) := ⟨_, rfl⟩
  obtain ⟨rd, hrd⟩ : ∃ r, r = d 1 h - (d 1 0 + h • d 2 0 + (h ^ 2 / 2) • d 3 0 +
    (h ^ 3 / 6) • d 4 0) := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ r, r = d 0 h - (d 0 0 + h • d 1 0 + (h ^ 2 / 2) • d 2 0 + (h ^ 3 / 6) • d 3 0 +
    (h ^ 4 / 24) • d 4 0) := ⟨_, rfl⟩
  obtain ⟨nb, na⟩ := taylor_four hd hD hh i2
  obtain ⟨nd, nc⟩ := taylor_four hd hD hh i1
  rw [← hrb] at nb; rw [← hra] at na; rw [← hrd] at nd; rw [← hrc] at nc
  -- values along the solution
  have g0 : f (d 0 0) = d 1 0 := (h1 0 i0).symm
  have gh : f (d 0 (h / 2)) = d 1 (h / 2) := (h1 _ i2).symm
  have g1 : f (d 0 h) = d 1 h := (h1 _ i1).symm
  have s2 := hdS _ i2
  have s1 := hdS _ i1
  have lip : ∀ u ∈ S, ∀ v ∈ S, ‖f v - f u‖ ≤ L * ‖v - u‖ := fun u hu v hv =>
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (hf x hx).hasFDerivWithinAt) hL hu hv
  have sm : ∀ (c : ℝ) (v : E), 0 ≤ c → ‖c • v‖ = c * ‖v‖ := fun c v hc => by
    rw [norm_smul, Real.norm_of_nonneg hc]
  -- stage errors
  obtain ⟨E₂, hE₂⟩ : ∃ e, e = Y₂ - d 0 (h / 2) := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ e, e = Y₃ - d 0 (h / 2) := ⟨_, rfl⟩
  obtain ⟨E₄, hE₄⟩ : ∃ e, e = Y₄ - d 0 h := ⟨_, rfl⟩
  obtain ⟨Δ₂, hΔ₂⟩ : ∃ e, e = f Y₂ - f (d 0 (h / 2)) := ⟨_, rfl⟩
  obtain ⟨Δ₃, hΔ₃⟩ : ∃ e, e = f Y₃ - f (d 0 (h / 2)) := ⟨_, rfl⟩
  have x2 : E₂ = -((h ^ 2 / 8) • d 2 0 + (h ^ 3 / 48) • d 3 0 + (h ^ 4 / 384) • d 4 0 + ra) := by
    rw [hE₂, e₂, g0, hra]; module
  have x3 : E₃ = (h ^ 2 / 8) • d 2 0 + (h ^ 3 / 24) • d 3 0 + (h ^ 4 / 128) • d 4 0 + (h / 2) • rb - ra +
      (h / 2) • Δ₂ := by
    rw [hE₃, e₃, hΔ₂, gh, hra, hrb]; module
  have x4 : E₄ = -((h ^ 3 / 24) • d 3 0 + (h ^ 4 / 48) • d 4 0) + h • rb - rc + h • Δ₃ := by
    rw [hE₄, e₄, hΔ₃, gh, hrc, hrb]; module
  have n2 : ‖E₂‖ ≤ B * h ^ 2 := by
    rw [x2, norm_neg]
    refine (norm_add₄_le).trans ?_
    rw [sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), hB]
    linarith [mul_le_mul_of_nonneg_left b2 p2, mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4), mul_le_mul_of_nonneg_left p32 hM0,
      mul_le_mul_of_nonneg_left p43 hM0, mul_le_mul_of_nonneg_left (p54.trans (p43.trans p32)) hD0,
      mul_nonneg hM0 p2]
  have l2 : ‖Δ₂‖ ≤ L * (B * h ^ 2) := by
    rw [hΔ₂]
    exact (lip _ s2 _ m₂).trans (mul_le_mul_of_nonneg_left (hE₂ ▸ n2) hL0)
  have x3' : ‖E₃ - (h / 2) • Δ₂‖ ≤ 2 * B * h ^ 2 := by
    rw [x3, add_sub_cancel_right]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add₄_le) _).trans ?_)
    rw [sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), hB]
    linarith [mul_le_mul_of_nonneg_left b2 p2, mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4), mul_le_mul_of_nonneg_left p32 hM0,
      mul_le_mul_of_nonneg_left p43 hM0, mul_le_mul_of_nonneg_left (p54.trans (p43.trans p32)) hD0,
      mul_nonneg hM0 p2, mul_le_mul_of_nonneg_left nb hh, mul_nonneg hD0 p2]
  have n3 : ‖E₃‖ ≤ (2 + L) * B * h ^ 2 := by
    have : ‖E₃‖ ≤ ‖E₃ - (h / 2) • Δ₂‖ + ‖(h / 2) • Δ₂‖ := by
      simpa using norm_add_le (E₃ - (h / 2) • Δ₂) ((h / 2) • Δ₂)
    rw [sm _ _ (by positivity)] at this
    have a : h / 2 * ‖Δ₂‖ ≤ 1 * (L * (B * h ^ 2)) :=
      mul_le_mul (by linarith) l2 (norm_nonneg _) zero_le_one
    linarith
  have l3 : ‖Δ₃‖ ≤ L * ((2 + L) * B * h ^ 2) := by
    rw [hΔ₃]
    exact (lip _ s2 _ m₃).trans (mul_le_mul_of_nonneg_left (hE₃ ▸ n3) hL0)
  have x4' : ‖E₄ - h • Δ₃‖ ≤ 2 * B * h ^ 3 := by
    rw [x4, add_sub_cancel_right]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_neg]
    refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
    rw [sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ hh, hB]
    linarith [mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4), mul_le_mul_of_nonneg_left p43 hM0,
      mul_le_mul_of_nonneg_left (p54.trans p43) hD0, mul_nonneg hM0 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_left nb hh, mul_nonneg hD0 (by positivity : 0 ≤ h ^ 3)]
  have n4 : ‖E₄‖ ≤ (2 + 2 * L + L ^ 2) * B * h ^ 3 := by
    have : ‖E₄‖ ≤ ‖E₄ - h • Δ₃‖ + ‖h • Δ₃‖ := by simpa using norm_add_le (E₄ - h • Δ₃) (h • Δ₃)
    rw [sm _ _ hh] at this
    linarith [mul_le_mul_of_nonneg_left l3 hh]
  -- linear parts
  obtain ⟨J, hJ⟩ : ∃ J, J = f' (d 0 (h / 2)) := ⟨_, rfl⟩
  have nJ : ∀ v, ‖J v‖ ≤ L * ‖v‖ := fun v => by
    rw [hJ]; exact (f' _).le_of_opNorm_le (hL _ s2) v
  obtain ⟨q₂, hq₂⟩ : ∃ q, q = Δ₂ - J E₂ := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ q, q = Δ₃ - J E₃ := ⟨_, rfl⟩
  obtain ⟨q₄, hq₄⟩ : ∃ q, q = f Y₄ - f (d 0 h) - f' (d 0 h) E₄ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = f' (d 0 h) E₄ - J E₄ := ⟨_, rfl⟩
  have nq₂ : ‖q₂‖ ≤ N * (B * h ^ 2) ^ 2 := by
    rw [hq₂, hΔ₂, hJ, hE₂]
    exact (norm_linearisation_le hS hf hN0 hN s2 m₂).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE₂ ▸ n2) 2) hN0)
  have nq₃ : ‖q₃‖ ≤ N * ((2 + L) * B * h ^ 2) ^ 2 := by
    rw [hq₃, hΔ₃, hJ, hE₃]
    exact (norm_linearisation_le hS hf hN0 hN s2 m₃).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE₃ ▸ n3) 2) hN0)
  have nq₄ : ‖q₄‖ ≤ N * ((2 + 2 * L + L ^ 2) * B * h ^ 2) ^ 2 := by
    rw [hq₄, hE₄]
    refine (norm_linearisation_le hS hf hN0 hN s1 m₄).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hN0)
    rw [← hE₄]
    exact n4.trans (mul_le_mul_of_nonneg_left p32 (by positivity))
  have half : ‖d 0 h - d 0 (h / 2)‖ ≤ 2 * B * h := by
    have : d 0 h - d 0 (h / 2) = (h / 2) • d 1 0 + (3 * h ^ 2 / 8) • d 2 0 + (7 * h ^ 3 / 48) • d 3 0 +
        (5 * h ^ 4 / 128) • d 4 0 + (rc - ra) := by rw [hrc, hra]; module
    rw [this]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add₄_le) (norm_sub_le _ _)).trans ?_)
    rw [sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), hB]
    linarith [mul_le_mul_of_nonneg_left b1 hh, mul_le_mul_of_nonneg_left b2 p2,
      mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4), mul_le_mul_of_nonneg_left p21 hM0,
      mul_le_mul_of_nonneg_left (p32.trans p21) hM0, mul_le_mul_of_nonneg_left (p43.trans (p32.trans p21)) hM0,
      mul_le_mul_of_nonneg_left (p54.trans (p43.trans (p32.trans p21))) hD0, mul_nonneg hM0 hh, mul_nonneg hD0 hh]
  have nj : ‖j‖ ≤ N * (2 * B * h) * ((2 + 2 * L + L ^ 2) * B * h ^ 3) := by
    rw [hj, hJ, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ n4 (norm_nonneg _) (by positivity))
    exact (hN _ s1 _ s2).trans (mul_le_mul_of_nonneg_left half hN0)
  -- the linear parts cancel up to `h⁴`
  have sum23 : ‖E₂ + E₃‖ ≤ (3 + L) * B * h ^ 3 := by
    have : E₂ + E₃ = ((h ^ 3 / 48) • d 3 0 + (h ^ 4 / 192) • d 4 0) + (h / 2) • rb - (2 : ℝ) • ra +
        (h / 2) • Δ₂ := by rw [x3, x2]; module
    rw [this]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans
      ((add_le_add_left (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _) _).trans ?_))
    rw [sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity),
      sm _ _ (by positivity)]
    have a := mul_le_mul_of_nonneg_left l2 hh
    have b := mul_le_mul_of_nonneg_left nb hh
    have c0 : 0 ≤ L * B * h ^ 3 := by positivity
    have c1 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ h ^ 3)
    have c2 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4)
    have c3 := mul_le_mul_of_nonneg_left p43 hM0
    have c4 := mul_le_mul_of_nonneg_left (p54.trans p43) hD0
    have c5 := mul_nonneg hM0 (by positivity : 0 ≤ h ^ 3)
    have c6 := mul_nonneg hD0 (by positivity : 0 ≤ h ^ 3)
    have c7 : B * h ^ 3 = M * h ^ 3 + D * h ^ 3 := by rw [hB]; ring
    linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (2 : ℝ) • (E₂ + E₃) + E₄ - h • J (E₂ + E₃) - h • (q₂ + q₃) := ⟨_, rfl⟩
  have nP : ‖P‖ ≤ 7 * B * h ^ 4 := by
    have : P = -((h ^ 4 / 96) • d 4 0) + ((2 * h) • rb - (4 : ℝ) • ra - rc) := by
      have q : (2 : ℝ) • (E₂ + E₃) + E₄ - h • J (E₂ + E₃) - h • (q₂ + q₃) =
          (2 : ℝ) • (E₂ + (E₃ - (h / 2) • Δ₂)) + (E₄ - h • Δ₃) := by
        rw [hq₂, hq₃, map_add]; module
      rw [hP, q, x4, x3, x2]; module
    rw [this]
    refine (norm_add_le _ _).trans ((add_le_add_right ((norm_sub_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_)
    rw [norm_neg, sm _ _ (by positivity), sm _ _ (by positivity), sm _ _ (by positivity), hB]
    linarith [mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ h ^ 4), mul_le_mul_of_nonneg_left nb hh,
      mul_le_mul_of_nonneg_left p54 hD0, mul_nonneg hM0 (by positivity : 0 ≤ h ^ 4),
      mul_nonneg hD0 (by positivity : 0 ≤ h ^ 4)]
  have main : d 0 0 + (h / 6) • (f (d 0 0) + (2 : ℝ) • f Y₂ + (2 : ℝ) • f Y₃ + f Y₄) - d 0 h =
      (h / 6) • (J P + h • J (J (E₂ + E₃)) + h • J (q₂ + q₃) + j + (2 : ℝ) • (q₂ + q₃) + q₄) +
        ((h / 6) • ((4 : ℝ) • rb + rd) - rc) := by
    have f2 : f Y₂ = d 1 (h / 2) + J E₂ + q₂ := by rw [hq₂, hΔ₂, gh]; abel
    have f3 : f Y₃ = d 1 (h / 2) + J E₃ + q₃ := by rw [hq₃, hΔ₃, gh]; abel
    have f4 : f Y₄ = d 1 h + J E₄ + j + q₄ := by rw [hq₄, hj, g1]; abel
    have hJP : J P = (2 : ℝ) • (J E₂ + J E₃) + J E₄ - h • J (J (E₂ + E₃)) - h • J (q₂ + q₃) := by
      rw [hP, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_add J E₂ E₃]
    rw [hJP, f2, f3, f4, g0]
    have rb' : d 1 (h / 2) = (d 1 0 + (h / 2) • d 2 0 + ((h / 2) ^ 2 / 2) • d 3 0 +
        ((h / 2) ^ 3 / 6) • d 4 0) + rb := by
      rw [hrb]; abel
    have rd' : d 1 h = (d 1 0 + h • d 2 0 + (h ^ 2 / 2) • d 3 0 + (h ^ 3 / 6) • d 4 0) + rd := by rw [hrd]; abel
    have rc' : d 0 h = (d 0 0 + h • d 1 0 + (h ^ 2 / 2) • d 2 0 + (h ^ 3 / 6) • d 3 0 + (h ^ 4 / 24) • d 4 0) + rc := by
      rw [hrc]; abel
    rw [rb', rd', rc']; module
  rw [main]
  have t1 : ‖J P‖ ≤ L * (7 * B * h ^ 4) := (nJ _).trans (mul_le_mul_of_nonneg_left nP hL0)
  have t2 : ‖h • J (J (E₂ + E₃))‖ ≤ L * (L * ((3 + L) * B)) * h ^ 4 := by
    rw [sm _ _ hh]
    have := (nJ (J (E₂ + E₃))).trans (mul_le_mul_of_nonneg_left ((nJ _).trans
      (mul_le_mul_of_nonneg_left sum23 hL0)) hL0)
    refine (mul_le_mul_of_nonneg_left this hh).trans (le_of_eq (by ring))
  have nq : ‖q₂ + q₃‖ ≤ N * B ^ 2 * (1 + (2 + L) ^ 2) * h ^ 4 :=
    (norm_add_le _ _).trans ((add_le_add nq₂ nq₃).trans (le_of_eq (by ring)))
  have t3 : ‖h • J (q₂ + q₃)‖ ≤ L * (N * B ^ 2 * (1 + (2 + L) ^ 2) * h ^ 4) := by
    rw [sm _ _ hh]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh1).trans ((nJ _).trans (mul_le_mul_of_nonneg_left nq hL0))
  have t4 : ‖(2 : ℝ) • (q₂ + q₃)‖ ≤ 2 * (N * B ^ 2 * (1 + (2 + L) ^ 2) * h ^ 4) := by
    rw [sm _ _ zero_le_two]; exact mul_le_mul_of_nonneg_left nq zero_le_two
  have W := (norm_add_le (J P + h • J (J (E₂ + E₃)) + h • J (q₂ + q₃) + j + (2 : ℝ) • (q₂ + q₃)) q₄).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) nj)) t4)) nq₄)
  have simpson : ‖(h / 6) • ((4 : ℝ) • rb + rd) - rc‖ ≤ 2 * B * h ^ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [sm _ _ (by positivity)]
    have a : ‖(4 : ℝ) • rb + rd‖ ≤ 5 * (D * h ^ 4) := by
      refine (norm_add_le _ _).trans ?_
      rw [sm _ _ (by norm_num)]; linarith
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ h / 6)
    have c := mul_le_mul_of_nonneg_right hDB p5
    have e := mul_nonneg hD0 p5
    linarith
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq (sm _ _ (by positivity))) simpson).trans ?_)
  have W' := mul_le_mul_of_nonneg_left W (by positivity : 0 ≤ h / 6)
  refine (add_le_add_left W' _).trans ?_
  rw [← hB]
  have k1 : 0 ≤ B * L * h ^ 5 := by positivity
  have k2 : 0 ≤ B * L * (L * (3 + L)) * h ^ 5 := by positivity
  have k3 : 0 ≤ N * B ^ 2 * (1 + (2 + L) ^ 2) * (2 + L) * h ^ 5 := by positivity
  have k4 : 0 ≤ N * B ^ 2 * (2 + 2 * L + L ^ 2) * h ^ 5 := by positivity
  have k5 : 0 ≤ N * B ^ 2 * (2 + 2 * L + L ^ 2) ^ 2 * h ^ 5 := by positivity
  linarith [k1, k2, k3, k4, k5]

/-- Coefficients of the stages. -/
noncomputable def rk4A (i j : Fin 4) : E →L[ℝ] E :=
  (![![0, 0, 0, 0], ![1 / 2, 0, 0, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1, 0]] i j : ℝ) • ContinuousLinearMap.id ℝ E

/-- Weights `1/6, 1/3, 1/3, 1/6`. -/
noncomputable def rk4b : Fin 4 → ℝ := ![1 / 6, 1 / 3, 1 / 3, 1 / 6]

/-- `F₀ = f`, `F_{k+1}(u) = F_k'(u) f(u)`, so that `y⁽ᵏ⁺¹⁾ = F_k(y)`. -/
noncomputable def flowDeriv (f : E → E) : ℕ → E → E
  | 0 => f
  | k + 1 => fun u => fderiv ℝ (flowDeriv f k) u (f u)

theorem flowDeriv_contDiffOn {f : E → E} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 4 f U) :
    ∀ k n : ℕ, k + n = 4 → ContDiffOn ℝ n (flowDeriv f k) U
  | 0, n, h => by obtain rfl : n = 4 := by omega
                  exact hf
  | k + 1, n, h => by
      have i := flowDeriv_contDiffOn hU hf k (n + 1) (by omega)
      have a : ContDiffOn ℝ n (fderiv ℝ (flowDeriv f k)) U := i.fderiv_of_isOpen hU (by norm_cast)
      exact a.clm_apply (hf.of_le (by exact_mod_cast (by omega : n ≤ 4)))

/-- The local error of order five along a solution, for `f ∈ C⁴(U)`. -/
theorem rk4_localOrder [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {y : ℝ → E} {T : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 4 f U) (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) : LocalOrder 4 rk4A rk4b f y T := by
  have := FiniteDimensional.completeSpace ℝ E
  have hK : IsCompact (y '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn fun t ht => (hy t ht).continuousWithinAt
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  obtain ⟨δ, hδ, M, hM0, L, hL0, hc, hsub, hML, hL⟩ :=
    exists_tube hU hK (by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht) hf1
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hloc : LocallyLipschitzOn (cthickening (2 * δ) (y '' Icc 0 T)) (fderiv ℝ f) := fun u hu => by
    obtain ⟨C, t, ht, hC⟩ := (hf'.contDiffAt (hU.mem_nhds (hsub hu))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨N, hN⟩ := hloc.exists_lipschitzOnWith_of_compact hc
  -- one bound for the derivatives of the solution
  have hbd : ∀ k ≤ 4, ∃ C, ∀ u ∈ y '' Icc 0 T, ‖flowDeriv f k u‖ ≤ C := fun k hk =>
    hK.exists_bound_of_continuousOn ((flowDeriv_contDiffOn hU hf k (4 - k) (by omega)).continuousOn.mono
      (by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht))
  choose! C hC using hbd
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ range 5, |C k| := ⟨_, rfl⟩
  have hCD : ∀ k ≤ 4, C k ≤ D := fun k hk => (le_abs_self _).trans (by
    rw [hD]; exact single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega)))
  have hD0 : 0 ≤ D := by rw [hD]; exact sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨δ, hδ, max M δ, le_max_of_le_left hM0, L, hL0, (D + D) * (2 + L * (7 + L * (3 + L)) +
    N * (D + D) * ((1 + (2 + L) ^ 2) * (2 + L) + (2 + 2 * L + L ^ 2) + (2 + 2 * L + L ^ 2) ^ 2)), by positivity,
    fun u hu => (hML u hu).1.trans (le_max_left _ _), hL, ?_⟩
  intro t h ht hh hth hMh Y hYb hY
  have hh1 : h ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right (le_max_right M δ) hh.le).trans hMh
    by_contra hc
    nlinarith [mul_pos hδ (sub_pos.2 (not_le.1 hc))]
  have hMh' : M * h ≤ δ := (mul_le_mul_of_nonneg_right (le_max_left M δ) hh.le).trans hMh
  have htT : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have hball : closedBall (y t) δ ⊆ cthickening (2 * δ) (y '' Icc 0 T) := fun v hv =>
    mem_cthickening_of_dist_le v (y t) _ _ ⟨t, htT, rfl⟩ (hv.trans (by linarith))
  have hsol := solution_shift ht hth hy
  have him : ∀ τ ∈ Icc 0 h, y (t + τ) ∈ y '' Icc 0 T := fun τ hτ =>
    ⟨t + τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
  have hyb : ∀ τ ∈ Icc 0 h, y (t + τ) ∈ closedBall (y t) δ := fun τ hτ => by
    have := norm_solution_sub_le (S := cthickening (2 * δ) (y '' Icc 0 T)) hsol
      (fun σ hσ => self_subset_cthickening _ (him σ hσ)) (fun u hu => (hML u hu).1) hτ
    rw [add_zero] at this
    rw [mem_closedBall, dist_eq_norm]
    exact this.trans ((mul_le_mul_of_nonneg_left hτ.2 hM0).trans hMh')
  let d : ℕ → ℝ → E := fun k τ => match k with
    | 0 => y (t + τ)
    | k + 1 => flowDeriv f k (y (t + τ))
  have hdd : ∀ k < 5, ∀ τ ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) τ) (Icc 0 h) τ := by
    rintro (_ | k) hk τ hτ
    · exact hsol τ hτ
    · have hu : y (t + τ) ∈ U := hsub (self_subset_cthickening _ (him τ hτ))
      have c := flowDeriv_contDiffOn hU hf k (4 - k) (by omega)
      have := ((c.contDiffAt (hU.mem_nhds hu)).differentiableAt
        (by exact_mod_cast (by omega : 4 - k ≠ 0))).hasFDerivAt
      exact this.comp_hasDerivWithinAt τ (hsol τ hτ)
  have hY0 := hY 0
  have hY1 := hY 1
  have hY2 := hY 2
  have hY3 := hY 3
  simp only [rk4A, Fin.sum_univ_four, smul_apply, ContinuousLinearMap.id_apply,
    Matrix.cons_val, zero_smul, add_zero, zero_add, smul_zero, one_smul, smul_smul] at hY0 hY1 hY2 hY3
  rw [hY0] at hY1
  have key := rk4_local_error (d := d) (D := D) (M := D) (convex_closedBall (y t) δ)
    (fun u hu => ((hf.contDiffAt (hU.mem_nhds (hsub (hball hu)))).differentiableAt four_ne_zero).hasFDerivAt)
    hL0 (fun u hu => (hML u (hball hu)).2) N.2
    (fun u hu v hv => by
      have := hN.dist_le_mul u (hball hu) v (hball hv)
      rwa [dist_eq_norm, dist_eq_norm] at this) hh.le hh1 hdd
    (fun τ hτ => (hC 4 le_rfl _ (him τ hτ)).trans (hCD 4 le_rfl))
    (fun k hk => by
      obtain ⟨a, b⟩ := Finset.mem_Icc.1 hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact (hC j (by omega) _ (him 0 (left_mem_Icc.2 hh.le))).trans (hCD j (by omega)))
    (fun τ _ => rfl) hyb (hYb 1) (hYb 2) (hYb 3)
    (by change Y 1 = y (t + 0) + (h / 2) • f (y (t + 0)); rw [add_zero, hY1]; congr 2; ring)
    (by change Y 2 = y (t + 0) + (h / 2) • f (Y 1); rw [add_zero, hY2]; congr 2; ring)
    (by change Y 3 = y (t + 0) + h • f (Y 2); rw [add_zero, hY3])
  have e : y t + h • ∑ i, rk4b i • f (Y i) = d 0 0 + (h / 6) • (f (d 0 0) + (2 : ℝ) • f (Y 1) +
      (2 : ℝ) • f (Y 2) + f (Y 3)) := by
    change _ = y (t + 0) + (h / 6) • (f (y (t + 0)) + _ + _ + _)
    rw [add_zero, Fin.sum_univ_four, hY0]
    simp only [rk4b, Matrix.cons_val]
    module
  rw [e]
  exact key

/-- **Order four on `[0, T]`** for `f ∈ C⁴(U)`. -/
theorem rk4_convergence [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {y : ℝ → E} {T : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 4 f U) (hT : 0 ≤ T) (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t)) (Icc 0 T) t)
    (hyU : ∀ t ∈ Icc 0 T, y t ∈ U) : ConvergesWithOrder 4 rk4A rk4b f y T :=
  have := FiniteDimensional.completeSpace ℝ E
  (rk4_localOrder hU hf hy hyU).converges four_ne_zero hT

/-- One step for `q' = ω p`, `p' = -ω q`, `x = h ω`. -/
noncomputable def rk4Rotate (x : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - x ^ 2 / 2 + x ^ 4 / 24) * w.1 + (x - x ^ 3 / 6) * w.2,
    (1 - x ^ 2 / 2 + x ^ 4 / 24) * w.2 - (x - x ^ 3 / 6) * w.1)

/-- `rk4Rotate` is the method applied to the oscillator. -/
theorem rk4Rotate_eq (h ω : ℝ) (w : ℝ × ℝ) : let f : ℝ × ℝ → ℝ × ℝ := fun v => (ω * v.2, -(ω * v.1))
    let k₁ := f w
    let k₂ := f (w + (h / 2) • k₁)
    let k₃ := f (w + (h / 2) • k₂)
    let k₄ := f (w + h • k₃)
    w + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) = rk4Rotate (h * ω) w := by
  ext <;> simp [rk4Rotate] <;> ring

theorem rk4_oscillator (x : ℝ) (w : ℝ × ℝ) : (rk4Rotate x w).1 ^ 2 + (rk4Rotate x w).2 ^ 2 =
    (1 - x ^ 6 / 72 + x ^ 8 / 576) * (w.1 ^ 2 + w.2 ^ 2) := by
  simp only [rk4Rotate]; ring

/-- After `n` steps with `x² ≤ 8` the oscillator has lost at most the fraction `n x⁶/72` of its energy. -/
theorem rk4_oscillator_iterate {x : ℝ} (hx : x ^ 2 ≤ 8) (w : ℝ × ℝ) (n : ℕ) :
    (1 - n * (x ^ 6 / 72)) * (w.1 ^ 2 + w.2 ^ 2) ≤ ((rk4Rotate x)^[n] w).1 ^ 2 + ((rk4Rotate x)^[n] w).2 ^ 2 ∧
      ((rk4Rotate x)^[n] w).1 ^ 2 + ((rk4Rotate x)^[n] w).2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  have e0 : 0 ≤ w.1 ^ 2 + w.2 ^ 2 := by positivity
  have a0 : 0 ≤ x ^ 6 / 72 := by positivity
  have g1 : 1 - x ^ 6 / 72 + x ^ 8 / 576 ≤ 1 := by nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 6) (sub_nonneg.2 hx)]
  have g0 : 1 - x ^ 6 / 72 ≤ 1 - x ^ 6 / 72 + x ^ 8 / 576 := by linarith [(by positivity : 0 ≤ x ^ 8 / 576)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rk4_oscillator]
    obtain ⟨l, u⟩ := ih
    set e := ((rk4Rotate x)^[n] w).1 ^ 2 + ((rk4Rotate x)^[n] w).2 ^ 2
    have he : 0 ≤ e := by positivity
    refine ⟨?_, (mul_le_of_le_one_left he g1).trans u⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right g0 he, mul_le_mul_of_nonneg_left u a0]

/-- **Restoring an invariant keeps the order.** `Y` is a step near the exact value `z`, and `Y + s e` has the value
`I(z)` of the invariant again. -/
theorem restored_order {I : E → ℝ} {S : Set E} {K m s : ℝ} {Y z e : E} (hm : 0 < m)
    (hI : ∀ u ∈ S, ∀ v ∈ S, |I u - I v| ≤ K * ‖u - v‖) (hY : Y ∈ S) (hz : z ∈ S)
    (hs : I (Y + s • e) = I z) (hmono : m * |s| ≤ |I (Y + s • e) - I Y|) :
    ‖Y + s • e - z‖ ≤ (1 + K / m * ‖e‖) * ‖Y - z‖ := by
  have a : m * |s| ≤ K * ‖Y - z‖ := by
    rw [hs, abs_sub_comm] at hmono
    exact hmono.trans (hI Y hY z hz)
  have b : |s| ≤ K / m * ‖Y - z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
  calc ‖Y + s • e - z‖ = ‖(Y - z) + s • e‖ := by congr 1; abel
    _ ≤ ‖Y - z‖ + |s| * ‖e‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ‖Y - z‖ + K / m * ‖Y - z‖ * ‖e‖ := by gcongr
    _ = _ := by ring

end Geomnum
