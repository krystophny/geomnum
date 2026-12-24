/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic functions with many zeros

If `g` is holomorphic near the disk `|t| ≤ ρ`, bounded by `B` on the circle and zero at
`0, 1, …, M` with `M < ρ`, then `|g(t)| ≤ B ∏_{l ≤ M} |t - l| / (ρ - l)` on the disk
(`norm_le_prod_of_zeros`). For `ρ ≥ 4M + 6` this is at most `B 3^(-(M + 1))` for `|t| ≤ 2`
(`norm_le_pow_of_zeros`).
-/

open Finset Metric

namespace Geomnum

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

theorem norm_le_prod_of_zeros {g : ℂ → G} {ρ ρ₁ B : ℝ} (hρ : ρ < ρ₁) {M : ℕ} (hM : (M : ℝ) < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ₁)) (hB : ∀ t ∈ sphere (0 : ℂ) ρ, ‖g t‖ ≤ B)
    (hz : ∀ l : ℕ, l ≤ M → g l = 0) {t : ℂ} (ht : ‖t‖ ≤ ρ) :
    ‖g t‖ ≤ B * ∏ l ∈ range (M + 1), (‖t - l‖ / (ρ - l)) := by
  have hρ0 : 0 < ρ := (Nat.cast_nonneg M).trans_lt hM
  have hpos : ∀ l : ℕ, l ≤ M → (0 : ℝ) < ρ - l := fun l hl => by
    have : (l : ℝ) ≤ M := by exact_mod_cast hl
    linarith
  have key : ∀ k ≤ M + 1, ∃ u : ℂ → G, DifferentiableOn ℂ u (ball 0 ρ₁) ∧
      (∀ t, g t = (∏ l ∈ range k, (t - l)) • u t) ∧
      ∀ t ∈ sphere (0 : ℂ) ρ, ‖u t‖ ≤ B * ∏ l ∈ range k, (ρ - l)⁻¹ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨g, hg, by simp, by simpa using hB⟩
    | succ k ih =>
      intro hk
      have hkM : k ≤ M := by omega
      obtain ⟨u, hu, hgu, hub⟩ := ih (by omega)
      have hk' : (0 : ℝ) < ρ - k := hpos k hkM
      have huk : u k = 0 := by
        have h1 := hgu k
        rw [hz k hkM] at h1
        refine (smul_eq_zero.1 h1.symm).resolve_left (prod_ne_zero_iff.2 fun l hl => ?_)
        rw [sub_ne_zero]
        exact_mod_cast (mem_range.1 hl).ne'
      have hd : ∀ t, u t = (t - k) • dslope u k t := fun t => by
        rw [sub_smul_dslope, huk, sub_zero]
      refine ⟨dslope u k, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ?_)).2 hu, ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_natCast]; linarith
      · intro t; rw [hgu t, prod_range_succ, mul_smul, ← hd]
      · intro t ht
        have h1 := hub t ht
        rw [hd t, norm_smul] at h1
        have h2 : ρ - k ≤ ‖t - k‖ := by
          have := norm_sub_norm_le t (k : ℂ)
          rw [mem_sphere_zero_iff_norm.1 ht, Complex.norm_natCast] at this
          exact this
        rw [prod_range_succ, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hk', mul_comm]
        exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
  obtain ⟨u, hu, hgu, hub⟩ := key (M + 1) le_rfl
  have hmax : ‖u t‖ ≤ B * ∏ l ∈ range (M + 1), (ρ - l)⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball ?_ ?_
      ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ0.ne']
      exact hu.mono (closedBall_subset_ball hρ)
    · rw [frontier_ball _ hρ0.ne']; exact hub
    · rw [closure_ball _ hρ0.ne']; simpa using ht
  rw [hgu t, norm_smul, norm_prod]
  calc _ ≤ (∏ l ∈ range (M + 1), ‖t - l‖) * (B * ∏ l ∈ range (M + 1), (ρ - l)⁻¹) := by gcongr
    _ = _ := by
      simp only [div_eq_mul_inv, prod_mul_distrib]; ring

theorem norm_le_pow_of_zeros {g : ℂ → G} {ρ ρ₁ B : ℝ} (hρ : ρ < ρ₁) {M : ℕ}
    (hM : 4 * (M : ℝ) + 6 ≤ ρ) (hB0 : 0 ≤ B)
    (hg : DifferentiableOn ℂ g (ball 0 ρ₁)) (hB : ∀ t ∈ sphere (0 : ℂ) ρ, ‖g t‖ ≤ B)
    (hz : ∀ l : ℕ, l ≤ M → g l = 0) {t : ℂ} (ht : ‖t‖ ≤ 2) : ‖g t‖ ≤ B * (1 / 3) ^ (M + 1) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine (norm_le_prod_of_zeros hρ (by linarith) hg hB hz (by linarith)).trans ?_
  gcongr
  rw [← card_range (M + 1), ← prod_const, card_range]
  refine prod_le_prod₀ (fun l hl => ?_) fun l hl => ?_ <;>
    have hl' : (l : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  · exact div_nonneg (norm_nonneg _) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    have := norm_sub_le t (l : ℂ)
    rw [Complex.norm_natCast] at this
    linarith

end Geomnum
