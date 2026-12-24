/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Analysis.ZeroProduct
import Geomnum.Numerics.NewtonCurve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz

/-!
# Newton interpolation of a holomorphic near-identity map

Let `Ψ` be holomorphic with `‖Ψ z - z‖ ≤ η` on the ball of radius `2r` around `x₀`.

* `norm_orbitDiff_le`: `‖Δʲ x‖ ≤ η (2ηj / r)^(j - 1)` for `2ηj ≤ r`, on the ball of radius `r`.
* `defect_analytic`: for `234 M η ≤ r` the interpolation defect and its derivative are at most
  `r 3^(-(M + 1))` on the unit disk.
-/

open Finset Metric Set

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ψ : E → E} {x₀ : E} {r η : ℝ}

/-- Differences on shrinking balls. -/
theorem orbitDiff_ball (hη : 0 < η) (hd : DifferentiableOn ℂ Ψ (ball x₀ (2 * r)))
    (hb : ∀ z ∈ ball x₀ (2 * r), ‖Ψ z - z‖ ≤ η) {J : ℕ} (hJ : 1 ≤ J) (hJr : 2 * η * J ≤ r) :
    ∀ i, i + 1 ≤ J → DifferentiableOn ℂ (orbitDiff Ψ (i + 1)) (ball x₀ (2 * r - i * (r / J))) ∧
      ∀ z ∈ ball x₀ (2 * r - i * (r / J)),
        ‖orbitDiff Ψ (i + 1) z‖ ≤ η * (2 * η * J / r) ^ i := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hJr
  set δ := r / J with hδ
  have hδ0 : 0 < δ := div_pos hr hJ0
  have hηδ : 2 * η ≤ δ := (le_div_iff₀ hJ0).2 hJr
  intro i
  induction i with
  | zero =>
    intro _
    have e : orbitDiff Ψ (0 + 1) = fun z => Ψ z - z := rfl
    rw [e]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one]
    exact ⟨hd.sub differentiableOn_id, hb⟩
  | succ i ih =>
    intro hi
    obtain ⟨ihd, ihb⟩ := ih (by omega)
    set D := ball x₀ (2 * r - i * δ) with hD
    have hrad : 2 * r - ((i + 1 : ℕ) : ℝ) * δ = 2 * r - i * δ - δ := by push_cast; ring
    rw [hrad]
    have hsub : ball x₀ (2 * r - i * δ - δ) ⊆ D := ball_subset_ball (by linarith)
    have hi0 : 0 ≤ (i : ℝ) * δ := by positivity
    have hsub2 : D ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
    have hnear : ∀ z ∈ ball x₀ (2 * r - i * δ - δ), ∀ w, ‖w - z‖ < δ → w ∈ D := by
      intro z hz w hw
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle w z x₀, dist_eq_norm w z]
    have hmaps : MapsTo Ψ (ball x₀ (2 * r - i * δ - δ)) D := fun z hz =>
      hnear z hz _ ((hb z (hsub2 (hsub hz))).trans_lt (by linarith))
    refine ⟨(ihd.comp (hd.mono (hsub.trans hsub2)) hmaps).sub (ihd.mono hsub), fun z hz => ?_⟩
    have hz2 := hsub2 (hsub hz)
    set B := η * (2 * η * J / r) ^ i with hB
    set g : ℂ → E := fun τ => orbitDiff Ψ (i + 1) (z + τ • (Ψ z - z)) with hg
    have hT : (0 : ℝ) < δ / η := div_pos hδ0 hη
    have hin : ∀ τ ∈ ball (0 : ℂ) (δ / η), z + τ • (Ψ z - z) ∈ D := fun τ hτ => by
      refine hnear z hz _ ?_
      rw [add_sub_cancel_left, norm_smul]
      rw [mem_ball_zero_iff, lt_div_iff₀ hη] at hτ
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb z hz2) (norm_nonneg _)) hτ
    have hgd : DifferentiableOn ℂ g (ball 0 (δ / η)) :=
      ihd.comp (by fun_prop) hin
    have hgm : MapsTo g (ball 0 (δ / η)) (closedBall (g 0) (2 * B)) := fun τ hτ => by
      rw [mem_closedBall, dist_eq_norm]
      have h1 := ihb _ (hin τ hτ)
      have h2 := ihb _ (hin 0 (mem_ball_self hT))
      linarith [norm_sub_le (g τ) (g 0)]
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (δ / η) := by
      rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hη]; linarith
    have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm h1
    have e : orbitDiff Ψ (i + 1 + 1) z = g 1 - g 0 := by
      simp only [hg, one_smul, zero_smul, add_zero, add_sub_cancel]
      rfl
    rw [e, ← dist_eq_norm]
    refine key.trans (le_of_eq ?_)
    rw [dist_zero_right, norm_one, mul_one, pow_succ, hB, hδ]
    field_simp

theorem norm_orbitDiff_le (hη : 0 < η) (hd : DifferentiableOn ℂ Ψ (ball x₀ (2 * r)))
    (hb : ∀ z ∈ ball x₀ (2 * r), ‖Ψ z - z‖ ≤ η) {j : ℕ} (hjr : 2 * η * (j + 1 : ℕ) ≤ r) {x : E}
    (hx : x ∈ ball x₀ r) :
    ‖orbitDiff Ψ (j + 1) x‖ ≤ η * (2 * η * (j + 1 : ℕ) / r) ^ j := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hjr
  refine (orbitDiff_ball hη hd hb (J := j + 1) (by omega) hjr j le_rfl).2 x ?_
  refine ball_subset_ball ?_ hx
  have : (j : ℝ) * (r / (j + 1 : ℕ)) ≤ r := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    push_cast; nlinarith
  linarith

theorem norm_binom_le {t : ℂ} {ρ : ℝ} (ht : ‖t‖ ≤ ρ) (j : ℕ) :
    ‖binom j t‖ ≤ (ρ + j) ^ j / j.factorial := by
  rw [binom, norm_div, norm_prod, Complex.norm_natCast]
  gcongr
  calc _ ≤ ∏ _l ∈ range j, (ρ + j) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        have : (l : ℝ) ≤ j := by exact_mod_cast (mem_range.1 hl).le
        linarith
    _ = _ := by simp

theorem norm_binom_le_two {t : ℂ} (ht : ‖t‖ ≤ 2) (j : ℕ) : ‖binom j t‖ ≤ j + 1 := by
  induction j with
  | zero => simp [binom]
  | succ j ih =>
    have e : binom (j + 1) t = binom j t * ((t - j) / (j + 1 : ℕ)) := by
      rw [binom, binom, prod_range_succ, Nat.factorial_succ]
      push_cast
      rw [div_mul_div_comm, mul_comm ((j : ℂ) + 1)]
    rw [e, norm_mul, norm_div, Complex.norm_natCast]
    have h1 : ‖t - j‖ ≤ 2 + j := (norm_sub_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
    calc _ ≤ ((j : ℝ) + 1) * ((2 + j) / (j + 1 : ℕ)) := by gcongr
      _ = _ := by push_cast; field_simp; ring

/-- Partial sums of a geometric series of ratio `1/2`. -/
theorem sum_half_le (n : ℕ) : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have := geom_sum_mul (1 / 2 : ℝ) n
  have h : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- The curve minus its initial point. -/
theorem newtonCurve_sub (M : ℕ) (x : E) (t : ℂ) : newtonCurve ℂ Ψ M x t - x =
    ∑ j ∈ range M, binom (j + 1) t • orbitDiff Ψ (j + 1) x := by
  rw [newtonCurve, sum_range_succ']
  simp [binom_zero, orbitDiff]

/-- On a disk of radius comparable to `M` the curve stays near `x`. -/
theorem norm_newtonCurve_sub_le (hη : 0 < η) (hd : DifferentiableOn ℂ Ψ (ball x₀ (2 * r)))
    (hb : ∀ z ∈ ball x₀ (2 * r), ‖Ψ z - z‖ ≤ η) {M : ℕ} (hM : 1 ≤ M) (hMr : 234 * M * η ≤ r) {x : E}
    (hx : x ∈ ball x₀ r) {t : ℂ} (ht : ‖t‖ ≤ 4 * M + 8) : ‖newtonCurve ℂ Ψ M x t - x‖ ≤ r / 3 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hMr
  rw [newtonCurve_sub]
  have hterm : ∀ j ∈ range M, ‖binom (j + 1) t • orbitDiff Ψ (j + 1) x‖ ≤
      39 * M * η * (1 / 2) ^ j := fun j hj => by
    have hjM : ((j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast mem_range.1 hj
    have hj0 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have h1 := norm_orbitDiff_le hη hd hb (j := j) (by nlinarith) hx
    have h2 : ‖binom (j + 1) t‖ ≤ (13 * M) ^ (j + 1) / (j + 1).factorial := by
      refine (norm_binom_le ht (j + 1)).trans ?_
      gcongr; linarith
    have h3 : ((j + 1 : ℕ) : ℝ) ^ j / (j + 1).factorial ≤ 3 ^ (j + 1) := by
      have e1 := Real.pow_div_factorial_le_exp _ hj0.le (j + 1)
      have e2 : Real.exp ((j + 1 : ℕ) : ℝ) ≤ 3 ^ (j + 1) := by
        rw [← Real.exp_one_pow]
        gcongr
        linarith [Real.exp_one_lt_d9]
      refine le_trans ?_ (e1.trans e2)
      gcongr
      · push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      · omega
    have h4 : 78 * M * η / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
    rw [norm_smul]
    calc _ ≤ (13 * M) ^ (j + 1) / (j + 1).factorial * (η * (2 * η * (j + 1 : ℕ) / r) ^ j) := by
          gcongr
      _ = 13 * M * η * (26 * M * η / r) ^ j * (((j + 1 : ℕ) : ℝ) ^ j / (j + 1).factorial) := by
          simp only [div_pow, mul_pow, pow_succ]
          rw [show (26 : ℝ) ^ j = 13 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
          ring
      _ ≤ 13 * M * η * (26 * M * η / r) ^ j * 3 ^ (j + 1) := by gcongr
      _ = 39 * M * η * (78 * M * η / r) ^ j := by
          rw [show (78 : ℝ) * M * η / r = 26 * M * η / r * 3 by ring, mul_pow]
          ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ j ∈ range M, 39 * M * η * (1 / 2) ^ j := norm_sum_le_of_le _ hterm
    _ = 39 * M * η * ∑ j ∈ range M, (1 / 2) ^ j := by rw [mul_sum]
    _ ≤ 39 * M * η * 2 := by gcongr; exact sum_half_le M
    _ ≤ r / 3 := by linarith

/-- The curve stays within `O(η²)` of its chord, uniformly in `M`. -/
theorem norm_newtonCurve_chord_le (hη : 0 < η) (hd : DifferentiableOn ℂ Ψ (ball x₀ (2 * r)))
    (hb : ∀ z ∈ ball x₀ (2 * r), ‖Ψ z - z‖ ≤ η) {M : ℕ} (hM : 1 ≤ M) (hMr : 234 * M * η ≤ r) {x : E}
    (hx : x ∈ ball x₀ r) {t : ℂ} (ht : ‖t‖ ≤ 2) :
    ‖newtonCurve ℂ Ψ M x t - x - t • (Ψ x - x)‖ ≤ 32 * η ^ 2 / r := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hMr
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [newtonCurve_sub, sum_range_succ']
  have e : binom (0 + 1) t • orbitDiff Ψ (0 + 1) x = t • (Ψ x - x) := by
    rw [zero_add, binom_one]; rfl
  rw [e, add_sub_cancel_right]
  have hsmall : ∀ j : ℕ, (j : ℝ) + 2 ≤ 4 * 2 ^ j := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  have hprod : ∀ j : ℕ, ((j : ℝ) + 3) * (j + 2) ≤ 8 * 2 ^ j := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have := hsmall j
      push_cast; rw [pow_succ]; nlinarith
  have hterm : ∀ j ∈ range m, ‖binom (j + 1 + 1) t • orbitDiff Ψ (j + 1 + 1) x‖ ≤
      16 * η ^ 2 / r * (1 / 2) ^ j := fun j hj => by
    have hjM : ((j + 1 + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (mem_range.1 hj)
    have h1 := norm_orbitDiff_le hη hd hb (j := j + 1) (by nlinarith) hx
    have h2 := norm_binom_le_two ht (j + 1 + 1)
    have h4 : 2 * η * (j + 1 + 1 : ℕ) / r ≤ 1 / 4 := by rw [div_le_iff₀ hr]; nlinarith
    rw [norm_smul]
    calc _ ≤ (((j + 1 + 1 : ℕ) : ℝ) + 1) * (η * (2 * η * (j + 1 + 1 : ℕ) / r) ^ (j + 1)) := by
          gcongr
      _ = 2 * η ^ 2 / r * (((j : ℝ) + 3) * (j + 2)) * (2 * η * (j + 1 + 1 : ℕ) / r) ^ j := by
          rw [pow_succ]; push_cast; ring
      _ ≤ 2 * η ^ 2 / r * (8 * 2 ^ j) * (1 / 4) ^ j :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hprod j) (by positivity))
            (pow_le_pow_left₀ (by positivity) h4 j) (by positivity) (by positivity)
      _ = _ := by
          rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
          have : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
          linear_combination 16 * η ^ 2 / r * (1 / 2) ^ j * this
  calc _ ≤ ∑ j ∈ range m, 16 * η ^ 2 / r * (1 / 2) ^ j := norm_sum_le_of_le _ hterm
    _ = 16 * η ^ 2 / r * ∑ j ∈ range m, (1 / 2) ^ j := by rw [mul_sum]
    _ ≤ 16 * η ^ 2 / r * 2 := by gcongr; exact sum_half_le m
    _ = _ := by ring

/-- Cauchy's estimate on the disk of radius `2` for the derivative on the unit disk. -/
theorem norm_deriv_le_of_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : ℂ → G}
    {ρ C : ℝ} (hρ : 2 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hC : ∀ t, ‖t‖ ≤ 2 → ‖g t‖ ≤ C)
    {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖deriv g t‖ ≤ C := by
  have hin : ∀ z ∈ closedBall t 1, ‖z‖ ≤ 2 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z t]
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := t) (R := 1) (C := C) (f := g)
    one_pos ?_ fun z hz => hC z (hin z (sphere_subset_closedBall hz))
  · simpa using this
  · refine DifferentiableOn.diffContOnCl (hg.mono fun z hz => ?_)
    rw [closure_ball _ one_ne_zero] at hz
    rw [mem_ball_zero_iff]; linarith [hin z hz]

/-- What the energy estimate needs from the interpolation, on the unit disk. -/
theorem defect_analytic [CompleteSpace E] (hη : 0 < η)
    (hd : DifferentiableOn ℂ Ψ (ball x₀ (2 * r)))
    (hb : ∀ z ∈ ball x₀ (2 * r), ‖Ψ z - z‖ ≤ η) {M : ℕ} (hM : 1 ≤ M) (hMr : 234 * M * η ≤ r) {x : E}
    (hx : x ∈ ball x₀ (r / 2)) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    newtonCurve ℂ Ψ M x t ∈ ball x₀ r ∧
    ‖Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M (Ψ x) t‖ ≤ r * (1 / 3) ^ (M + 1) ∧
    ‖deriv (fun t => Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M (Ψ x) t) t‖ ≤
      r * (1 / 3) ^ (M + 1) ∧
    ‖newtonCurve ℂ Ψ M (Ψ x) t‖ ≤ ‖x₀‖ + 2 * r ∧
    ‖deriv (newtonCurve ℂ Ψ M (Ψ x)) t‖ ≤ ‖x₀‖ + 2 * r ∧
    ‖newtonCurve ℂ Ψ M x t - x - t • (Ψ x - x)‖ ≤ 32 * η ^ 2 / r ∧
    ‖deriv (newtonCurve ℂ Ψ M x) t - (Ψ x - x)‖ ≤ 32 * η ^ 2 / r := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hMr
  have hηr : η ≤ r / 234 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hxr : x ∈ ball x₀ r := ball_subset_ball (by linarith) hx
  have hx2 : x ∈ ball x₀ (2 * r) := ball_subset_ball (by linarith) hx
  have hΨx : ‖Ψ x - x‖ ≤ η := hb x hx2
  rw [mem_ball, dist_eq_norm] at hx
  have hΨxr : Ψ x ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (Ψ x) x x₀]
  have h1 : ∀ t : ℂ, ‖t‖ ≤ 4 * M + 8 → ‖newtonCurve ℂ Ψ M x t - x‖ ≤ r / 3 := fun t ht =>
    norm_newtonCurve_sub_le hη hd hb hM hMr hxr ht
  have h2 : ∀ t : ℂ, ‖t‖ ≤ 4 * M + 8 → ‖newtonCurve ℂ Ψ M (Ψ x) t - Ψ x‖ ≤ r / 3 := fun t ht =>
    norm_newtonCurve_sub_le hη hd hb hM hMr hΨxr ht
  have hin : ∀ t : ℂ, ‖t‖ ≤ 4 * M + 8 → newtonCurve ℂ Ψ M x t ∈ ball x₀ r := fun t ht => by
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (newtonCurve ℂ Ψ M x t) x x₀, h1 t ht]
  have cγ : ∀ y, Differentiable ℂ (newtonCurve ℂ Ψ M y) := fun y =>
    (contDiff_newtonCurve (n := 1) Ψ M y).differentiable one_ne_zero
  set D : ℂ → E := fun t => Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M (Ψ x) t with hD
  have hDd : DifferentiableOn ℂ D (ball 0 (4 * M + 8)) := by
    refine DifferentiableOn.sub (DifferentiableOn.comp hd (cγ x).differentiableOn fun t ht => ?_)
      (cγ _).differentiableOn
    rw [mem_ball_zero_iff] at ht
    exact ball_subset_ball (by linarith) (hin t ht.le)
  have hDb : ∀ t : ℂ, ‖t‖ ≤ 4 * M + 8 → ‖D t‖ ≤ r := fun t ht => by
    have e : D t = (Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M x t) +
        (newtonCurve ℂ Ψ M x t - x) - (newtonCurve ℂ Ψ M (Ψ x) t - Ψ x) - (Ψ x - x) := by
      simp only [hD]; abel
    have h3 := hb _ (ball_subset_ball (by linarith) (hin t ht) :
      newtonCurve ℂ Ψ M x t ∈ ball x₀ (2 * r))
    rw [e]
    have n1 := norm_sub_le ((Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M x t) +
        (newtonCurve ℂ Ψ M x t - x) - (newtonCurve ℂ Ψ M (Ψ x) t - Ψ x)) (Ψ x - x)
    have n2 := norm_sub_le ((Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M x t) +
        (newtonCurve ℂ Ψ M x t - x)) (newtonCurve ℂ Ψ M (Ψ x) t - Ψ x)
    have n3 := norm_add_le (Ψ (newtonCurve ℂ Ψ M x t) - newtonCurve ℂ Ψ M x t)
        (newtonCurve ℂ Ψ M x t - x)
    linarith [h1 t ht, h2 t ht]
  have hDs : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖D t‖ ≤ r * (1 / 3) ^ (M + 1) := fun t ht =>
    norm_le_pow_of_zeros (ρ := 4 * M + 6) (ρ₁ := 4 * M + 8) (by linarith) le_rfl hr.le hDd
      (fun t ht => hDb t (by rw [mem_sphere_zero_iff_norm] at ht; linarith))
      (fun l hl => defect_nat (𝕜 := ℂ) Ψ hl x) ht
  have hbig : (2 : ℝ) < 4 * M + 8 := by linarith
  have hy : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖newtonCurve ℂ Ψ M (Ψ x) t‖ ≤ ‖x₀‖ + 2 * r := fun t ht => by
    have a1 := h2 t (by linarith)
    rw [mem_ball, dist_eq_norm] at hΨxr
    have a2 := norm_le_norm_add_norm_sub' (newtonCurve ℂ Ψ M (Ψ x) t) (Ψ x)
    have a3 := norm_le_norm_add_norm_sub' (Ψ x) x₀
    linarith
  have hc : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖newtonCurve ℂ Ψ M x t - x - t • (Ψ x - x)‖ ≤ 32 * η ^ 2 / r :=
    fun t ht => norm_newtonCurve_chord_le hη hd hb hM hMr hxr ht
  refine ⟨hin t (by linarith), hDs t (by linarith), norm_deriv_le_of_two hbig hDd hDs ht,
    hy t (by linarith), norm_deriv_le_of_two hbig (cγ _).differentiableOn hy ht,
    hc t (by linarith), ?_⟩
  have hcd : HasDerivAt (fun t : ℂ => newtonCurve ℂ Ψ M x t - x - t • (Ψ x - x))
      (deriv (newtonCurve ℂ Ψ M x) t - (Ψ x - x)) t := by
    have := (((cγ x) t).hasDerivAt.sub_const x).fun_sub
      ((hasDerivAt_id t).smul_const (Ψ x - x))
    simpa using this
  rw [← hcd.deriv]
  refine norm_deriv_le_of_two (ρ := 3) (by norm_num) ?_ hc ht
  exact (((cγ x).sub_const x).sub (differentiable_id.smul_const _)).differentiableOn

end Geomnum
