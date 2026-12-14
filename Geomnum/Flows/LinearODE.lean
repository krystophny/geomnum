/-
Copyright (c) 2026 Christopher Albert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear ODEs on a compact interval

Let `F` be a Banach space and `A : ℝ → F →L[ℝ] F` continuous on `[a, b]`. The
linear equation

  `x'(t) = A(t) x(t)`,  `x(a) = x₀`

has a solution on all of `[a, b]` (`exists_linearODE_solution`). Mathlib's
Picard–Lindelöf theorem gives a solution only on intervals of length below
`1 / sup ‖A‖`, so solutions on such intervals are glued (`glue_hasDerivWithinAt`).
-/

open Set Filter Metric
open scoped NNReal Topology

namespace Geomnum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two solutions on `[a, s]` and `[s, c]` that agree at `s` glue to one on `[a, c]`. -/
theorem glue_hasDerivWithinAt {v : ℝ → F → F} {α β : ℝ → F} {a s c : ℝ}
    (hα : ∀ t ∈ Icc a s, HasDerivWithinAt α (v t (α t)) (Icc a s) t)
    (hβ : ∀ t ∈ Icc s c, HasDerivWithinAt β (v t (β t)) (Icc s c) t) (hs : β s = α s) :
    ∀ t ∈ Icc a c, HasDerivWithinAt (fun t => if t ≤ s then α t else β t)
      (v t (if t ≤ s then α t else β t)) (Icc a c) t := by
  set γ : ℝ → F := fun t => if t ≤ s then α t else β t
  have hγα : ∀ t ∈ Icc a s, γ t = α t := fun t ht => by simp [γ, ht.2]
  have hγβ : ∀ t ∈ Icc s c, γ t = β t := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp [γ, hs]
    · simp [γ, not_le.2 h]
  intro t ht
  show HasDerivWithinAt γ (v t (γ t)) (Icc a c) t
  rcases lt_trichotomy t s with h | rfl | h
  · have hmem : Icc a s ∈ 𝓝[Icc a c] t :=
      mem_nhdsWithin.2 ⟨Iio s, isOpen_Iio, h, fun y hy => ⟨hy.2.1, hy.1.le⟩⟩
    have := ((hα t ⟨ht.1, h.le⟩).congr_of_mem hγα ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin hmem
    rwa [hγα t ⟨ht.1, h.le⟩]
  · have h1 := (hα t ⟨ht.1, le_rfl⟩).congr_of_mem hγα ⟨ht.1, le_rfl⟩
    have h2 := (hβ t ⟨le_rfl, ht.2⟩).congr_of_mem hγβ ⟨le_rfl, ht.2⟩
    rw [hγα t ⟨ht.1, le_rfl⟩]
    rw [hs] at h2
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc ht.1 ht.2] at this
  · have hmem : Icc s c ∈ 𝓝[Icc a c] t :=
      mem_nhdsWithin.2 ⟨Ioi s, isOpen_Ioi, h, fun y hy => ⟨hy.1.le, hy.2.2⟩⟩
    have := ((hβ t ⟨h.le, ht.2⟩).congr_of_mem hγβ ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    rwa [hγβ t ⟨h.le, ht.2⟩]

variable [CompleteSpace F]

/-- On an interval with `(c - s) K ≤ 1/2` and `‖A t‖ ≤ K`, the linear equation has a
solution from any initial value. -/
theorem exists_linearODE_solution_short {A : ℝ → F →L[ℝ] F} {s c : ℝ} {K : ℝ≥0}
    (hsc : s ≤ c) (hA : ContinuousOn A (Icc s c)) (hK : ∀ t ∈ Icc s c, ‖A t‖ ≤ K)
    (hlen : (c - s) * K ≤ 1 / 2) (x₀ : F) :
    ∃ α : ℝ → F, α s = x₀ ∧ ∀ t ∈ Icc s c, HasDerivWithinAt α (A t (α t)) (Icc s c) t := by
  set R : ℝ≥0 := ‖x₀‖₊
  have hpl : IsPicardLindelof (fun t x => A t x) (⟨s, le_rfl, hsc⟩ : Icc s c) x₀ R 0
      (K * (R + R)) K := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x hx => ?_, ?_⟩
    · exact ((A t).lipschitzWith.weaken (by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hK t ht)).lipschitzOnWith
    · exact (hA.clm_apply continuousOn_const)
    · have hx' : ‖x‖ ≤ R + R := by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [mem_closedBall, dist_eq_norm] at hx
        have hR : (R : ℝ) = ‖x₀‖ := coe_nnNorm x₀
        rw [hR] at hx ⊢; linarith
      calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := (A t).le_opNorm x
        _ ≤ K * (R + R) := by
          exact mul_le_mul (hK t ht) hx' (norm_nonneg _) K.2
    · simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_zero, sub_zero, sub_self,
        max_eq_left (sub_nonneg.2 hsc)]
      have hR : (0 : ℝ) ≤ R := R.2
      nlinarith [K.2]
  obtain ⟨α, h0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

/-- **Global existence for linear ODEs.** For `A` continuous on `[a, b]`, the equation
`x' = A(t) x` has a solution on `[a, b]` with `x(a) = x₀`. -/
theorem exists_linearODE_solution {A : ℝ → F →L[ℝ] F} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (x₀ : F) :
    ∃ α : ℝ → F, α a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K : ℝ≥0 := ⟨max C 0 + 1, by positivity⟩
  have hKpos : (0 : ℝ) < K := by show (0 : ℝ) < max C 0 + 1; positivity
  have hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K := fun t ht => by
    show ‖A t‖ ≤ max C 0 + 1; linarith [hC t ht, le_max_left C 0]
  set h : ℝ := 1 / (2 * K)
  have hh : 0 < h := by positivity
  set e : ℕ → ℝ := fun n => min b (a + n * h)
  have he0 : e 0 = a := by simp [e, hab]
  have hae : ∀ n, a ≤ e n := fun n => le_min hab (by nlinarith [n.cast_nonneg (α := ℝ)])
  have heb : ∀ n, e n ≤ b := fun n => min_le_left _ _
  have hmono : ∀ n, e n ≤ e (n + 1) := fun n =>
    min_le_min le_rfl (by push_cast; nlinarith)
  have hstep : ∀ n, (e (n + 1) - e n) * K ≤ 1 / 2 := fun n => by
    have h1 : e (n + 1) ≤ a + (n + 1) * h := by push_cast [e]; exact min_le_right _ _
    have h2 : e (n + 1) - e n ≤ h := by
      rcases le_total b (a + n * h) with hb | hb
      · have : e n = b := min_eq_left hb
        linarith [heb (n + 1)]
      · have : e n = a + n * h := min_eq_right hb
        linarith
    have : h * K = 1 / 2 := by simp only [h]; field_simp
    nlinarith [sub_nonneg.2 (hmono n)]
  have hP : ∀ n : ℕ, ∃ α : ℝ → F, α a = x₀ ∧
      ∀ t ∈ Icc a (e n), HasDerivWithinAt α (A t (α t)) (Icc a (e n)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, h0, hα⟩ := exists_linearODE_solution_short (le_refl a)
        (hA.mono (Icc_subset_Icc le_rfl hab)) (fun t ht => hK t ⟨ht.1, ht.2.trans hab⟩)
        (by simp) x₀
      exact ⟨α, h0, by rw [he0]; exact hα⟩
    | succ n ih =>
      obtain ⟨α, h0, hα⟩ := ih
      obtain ⟨β, hβ0, hβ⟩ := exists_linearODE_solution_short (hmono n)
        (hA.mono (Icc_subset_Icc (hae n) (heb _)))
        (fun t ht => hK t ⟨(hae n).trans ht.1, ht.2.trans (heb _)⟩) (hstep n) (α (e n))
      refine ⟨fun t => if t ≤ e n then α t else β t, by simp [hae n, h0], ?_⟩
      exact glue_hasDerivWithinAt hα hβ hβ0
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / h)
  have heN : e N = b := min_eq_left (by
    have := (div_lt_iff₀ hh).1 hN
    linarith)
  obtain ⟨α, h0, hα⟩ := hP N
  exact ⟨α, h0, by rw [← heN]; exact hα⟩

end Geomnum
