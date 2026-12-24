/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.Reversible
import Geomnum.Numerics.StageEquations

/-!
# One-step methods as relations

An implicit method with coefficient operators `A i j` and weights `b i` relates `x` to `y` through
stages `Y i` in a domain `U`:

  `Y i = x + h • ∑ j, A i j (f (Y j))`,  `y = x + h • ∑ i, b i • f (Y i)`   (`IsStep`).

* `exists_stages_ball`, `stages_unique_ball`: exactly one solution with stages in the ball
  `‖Y i - x‖ ≤ R` where `‖f‖ ≤ M` and `f` is `L`-Lipschitz, if `|h| α M ≤ R` and `|h| α L < 1`.
  Here `α` bounds the row sums `∑ j, ‖A i j‖`.
* `IsStep.reverse`: under a reversible `f`, `ρ` maps a step `h` to a step `-h` when `ρ` commutes
  with every `A i j`.
* `IsStep.symm` (Hairer, Lubich and Wanner, Theorem V.2.3): a method with
  `A (σ i) (σ j) + A i j = b j` and `b (σ i) = b i` for a permutation `σ` is symmetric.
* `reversible_map`: a step map of a symmetric method satisfies `Ψ ∘ ρ ∘ Ψ = ρ` where the step is
  unique.
-/

open Finset Metric

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

/-- `y` is reached from `x` by one step with stages in `U`. -/
def IsStep (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (U : Set E) (h : ℝ)
    (x y : E) : Prop :=
  ∃ Y : Fin s → E, (∀ i, Y i ∈ U) ∧ (∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) ∧
    y = x + h • ∑ i, b i • f (Y i)

variable {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} {f : E → E} {U : Set E} {h : ℝ}

theorem norm_sum_apply_le {α M : ℝ} {i : Fin s} (hA : ∑ j, ‖A i j‖ ≤ α) (hM : 0 ≤ M)
    {v : Fin s → E} (hv : ∀ j, ‖v j‖ ≤ M) : ‖∑ j, A i j (v j)‖ ≤ α * M :=
  calc ‖∑ j, A i j (v j)‖ ≤ ∑ j, ‖A i j‖ * M := (norm_sum_le _ _).trans <|
        sum_le_sum fun j _ => ((A i j).le_opNorm _).trans <| by gcongr; exact hv j
    _ = (∑ j, ‖A i j‖) * M := by rw [sum_mul]
    _ ≤ α * M := by gcongr

section Ball

variable {x : E} {R M L α : ℝ}

theorem stageMap_dist_ball (hL : ∀ u ∈ closedBall x R, ∀ v ∈ closedBall x R,
    ‖f u - f v‖ ≤ L * ‖u - v‖) (hL0 : 0 ≤ L) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) {Y Z : Fin s → E}
    (hY : ∀ i, Y i ∈ closedBall x R) (hZ : ∀ i, Z i ∈ closedBall x R) (i : Fin s) :
    ‖stageMap A h f x Y i - stageMap A h f x Z i‖ ≤ |h| * α * L * ‖Y - Z‖ := by
  have e : stageMap A h f x Y i - stageMap A h f x Z i =
      h • ∑ j, A i j (f (Y j) - f (Z j)) := by
    simp only [stageMap, map_sub, sum_sub_distrib, smul_sub]; abel
  rw [e, norm_smul, Real.norm_eq_abs]
  have := norm_sum_apply_le (hA i) (M := L * ‖Y - Z‖) (by positivity)
    (v := fun j => f (Y j) - f (Z j)) fun j => (hL _ (hY j) _ (hZ j)).trans <| by
      gcongr; exact norm_le_pi_norm (Y - Z) j
  calc |h| * ‖∑ j, A i j (f (Y j) - f (Z j))‖ ≤ |h| * (α * (L * ‖Y - Z‖)) := by gcongr
    _ = _ := by ring

theorem stages_unique_ball (hL : ∀ u ∈ closedBall x R, ∀ v ∈ closedBall x R,
    ‖f u - f v‖ ≤ L * ‖u - v‖) (hL0 : 0 ≤ L) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hsmall : |h| * α * L < 1) {Y Z : Fin s → E} (hY : ∀ i, Y i ∈ closedBall x R)
    (hZ : ∀ i, Z i ∈ closedBall x R) (eY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)))
    (eZ : ∀ i, Z i = x + h • ∑ j, A i j (f (Z j))) : Y = Z := by
  by_contra hne
  have hpos : 0 < ‖Y - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rcases isEmpty_or_nonempty (Fin s) with he | he
  · exact hne (Subsingleton.elim _ _)
  have : ‖Y - Z‖ ≤ |h| * α * L * ‖Y - Z‖ := (pi_norm_le_iff_of_nonempty _).2 fun i => by
    have := stageMap_dist_ball (h := h) hL hL0 hA hY hZ i
    simp only [stageMap] at this
    rwa [← eY i, ← eZ i] at this
  nlinarith

theorem exists_stages_ball [CompleteSpace E] (hR : 0 ≤ R) (hM : ∀ u ∈ closedBall x R, ‖f u‖ ≤ M)
    (hL : ∀ u ∈ closedBall x R, ∀ v ∈ closedBall x R, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL0 : 0 ≤ L)
    (hα : 0 ≤ α) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α) (hhM : |h| * α * M ≤ R)
    (hsmall : |h| * α * L < 1) :
    ∃ Y : Fin s → E, (∀ i, Y i ∈ closedBall x R) ∧ ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hR))
  set S : Set (Fin s → E) := closedBall (fun _ => x) R with hS
  have hmem : ∀ {Y : Fin s → E}, Y ∈ S ↔ ∀ i, Y i ∈ closedBall x R := fun {Y} => by
    simp only [hS, mem_closedBall, dist_pi_le_iff hR]
  have hmaps : Set.MapsTo (stageMap A h f x) S S := fun Y hY => hmem.2 fun i => by
    rw [mem_closedBall, dist_eq_norm]
    simp only [stageMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖∑ j, A i j (f (Y j))‖ ≤ |h| * (α * M) := by
          gcongr; exact norm_sum_apply_le (hA i) hM0 fun j => hM _ (hmem.1 hY j)
      _ ≤ R := by rwa [← mul_assoc]
  have hK : 0 ≤ |h| * α * L := by positivity
  have hc : ContractingWith (Real.toNNReal (|h| * α * L)) (hmaps.restrict (stageMap A h f x) S S) :=
    ⟨by rw [Real.toNNReal_lt_one]; exact hsmall, LipschitzWith.of_dist_le_mul fun Y Z => by
      rw [Real.coe_toNNReal _ hK]
      simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2 fun i => ?_
      exact stageMap_dist_ball hL hL0 hA (hmem.1 Y.2) (hmem.1 Z.2) i⟩
  obtain ⟨Y, hY, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (hmem.2 fun _ => mem_closedBall_self hR : (fun _ => x) ∈ S) (edist_ne_top _ _)
  exact ⟨Y, hmem.1 hY, fun i => (congrFun hfix i).symm⟩

end Ball

/-- A reversing map `ρ` turns a step `h` into a step `-h`. -/
theorem IsStep.reverse {ρ : E →L[ℝ] E} (hf : ReversibleOn ρ f U) (hρ : Set.MapsTo ρ U U)
    (hA : ∀ i j v, A i j (ρ v) = ρ (A i j v)) {x y : E} (hs : IsStep A b f U h x y) :
    IsStep A b f U (-h) (ρ x) (ρ y) := by
  obtain ⟨Y, hU, hY, hy⟩ := hs
  refine ⟨fun i => ρ (Y i), fun i => hρ (hU i), fun i => ?_, ?_⟩
  · show ρ (Y i) = _
    conv_lhs => rw [hY i]
    simp only [map_add, map_smul, map_sum, hf _ (hU _), map_neg, hA, sum_neg_distrib, smul_neg,
      neg_smul, neg_neg]
  · rw [hy]
    simp only [map_add, map_smul, map_sum, hf _ (hU _), sum_neg_distrib, smul_neg, neg_smul,
      neg_neg]

/-- **Symmetric methods**: a step `h` from `x` to `y` is a step `-h` from `y` to `x`. -/
theorem IsStep.symm (σ : Equiv.Perm (Fin s)) (hb : ∀ i, b (σ i) = b i)
    (hA : ∀ i j v, A (σ i) (σ j) v + A i j v = b j • v) {x y : E}
    (hs : IsStep A b f U h x y) : IsStep A b f U (-h) y x := by
  obtain ⟨Y, hU, hY, hy⟩ := hs
  have hsum : ∑ i, b i • f (Y (σ i)) = ∑ i, b i • f (Y i) := by
    rw [← Equiv.sum_comp σ (fun i => b i • f (Y i))]
    simp only [hb]
  refine ⟨fun i => Y (σ i), fun i => hU _, fun i => ?_, ?_⟩
  · have e : ∑ j, A (σ i) j (f (Y j)) = ∑ j, b j • f (Y j) - ∑ j, A i j (f (Y (σ j))) := by
      rw [← Equiv.sum_comp σ (fun j => A (σ i) j (f (Y j))), ← hsum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [← hA i j]; abel
    show Y (σ i) = y + -h • ∑ j, A i j (f (Y (σ j)))
    rw [hY (σ i), e, hy, smul_sub, neg_smul]; abel
  · rw [hsum, hy, neg_smul]; abel

/-- **Reversible step maps.** Let `Ψ` be a step map of a symmetric method on `D`, and let the step
from `ρ (Ψ x)` be unique. Then `Ψ (ρ (Ψ x)) = ρ x`. -/
theorem reversible_map {ρ : E →L[ℝ] E} (hf : ReversibleOn ρ f U) (hρ : Set.MapsTo ρ U U)
    (hAρ : ∀ i j v, A i j (ρ v) = ρ (A i j v)) (σ : Equiv.Perm (Fin s))
    (hb : ∀ i, b (σ i) = b i) (hA : ∀ i j v, A (σ i) (σ j) v + A i j v = b j • v) {Ψ : E → E}
    {D : Set E} (hΨ : ∀ x ∈ D, IsStep A b f U h x (Ψ x)) {x : E} (hx : x ∈ D)
    (hx' : ρ (Ψ x) ∈ D) (huniq : ∀ y z, IsStep A b f U h (ρ (Ψ x)) y →
      IsStep A b f U h (ρ (Ψ x)) z → y = z) : Ψ (ρ (Ψ x)) = ρ x := by
  refine huniq _ _ (hΨ _ hx') ?_
  have := ((hΨ x hx).reverse hf hρ hAρ).symm σ hb hA
  rwa [neg_neg] at this

end Geomnum
