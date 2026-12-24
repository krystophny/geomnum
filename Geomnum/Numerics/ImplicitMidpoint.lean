/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Mathlib

/-!
# The implicit midpoint rule for a Hamiltonian vector field

Let `E` be a real Banach space, `f : E → E` and `h` a step. A step of the implicit midpoint rule
from `z` to `z'` satisfies `z' = z + h f((z + z')/2)`. Written with the midpoint `m` it reads

  `m = z + (h/2) f(m)`,  `z' = 2 m - z`.                                                    (1)

* `exists_unique_midpoint`: if `‖f‖ ≤ M` and `f` is Lipschitz with constant `L` on the closed ball
  of radius `r` about `z`, with `|h| M ≤ 2 r` and `|h| L < 2`, then (1) has exactly one solution
  `m` in the ball.
* `exists_local_midpointStep`: near a solution of (1) with `|h| ‖Df(m)‖ < 2` the step is a map
  `Ψ`, as smooth as `f`.
* `midpointStep_symplectic`: if `ω(Df(m) u, w) + ω(u, Df(m) w) = 0`, then `ω(DΨ u, DΨ w) = ω(u, w)`.
* `hamiltonian_fderiv`: the condition holds for `ω(f(z), w) = dH(z) w` with `H` of class `C²`.

All hypotheses are local, so `f` may be singular away from the orbit. For the symplecticity let
`u' = DΨ u` and `ū = (u + u')/2`. The derivative of the rule is `u' - u = h Df(m) ū`, hence

  `ω(u', w') - ω(u, w) = ω(u' - u, w̄) + ω(ū, w' - w) = h (ω(Df ū, w̄) + ω(ū, Df w̄)) = 0`.
-/

open Set Metric Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `z'` is a step of the implicit midpoint rule from `z`. -/
def IsMidpointStep (f : E → E) (h : ℝ) (z z' : E) : Prop :=
  z' = z + h • f ((1 / 2 : ℝ) • (z + z'))

/-- The rule in terms of the midpoint. -/
lemma isMidpointStep_iff {f : E → E} {h : ℝ} {z z' : E} :
    IsMidpointStep f h z z' ↔
      (1 / 2 : ℝ) • (z + z') = z + (h / 2) • f ((1 / 2 : ℝ) • (z + z')) := by
  unfold IsMidpointStep
  set y := f ((1 / 2 : ℝ) • (z + z'))
  constructor
  · intro e
    linear_combination (norm := module) (1 / 2 : ℝ) • e
  · intro e
    linear_combination (norm := module) (2 : ℝ) • e

/-- A solution `m` of (1) gives the step `2 m - z`. -/
lemma isMidpointStep_of_midpoint {f : E → E} {h : ℝ} {z m : E} (hm : m = z + (h / 2) • f m) :
    IsMidpointStep f h z ((2 : ℝ) • m - z) := by
  have e : (1 / 2 : ℝ) • (z + ((2 : ℝ) • m - z)) = m := by module
  rw [isMidpointStep_iff, e]
  exact hm

/-- **Solvability with an explicit step bound.** On the closed ball of radius `r` about `z` let
`‖f‖ ≤ M` and let `f` be `L`-Lipschitz. For `|h| M ≤ 2 r` and `|h| L < 2` the midpoint equation has
exactly one solution in the ball. -/
theorem exists_unique_midpoint [CompleteSpace E] {f : E → E} {h r M L : ℝ} {z : E} (hr : 0 ≤ r)
    (hM : ∀ y ∈ closedBall z r, ‖f y‖ ≤ M)
    (hL : ∀ y ∈ closedBall z r, ∀ y' ∈ closedBall z r, ‖f y - f y'‖ ≤ L * ‖y - y'‖)
    (hL0 : 0 ≤ L) (hhM : |h| * M ≤ 2 * r) (hhL : |h| * L < 2) :
    ∃! m, m ∈ closedBall z r ∧ m = z + (h / 2) • f m := by
  set T : E → E := fun y => z + (h / 2) • f y with hT
  have hh : ‖h / 2‖ = |h| / 2 := by rw [Real.norm_eq_abs, abs_div, abs_two]
  have hmaps : MapsTo T (closedBall z r) (closedBall z r) := fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    have e : T y - z = (h / 2) • f y := by simp only [hT]; abel
    rw [e, norm_smul, hh]
    have := mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg h)
    linarith
  have hdist : ∀ y ∈ closedBall z r, ∀ y' ∈ closedBall z r,
      ‖T y - T y'‖ ≤ |h| * L / 2 * ‖y - y'‖ := fun y hy y' hy' => by
    have e : T y - T y' = (h / 2) • (f y - f y') := by simp only [hT, smul_sub]; abel
    rw [e, norm_smul, hh]
    have := mul_le_mul_of_nonneg_left (hL y hy y' hy') (abs_nonneg h)
    linarith
  have hk : 0 ≤ |h| * L / 2 := by positivity
  have hc : ContractingWith ⟨|h| * L / 2, hk⟩ (hmaps.restrict T _ _) := by
    refine ⟨NNReal.coe_lt_coe.1 (show |h| * L / 2 < ((1 : NNReal) : ℝ) by rw [NNReal.coe_one]; linarith),
      LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hdist y y.2 y' y'.2
  obtain ⟨m, hm, hfix, -⟩ := hc.exists_fixedPoint' (s := closedBall z r) isClosed_closedBall.isComplete
    hmaps (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨m, ⟨hm, hfix.symm⟩, fun m' ⟨hm', hfix'⟩ => ?_⟩
  have h1 := hdist m' hm' m hm
  have e1 : T m' = m' := hfix'.symm
  have e2 : T m = m := hfix
  rw [e1, e2] at h1
  have h2 : (1 - |h| * L / 2) * ‖m' - m‖ ≤ 0 := by linarith
  have h3 : 0 < 1 - |h| * L / 2 := by linarith
  have h4 : ‖m' - m‖ ≤ 0 := by
    by_contra hcon
    exact absurd h2 (not_le.2 (mul_pos h3 (not_le.1 hcon)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

/-- `1 - (h/2) A` is invertible for `|h| ‖A‖ < 2`. -/
lemma isUnit_one_sub_half_smul [CompleteSpace E] {A : E →L[ℝ] E} {h : ℝ} (hA : |h| * ‖A‖ < 2) :
    IsUnit (1 - (h / 2) • A) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
  linarith

/-- **Local step map.** Let `m` solve the midpoint equation for `z`, let `f` be `Cⁿ` near `m` with
`n ≥ 1`, and let `1 - (h/2) Df(m)` be invertible. There is a map `Ψ`, `Cⁿ` near `z`, whose values are
the steps of the rule. -/
theorem exists_local_midpointStep_of_isUnit [CompleteSpace E] {f : E → E} {h : ℝ} {z m : E}
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f m) (hm : m = z + (h / 2) • f m)
    (hA : IsUnit (1 - (h / 2) • fderiv ℝ f m)) :
    ∃ Ψ : E → E, Ψ z = (2 : ℝ) • m - z ∧ ContDiffAt ℝ n Ψ z ∧
      ∀ᶠ y in 𝓝 z, IsMidpointStep f h y (Ψ y) := by
  set A := fderiv ℝ f m
  obtain ⟨u, hu⟩ := hA
  set G : E → E := fun y => y - (h / 2) • f y with hG
  have hGc : ContDiffAt ℝ n G m := contDiffAt_id.sub (contDiffAt_const.smul hf)
  let A' : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hA' : (A' : E →L[ℝ] E) = 1 - (h / 2) • A := by rw [← hu]; rfl
  have hGd : HasFDerivAt G (A' : E →L[ℝ] E) m := by
    rw [hA']
    have h1 : HasFDerivAt f A m := (hf.differentiableAt hn).hasFDerivAt
    exact HasFDerivAt.sub (hasFDerivAt_id m) (h1.const_smul (h / 2))
  have hGm : G m = z := by
    simp only [hG]
    nth_rewrite 1 [hm]
    abel
  have hinv : ContDiffAt ℝ n (hGc.localInverse hGd hn) (G m) := hGc.to_localInverse hGd hn
  have hinvm : hGc.localInverse hGd hn (G m) = m := hGc.localInverse_apply_image hGd hn
  rw [hGm] at hinv hinvm
  have hright : ∀ᶠ y in 𝓝 z, G (hGc.localInverse hGd hn y) = y := by
    have := (hGc.hasStrictFDerivAt hGd hn).eventually_right_inverse
    rw [hGm] at this
    exact this
  refine ⟨fun y => (2 : ℝ) • hGc.localInverse hGd hn y - y, by simp only [hinvm],
    (contDiffAt_const.smul hinv).sub contDiffAt_id, hright.mono fun y hy => ?_⟩
  refine isMidpointStep_of_midpoint ?_
  have : hGc.localInverse hGd hn y - (h / 2) • f (hGc.localInverse hGd hn y) = y := hy
  exact sub_eq_iff_eq_add.1 this

/-- The local step map for `|h| ‖Df(m)‖ < 2`. -/
theorem exists_local_midpointStep [CompleteSpace E] {f : E → E} {h : ℝ} {z m : E}
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f m) (hm : m = z + (h / 2) • f m)
    (hA : |h| * ‖fderiv ℝ f m‖ < 2) :
    ∃ Ψ : E → E, Ψ z = (2 : ℝ) • m - z ∧ ContDiffAt ℝ n Ψ z ∧
      ∀ᶠ y in 𝓝 z, IsMidpointStep f h y (Ψ y) :=
  exists_local_midpointStep_of_isUnit hn hf hm (isUnit_one_sub_half_smul hA)

/-- **Symplecticity.** Let `Ψ` be differentiable at `z`, let its values near `z` be steps of the
rule, and let `m = (z + Ψ z)/2`. If `Df(m)` is infinitesimally symplectic for the bilinear form
`ω`, then `DΨ(z)` preserves `ω`. -/
theorem midpointStep_symplectic {f Ψ : E → E} {h : ℝ} {z : E} (ω : E →L[ℝ] E →L[ℝ] ℝ)
    (hΨ : DifferentiableAt ℝ Ψ z) (hstep : ∀ᶠ y in 𝓝 z, IsMidpointStep f h y (Ψ y))
    (hf : DifferentiableAt ℝ f ((1 / 2 : ℝ) • (z + Ψ z)))
    (hω : ∀ u w, ω (fderiv ℝ f ((1 / 2 : ℝ) • (z + Ψ z)) u) w
      + ω u (fderiv ℝ f ((1 / 2 : ℝ) • (z + Ψ z)) w) = 0) (u w : E) :
    ω (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) = ω u w := by
  set A := fderiv ℝ f ((1 / 2 : ℝ) • (z + Ψ z))
  set D := fderiv ℝ Ψ z
  have hmid : HasFDerivAt (fun y => (1 / 2 : ℝ) • (y + Ψ y))
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + D)) z :=
    HasFDerivAt.const_smul (HasFDerivAt.add (hasFDerivAt_id z) hΨ.hasFDerivAt) _
  have hfm : HasFDerivAt (fun y => f ((1 / 2 : ℝ) • (y + Ψ y)))
      (A.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + D))) z :=
    HasFDerivAt.comp z (g := f) hf.hasFDerivAt hmid
  have hr : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E
      + h • A.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + D))) z :=
    HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.add (hasFDerivAt_id z) (HasFDerivAt.const_smul hfm h)) hstep
  have hD : ∀ v, D v = v + h • A ((1 / 2 : ℝ) • (v + D v)) := fun v => by
    have := congrArg (fun L : E →L[ℝ] E => L v) (hΨ.hasFDerivAt.unique hr)
    exact this
  have hu := hD u
  have hw := hD w
  set u' := D u
  set w' := D w
  have e := hω ((1 / 2 : ℝ) • (u + u')) ((1 / 2 : ℝ) • (w + w'))
  have e1 : ω (u' - u) ((1 / 2 : ℝ) • (w + w'))
      = h * ω (A ((1 / 2 : ℝ) • (u + u'))) ((1 / 2 : ℝ) • (w + w')) := by
    have : u' - u = h • A ((1 / 2 : ℝ) • (u + u')) := by rw [sub_eq_iff_eq_add']; exact hu
    rw [this, ω.map_smul, _root_.smul_apply, smul_eq_mul]
  have e2 : ω ((1 / 2 : ℝ) • (u + u')) (w' - w)
      = h * ω ((1 / 2 : ℝ) • (u + u')) (A ((1 / 2 : ℝ) • (w + w'))) := by
    have : w' - w = h • A ((1 / 2 : ℝ) • (w + w')) := by rw [sub_eq_iff_eq_add']; exact hw
    rw [this, (ω _).map_smul, smul_eq_mul]
  have e3 : ω u' w' - ω u w
      = ω (u' - u) ((1 / 2 : ℝ) • (w + w')) + ω ((1 / 2 : ℝ) • (u + u')) (w' - w) := by
    simp only [map_sub, map_smul, map_add, _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      smul_eq_mul]
    ring
  have e4 : ω u' w' - ω u w = 0 := by rw [e3, e1, e2, ← mul_add, e, mul_zero]
  exact sub_eq_zero.1 e4

/-- The derivative of a Hamiltonian vector field, `ω(f(y), w) = dH(y) w` near `m` with `H` of
class `C²` and `ω` alternating, is infinitesimally symplectic. -/
theorem hamiltonian_fderiv {f : E → E} {H : E → ℝ} {m : E} {ω : E →L[ℝ] E →L[ℝ] ℝ}
    (hω : ∀ u w, ω u w = -ω w u) (hf : DifferentiableAt ℝ f m) (hH : ContDiffAt ℝ 2 H m)
    (hfH : ∀ᶠ y in 𝓝 m, ω (f y) = fderiv ℝ H y) (u w : E) :
    ω (fderiv ℝ f m u) w + ω u (fderiv ℝ f m w) = 0 := by
  have h1 : HasFDerivAt (fun y => ω (f y)) (ω.comp (fderiv ℝ f m)) m :=
    HasFDerivAt.comp m (g := ω) ω.hasFDerivAt hf.hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ H) m = ω.comp (fderiv ℝ f m) :=
    (HasFDerivAt.congr_of_eventuallyEq h1 (hfH.mono fun y hy => hy.symm)).fderiv
  have hs : IsSymmSndFDerivAt ℝ H m := hH.isSymmSndFDerivAt (by simp)
  have h3 := hs u w
  rw [h2] at h3
  have h4 : ω (fderiv ℝ f m u) w = ω (fderiv ℝ f m w) u := h3
  rw [h4, hω u, add_neg_cancel]

end Geomnum
