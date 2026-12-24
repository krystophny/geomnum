/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.Convergence
import Geomnum.Numerics.LocalStep

/-!
# Step maps near a compact set

For `f ∈ Cⁿ(U)`, `n ≥ 1`, and a compact `K ⊆ U` there are `δ, h₀ > 0` so that for `x` in the
`δ`-neighbourhood of `K` and `|h| < h₀` the stage equations have exactly one solution
`ballStages A f δ h x` in the ball of radius `δ` around `x`, and it is `Cⁿ` in `(x, h)`
(`exists_stepMap`). The step map is `stepMap A b f δ h x`, symplectic for a partitioned method
under the usual condition on its coefficients (`IsStepRegion.stepMap_symplectic`).
-/

open Finset Filter Matrix Metric Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

open Classical in
/-- Stages in the `δ`-ball around `x`, if they exist. -/
noncomputable def ballStages (A : Fin s → Fin s → E →L[ℝ] E) (f : E → E) (δ h : ℝ) (x : E) :
    Fin s → E :=
  if hx : ∃ Y : Fin s → E, (∀ i, Y i ∈ closedBall x δ) ∧
    ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)) then hx.choose else fun _ => x

/-- The step map with stages in the `δ`-ball. -/
noncomputable def stepMap (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (δ h : ℝ)
    (x : E) : E := x + h • ∑ i, b i • f (ballStages A f δ h x i)

theorem stepMap_zero (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) (f : E → E) (δ : ℝ) (x : E) :
    stepMap A b f δ 0 x = x := by simp [stepMap]

/-- What `exists_stepMap` provides on the neighbourhood `V` for `|h| < h₀`. -/
structure IsStepRegion (A : Fin s → Fin s → E →L[ℝ] E) (f : E → E) (n : WithTop ℕ∞) (U V : Set E)
    (δ h₀ m L : ℝ) : Prop where
  isOpen : IsOpen V
  ball : ∀ x ∈ V, closedBall x δ ⊆ U
  bound : ∀ x ∈ V, ∀ y ∈ closedBall x δ, ‖f y‖ ≤ m
  lipschitz : ∀ x ∈ V, ∀ u ∈ closedBall x δ, ∀ v ∈ closedBall x δ, ‖f u - f v‖ ≤ L * ‖u - v‖
  mem : ∀ x ∈ V, ∀ h, |h| < h₀ → ∀ i, ballStages A f δ h x i ∈ closedBall x δ
  eqn : ∀ x ∈ V, ∀ h, |h| < h₀ → ∀ i,
    ballStages A f δ h x i = x + h • ∑ j, A i j (f (ballStages A f δ h x j))
  unique : ∀ x ∈ V, ∀ h, |h| < h₀ → ∀ Y : Fin s → E, (∀ i, Y i ∈ closedBall x δ) →
    (∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) → Y = ballStages A f δ h x
  contDiffAt : ∀ x ∈ V, ∀ h, |h| < h₀ →
    ContDiffAt ℝ n (fun q : E × ℝ => ballStages A f δ q.2 q.1) (x, h)
  regular : ∀ x ∈ V, ∀ h, |h| < h₀ → (stageJac A h f (ballStages A f δ h x)).IsInvertible

/-- **Step maps near a compact set.** -/
theorem exists_stepMap [FiniteDimensional ℝ E] (A : Fin s → Fin s → E →L[ℝ] E) {f : E → E}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n f U) :
    ∃ V, K ⊆ V ∧ ∃ δ > 0, ∃ h₀ > 0, ∃ m ≥ 0, ∃ L ≥ 0, IsStepRegion A f n U V δ h₀ m L := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨δ, hδ, m, hm0, L, hL0, -, hsub, hML, hL⟩ := exists_tube hU hK hKU (hf.of_le hn)
  set α : ℝ := ∑ i, ∑ j, ‖A i j‖ with hα
  have hα0 : 0 ≤ α := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  have hA : ∀ i, ∑ j, ‖A i j‖ ≤ α := fun i =>
    single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => sum_nonneg fun j _ => norm_nonneg _)
      (mem_univ i)
  have hball : ∀ x ∈ thickening δ K, closedBall x δ ⊆ cthickening (2 * δ) K := fun x hx y hy => by
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    refine mem_cthickening_of_dist_le y z _ K hz ?_
    linarith [dist_triangle y x z, mem_closedBall.1 hy]
  set h₀ : ℝ := min (δ / (2 * (α * m + 1))) (1 / (2 * (α * L + 1))) with hh₀
  have hh₀pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hs1 : ∀ h : ℝ, |h| < h₀ → |h| * α * m < δ := fun h hh => by
    have h1 : |h| * (2 * (α * m + 1)) < δ :=
      (lt_div_iff₀ (by positivity)).1 (hh.trans_le (min_le_left _ _))
    have : 0 ≤ |h| * (α * m) := by positivity
    nlinarith [abs_nonneg h]
  have hs2 : ∀ h : ℝ, |h| < h₀ → |h| * α * L < 1 := fun h hh => by
    have h1 : |h| * (2 * (α * L + 1)) < 1 :=
      (lt_div_iff₀ (by positivity)).1 (hh.trans_le (min_le_right _ _))
    have : 0 ≤ |h| * (α * L) := by positivity
    nlinarith [abs_nonneg h]
  have hbd : ∀ x ∈ thickening δ K, ∀ y ∈ closedBall x δ, ‖f y‖ ≤ m := fun x hx y hy =>
    (hML y (hball x hx hy)).1
  have hlip : ∀ x ∈ thickening δ K, ∀ u ∈ closedBall x δ, ∀ v ∈ closedBall x δ,
      ‖f u - f v‖ ≤ L * ‖u - v‖ := fun x hx u hu v hv =>
    hL u (hball x hx hu) v (hball x hx hv)
  have hspec : ∀ x ∈ thickening δ K, ∀ h, |h| < h₀ → (∀ i, ballStages A f δ h x i ∈ closedBall x δ) ∧
      ∀ i, ballStages A f δ h x i = x + h • ∑ j, A i j (f (ballStages A f δ h x j)) := fun x hx h hh => by
    have hex := exists_stages_ball (A := A) (h := h) hδ.le (hbd x hx) (hlip x hx) hL0 hα0 hA
      (hs1 h hh).le (hs2 h hh)
    have e : ballStages A f δ h x = hex.choose := by unfold ballStages; exact dite_eq_left hex
    rw [e]; exact hex.choose_spec
  have huniq : ∀ x ∈ thickening δ K, ∀ h, |h| < h₀ → ∀ Y : Fin s → E,
      (∀ i, Y i ∈ closedBall x δ) → (∀ i, Y i = x + h • ∑ j, A i j (f (Y j))) →
      Y = ballStages A f δ h x := fun x hx h hh Y hY hYe =>
    stages_unique_ball (hlip x hx) hL0 hA (hs2 h hh) hY (hspec x hx h hh).1 hYe (hspec x hx h hh).2
  have hinv : ∀ x ∈ thickening δ K, ∀ h, |h| < h₀ →
      (stageJac A h f (ballStages A f δ h x)).IsInvertible := fun x hx h hh =>
    stageJac_isInvertible hα0 hL0 hA
      (fun j => (hML _ (hball x hx ((hspec x hx h hh).1 j))).2) (hs2 h hh)
  refine ⟨thickening δ K, self_subset_thickening hδ K, δ, hδ, h₀, hh₀pos, m, hm0, L, hL0,
    ⟨isOpen_thickening, fun x hx => (hball x hx).trans hsub, hbd, hlip,
      fun x hx h hh => (hspec x hx h hh).1, fun x hx h hh => (hspec x hx h hh).2, huniq, ?_, hinv⟩⟩
  intro x hx h hh
  set Y := ballStages A f δ h x with hYdef
  obtain ⟨hYb, hYe⟩ := hspec x hx h hh
  have hYU : ∀ i, Y i ∈ U := fun i => hsub (hball x hx (hYb i))
  obtain ⟨φ, hφ0, hφc, hφe, -⟩ := exists_local_stages (n := n) (by
    rintro rfl; simp at hn) (fun i => hf.contDiffAt (hU.mem_nhds (hYU i))) hYe (hinv x hx h hh)
  -- the stages lie strictly inside the ball
  have hstrict : ∀ i, dist (φ (h, x) i) x < δ := fun i => by
    rw [hφ0, dist_eq_norm]
    have e : Y i - x = h • ∑ j, A i j (f (Y j)) := by
      rw [sub_eq_iff_eq_add']; exact hYe i
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖∑ j, A i j (f (Y j))‖ ≤ |h| * (α * m) := by
          gcongr; exact norm_sum_apply_le (hA i) hm0 fun j => hbd x hx _ (hYb j)
      _ < δ := by rw [← mul_assoc]; exact hs1 h hh
  have hin : ∀ᶠ p in 𝓝 (h, x), ∀ i, dist (φ p i) p.2 < δ := eventually_all.2 fun i => by
    have c1 : ContinuousAt (fun p => φ p i) (h, x) :=
      (contDiffAt_pi.1 hφc i).continuousAt
    exact (c1.dist continuousAt_snd).eventually_lt_const (hstrict i)
  have hx' : ∀ᶠ p in 𝓝 (h, x), p.2 ∈ thickening δ K :=
    continuousAt_snd.eventually (isOpen_thickening.mem_nhds hx)
  have hh' : ∀ᶠ p : ℝ × E in 𝓝 (h, x), |p.1| < h₀ := by
    have : ContinuousAt (fun p : ℝ × E => |p.1|) (h, x) := by fun_prop
    exact this.eventually_lt_const hh
  have hev : (fun p : ℝ × E => ballStages A f δ p.1 p.2) =ᶠ[𝓝 (h, x)] φ := by
    filter_upwards [hφe, hin, hx', hh'] with p h1 h2 h3 h4
    exact (huniq p.2 h3 p.1 h4 (φ p) (fun i => (h2 i).le) h1).symm
  have hswap : ContDiffAt ℝ n (fun q : E × ℝ => (q.2, q.1)) (x, h) := by fun_prop
  exact ContDiffAt.comp (x, h) (g := fun p : ℝ × E => ballStages A f δ p.1 p.2)
    (hφc.congr_of_eventuallyEq hev) hswap

namespace IsStepRegion

variable {A : Fin s → Fin s → E →L[ℝ] E} {f : E → E} {n : WithTop ℕ∞} {U V : Set E}
  {δ h₀ m L : ℝ} (R : IsStepRegion A f n U V δ h₀ m L)
include R

theorem isStep {b : Fin s → ℝ} {x : E} (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀) :
    IsStep A b f (closedBall x δ) h x (stepMap A b f δ h x) :=
  ⟨ballStages A f δ h x, R.mem x hx h hh, R.eqn x hx h hh, rfl⟩

theorem eq_stepMap {b : Fin s → ℝ} {x y : E} (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀)
    (hs : IsStep A b f (closedBall x δ) h x y) : y = stepMap A b f δ h x := by
  obtain ⟨Y, hY, hYe, rfl⟩ := hs
  rw [R.unique x hx h hh Y hY hYe]; rfl

theorem contDiffAt_field (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) {x : E} (hx : x ∈ V) {h : ℝ}
    (hh : |h| < h₀) (i : Fin s) : ContDiffAt ℝ n f (ballStages A f δ h x i) :=
  hf.contDiffAt (hU.mem_nhds (R.ball x hx (R.mem x hx h hh i)))

theorem contDiffAt_stepMap (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (b : Fin s → ℝ) {x : E}
    (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀) :
    ContDiffAt ℝ n (fun q : E × ℝ => stepMap A b f δ q.2 q.1) (x, h) := by
  refine contDiffAt_fst.add (contDiffAt_snd.smul (ContDiffAt.sum fun i _ => ?_))
  refine ContDiffAt.comp (x, h) ((contDiff_const_smul (b i)).contDiffAt) ?_
  exact ContDiffAt.comp (x, h) (g := f) (f := fun q : E × ℝ => ballStages A f δ q.2 q.1 i)
    (R.contDiffAt_field hU hf hx hh i) (contDiffAt_pi.1 (R.contDiffAt x hx h hh) i)

theorem contDiffAt_stages_left {x : E} (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀) :
    ContDiffAt ℝ n (fun x => ballStages A f δ h x) x :=
  ContDiffAt.comp x (g := fun q : E × ℝ => ballStages A f δ q.2 q.1) (f := fun x => (x, h))
    (R.contDiffAt x hx h hh) (by fun_prop)

theorem contDiffAt_stepMap_left (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (b : Fin s → ℝ) {x : E}
    (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀) : ContDiffAt ℝ n (stepMap A b f δ h) x :=
  ContDiffAt.comp x (g := fun q : E × ℝ => stepMap A b f δ q.2 q.1) (f := fun x => (x, h))
    (R.contDiffAt_stepMap hU hf b hx hh) (by fun_prop)

theorem norm_stepMap_sub_le (b : Fin s → ℝ) (hm : 0 ≤ m) {x : E} (hx : x ∈ V) {h : ℝ}
    (hh : |h| < h₀) : ‖stepMap A b f δ h x - x‖ ≤ |h| * ((∑ i, |b i|) * m) := by
  have e : stepMap A b f δ h x - x = h • ∑ i, b i • f (ballStages A f δ h x i) := by
    simp [stepMap]
  rw [e, norm_smul, Real.norm_eq_abs]
  gcongr
  exact norm_weighted_le le_rfl hm fun i => R.bound x hx _ (R.mem x hx h hh i)

/-- For small steps the step map stays in the ball of radius `δ`, hence in `U`. -/
theorem stepMap_mem (b : Fin s → ℝ) (hm : 0 ≤ m) (hδ : 0 < δ) {x : E} (hx : x ∈ V) {h : ℝ}
    (hh : |h| < h₀) (hs : |h| < δ / ((∑ i, |b i|) * m + 1)) :
    stepMap A b f δ h x ∈ closedBall x δ := by
  have hβ : 0 ≤ ∑ i, |b i| := sum_nonneg fun i _ => abs_nonneg _
  rw [mem_closedBall, dist_eq_norm]
  refine (R.norm_stepMap_sub_le b hm hx hh).trans ?_
  rw [lt_div_iff₀ (by positivity)] at hs
  nlinarith [abs_nonneg h]

end IsStepRegion

/-- **Symplectic step maps near a compact set.** -/
theorem IsStepRegion.stepMap_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ}
    {Pq Pp : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hP : mat Pq + mat Pp = 1) (hq : (mat Pq)ᵀ * J * mat Pq = 0)
    (hp : (mat Pp)ᵀ * J * mat Pp = 0) {a â : Fin s → Fin s → ℝ} {b : Fin s → ℝ}
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j) {f : (ι → ℝ) → ι → ℝ}
    {n : WithTop ℕ∞} {U V : Set (ι → ℝ)} {δ h₀ m L : ℝ}
    (R : IsStepRegion (fun i j => a i j • Pq + â i j • Pp) f n U V δ h₀ m L) (hn : n ≠ 0)
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    (hHam : ∀ y ∈ U, (mat (fderiv ℝ f y))ᵀ * J + J * mat (fderiv ℝ f y) = 0) {x : ι → ℝ}
    (hx : x ∈ V) {h : ℝ} (hh : |h| < h₀) :
    (mat (fderiv ℝ (stepMap (fun i j => a i j • Pq + â i j • Pp) b f δ h) x))ᵀ * J *
      mat (fderiv ℝ (stepMap (fun i j => a i j • Pq + â i j • Pp) b f δ h) x) = J :=
  prk_step_symplectic_of_stages hP hq hp hcoef
    (by filter_upwards [R.isOpen.mem_nhds hx] with x' hx' using R.eqn x' hx' h hh)
    (fun i => (contDiffAt_pi.1 (R.contDiffAt_stages_left hx hh) i).differentiableAt hn)
    (fun i => (R.contDiffAt_field hU hf hx hh i).differentiableAt hn)
    fun i => hHam _ (R.ball x hx (R.mem x hx h hh i))

end Geomnum
