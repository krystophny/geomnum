/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.OneStep

/-!
# Smooth step maps near one solution of the stage equations

Let `Y` solve the stage equations `Y i = x + h • ∑ j, A i j (f (Y j))` for one `(h, x)`, let `f` be
`Cⁿ` near every `Y i`, and let the Jacobian `stageJac` of the equations in `Y` be invertible. No
global bound on `f` is used, so `f` may live on an open subset.

* `exists_local_stages`: near `(h, x)` there are stages `φ (h', x')` that depend `Cⁿ` on `(h', x')`,
  and they are the only solutions near `Y`. This holds over `ℝ` and `ℂ`.
* `stageJac_isInvertible`: the Jacobian is invertible for `‖h‖ α L < 1` with `‖Df(Y j)‖ ≤ L`.
* `exists_local_step_symplectic`: for a Hamiltonian `f` and coefficients with
  `b i * â i j + b j * a j i = b i * b j` the local step map preserves `J`.
-/

open Finset Matrix Filter Topology

namespace Geomnum

section General

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {s : ℕ}

/-- Defect of the stage equations as a function of `((h, x), Y)`. -/
def stageRes (A : Fin s → Fin s → E →L[𝕜] E) (f : E → E) (q : (𝕜 × E) × (Fin s → E)) :
    Fin s → E :=
  fun i => q.2 i - (q.1.2 + q.1.1 • ∑ j, A i j (f (q.2 j)))

/-- Jacobian of the stage equations in the stages. -/
noncomputable def stageJac (A : Fin s → Fin s → E →L[𝕜] E) (h : 𝕜) (f : E → E) (Y : Fin s → E) :
    (Fin s → E) →L[𝕜] (Fin s → E) :=
  ContinuousLinearMap.id 𝕜 _ - ContinuousLinearMap.pi fun i =>
    h • ∑ j, (A i j).comp ((fderiv 𝕜 f (Y j)).comp (ContinuousLinearMap.proj j))

theorem stageRes_eq_zero {A : Fin s → Fin s → E →L[𝕜] E} {f : E → E}
    {q : (𝕜 × E) × (Fin s → E)} :
    stageRes A f q = 0 ↔ ∀ i, q.2 i = q.1.2 + q.1.1 • ∑ j, A i j (f (q.2 j)) := by
  simp [funext_iff, stageRes, sub_eq_zero]

theorem contDiffAt_stageRes {A : Fin s → Fin s → E →L[𝕜] E} {f : E → E} {n : WithTop ℕ∞}
    {q : (𝕜 × E) × (Fin s → E)} (hf : ∀ i, ContDiffAt 𝕜 n f (q.2 i)) :
    ContDiffAt 𝕜 n (stageRes A f) q := by
  refine contDiffAt_pi.2 fun i => ?_
  have hp : ∀ j, ContDiffAt 𝕜 n (fun q : (𝕜 × E) × (Fin s → E) => q.2 j) q := fun j =>
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s => E) j).comp
      (ContinuousLinearMap.snd 𝕜 (𝕜 × E) (Fin s → E))).contDiff.contDiffAt
  have hs : ContDiffAt 𝕜 n (fun q : (𝕜 × E) × (Fin s → E) => ∑ j, A i j (f (q.2 j))) q :=
    ContDiffAt.sum fun j _ => (A i j).contDiff.contDiffAt.comp q ((hf j).comp q (hp j))
  exact (hp i).sub ((contDiffAt_fst.snd).add ((contDiffAt_fst.fst).smul hs))

theorem stageRes_inr [CompleteSpace E] {A : Fin s → Fin s → E →L[𝕜] E} {f : E → E}
    {q : (𝕜 × E) × (Fin s → E)} (hf : ∀ i, DifferentiableAt 𝕜 f (q.2 i))
    (hd : DifferentiableAt 𝕜 (stageRes A f) q) :
    fderiv 𝕜 (stageRes A f) q ∘L ContinuousLinearMap.inr 𝕜 (𝕜 × E) (Fin s → E) =
      stageJac A q.1.1 f q.2 := by
  have hl : HasFDerivAt (fun Y : Fin s → E => (q.1, Y))
      (ContinuousLinearMap.inr 𝕜 (𝕜 × E) (Fin s → E)) q.2 := hasFDerivAt_prodMk_right _ _
  have h1 := HasFDerivAt.comp q.2 (g := stageRes A f) (f := fun Y => (q.1, Y)) hd.hasFDerivAt hl
  have h2 : HasFDerivAt (fun Y : Fin s → E => stageRes A f (q.1, Y)) (stageJac A q.1.1 f q.2)
      q.2 := by
    have hs : ∀ i, HasFDerivAt (fun Y : Fin s → E => q.1.2 + q.1.1 • ∑ j, A i j (f (Y j)))
        (q.1.1 • ∑ j, (A i j).comp ((fderiv 𝕜 f (q.2 j)).comp
          (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s => E) j))) q.2 := fun i => by
      refine HasFDerivAt.const_add _ (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum
        fun j _ => ?_) _)
      exact (A i j).hasFDerivAt.comp q.2 ((hf j).hasFDerivAt.comp q.2
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s => E) j).hasFDerivAt)
    exact HasFDerivAt.sub (hasFDerivAt_id q.2) (hasFDerivAt_pi'.2 hs)
  exact h1.unique h2

/-- **Local stages.** -/
theorem exists_local_stages [CompleteSpace E] {A : Fin s → Fin s → E →L[𝕜] E} {f : E → E}
    {n : WithTop ℕ∞} (hn : n ≠ 0) {h : 𝕜} {x : E} {Y : Fin s → E}
    (hf : ∀ i, ContDiffAt 𝕜 n f (Y i)) (hY : ∀ i, Y i = x + h • ∑ j, A i j (f (Y j)))
    (hinv : (stageJac A h f Y).IsInvertible) :
    ∃ φ : 𝕜 × E → Fin s → E, φ (h, x) = Y ∧ ContDiffAt 𝕜 n φ (h, x) ∧
      (∀ᶠ p in 𝓝 (h, x), ∀ i, φ p i = p.2 + p.1 • ∑ j, A i j (f (φ p j))) ∧
      ∀ᶠ q in 𝓝 ((h, x), Y), (∀ i, q.2 i = q.1.2 + q.1.1 • ∑ j, A i j (f (q.2 j))) →
        q.2 = φ q.1 := by
  set u : (𝕜 × E) × (Fin s → E) := ((h, x), Y)
  have cdf : ContDiffAt 𝕜 n (stageRes A f) u := contDiffAt_stageRes hf
  have hzero : stageRes A f u = 0 := stageRes_eq_zero.2 hY
  have if₂ : (fderiv 𝕜 (stageRes A f) u ∘L
      ContinuousLinearMap.inr 𝕜 (𝕜 × E) (Fin s → E)).IsInvertible := by
    rw [stageRes_inr (fun i => (hf i).differentiableAt hn) (cdf.differentiableAt hn)]
    exact hinv
  refine ⟨cdf.implicitFunction hn if₂, cdf.implicitFunction_apply_self hn if₂,
    cdf.contDiffAt_implicitFunction hn if₂, ?_, ?_⟩
  · filter_upwards [cdf.eventually_apply_implicitFunction hn if₂] with p hp
    rw [hzero] at hp
    exact stageRes_eq_zero.1 hp
  · filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction hn if₂] with q hq hs
    rw [hzero] at hq
    exact (hq.1 (stageRes_eq_zero.2 hs)).symm

theorem stageJac_isInvertible [CompleteSpace E] {A : Fin s → Fin s → E →L[𝕜] E} {f : E → E} {h : 𝕜}
    {Y : Fin s → E} {α L : ℝ} (hα : 0 ≤ α) (hL0 : 0 ≤ L) (hA : ∀ i, ∑ j, ‖A i j‖ ≤ α)
    (hL : ∀ j, ‖fderiv 𝕜 f (Y j)‖ ≤ L) (hsmall : ‖h‖ * α * L < 1) :
    (stageJac A h f Y).IsInvertible := by
  set T : (Fin s → E) →L[𝕜] (Fin s → E) := ContinuousLinearMap.pi fun i =>
    h • ∑ j, (A i j).comp ((fderiv 𝕜 f (Y j)).comp (ContinuousLinearMap.proj j)) with hT
  have hTn : ‖T‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_) hsmall
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have e : T δ i = h • ∑ j, A i j (fderiv 𝕜 f (Y j) (δ j)) := by simp [hT]
    rw [e, norm_smul]
    calc ‖h‖ * ‖∑ j, A i j (fderiv 𝕜 f (Y j) (δ j))‖
        ≤ ‖h‖ * ∑ j, ‖A i j‖ * (L * ‖δ‖) := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ((A i j).le_opNorm _).trans ?_)
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hL j) (norm_le_pi_norm δ j) (norm_nonneg _) hL0)
      _ = ‖h‖ * (∑ j, ‖A i j‖) * (L * ‖δ‖) := by rw [mul_assoc, sum_mul]
      _ ≤ ‖h‖ * α * (L * ‖δ‖) := by gcongr; exact hA i
      _ = _ := by ring
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_norm_lt_one hTn
  have hw' : (w : (Fin s → E) →L[𝕜] (Fin s → E)) = stageJac A h f Y := hw
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑w⁻¹) ?_ ?_
  · rw [← hw']; exact w.mul_inv
  · rw [← hw']; exact w.inv_mul

end General

section Symplectic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- The derivative of a partitioned step preserves `J` if the stages `Z` are differentiable in the
initial point. -/
theorem prk_step_symplectic_of_stages {J : Matrix ι ι ℝ} {Pq Pp : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hP : mat Pq + mat Pp = 1) (hq : (mat Pq)ᵀ * J * mat Pq = 0)
    (hp : (mat Pp)ᵀ * J * mat Pp = 0) {a â : Fin s → Fin s → ℝ} {b : Fin s → ℝ}
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j) {f : (ι → ℝ) → ι → ℝ} {h : ℝ}
    {x : ι → ℝ} {Z : (ι → ℝ) → Fin s → ι → ℝ}
    (hZe : ∀ᶠ x' in 𝓝 x, ∀ i, Z x' i = x' + h • ∑ j, (a i j • Pq + â i j • Pp) (f (Z x' j)))
    (hZd : ∀ i, DifferentiableAt ℝ (fun x' => Z x' i) x)
    (hf : ∀ i, DifferentiableAt ℝ f (Z x i))
    (hHam : ∀ i, (mat (fderiv ℝ f (Z x i)))ᵀ * J + J * mat (fderiv ℝ f (Z x i)) = 0) :
    (mat (fderiv ℝ (fun x' => x' + h • ∑ i, b i • f (Z x' i)) x))ᵀ * J *
      mat (fderiv ℝ (fun x' => x' + h • ∑ i, b i • f (Z x' i)) x) = J := by
  set D : Fin s → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun i => fderiv ℝ (fun x' => Z x' i) x with hD
  have dZ : ∀ i, HasFDerivAt (fun x' => Z x' i) (D i) x := fun i =>
    (hZd i).hasFDerivAt
  have dfZ : ∀ i, HasFDerivAt (fun x' => f (Z x' i)) ((fderiv ℝ f (Z x i)).comp (D i)) x :=
    fun i => by
      exact (hf i).hasFDerivAt.comp x (dZ i)
  have hDi : ∀ i, D i = ContinuousLinearMap.id ℝ _ +
      h • ∑ j, (a i j • Pq + â i j • Pp).comp ((fderiv ℝ f (Z x j)).comp (D j)) := fun i => by
    have hr : HasFDerivAt (fun x' => x' + h • ∑ j, (a i j • Pq + â i j • Pp) (f (Z x' j)))
        (ContinuousLinearMap.id ℝ _ + h • ∑ j, (a i j • Pq + â i j • Pp).comp ((fderiv ℝ f (Z x j)).comp (D j)))
        x :=
      (hasFDerivAt_id x).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun j _ =>
        (a i j • Pq + â i j • Pp).hasFDerivAt.comp x (dfZ j)) h)
    exact (dZ i).unique (hr.congr_of_eventuallyEq (hZe.mono fun x' hx' => hx' i))
  have hΨ : HasFDerivAt (fun x' => x' + h • ∑ i, b i • f (Z x' i))
      (ContinuousLinearMap.id ℝ _ + h • ∑ i, b i • (fderiv ℝ f (Z x i)).comp (D i)) x :=
    (hasFDerivAt_id x).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun i _ =>
      (dfZ i).const_smul (b i)) h)
  rw [hΨ.fderiv]
  refine prk_symplectic J (mat Pq) (mat Pp) hP hq hp a â b h
    (fun i => mat (fderiv ℝ f (Z x i))) (fun i => mat (D i)) _ hHam (fun i => ?_) ?_ hcoef
  · conv_lhs => rw [hDi i]
    simp only [mat_add, mat_id, mat_smul, mat_sum, mat_comp]
  · simp only [mat_add, mat_id, mat_smul, mat_sum, mat_comp]

/-- **A partitioned Runge–Kutta step map is symplectic near every solved step.** The field `f` is
`Cⁿ` near the stages `Y`, `n ≥ 1`, its derivative at the stages is Hamiltonian for `J`, and the
stage equations are regular at `Y`. Then the solution continues to a `Cⁿ` step map `Ψ` near `x`,
with stages in the given open set `U`, and `DΨ(x)` preserves `J`. -/
theorem exists_local_step_symplectic {J : Matrix ι ι ℝ} {Pq Pp : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hP : mat Pq + mat Pp = 1) (hq : (mat Pq)ᵀ * J * mat Pq = 0)
    (hp : (mat Pp)ᵀ * J * mat Pp = 0) {a â : Fin s → Fin s → ℝ} {b : Fin s → ℝ}
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j) {f : (ι → ℝ) → ι → ℝ}
    {n : WithTop ℕ∞} (hn : n ≠ 0) {h : ℝ} {x : ι → ℝ} {Y : Fin s → ι → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hYU : ∀ i, Y i ∈ U) (hf : ∀ i, ContDiffAt ℝ n f (Y i))
    (hHam : ∀ i, (mat (fderiv ℝ f (Y i)))ᵀ * J + J * mat (fderiv ℝ f (Y i)) = 0)
    (hY : ∀ i, Y i = x + h • ∑ j, (a i j • Pq + â i j • Pp) (f (Y j)))
    (hinv : (stageJac (fun i j => a i j • Pq + â i j • Pp) h f Y).IsInvertible) :
    ∃ Ψ : (ι → ℝ) → ι → ℝ, Ψ x = x + h • ∑ i, b i • f (Y i) ∧ ContDiffAt ℝ n Ψ x ∧
      (∀ᶠ x' in 𝓝 x, IsStep (fun i j => a i j • Pq + â i j • Pp) b f U h x' (Ψ x')) ∧
      (mat (fderiv ℝ Ψ x))ᵀ * J * mat (fderiv ℝ Ψ x) = J := by
  set A : Fin s → Fin s → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun i j => a i j • Pq + â i j • Pp with hA
  obtain ⟨φ, hφ0, hφc, hφe, -⟩ := exists_local_stages hn hf hY hinv
  have hins : ContDiffAt ℝ n (fun x' : ι → ℝ => (h, x')) x := by fun_prop
  set Z : (ι → ℝ) → Fin s → ι → ℝ := fun x' => φ (h, x') with hZ
  have hZ0 : Z x = Y := hφ0
  have hZc : ContDiffAt ℝ n Z x := ContDiffAt.comp x (g := φ) hφc hins
  have hZe : ∀ᶠ x' in 𝓝 x, ∀ i, Z x' i = x' + h • ∑ j, A i j (f (Z x' j)) :=
    hins.continuousAt.eventually hφe
  have hZi : ∀ i, ContDiffAt ℝ n (fun x' => Z x' i) x := fun i => contDiffAt_pi.1 hZc i
  have hfZ : ∀ i, ContDiffAt ℝ n (fun x' => f (Z x' i)) x := fun i => by
    refine ContDiffAt.comp x (g := f) ?_ (hZi i)
    rw [hZ0]; exact hf i
  refine ⟨fun x' => x' + h • ∑ i, b i • f (Z x' i), by simp only [hZ0], ?_, ?_, ?_⟩
  · have h1 : ∀ i, ContDiffAt ℝ n (fun x' => b i • f (Z x' i)) x := fun i =>
      (contDiff_const_smul (b i)).contDiffAt.comp x (hfZ i)
    have h2 : ContDiffAt ℝ n (fun x' => ∑ i, b i • f (Z x' i)) x := ContDiffAt.sum fun i _ => h1 i
    have h3 : ContDiffAt ℝ n (fun x' => h • ∑ i, b i • f (Z x' i)) x :=
      (contDiff_const_smul h).contDiffAt.comp x h2
    exact contDiffAt_id.add h3
  · have hmem : ∀ᶠ x' in 𝓝 x, ∀ i, Z x' i ∈ U := eventually_all.2 fun i =>
      (hZi i).continuousAt.eventually (hU.mem_nhds (by show Z x i ∈ U; rw [hZ0]; exact hYU i))
    filter_upwards [hZe, hmem] with x' h1 h2
    exact ⟨Z x', h2, h1, rfl⟩
  · exact prk_step_symplectic_of_stages hP hq hp hcoef hZe
      (fun i => (hZi i).differentiableAt hn)
      (fun i => by rw [hZ0]; exact (hf i).differentiableAt hn) (fun i => by rw [hZ0]; exact hHam i)

end Symplectic

end Geomnum
