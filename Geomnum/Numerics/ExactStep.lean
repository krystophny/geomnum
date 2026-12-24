/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Numerics.OneStep
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Symplectic Runge–Kutta steps are exact symplectic

Let `ω` be antisymmetric, `ω(f(y), v) = dH(y) v`, and let the operators satisfy

  `b i ω(u, A i j v) + b j ω(A j i u, v) = b i b j ω(u, v)`,

which holds for a partitioned Runge–Kutta method with `b i * â i j + b j * a j i = b i * b j`
(`prk_operator_condition`). The step `Ψ` obeys `½ ω(Ψ, dΨ) - ½ ω(x, dx) = dS` with the explicit
generating function (`step_exact`)

  `S = h ∑ b i (½ ω(Y i, f(Y i)) + H(Y i))`.

For the exact flow `S` is the integral of `½ ω(y, ẏ) + H`.
-/

open Finset Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}

/-- The symplecticity condition for coefficient operators. -/
def SymplecticCoef (ω : E →L[ℝ] E →L[ℝ] ℝ) (A : Fin s → Fin s → E →L[ℝ] E) (b : Fin s → ℝ) :
    Prop :=
  ∀ i j u v, b i * ω u (A i j v) + b j * ω (A j i u) v = b i * b j * ω u v

/-- Partitioned methods: `A i j = a i j Pq + â i j Pp` for a splitting into isotropic subspaces. -/
theorem prk_operator_condition {ω : E →L[ℝ] E →L[ℝ] ℝ} {Pq Pp : E →L[ℝ] E}
    (hP : ∀ v, Pq v + Pp v = v) (hq : ∀ u v, ω (Pq u) (Pq v) = 0)
    (hp : ∀ u v, ω (Pp u) (Pp v) = 0) {a â : Fin s → Fin s → ℝ} {b : Fin s → ℝ}
    (hcoef : ∀ i j, b i * â i j + b j * a j i = b i * b j) :
    SymplecticCoef ω (fun i j => a i j • Pq + â i j • Pp) b := by
  intro i j u v
  have h1 : ∀ u v, ω u v = ω (Pq u) (Pp v) + ω (Pp u) (Pq v) := fun u v => by
    conv_lhs => rw [← hP u, ← hP v]
    simp only [map_add, FunLike.coe_add, Pi.add_apply, hq, hp]; ring
  have h2 : ∀ u v, ω u (Pq v) = ω (Pp u) (Pq v) := fun u v => by
    conv_lhs => rw [← hP u]
    simp only [map_add, FunLike.coe_add, Pi.add_apply, hq, zero_add]
  have h3 : ∀ u v, ω u (Pp v) = ω (Pq u) (Pp v) := fun u v => by
    conv_lhs => rw [← hP u]
    simp only [map_add, FunLike.coe_add, Pi.add_apply, hp, add_zero]
  have h4 : ∀ u v, ω (Pq u) v = ω (Pq u) (Pp v) := fun u v => by
    conv_lhs => rw [← hP v]
    simp only [map_add, hq, zero_add]
  have h5 : ∀ u v, ω (Pp u) v = ω (Pp u) (Pq v) := fun u v => by
    conv_lhs => rw [← hP v]
    simp only [map_add, hp, add_zero]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    smul_eq_mul]
  rw [h2 u v, h3 u v, h4 u v, h5 u v, h1 u v]
  linear_combination ω (Pq u) (Pp v) * hcoef i j + ω (Pp u) (Pq v) * hcoef j i

/-- The variation identity behind `step_exact`. -/
theorem variation_identity {ω : E →L[ℝ] E →L[ℝ] ℝ} {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ}
    (hA : SymplecticCoef ω A b) {h : ℝ} {x v : E} {Y F δY δF : Fin s → E}
    (hY : ∀ i, Y i = x + h • ∑ j, A i j (F j)) (hδ : ∀ i, δY i = v + h • ∑ j, A i j (δF j)) :
    ω (x + h • ∑ i, b i • F i) (v + h • ∑ i, b i • δF i) - ω x v =
      h * ∑ i, b i * (ω (F i) (δY i) + ω (Y i) (δF i)) := by
  have e1 : ∀ i, ω (F i) (δY i) = ω (F i) v + h * ∑ j, ω (F i) (A i j (δF j)) := fun i => by
    rw [hδ i]; simp only [map_add, map_smul, map_sum, smul_eq_mul]
  have e2 : ∀ i, ω (Y i) (δF i) = ω x (δF i) + h * ∑ j, ω (A i j (F j)) (δF i) := fun i => by
    rw [hY i]
    simp only [map_add, map_smul, map_sum, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have p1 : ∀ g : Fin s → ℝ, ∑ i, b i * (h * g i) = h * ∑ i, b i * g i := fun g => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e3 : ω (x + h • ∑ i, b i • F i) (v + h • ∑ i, b i • δF i) - ω x v =
      h * ∑ i, b i * ω (F i) v + h * ∑ i, b i * ω x (δF i) +
        h * h * ∑ i, ∑ j, b i * b j * ω (F i) (δF j) := by
    simp only [map_add, map_smul, map_sum, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have : ∑ i, b i * ∑ j, b j * ω (F j) (δF i) = ∑ i, ∑ j, b i * b j * ω (F i) (δF j) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [← this]
    simp only [mul_add, sum_add_distrib, p1]
    ring
  have e4 : ∑ i, ∑ j, b i * b j * ω (F i) (δF j) =
      ∑ i, b i * ∑ j, ω (F i) (A i j (δF j)) + ∑ i, b i * ∑ j, ω (A i j (F j)) (δF i) := by
    have : ∑ i, b i * ∑ j, ω (A i j (F j)) (δF i) = ∑ i, ∑ j, b j * ω (A j i (F i)) (δF j) := by
      simp only [mul_sum]
      rw [sum_comm]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (hA i j _ _).symm
  rw [e3, e4]
  simp only [e1, e2, mul_add, sum_add_distrib]
  rw [p1, p1]
  ring

/-- **Exactness of a symplectic step.** The stages `Y x'` solve the stage equations for `x'` near
`x` and are differentiable at `x`. -/
theorem step_exact {ω : E →L[ℝ] E →L[ℝ] ℝ} (hω : ∀ u v, ω u v = -ω v u)
    {A : Fin s → Fin s → E →L[ℝ] E} {b : Fin s → ℝ} (hA : SymplecticCoef ω A b) {f : E → E}
    {H : E → ℝ} {H' : E → E →L[ℝ] ℝ} {h : ℝ} {x : E} {Y : E → Fin s → E}
    (hY : ∀ᶠ x' in 𝓝 x, ∀ i, Y x' i = x' + h • ∑ j, A i j (f (Y x' j)))
    (hYd : ∀ i, DifferentiableAt ℝ (fun x' => Y x' i) x)
    (hf : ∀ i, DifferentiableAt ℝ f (Y x i)) (hH : ∀ i, HasFDerivAt H (H' (Y x i)) (Y x i))
    (hHf : ∀ i v, ω (f (Y x i)) v = H' (Y x i) v) :
    ∃ Ψ' : E →L[ℝ] E, ∃ S' : E →L[ℝ] ℝ,
      HasFDerivAt (fun x' => x' + h • ∑ i, b i • f (Y x' i)) Ψ' x ∧
      HasFDerivAt (fun x' => h * ∑ i, b i * (1 / 2 * ω (Y x' i) (f (Y x' i)) + H (Y x' i))) S' x ∧
      ∀ v, 1 / 2 * ω (x + h • ∑ i, b i • f (Y x i)) (Ψ' v) - 1 / 2 * ω x v = S' v := by
  set D : Fin s → E →L[ℝ] E := fun i => fderiv ℝ (fun x' => Y x' i) x with hD
  have dY : ∀ i, HasFDerivAt (fun x' => Y x' i) (D i) x := fun i => (hYd i).hasFDerivAt
  set G : Fin s → E →L[ℝ] E := fun i => (fderiv ℝ f (Y x i)).comp (D i) with hG
  have dF : ∀ i, HasFDerivAt (fun x' => f (Y x' i)) (G i) x := fun i =>
    (hf i).hasFDerivAt.comp x (dY i)
  have hDi : ∀ i, D i = ContinuousLinearMap.id ℝ E + h • ∑ j, (A i j).comp (G j) := fun i => by
    have hr : HasFDerivAt (fun x' => x' + h • ∑ j, A i j (f (Y x' j)))
        (ContinuousLinearMap.id ℝ E + h • ∑ j, (A i j).comp (G j)) x :=
      (hasFDerivAt_id x).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun j _ =>
        (A i j).hasFDerivAt.comp x (dF j)) h)
    exact (dY i).unique (hr.congr_of_eventuallyEq (hY.mono fun x' hx' => hx' i))
  have dω : ∀ i, HasFDerivAt (fun x' => ω (Y x' i) (f (Y x' i)))
      ((ω (Y x i)).comp (G i) + (ω.flip (f (Y x i))).comp (D i)) x := fun i => by
    have := (ω.hasFDerivAt.comp x (dY i)).clm_apply (dF i)
    refine HasFDerivAt.congr_fderiv this ?_
    ext v; simp
  refine ⟨ContinuousLinearMap.id ℝ E + h • ∑ i, b i • G i,
    h • ∑ i, b i • ((1 / 2 : ℝ) • ((ω (Y x i)).comp (G i) + (ω.flip (f (Y x i))).comp (D i)) +
      (H' (Y x i)).comp (D i)), ?_, ?_, fun v => ?_⟩
  · exact (hasFDerivAt_id x).add (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun i _ =>
      HasFDerivAt.fun_const_smul (dF i) (b i)) h)
  · refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.const_mul
      (HasFDerivAt.fun_add (HasFDerivAt.const_mul (dω i) (1 / 2)) ((hH i).comp x (dY i))) (b i)) h
  · have key := variation_identity (v := v) hA (hY.self_of_nhds) (δY := fun i => D i v)
      (δF := fun i => G i v) fun i => by
        have := congrArg (fun T : E →L[ℝ] E => T v) (hDi i)
        simpa using this
    have e : (ContinuousLinearMap.id ℝ E + h • ∑ i, b i • G i) v =
        v + h • ∑ i, b i • G i v := by simp
    rw [e]
    have hs : (h • ∑ i, b i • ((1 / 2 : ℝ) • ((ω (Y x i)).comp (G i) +
        (ω.flip (f (Y x i))).comp (D i)) + (H' (Y x i)).comp (D i))) v =
        h * ∑ i, b i * (1 / 2 * (ω (f (Y x i)) (D i v) + ω (Y x i) (G i v))) := by
      simp only [FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
        Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        smul_eq_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← hHf i (D i v), hω (D i v) (f (Y x i))]
      ring
    rw [hs]
    have hhalf : ∑ i, b i * (1 / 2 * (ω (f (Y x i)) (D i v) + ω (Y x i) (G i v))) =
        1 / 2 * ∑ i, b i * (ω (f (Y x i)) (D i v) + ω (Y x i) (G i v)) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [hhalf]
    linear_combination (1 / 2 : ℝ) * key

end Geomnum
