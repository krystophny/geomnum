/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.StripCohomology

/-!
# Newton step for invariant curves of exact symplectic maps of the plane

`F` is a holomorphic exact symplectic map on an open set `V ⊆ ℂ²` with `F(z + (e, 0)) = F(z) + (e, 0)`
and `|DF - 1| ≤ h M` (`ExactMap`). A curve `K = (X, Y)` on the strip `S_ρ` with
`K(θ + 1) = K(θ) + (e, 0)` has the error `E(θ) = F(K(θ)) - K(θ + τ)`. With `u = K'`,
`N = (-u₂, u₁)/(u₁² + u₂²)` and `Ω(a, b) = a₁ b₂ - a₂ b₁` the shear per step is

  `S(θ) = Ω(DF(K(θ)) N(θ), N(θ + τ))`.

`newton_step`: if `|u| ≤ M`, `|u₁² + u₂²| ≥ 1/M`, `|⟨S⟩| ≥ h/M`, `|e^{2πikτ} - 1| ≥ (h/M) |k|^{-ν}` and
`|E| ≤ h ε` on `S_ρ`, there is a correction `Δ` on `S_{ρ-2δ}` with `|Δ| ≤ Q ε δ^{-κ}`, `κ = 2ν + 4`, and
the error of `K + Δ` is at most `h (4 M Q²) ε² δ^{-2κ}`. `Q` depends on `M` and `ν` only.

The mean of `Ω(u⁺, E)` is quadratic in `E` because `F` is exact (`mean_flux`).
The proof is written out in `docs/twist-theorem.md`.
-/

open Set Filter Topology Complex

namespace Geomnum

/-- `Ω(a, b) = a₁ b₂ - a₂ b₁`. -/
def area (a b : ℂ × ℂ) : ℂ := a.1 * b.2 - a.2 * b.1

theorem norm_area_le (a b : ℂ × ℂ) : ‖area a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have h1 := norm_fst_le a
  have h2 := norm_snd_le a
  have h3 := norm_fst_le b
  have h4 := norm_snd_le b
  calc _ ≤ ‖a.1‖ * ‖b.2‖ + ‖a.2‖ * ‖b.1‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr
    _ = _ := by ring

/-- Componentwise reality. -/
def IsReal (v : ℂ × ℂ) : Prop := (starRingEnd ℂ) v.1 = v.1 ∧ (starRingEnd ℂ) v.2 = v.2

/-- Exact symplectic maps close to the identity on an open set `V` of `ℂ²`. -/
structure ExactMap (V : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ × ℂ) (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (P : ℂ × ℂ → ℂ) (e : ℂ) (h M : ℝ) : Prop where
  isOpen : IsOpen V
  deriv : ∀ z ∈ V, HasFDerivAt F (F' z) z
  diff : DifferentiableOn ℂ F' V
  exact : ∀ z ∈ V, ∃ L : ℂ × ℂ →L[ℂ] ℂ, HasFDerivAt P L z ∧
    ∀ v, L v = (F z).2 * (F' z v).1 - z.2 * v.1
  mem : ∀ z ∈ V, z + (e, 0) ∈ V
  per : ∀ z ∈ V, F (z + (e, 0)) = F z + (e, 0)
  perP : ∀ z ∈ V, P (z + (e, 0)) = P z
  symp : ∀ z ∈ V, ∀ a b, area (F' z a) (F' z b) = area a b
  near : ∀ z ∈ V, ‖F' z - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ h * M
  lip : ∀ z ∈ V, ∀ w ∈ V, ‖F' z - F' w‖ ≤ h * M * ‖z - w‖
  real : ∀ z ∈ V, IsReal z → IsReal (F z) ∧ ∀ v, IsReal v → IsReal (F' z v)

/-- Holomorphic curves on the strip with `K(θ + 1) = K(θ) + (e, 0)`. -/
structure CurveOn (ρ : ℝ) (e : ℂ) (X Y : ℂ → ℂ) : Prop where
  diffX : DifferentiableOn ℂ X (strip ρ)
  perX : ∀ z ∈ strip ρ, X (z + 1) = X z + e
  perY : PeriodicOn ρ Y
  realX : RealOn X
  realY : RealOn Y

namespace CurveOn

variable {ρ : ℝ} {e : ℂ} {X Y : ℂ → ℂ}

theorem mono (hK : CurveOn ρ e X Y) {ρ' : ℝ} (h : ρ' ≤ ρ) : CurveOn ρ' e X Y :=
  ⟨hK.diffX.mono (strip_mono h), fun z hz => hK.perX z (strip_mono h hz), hK.perY.mono h, hK.realX, hK.realY⟩

theorem add (hK : CurveOn ρ e X Y) {A B : ℂ → ℂ} (hA : PeriodicOn ρ A) (hB : PeriodicOn ρ B)
    (rA : RealOn A) (rB : RealOn B) : CurveOn ρ e (fun z => X z + A z) fun z => Y z + B z :=
  ⟨hK.diffX.add hA.diff, fun z hz => by rw [hK.perX z hz, hA.per z hz]; ring, hK.perY.add hB,
    fun x => by rw [map_add, hK.realX x, rA x], fun x => by rw [map_add, hK.realY x, rB x]⟩

theorem hasDerivAt (hK : CurveOn ρ e X Y) {z : ℂ} (hz : z ∈ strip ρ) :
    HasDerivAt (fun z => (X z, Y z)) (deriv X z, deriv Y z) z :=
  (hK.diffX.differentiableAt ((isOpen_strip ρ).mem_nhds hz)).hasDerivAt.prodMk (hK.perY.hasDerivAt hz)

theorem derivX (hK : CurveOn ρ e X Y) : PeriodicOn ρ (deriv X) := by
  refine ⟨hK.diffX.deriv (isOpen_strip ρ), fun z hz => ?_⟩
  have h1 : (fun w => X (w + 1)) =ᶠ[𝓝 z] fun w => X w + e := by
    filter_upwards [(isOpen_strip ρ).mem_nhds hz] with w hw using hK.perX w hw
  rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]

end CurveOn

/-! ### Data of a curve -/

section Data

variable (F : ℂ × ℂ → ℂ × ℂ) (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (τ : ℝ) (X Y : ℂ → ℂ)

/-- `u = K'`. -/
noncomputable def tangent (z : ℂ) : ℂ × ℂ := (deriv X z, deriv Y z)

/-- `N = (-u₂, u₁)/(u₁² + u₂²)`. -/
noncomputable def conormal (z : ℂ) : ℂ × ℂ :=
  (-deriv Y z * (deriv X z ^ 2 + deriv Y z ^ 2)⁻¹, deriv X z * (deriv X z ^ 2 + deriv Y z ^ 2)⁻¹)

/-- `E(θ) = F(K(θ)) - K(θ + τ)`. -/
noncomputable def curveError (z : ℂ) : ℂ × ℂ := F (X z, Y z) - (X (z + τ), Y (z + τ))

/-- `W = DF(K) N`. -/
noncomputable def pushNormal (z : ℂ) : ℂ × ℂ := F' (X z, Y z) (conormal X Y z)

/-- The shear per step. -/
noncomputable def shear (z : ℂ) : ℂ := area (pushNormal F' X Y z) (conormal X Y (z + τ))

end Data

variable {V : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ × ℂ} {F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ} {P : ℂ × ℂ → ℂ}
  {e : ℂ} {h M ρ τ : ℝ} {X Y : ℂ → ℂ}

/-- Vector-valued periodic functions. -/
def PeriodicOn₂ (ρ : ℝ) (f : ℂ → ℂ × ℂ) : Prop :=
  PeriodicOn ρ (fun z => (f z).1) ∧ PeriodicOn ρ fun z => (f z).2

theorem PeriodicOn₂.area {f g : ℂ → ℂ × ℂ} (hf : PeriodicOn₂ ρ f) (hg : PeriodicOn₂ ρ g) :
    PeriodicOn ρ fun z => area (f z) (g z) := (hf.1.mul hg.2).sub (hf.2.mul hg.1)

theorem PeriodicOn₂.shift {f : ℂ → ℂ × ℂ} (hf : PeriodicOn₂ ρ f) (τ : ℝ) :
    PeriodicOn₂ ρ fun z => f (z + τ) := ⟨hf.1.shift τ, hf.2.shift τ⟩

theorem PeriodicOn₂.mono {f : ℂ → ℂ × ℂ} (hf : PeriodicOn₂ ρ f) {ρ' : ℝ} (h : ρ' ≤ ρ) :
    PeriodicOn₂ ρ' f := ⟨hf.1.mono h, hf.2.mono h⟩

theorem periodic_tangent (hK : CurveOn ρ e X Y) : PeriodicOn₂ ρ (tangent X Y) :=
  ⟨hK.derivX, hK.perY.deriv⟩

theorem periodic_conormal (hK : CurveOn ρ e X Y)
    (h0 : ∀ z ∈ strip ρ, deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0) : PeriodicOn₂ ρ (conormal X Y) := by
  have h1 := hK.derivX
  have h2 := hK.perY.deriv
  have h3 : PeriodicOn ρ fun z => (deriv X z ^ 2 + deriv Y z ^ 2)⁻¹ := by
    refine PeriodicOn.inv ?_ h0
    simpa only [sq] using (h1.mul h1).add (h2.mul h2)
  exact ⟨h2.neg.mul h3, h1.mul h3⟩

theorem periodic_error (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) : PeriodicOn₂ ρ (curveError F τ X Y) := by
  have hd : DifferentiableOn ℂ (fun z => F (X z, Y z)) (strip ρ) := fun z hz =>
    ((hF.deriv _ (hV z hz)).comp_hasDerivAt z (hK.hasDerivAt hz)).differentiableAt.differentiableWithinAt
  have hs : MapsTo (fun z : ℂ => z + τ) (strip ρ) (strip ρ) := fun z hz =>
    (add_ofReal_mem_strip τ).2 hz
  have hp : ∀ z ∈ strip ρ, F (X (z + 1), Y (z + 1)) = F (X z, Y z) + (e, 0) := fun z hz => by
    rw [← hF.per _ (hV z hz), hK.perX z hz, hK.perY.per z hz]; simp
  constructor
  · refine ⟨hd.fst.sub (hK.diffX.comp (by fun_prop) hs), fun z hz => ?_⟩
    show (F (X (z + 1), Y (z + 1))).1 - X (z + 1 + τ) = _ - X (z + τ)
    rw [hp z hz, show z + 1 + (τ : ℂ) = z + τ + 1 by ring, hK.perX _ (hs hz)]
    simp
  · refine ⟨hd.snd.sub (hK.perY.shift τ).diff, fun z hz => ?_⟩
    show (F (X (z + 1), Y (z + 1))).2 - Y (z + 1 + τ) = _ - Y (z + τ)
    rw [hp z hz, (hK.perY.shift τ).per z hz]
    simp

theorem fderiv_periodic (hF : ExactMap V F F' P e h M) {z : ℂ × ℂ} (hz : z ∈ V) :
    F' (z + (e, 0)) = F' z := by
  have h1 : HasFDerivAt (fun w => F (w + (e, 0))) (F' (z + (e, 0))) z := by
    simpa using! HasFDerivAt.comp z (hF.deriv _ (hF.mem z hz)) ((hasFDerivAt_id z).add_const (e, 0))
  have h2 : HasFDerivAt (fun w => F w + (e, 0)) (F' z) z := (hF.deriv z hz).add_const _
  exact h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [hF.isOpen.mem_nhds hz] with w hw using hF.per w hw))

theorem periodic_push (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V)
    (h0 : ∀ z ∈ strip ρ, deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0) : PeriodicOn₂ ρ (pushNormal F' X Y) := by
  have hN := periodic_conormal hK h0
  have hd : DifferentiableOn ℂ (pushNormal F' X Y) (strip ρ) :=
    (hF.diff.comp (hK.diffX.prodMk hK.perY.diff) hV).clm_apply (hN.1.diff.prodMk hN.2.diff)
  have hp : ∀ z ∈ strip ρ, pushNormal F' X Y (z + 1) = pushNormal F' X Y z := fun z hz => by
    have e1 : conormal X Y (z + 1) = conormal X Y z := Prod.ext (hN.1.per z hz) (hN.2.per z hz)
    have e2 : ((X (z + 1), Y (z + 1)) : ℂ × ℂ) = (X z, Y z) + (e, 0) := by
      rw [hK.perX z hz, hK.perY.per z hz]; simp
    rw [pushNormal, e1, e2, fderiv_periodic hF (hV z hz)]; rfl
  exact ⟨⟨hd.fst, fun z hz => by rw [hp z hz]⟩, ⟨hd.snd, fun z hz => by rw [hp z hz]⟩⟩

theorem area_tangent_conormal {z : ℂ} (h0 : deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0) :
    area (tangent X Y z) (conormal X Y z) = 1 := by
  simp only [area, tangent, conormal]; field_simp; ring

/-- `v = Ω(v, N) u + Ω(u, v) N` for `Ω(u, N) = 1`. -/
theorem area_decomp {u N : ℂ × ℂ} (h1 : area u N = 1) (v : ℂ × ℂ) :
    v = area v N • u + area u v • N := by
  simp only [area] at *
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -v.1 * h1
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -v.2 * h1

/-- `DF(K) u = u⁺ + E'`. -/
theorem push_tangent (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) {z : ℂ} (hz : z ∈ strip ρ) :
    F' (X z, Y z) (tangent X Y z) = tangent X Y (z + τ) +
      (deriv (fun z => (curveError F τ X Y z).1) z, deriv (fun z => (curveError F τ X Y z).2) z) := by
  have hE := periodic_error (τ := τ) hF hK hV
  have h1 : HasDerivAt (fun z => F (X z, Y z)) (F' (X z, Y z) (tangent X Y z)) z :=
    (hF.deriv _ (hV z hz)).comp_hasDerivAt z (hK.hasDerivAt hz)
  have h2 : HasDerivAt (fun z : ℂ => ((X (z + τ), Y (z + τ)) : ℂ × ℂ)) (tangent X Y (z + τ)) z :=
    (hK.hasDerivAt ((add_ofReal_mem_strip τ).2 hz)).comp_add_const z τ
  have h3 := (hE.1.hasDerivAt hz).prodMk (hE.2.hasDerivAt hz)
  refine h1.unique (HasDerivAt.congr_of_eventuallyEq (HasDerivAt.add h2 h3)
    (Eventually.of_forall fun w => ?_))
  show F (X w, Y w) = (X (w + τ), Y (w + τ)) + ((curveError F τ X Y w).1, (curveError F τ X Y w).2)
  simp [curveError]

/-- **Exactness.** `⟨Ω(u⁺, E)⟩ = -⟨E₂ E₁'⟩`. -/
theorem mean_flux (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y) (hρ : 0 < ρ)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) :
    mean (fun z => area (tangent X Y (z + τ)) (curveError F τ X Y z)) =
      -mean fun z => (curveError F τ X Y z).2 * deriv (fun z => (curveError F τ X Y z).1) z := by
  have hE := periodic_error (τ := τ) hF hK hV
  set E := curveError F τ X Y with hEdef
  have hu := (periodic_tangent hK).shift τ
  have hb := hu.area hE
  have hq := hE.2.mul hE.1.deriv
  have hYX : PeriodicOn ρ fun z => Y z * deriv X z := hK.perY.mul hK.derivX
  -- `G = P(K) - Y⁺ E₁`
  have hPd : ∀ z ∈ strip ρ, HasDerivAt (fun z => P (X z, Y z))
      ((F (X z, Y z)).2 * (F' (X z, Y z) (tangent X Y z)).1 - Y z * deriv X z) z := fun z hz => by
    obtain ⟨L, hL, hLv⟩ := hF.exact _ (hV z hz)
    have := hL.comp_hasDerivAt z (hK.hasDerivAt hz)
    rwa [hLv] at this
  have hPp : PeriodicOn ρ fun z => P (X z, Y z) :=
    ⟨fun z hz => (hPd z hz).differentiableAt.differentiableWithinAt, fun z hz => by
      rw [← hF.perP _ (hV z hz), hK.perX z hz, hK.perY.per z hz]; simp⟩
  have hG := hPp.sub ((hK.perY.shift τ).mul hE.1)
  have h1 := hG.mean_deriv hρ
  have h2 := (((hYX.shift τ).sub hYX).add (hb.add hq))
  have e1 : mean (deriv fun z => P (X z, Y z) - Y (z + τ) * (E z).1) =
      mean fun z => (Y (z + τ) * deriv X (z + τ) - Y z * deriv X z) +
        (area (tangent X Y (z + τ)) (E z) + (E z).2 * deriv (fun z => (E z).1) z) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hx := ofReal_mem_strip hρ x
    have hx' := (add_ofReal_mem_strip τ).2 hx
    have d1 := HasDerivAt.sub (hPd x hx) (HasDerivAt.mul ((hK.perY.hasDerivAt hx').comp_add_const (x : ℂ) (τ : ℂ))
      (hE.1.hasDerivAt hx))
    have e2 := push_tangent (τ := τ) hF hK hV hx
    have e3 : (F (X x, Y x)).2 = Y (x + τ) + (E x).2 := by simp [hEdef, curveError]
    refine (HasDerivAt.deriv d1).trans ?_
    rw [e2, e3]
    simp only [area, tangent, Prod.fst_add]
    ring
  rw [e1, ((hYX.shift τ).sub hYX).mean_add (hb.add hq) hρ, (hYX.shift τ).mean_sub hYX hρ,
    hYX.mean_shift hρ, sub_self, zero_add, hb.mean_add hq hρ] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- Quadratic remainder of `F`. -/
theorem ExactMap.taylor (hF : ExactMap V F F' P e h M) (hhM : 0 ≤ h * M) {z v : ℂ × ℂ} {r : ℝ}
    (hr : Metric.closedBall z r ⊆ V) (hv : ‖v‖ ≤ r) :
    ‖F (z + v) - F z - F' z v‖ ≤ h * M * ‖v‖ ^ 2 := by
  have hsub : Metric.closedBall z ‖v‖ ⊆ V := (Metric.closedBall_subset_closedBall hv).trans hr
  have hz : z ∈ V := hsub (Metric.mem_closedBall_self (norm_nonneg _))
  have := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℂ)
    (f := F) (f' := F') (φ := F' z) (C := h * M * ‖v‖) (x := z) (y := z + v)
    (fun w hw => (hF.deriv w (hsub hw)).hasFDerivWithinAt)
    (fun w hw => (hF.lip w (hsub hw) z hz).trans (by
      gcongr; rwa [← dist_eq_norm, ← Metric.mem_closedBall]))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp)
  simpa [sq, mul_assoc] using this

/-- **Error identity of the Newton step.** -/
theorem newton_identity {u₁ N₁ E D W w Z₀ Z₁ Kp Δp : ℂ × ℂ} {S x₁ x₂ x₁p x₂p m : ℂ}
    (hN : area u₁ N₁ = 1) (hS : S = area W N₁) (hE : E = Z₀ - Kp)
    (h2 : x₂p - x₂ = area u₁ E - m) (h1 : x₁p - x₁ = area E N₁ + S * x₂)
    (hp : Δp = x₁p • u₁ + x₂p • N₁) (hw : w = x₁ • (u₁ + D) + x₂ • W) :
    Z₁ - (Kp + Δp) = (Z₁ - Z₀ - w) + x₁ • D + (x₂ * (area u₁ W - 1)) • N₁ + m • N₁ := by
  have dE := area_decomp hN E
  have dW := area_decomp hN W
  rw [← hS] at dW
  have q1 : x₁p = x₁ + (area E N₁ + S * x₂) := by linear_combination h1
  have q2 : x₂p = x₂ + (area u₁ E - m) := by linear_combination h2
  have hw' : w = x₁ • (u₁ + D) + x₂ • (S • u₁ + area u₁ W • N₁) := by rw [← dW]; exact hw
  have hZ : Z₀ = Kp + E := by rw [hE]; abel
  rw [hw', hp, q1, q2, hZ]
  generalize area E N₁ = α at *
  generalize area u₁ E = β at *
  rw [dE]
  module

theorem PeriodicOn.norm_shift_sub_le {f : ℂ → ℂ} (hf : PeriodicOn ρ f) {A δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ A) (τ : ℝ) :
    ∀ z ∈ strip (ρ - δ), ‖f (z + τ) - f z‖ ≤ A / δ * |τ| := fun z hz => by
  have hsub : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := f) (C := A / δ)
    (fun w hw => (hf.hasDerivAt (hsub hw)).differentiableAt) (hf.norm_deriv_le hδ hA)
    (convex_strip (ρ - δ)) hz ((add_ofReal_mem_strip τ).2 hz)
  simpa using this

theorem norm_mk_le {a b : ℂ} {A : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) : ‖((a, b) : ℂ × ℂ)‖ ≤ A :=
  norm_prod_le_iff.2 ⟨ha, hb⟩

/-- Bounds of a curve that the Newton step needs. -/
structure Nondeg (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (ρ h M τ : ℝ) (X Y : ℂ → ℂ) : Prop where
  tan : ∀ z ∈ strip ρ, ‖tangent X Y z‖ ≤ M
  inv : ∀ z ∈ strip ρ, M⁻¹ ≤ ‖deriv X z ^ 2 + deriv Y z ^ 2‖
  shear : h / M ≤ ‖mean (shear F' τ X Y)‖

theorem Nondeg.ne (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M) :
    ∀ z ∈ strip ρ, deriv X z ^ 2 + deriv Y z ^ 2 ≠ 0 := fun z hz h0 => by
  have := hG.inv z hz
  rw [h0, norm_zero] at this
  have : 0 < M⁻¹ := by positivity
  linarith

theorem Nondeg.norm_conormal (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M) :
    ∀ z ∈ strip ρ, ‖conormal X Y z‖ ≤ M ^ 2 := fun z hz => by
  have h1 := hG.tan z hz
  have h2 : ‖(deriv X z ^ 2 + deriv Y z ^ 2)⁻¹‖ ≤ M := by
    rw [norm_inv]; exact inv_le_of_inv_le₀ (by positivity) (hG.inv z hz)
  have h3 : ‖deriv X z‖ ≤ M := (norm_fst_le (tangent X Y z)).trans h1
  have h4 : ‖deriv Y z‖ ≤ M := (norm_snd_le (tangent X Y z)).trans h1
  rw [sq]
  refine norm_mk_le ?_ ?_
  · rw [norm_mul, norm_neg]; gcongr
  · rw [norm_mul]; gcongr

theorem Nondeg.norm_push (hF : ExactMap V F F' P e h M) (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M)
    (hhM : h * M ≤ 1) (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) :
    ∀ z ∈ strip ρ, ‖pushNormal F' X Y z‖ ≤ 2 * M ^ 2 := fun z hz => by
  have h1 := hG.norm_conormal hM z hz
  have h2 := (F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_of_opNorm_le
    ((hF.near _ (hV z hz)).trans hhM) (conormal X Y z)
  have h3 : pushNormal F' X Y z =
      (F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)) (conormal X Y z) + conormal X Y z := by
    simp [pushNormal]
  rw [h3]
  exact (norm_add_le _ _).trans (by linarith)

/-- `|S| ≤ 4 h M⁵/δ`. -/
theorem Nondeg.norm_shear (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M) (hh : 0 < h) (hτ : |τ| ≤ h * M) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) :
    ∀ z ∈ strip (ρ - δ), ‖Geomnum.shear F' τ X Y z‖ ≤ 4 * h * M ^ 5 / δ := fun z hz => by
  have hz1 : z ∈ strip ρ := strip_mono (by linarith) hz
  have hz2 := (add_ofReal_mem_strip τ).2 hz1
  have hN := hG.norm_conormal hM
  have hNp := periodic_conormal hK (hG.ne hM)
  have h2 := (F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)).le_of_opNorm_le
    (hF.near _ (hV z hz1)) (conormal X Y z)
  have h3 : ‖conormal X Y (z + τ) - conormal X Y z‖ ≤ M ^ 2 / δ * |τ| :=
    norm_mk_le (hNp.1.norm_shift_sub_le hδ (fun w hw => (norm_fst_le _).trans (hN w hw)) τ z hz)
      (hNp.2.norm_shift_sub_le hδ (fun w hw => (norm_snd_le _).trans (hN w hw)) τ z hz)
  have h4 : Geomnum.shear F' τ X Y z =
      area ((F' (X z, Y z) - ContinuousLinearMap.id ℂ (ℂ × ℂ)) (conormal X Y z)) (conormal X Y (z + τ)) +
        area (conormal X Y z) (conormal X Y (z + τ) - conormal X Y z) := by
    simp only [Geomnum.shear, pushNormal, area, sub_apply,
      ContinuousLinearMap.id_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [h4]
  have hD : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  calc _ ≤ 2 * (h * M * M ^ 2) * M ^ 2 + 2 * M ^ 2 * (M ^ 2 / δ * (h * M)) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_area_le _ _).trans ?_)
          ((norm_area_le _ _).trans ?_))
        · gcongr
          · exact h2.trans (by gcongr; exact hN z hz1)
          · exact hN _ hz2
        · gcongr
          · exact hN z hz1
          · exact h3.trans (by gcongr)
    _ = 2 * h * M ^ 5 * 1 + 2 * h * M ^ 5 * (1 / δ) := by ring
    _ ≤ 2 * h * M ^ 5 * (1 / δ) + 2 * h * M ^ 5 * (1 / δ) := by gcongr
    _ = _ := by ring

theorem mono4 {L M D p : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M) (hD : 1 ≤ D) (hp : 1 ≤ p)
    {a a' b b' c c' d d' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    L ^ a * M ^ b * D ^ c * p ^ d ≤ L ^ a' * M ^ b' * D ^ c' * p ^ d' := by gcongr

/-- The constant `Q = 112 L² M¹⁶`, `L = 4 ν!`, of the Newton step. -/
noncomputable def newtonConst (ν : ℕ) (M : ℝ) : ℝ := 112 * (4 * ν.factorial : ℝ) ^ 2 * M ^ 16

theorem one_le_four_factorial (ν : ℕ) : (1 : ℝ) ≤ 4 * ν.factorial := by
  have : (1 : ℝ) ≤ ν.factorial := by exact_mod_cast ν.factorial_pos
  linarith

/-- Solution of `g(z + τ) - g(z) = f(z)` with the bound in the form used below. -/
theorem solve_shift {ν : ℕ} {f : ℂ → ℂ} {A δ D : ℝ} (hf : PeriodicOn ρ f) (hρ : 0 < ρ)
    (hA : ∀ z ∈ strip ρ, ‖f z‖ ≤ h * A) (h0 : mean f = 0) (hh : 0 < h) (hM : 1 ≤ M)
    (hdio : ∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖) (rf : RealOn f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hD : D = 1 / δ) :
    ∃ g, PeriodicOn ρ g ∧ RealOn g ∧ (∀ z ∈ strip ρ, g (z + τ) - g z = f z) ∧
      ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ 4 * ν.factorial * A * M * (D ^ ν * D) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_strip_solution hf hρ hA h0 (by positivity) hdio
  refine ⟨g, h1, h4 rf, h2, fun z hz => (h3 δ hδ hδ1 z hz).trans (le_of_eq ?_)⟩
  rw [hD, one_div, inv_pow, pow_succ]
  field_simp

theorem isReal_curve (hK : CurveOn ρ e X Y) (x : ℝ) : IsReal (X x, Y x) := ⟨hK.realX x, hK.realY x⟩

theorem realOn_deriv {f : ℂ → ℂ} (hf : RealOn f) (hd : DifferentiableOn ℂ f (strip ρ)) (hρ : 0 < ρ) :
    RealOn (deriv f) := fun x => by
  have h1 := ((hd.differentiableAt ((isOpen_strip ρ).mem_nhds
    (ofReal_mem_strip hρ x))).hasDerivAt).comp_ofReal
  have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x h1
  have e : (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun y : ℝ => f y) = fun y : ℝ => f y := funext hf
  rw [e] at h2
  exact h2.unique h1

theorem isReal_tangent (hK : CurveOn ρ e X Y) (hρ : 0 < ρ) (x : ℝ) : IsReal (tangent X Y x) :=
  ⟨realOn_deriv hK.realX hK.diffX hρ x, realOn_deriv hK.realY hK.perY.diff hρ x⟩

theorem isReal_conormal (hK : CurveOn ρ e X Y) (hρ : 0 < ρ) (x : ℝ) : IsReal (conormal X Y x) := by
  obtain ⟨h1, h2⟩ := isReal_tangent hK hρ x
  simp only [tangent] at h1 h2
  constructor <;> simp only [conormal, map_mul, map_neg, map_inv₀, map_add, map_pow, h1, h2]

theorem IsReal.area {a b : ℂ × ℂ} (ha : IsReal a) (hb : IsReal b) :
    (starRingEnd ℂ) (area a b) = Geomnum.area a b := by
  simp only [Geomnum.area, map_sub, map_mul, ha.1, ha.2, hb.1, hb.2]

theorem isReal_error (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y) (hρ : 0 < ρ)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) (x : ℝ) : IsReal (curveError F τ X Y x) := by
  obtain ⟨h1, h2⟩ := (hF.real _ (hV x (ofReal_mem_strip hρ x)) (isReal_curve hK x)).1
  have h3 := hK.realX (x + τ)
  have h4 := hK.realY (x + τ)
  push_cast at h3 h4
  constructor <;> simp only [curveError, Prod.fst_sub, Prod.snd_sub, map_sub, h1, h2, h3, h4]

theorem isReal_push (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y) (hρ : 0 < ρ)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V) (x : ℝ) : IsReal (pushNormal F' X Y x) :=
  (hF.real _ (hV x (ofReal_mem_strip hρ x)) (isReal_curve hK x)).2 _ (isReal_conormal hK hρ x)

/-- The two cohomological equations of the Newton step. -/
theorem newton_solve {ν : ℕ} {ε δ D : ℝ} (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M) (hh : 0 < h) (hτ : |τ| ≤ h * M)
    (hdio : ∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδρ : 2 * δ < ρ) (hD : D = 1 / δ)
    (hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V)
    (hE : ∀ z ∈ strip ρ, ‖curveError F τ X Y z‖ ≤ h * ε) (hε : 0 ≤ ε) :
    ∃ ξ₁ ξ₂ : ℂ → ℂ, PeriodicOn (ρ - δ) ξ₁ ∧ PeriodicOn (ρ - δ) ξ₂ ∧ RealOn ξ₁ ∧ RealOn ξ₂ ∧
      (∀ z ∈ strip (ρ - δ), ξ₂ (z + τ) - ξ₂ z =
        area (tangent X Y (z + τ)) (curveError F τ X Y z) -
          mean fun z => area (tangent X Y (z + τ)) (curveError F τ X Y z)) ∧
      (∀ z ∈ strip (ρ - δ), ξ₁ (z + τ) - ξ₁ z =
        area (curveError F τ X Y z) (conormal X Y (z + τ)) + shear F' τ X Y z * ξ₂ z) ∧
      (∀ z ∈ strip (ρ - δ), ‖ξ₂ z‖ ≤ 22 * (4 * ν.factorial) * M ^ 9 * D ^ 2 * D ^ ν * ε) ∧
      ∀ z ∈ strip (ρ - 2 * δ),
        ‖ξ₁ z‖ ≤ 90 * (4 * ν.factorial) ^ 2 * M ^ 15 * D ^ 4 * (D ^ ν) ^ 2 * ε := by
  have hρ : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - δ := by linarith
  have hs1 : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have hD1 : 1 ≤ D := by rw [hD, le_div_iff₀ hδ]; linarith
  have hp1 : 1 ≤ D ^ ν := one_le_pow₀ hD1
  have hL := one_le_four_factorial ν
  have hEp := periodic_error (τ := τ) hF hK hV
  have hu := (periodic_tangent hK).shift τ
  have hNp := (periodic_conormal hK (hG.ne hM)).shift τ
  have hWp := periodic_push hF hK hV (hG.ne hM)
  have hNb := hG.norm_conormal hM
  have hsh : ∀ x : ℝ, ((x : ℂ) + τ) = ((x + τ : ℝ) : ℂ) := fun x => by push_cast; rfl
  have rE := isReal_error (τ := τ) hF hK hρ hV
  have rN : ∀ x : ℝ, IsReal (conormal X Y (x + τ)) := fun x => by
    rw [hsh]; exact isReal_conormal hK hρ _
  have ru : ∀ x : ℝ, IsReal (tangent X Y (x + τ)) := fun x => by
    rw [hsh]; exact isReal_tangent hK hρ _
  -- first equation
  obtain ⟨b, hb⟩ : ∃ b, b = fun z => area (tangent X Y (z + τ)) (curveError F τ X Y z) := ⟨_, rfl⟩
  have pb : PeriodicOn ρ b := hb ▸ hu.area hEp
  have rb : RealOn b := fun x => by rw [hb]; exact (ru x).area (rE x)
  have bb : ∀ z ∈ strip ρ, ‖b z‖ ≤ h * (2 * M * ε) := fun z hz => by
    rw [hb]
    refine (norm_area_le _ _).trans ?_
    have h1 := hG.tan _ ((add_ofReal_mem_strip τ).2 hz)
    calc _ ≤ 2 * M * (h * ε) := by gcongr; exact hE z hz
      _ = _ := by ring
  have bm : ‖mean b‖ ≤ h * (2 * M * ε) := norm_mean_le fun x => bb x (ofReal_mem_strip hρ x)
  obtain ⟨g, pg, rg, eg, bg⟩ := solve_shift (h := h) (M := M) (D := D) (A := 4 * M * ε) (ν := ν)
    (pb.sub (PeriodicOn.const (mean b))) hρ
    (fun z hz => (norm_sub_le _ _).trans (by linarith [bb z hz])) (by
      rw [pb.mean_sub (PeriodicOn.const _) hρ, mean_const, sub_self]) hh hM hdio
    (fun x => by rw [map_sub, rb x, rb.mean]) hδ hδ1 hD
  -- the constant
  obtain ⟨S, hS⟩ : ∃ S, S = shear F' τ X Y := ⟨_, rfl⟩
  have pS : PeriodicOn ρ S := hS ▸ hWp.area hNp
  have rS : RealOn S := fun x => by rw [hS]; exact (isReal_push hF hK hρ hV x).area (rN x)
  have bS : ∀ z ∈ strip (ρ - δ), ‖S z‖ ≤ 4 * h * M ^ 5 * D := fun z hz => by
    rw [hS, hD, mul_one_div]; exact hG.norm_shear hF hK hM hh hτ hδ hδ1 hV z hz
  obtain ⟨a, ha⟩ : ∃ a, a = fun z => area (curveError F τ X Y z) (conormal X Y (z + τ)) := ⟨_, rfl⟩
  have pa : PeriodicOn ρ a := ha ▸ hEp.area hNp
  have ra : RealOn a := fun x => by rw [ha]; exact (rE x).area (rN x)
  have ba : ∀ z ∈ strip ρ, ‖a z‖ ≤ 2 * h * M ^ 2 * ε := fun z hz => by
    rw [ha]
    refine (norm_area_le _ _).trans ?_
    calc _ ≤ 2 * (h * ε) * M ^ 2 := by
          gcongr
          · exact hE z hz
          · exact hNb _ ((add_ofReal_mem_strip τ).2 hz)
      _ = _ := by ring
  have mS0 : 0 < ‖mean S‖ := by rw [hS]; exact lt_of_lt_of_le (by positivity) hG.shear
  have mS : mean S ≠ 0 := norm_pos_iff.1 mS0
  have pq := pa.add (pS.mul pg)
  have rq : RealOn fun z => a z + S z * g z := fun x => by
    rw [map_add, map_mul, ra x, rS x, rg x]
  generalize hLe : (4 * ν.factorial : ℝ) = L at *
  generalize hpe : D ^ ν = p at *
  have hhε : 0 ≤ h * ε := by positivity
  have bg' : ∀ z ∈ strip (ρ - δ), ‖g z‖ ≤ 4 * L * M ^ 9 * D ^ 2 * p * ε := fun z hz =>
    (bg z hz).trans (by
      have := mul_le_mul_of_nonneg_left (mono4 hL hM hD1 hp1 (le_refl 1) (show 2 ≤ 9 by norm_num)
        (show 1 ≤ 2 by norm_num) (le_refl 1)) hε
      nlinarith [this])
  have bq0 : ∀ z ∈ strip (ρ - δ), ‖a z + S z * g z‖ ≤ 18 * h * L * M ^ 8 * D ^ 2 * p * ε :=
    fun z hz => by
      have h1 := ba z (hs1 hz)
      have h2 : ‖S z * g z‖ ≤ 4 * h * M ^ 5 * D * (L * (4 * M * ε) * M * (p * D)) := by
        rw [norm_mul]; exact mul_le_mul (bS z hz) (bg z hz) (norm_nonneg _) (by positivity)
      have e1 := mul_le_mul_of_nonneg_left (mono4 hL hM hD1 hp1 (zero_le_one)
        (show 2 ≤ 8 by norm_num) (show 0 ≤ 2 by norm_num) zero_le_one) hhε
      have e2 := mul_le_mul_of_nonneg_left (mono4 hL hM hD1 hp1 (le_refl 1)
        (show 7 ≤ 8 by norm_num) (le_refl 2) (le_refl 1)) hhε
      calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 * (h * ε * (L ^ 0 * M ^ 2 * D ^ 0 * p ^ 0)) +
            16 * (h * ε * (L ^ 1 * M ^ 7 * D ^ 2 * p ^ 1)) := by ring
        _ ≤ 2 * (h * ε * (L ^ 1 * M ^ 8 * D ^ 2 * p ^ 1)) +
            16 * (h * ε * (L ^ 1 * M ^ 8 * D ^ 2 * p ^ 1)) := by linarith
        _ = _ := by ring
  obtain ⟨c, hc⟩ : ∃ c, c = -(mean (fun z => a z + S z * g z) / mean S) := ⟨_, rfl⟩
  have rc : (starRingEnd ℂ) c = c := by rw [hc, map_neg, map_div₀, rq.mean, rS.mean]
  have bc : ‖c‖ ≤ 18 * L * M ^ 9 * D ^ 2 * p * ε := by
    rw [hc, norm_neg, norm_div, div_le_iff₀ mS0]
    have h1 := norm_mean_le (f := fun z => a z + S z * g z) fun x => bq0 x (ofReal_mem_strip hρ1 x)
    have h2 : h / M ≤ ‖mean S‖ := by rw [hS]; exact hG.shear
    calc _ ≤ _ := h1
      _ = 18 * L * M ^ 9 * D ^ 2 * p * ε * (h / M) := by field_simp
      _ ≤ _ := by gcongr
  have pc := pg.add (PeriodicOn.const (ρ := ρ) c)
  have bx : ∀ z ∈ strip (ρ - δ), ‖g z + c‖ ≤ 22 * L * M ^ 9 * D ^ 2 * p * ε := fun z hz =>
    (norm_add_le _ _).trans (by linarith [bg' z hz])
  have m0 : mean (fun z => a z + S z * (g z + c)) = 0 := by
    have e1 : (fun z => a z + S z * (g z + c)) = fun z => (a z + S z * g z) + S z * c := by
      funext z; ring
    rw [e1, pq.mean_add (pS.mul (PeriodicOn.const c)) hρ, mean_mul_const, hc]
    field_simp
    ring
  have bq : ∀ z ∈ strip (ρ - δ),
      ‖a z + S z * (g z + c)‖ ≤ h * (90 * L * M ^ 14 * D ^ 3 * p * ε) := fun z hz => by
    have h1 := ba z (hs1 hz)
    have h2 : ‖S z * (g z + c)‖ ≤ 4 * h * M ^ 5 * D * (22 * L * M ^ 9 * D ^ 2 * p * ε) := by
      rw [norm_mul]; exact mul_le_mul (bS z hz) (bx z hz) (norm_nonneg _) (by positivity)
    have e1 := mul_le_mul_of_nonneg_left (mono4 hL hM hD1 hp1 (zero_le_one)
      (show 2 ≤ 14 by norm_num) (show 0 ≤ 3 by norm_num) zero_le_one) hhε
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (h * ε * (L ^ 0 * M ^ 2 * D ^ 0 * p ^ 0)) +
          88 * (h * ε * (L ^ 1 * M ^ 14 * D ^ 3 * p ^ 1)) := by ring
      _ ≤ 2 * (h * ε * (L ^ 1 * M ^ 14 * D ^ 3 * p ^ 1)) +
          88 * (h * ε * (L ^ 1 * M ^ 14 * D ^ 3 * p ^ 1)) := by linarith
      _ = _ := by ring
  obtain ⟨g₁, pg₁, rg₁, eg₁, bg₁⟩ := solve_shift (h := h) (M := M) (D := D) (ν := ν)
    ((pa.add (pS.mul pc)).mono (show ρ - δ ≤ ρ by linarith)) hρ1 bq m0 hh hM hdio
    (fun x => by rw [map_add, map_mul, map_add, ra x, rS x, rg x, rc]) hδ hδ1 hD
  refine ⟨g₁, fun z => g z + c, pg₁, pc.mono (by linarith), rg₁,
    fun x => by rw [map_add, rg x, rc], fun z hz => ?_, fun z hz => ?_, bx, fun z hz => ?_⟩
  · have := eg z (hs1 hz)
    rw [hb] at this
    rw [← this]; ring
  · rw [eg₁ z hz, ha, hS]
  · rw [hLe, hpe] at bg₁
    refine (bg₁ z (by rwa [show ρ - δ - δ = ρ - 2 * δ by ring])).trans (le_of_eq ?_)
    ring

/-- **Newton step.** With `κ = 2ν + 4` and `Q = newtonConst ν M` the correction is at most
`Q ε δ^{-κ}`, and the error `h ε` of the curve becomes `h (4 M Q²) ε² δ^{-2κ}`. -/
theorem newton_step {ν : ℕ} {ε δ r : ℝ} (hF : ExactMap V F F' P e h M) (hK : CurveOn ρ e X Y)
    (hG : Nondeg F' ρ h M τ X Y) (hM : 1 ≤ M) (hh : 0 < h) (hhM : h * M ≤ 1) (hτ : |τ| ≤ h * M)
    (hdio : ∀ k : ℤ, k ≠ 0 → h / M / |(k : ℝ)| ^ ν ≤ ‖harmonic k τ - 1‖)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδρ : 2 * δ < ρ)
    (hr : ∀ z ∈ strip ρ, Metric.closedBall (X z, Y z) r ⊆ V)
    (hE : ∀ z ∈ strip ρ, ‖curveError F τ X Y z‖ ≤ h * ε) (hε : 0 ≤ ε)
    (hsmall : newtonConst ν M * ε / δ ^ (2 * ν + 4) ≤ r) :
    ∃ A B : ℂ → ℂ, PeriodicOn (ρ - 2 * δ) A ∧ PeriodicOn (ρ - 2 * δ) B ∧ RealOn A ∧ RealOn B ∧
      (∀ z ∈ strip (ρ - 2 * δ), ‖((A z, B z) : ℂ × ℂ)‖ ≤ newtonConst ν M * ε / δ ^ (2 * ν + 4)) ∧
      ∀ z ∈ strip (ρ - 2 * δ), ‖curveError F τ (fun z => X z + A z) (fun z => Y z + B z) z‖ ≤
        h * (4 * M * newtonConst ν M ^ 2 * ε ^ 2 / δ ^ (2 * (2 * ν + 4))) := by
  have hρ : 0 < ρ := by linarith
  have hs1 : strip (ρ - δ) ⊆ strip ρ := strip_mono (by linarith)
  have hs2 : strip (ρ - 2 * δ) ⊆ strip (ρ - δ) := strip_mono (by linarith)
  have hQ0 : 0 ≤ newtonConst ν M := by unfold newtonConst; positivity
  have hr0 : 0 ≤ r := le_trans (by positivity) hsmall
  have hV : ∀ z ∈ strip ρ, (X z, Y z) ∈ V := fun z hz => hr z hz (Metric.mem_closedBall_self hr0)
  obtain ⟨D, hD⟩ : ∃ D, D = 1 / δ := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD, le_div_iff₀ hδ]; linarith
  obtain ⟨x₁, x₂, p1, p2, r1, r2, e2, e1, b2, b1⟩ :=
    newton_solve hF hK hG hM hh hτ hdio hδ hδ1 hδρ hD hV hE hε
  have hEp := periodic_error (τ := τ) hF hK hV
  have hu := periodic_tangent hK
  have hNp := periodic_conormal hK (hG.ne hM)
  have hNb := hG.norm_conormal hM
  have hWb := hG.norm_push hF hM hhM hV
  obtain ⟨E, hEd⟩ : ∃ E, E = curveError F τ X Y := ⟨_, rfl⟩
  rw [← hEd] at hE e1 e2 hEp
  obtain ⟨E', hE'⟩ : ∃ E' : ℂ → ℂ × ℂ,
    E' = fun z => (deriv (fun z => (E z).1) z, deriv (fun z => (E z).2) z) := ⟨_, rfl⟩
  have bE' : ∀ z ∈ strip (ρ - δ), ‖E' z‖ ≤ h * ε * D := fun z hz => by
    rw [hE', hD, mul_one_div]
    exact norm_mk_le (hEp.1.norm_deriv_le hδ (fun w hw => (norm_fst_le _).trans (hE w hw)) z hz)
      (hEp.2.norm_deriv_le hδ (fun w hw => (norm_snd_le _).trans (hE w hw)) z hz)
  obtain ⟨m, hm⟩ : ∃ m, m = mean fun z => area (tangent X Y (z + τ)) (E z) := ⟨_, rfl⟩
  have bm : ‖m‖ ≤ h * ε * (h * ε * D) := by
    rw [hm, hEd, mean_flux hF hK hρ hV, norm_neg, ← hEd]
    refine norm_mean_le fun x => ?_
    rw [norm_mul]
    have hx := ofReal_mem_strip (show 0 < ρ - δ by linarith) x
    refine mul_le_mul ((norm_snd_le _).trans (hE _ (hs1 hx))) ?_ (norm_nonneg _) (by positivity)
    have := (norm_fst_le _).trans (bE' _ hx)
    rwa [hE'] at this
  have hh1 : h ≤ 1 := by nlinarith
  have hp1 : 1 ≤ D ^ ν := one_le_pow₀ hD1
  have hL := one_le_four_factorial ν
  have eκ : ∀ q : ℝ, q / δ ^ (2 * ν + 4) = q * (D ^ 4 * (D ^ ν) ^ 2) := fun q => by
    rw [hD, one_div, inv_pow, inv_pow, div_eq_mul_inv, pow_add, pow_mul']
    field_simp
  have eκ2 : ∀ q : ℝ, q / δ ^ (2 * (2 * ν + 4)) = q * (D ^ 4 * (D ^ ν) ^ 2) ^ 2 := fun q => by
    rw [pow_mul', sq (δ ^ (2 * ν + 4)), ← div_div, eκ, eκ]; ring
  rw [eκ] at hsmall ⊢
  rw [eκ2]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ → ℂ × ℂ, Δ = fun z => x₁ z • tangent X Y z + x₂ z • conormal X Y z :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = newtonConst ν M := ⟨_, rfl⟩
  rw [← hQ] at hsmall hQ0 ⊢
  unfold newtonConst at hQ
  generalize (4 * ν.factorial : ℝ) = L at *
  generalize D ^ ν = p at *
  have bΔ : ∀ z ∈ strip (ρ - 2 * δ), ‖Δ z‖ ≤ Q * ε * (D ^ 4 * p ^ 2) := fun z hz => by
    have h1 := b1 z hz
    have h2 := b2 z (hs2 hz)
    have h3 := hG.tan z (hs1 (hs2 hz))
    have h4 := hNb z (hs1 (hs2 hz))
    have m1 := mul_le_mul_of_nonneg_left (mono4 hL hM hD1 hp1 (show 1 ≤ 2 by norm_num)
      (show 11 ≤ 16 by norm_num) (show 2 ≤ 4 by norm_num) (show 1 ≤ 2 by norm_num)) hε
    rw [hΔ]
    calc _ ≤ ‖x₁ z‖ * ‖tangent X Y z‖ + ‖x₂ z‖ * ‖conormal X Y z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
      _ ≤ (90 * L ^ 2 * M ^ 15 * D ^ 4 * p ^ 2 * ε) * M + (22 * L * M ^ 9 * D ^ 2 * p * ε) * M ^ 2 := by
          gcongr
      _ = 90 * (ε * (L ^ 2 * M ^ 16 * D ^ 4 * p ^ 2)) + 22 * (ε * (L ^ 1 * M ^ 11 * D ^ 2 * p ^ 1)) := by
          ring
      _ ≤ 90 * (ε * (L ^ 2 * M ^ 16 * D ^ 4 * p ^ 2)) + 22 * (ε * (L ^ 2 * M ^ 16 * D ^ 4 * p ^ 2)) := by
          linarith
      _ = _ := by rw [hQ]; ring
  have p1' := p1.mono (show ρ - 2 * δ ≤ ρ - δ by linarith)
  have p2' := p2.mono (show ρ - 2 * δ ≤ ρ - δ by linarith)
  have hu' := hu.mono (show ρ - 2 * δ ≤ ρ by linarith)
  have hN' := hNp.mono (show ρ - 2 * δ ≤ ρ by linarith)
  refine ⟨fun z => (Δ z).1, fun z => (Δ z).2, ?_, ?_, fun x => ?_, fun x => ?_, bΔ, fun z hz => ?_⟩
  · rw [hΔ]; exact (p1'.mul hu'.1).add (p2'.mul hN'.1)
  · rw [hΔ]; exact (p1'.mul hu'.2).add (p2'.mul hN'.2)
  · obtain ⟨t1, -⟩ := isReal_tangent hK hρ x
    obtain ⟨n1, -⟩ := isReal_conormal hK hρ x
    rw [hΔ]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_mul, r1 x, r2 x, t1, n1]
  · obtain ⟨-, t1⟩ := isReal_tangent hK hρ x
    obtain ⟨-, n1⟩ := isReal_conormal hK hρ x
    rw [hΔ]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, map_add, map_mul, r1 x, r2 x, t1, n1]
  · have hz1 := hs2 hz
    have hz0 := hs1 hz1
    have hzτ := (add_ofReal_mem_strip τ).2 hz0
    have aN := area_tangent_conormal (hG.ne hM _ hzτ)
    have hpt := push_tangent (τ := τ) hF hK hV hz0
    rw [← hEd] at hpt
    have hpt' : F' (X z, Y z) (tangent X Y z) = tangent X Y (z + τ) + E' z := by rw [hpt, hE']
    have hw : F' (X z, Y z) (Δ z) =
        x₁ z • (tangent X Y (z + τ) + E' z) + x₂ z • pushNormal F' X Y z := by
      rw [hΔ, ← hpt']; simp only [map_add, map_smul]; rfl
    have hid := newton_identity (D := E' z) (W := pushNormal F' X Y z) (S := shear F' τ X Y z)
      (Z₀ := F (X z, Y z)) (Z₁ := F ((X z, Y z) + Δ z)) (Kp := (X (z + τ), Y (z + τ))) (E := E z)
      (Δp := Δ (z + τ)) (m := m) aN rfl (by rw [hEd]; rfl) (by rw [hm]; exact e2 z hz1) (e1 z hz1)
      (by rw [hΔ]) hw
    have hlam : area (tangent X Y (z + τ)) (pushNormal F' X Y z) - 1 =
        -area (E' z) (pushNormal F' X Y z) := by
      have q1 := hF.symp _ (hV z hz0) (tangent X Y z) (conormal X Y z)
      rw [area_tangent_conormal (hG.ne hM _ hz0), hpt'] at q1
      simp only [area, pushNormal, Prod.fst_add, Prod.snd_add] at q1 ⊢
      linear_combination q1
    rw [hlam] at hid
    have hd := bΔ z hz
    have t1 := hF.taylor (by positivity) (hr z hz0) (hd.trans hsmall)
    have t2 := bE' z hz1
    have t3 := hNb _ hzτ
    have t4 := hWb z hz0
    have goal_eq : curveError F τ (fun z => X z + (Δ z).1) (fun z => Y z + (Δ z).2) z =
        F ((X z, Y z) + Δ z) - ((X (z + τ), Y (z + τ)) + Δ (z + τ)) := by
      simp only [curveError]; rfl
    rw [goal_eq, hid]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = h * (ε ^ 2) * (L ^ 4 * M ^ 32 * D ^ 8 * p ^ 4) := ⟨_, rfl⟩
    have hhε : 0 ≤ h * ε ^ 2 := by positivity
    have s1 : ‖F ((X z, Y z) + Δ z) - F (X z, Y z) - F' (X z, Y z) (Δ z)‖ ≤ M * (12544 * Z) := by
      refine t1.trans ?_
      calc _ ≤ h * M * (Q * ε * (D ^ 4 * p ^ 2)) ^ 2 := by gcongr
        _ = _ := by rw [hZ, hQ]; ring
    have s2 : ‖x₁ z • E' z‖ ≤ 90 * Z := by
      rw [norm_smul]
      calc _ ≤ (90 * L ^ 2 * M ^ 15 * D ^ 4 * p ^ 2 * ε) * (h * ε * D) := by
            gcongr; exact b1 z hz
        _ = 90 * (h * ε ^ 2 * (L ^ 2 * M ^ 15 * D ^ 5 * p ^ 2)) := by ring
        _ ≤ 90 * (h * ε ^ 2 * (L ^ 4 * M ^ 32 * D ^ 8 * p ^ 4)) := by
            gcongr 90 * (h * ε ^ 2 * ?_)
            exact mono4 hL hM hD1 hp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        _ = _ := by rw [hZ]
    have s3 : ‖(x₂ z * -area (E' z) (pushNormal F' X Y z)) • conormal X Y (z + τ)‖ ≤ 88 * Z := by
      rw [norm_smul, norm_mul, norm_neg]
      calc _ ≤ (22 * L * M ^ 9 * D ^ 2 * p * ε) * (2 * (h * ε * D) * (2 * M ^ 2)) * M ^ 2 := by
            gcongr
            · exact b2 z hz1
            · exact (norm_area_le _ _).trans (by gcongr)
        _ = 88 * (h * ε ^ 2 * (L ^ 1 * M ^ 13 * D ^ 3 * p ^ 1)) := by ring
        _ ≤ 88 * (h * ε ^ 2 * (L ^ 4 * M ^ 32 * D ^ 8 * p ^ 4)) := by
            gcongr 88 * (h * ε ^ 2 * ?_)
            exact mono4 hL hM hD1 hp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        _ = _ := by rw [hZ]
    have s4 : ‖m • conormal X Y (z + τ)‖ ≤ Z := by
      rw [norm_smul]
      calc _ ≤ (h * ε * (h * ε * D)) * M ^ 2 := by gcongr
        _ = h * (h * ε ^ 2 * (L ^ 0 * M ^ 2 * D ^ 1 * p ^ 0)) := by ring
        _ ≤ 1 * (h * ε ^ 2 * (L ^ 4 * M ^ 32 * D ^ 8 * p ^ 4)) := by
            refine mul_le_mul hh1 (mul_le_mul_of_nonneg_left ?_ hhε) (by positivity) zero_le_one
            exact mono4 hL hM hD1 hp1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        _ = _ := by rw [hZ, one_mul]
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    have eZ : h * (4 * M * Q ^ 2 * ε ^ 2 * (D ^ 4 * p ^ 2) ^ 2) = 50176 * (M * Z) := by
      rw [hZ, hQ]; ring
    rw [eZ]
    have hMZ : Z ≤ M * Z := by nlinarith
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s3)) s4)
      _ ≤ _ := by linarith

end Geomnum
