/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Mesh

/-!
# Lowest-order Lagrange, Nédélec and Raviart–Thomas elements on a planar mesh

`λᵢ` are the barycentric coordinates of a triangle with edges `i` from `pᵢ` to `pᵢ₊₁` and
`D` twice its area. Degrees of freedom:

* Lagrange (`lagrange`): vertex values `v`, `u = ∑ᵢ vᵢ λᵢ`.
* Nédélec (`nedelec`): circulations `cᵢ` along the edges,
  `a = ∑ᵢ cᵢ (λᵢ ∇λᵢ₊₁ - λᵢ₊₁ ∇λᵢ)`, with `a ⬝ d = cᵢ` on edge `i` and `curl a = 2 ∑ᵢ cᵢ / D`.
* Raviart–Thomas (`raviartThomas`): the field rotated by a right angle, `(a₂, -a₁)`, with flux
  `cᵢ` through edge `i` and `div = 2 ∑ᵢ cᵢ / D`.

On a mesh, vertex values are a function on the vertices and edge values satisfy
`c (twin h) = -c h` on interior edges (`IsCochain`).

* `nedelec_isWeak`, `raviartThomas_isWeak`, `lagrange_isWeak`: the elements are conforming in
  `H(curl)`, `H(div)` and `H¹`. The weak gradient of a Lagrange field is the Nédélec field of
  the vertex differences.
* `exact_of_disk`: on a mesh assembled triangle by triangle without closing a hole (`Disk`),
  every Nédélec field with `curl a = 0` is the gradient of a Lagrange field.
* `circ_grad`, `sum_circ`: the interpolation by edge circulations commutes with `grad` and
  `curl`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Geomnum

section Local

/-- Barycentric coordinate `λᵢ`. -/
noncomputable def lam (p : Fin 3 → Plane) (i : Fin 3) (x : Plane) : ℝ :=
  cross (p (i + 2) - p (i + 1)) (x - p (i + 1)) / triDet p

/-- The constant gradient of `λᵢ`. -/
noncomputable def gradLam (p : Fin 3 → Plane) (i : Fin 3) : Vec 2 :=
  !₂[-(p (i + 2) - p (i + 1)) 1 / triDet p, (p (i + 2) - p (i + 1)) 0 / triDet p]

/-- The Lagrange field `∑ᵢ vᵢ λᵢ`. -/
noncomputable def lagrange (p : Fin 3 → Plane) (v : Fin 3 → ℝ) (x : Plane) : ℝ :=
  ∑ i, v i * lam p i x

/-- The Nédélec field `∑ᵢ cᵢ (λᵢ ∇λᵢ₊₁ - λᵢ₊₁ ∇λᵢ)`. -/
noncomputable def nedelec (p : Fin 3 → Plane) (c : Fin 3 → ℝ) (x : Plane) : Vec 2 :=
  ∑ i, c i • (lam p i x • gradLam p (i + 1) - lam p (i + 1) x • gradLam p i)

/-- Rotation by a right angle, `(a₁, a₂) ↦ (a₂, -a₁)`. -/
noncomputable def rot90 : Vec 2 →L[ℝ] Vec 2 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)).comp
      (EuclideanSpace.proj 1) -
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)).comp
      (EuclideanSpace.proj 0)

/-- The Raviart–Thomas field with fluxes `c`. -/
noncomputable def raviartThomas (p : Fin 3 → Plane) (c : Fin 3 → ℝ) (x : Plane) : Vec 2 :=
  rot90 (nedelec p c x)

variable {p : Fin 3 → Plane}

theorem hasFDerivAt_lam (p : Fin 3 → Plane) (i : Fin 3) (x : Plane) :
    HasFDerivAt (lam p i) ((gradLam p i 0) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 0 + (gradLam p i 1) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 1) x := by
  set L : Plane →L[ℝ] ℝ := (gradLam p i 0) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 0 + (gradLam p i 1) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 1 with hL
  have h : lam p i = fun x => L x - L (p (i + 1)) := by
    funext y
    simp [hL, lam, gradLam, cross]
    ring
  rw [h]
  exact L.hasFDerivAt.sub_const _

theorem contDiff_lam (p : Fin 3 → Plane) (i : Fin 3) {n : ℕ∞ω} : ContDiff ℝ n (lam p i) := by
  have : lam p i = fun x => ((p (i + 2) - p (i + 1)) 0 * (x 1 - p (i + 1) 1) -
      (p (i + 2) - p (i + 1)) 1 * (x 0 - p (i + 1) 0)) / triDet p := rfl
  rw [this]
  have h0 : ∀ k : Fin 2, ContDiff ℝ n fun x : Plane => x k := fun k =>
    contDiff_apply ℝ (fun _ : Fin 2 => ℝ) k
  exact ((contDiff_const.mul ((h0 1).sub contDiff_const)).sub
    (contDiff_const.mul ((h0 0).sub contDiff_const))).div_const _

theorem contDiff_lagrange (p : Fin 3 → Plane) (v : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (lagrange p v) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_lam p i)

theorem contDiff_nedelec (p : Fin 3 → Plane) (c : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (nedelec p c) :=
  ContDiff.sum fun i _ => (((contDiff_lam p i).smul contDiff_const).sub
    ((contDiff_lam p (i + 1)).smul contDiff_const)).const_smul (c i)

/-- `∑ᵢ λᵢ = 1`. -/
theorem sum_lam (hp : triDet p ≠ 0) (x : Plane) : lam p 0 x + lam p 1 x + lam p 2 x = 1 := by
  simp only [lam, ← add_div]
  rw [div_eq_one_iff_eq hp]
  simp [cross, triDet, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring

theorem sum_gradLam (p : Fin 3 → Plane) : gradLam p 0 + gradLam p 1 + gradLam p 2 = 0 := by
  ext k
  fin_cases k <;>
    simp [gradLam, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- The barycentric coordinates along edge `i` are `1 - s, s, 0`. -/
theorem lam_edge (hp : triDet p ≠ 0) (i : Fin 3) (s : ℝ) :
    lam p i (p i + s • (p (i + 1) - p i)) = 1 - s ∧
      lam p (i + 1) (p i + s • (p (i + 1) - p i)) = s ∧
      lam p (i + 2) (p i + s • (p (i + 1) - p i)) = 0 := by
  simp only [lam]
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_iff hp] <;> fin_cases i <;>
    simp [cross, triDet, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- `∇λⱼ ⬝ dᵢ` for the edge vector `dᵢ = pᵢ₊₁ - pᵢ`. -/
theorem gradLam_edge (hp : triDet p ≠ 0) (i : Fin 3) :
    (gradLam p i 0 * (p (i + 1) - p i) 0 + gradLam p i 1 * (p (i + 1) - p i) 1 = -1) ∧
    (gradLam p (i + 1) 0 * (p (i + 1) - p i) 0 + gradLam p (i + 1) 1 * (p (i + 1) - p i) 1 = 1) ∧
    (gradLam p (i + 2) 0 * (p (i + 1) - p i) 0 +
      gradLam p (i + 2) 1 * (p (i + 1) - p i) 1 = 0) := by
  have hD : triDet p = (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;>
    simp [gradLam, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> field_simp <;> rw [hD] <;> ring

theorem lagrange_edge (hp : triDet p ≠ 0) (v : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    lagrange p v (p i + s • (p (i + 1) - p i)) = (1 - s) * v i + s * v (i + 1) := by
  obtain ⟨h0, h1, h2⟩ := lam_edge hp i s
  have hs : ∀ x, lagrange p v x =
      v i * lam p i x + v (i + 1) * lam p (i + 1) x + v (i + 2) * lam p (i + 2) x := fun x => by
    rw [lagrange, Fin.sum_univ_three]
    fin_cases i <;> simp [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
  rw [hs, h0, h1, h2]
  ring

/-- The tangential component on edge `i` is the constant `cᵢ` (times the edge length). -/
theorem nedelec_edge (hp : triDet p ≠ 0) (c : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    nedelec p c (p i + s • (p (i + 1) - p i)) 0 * (p (i + 1) - p i) 0 +
      nedelec p c (p i + s • (p (i + 1) - p i)) 1 * (p (i + 1) - p i) 1 = c i := by
  obtain ⟨h0, h1, h2⟩ := lam_edge hp i s
  obtain ⟨g0, g1, g2⟩ := gradLam_edge hp i
  have hs : ∀ x, nedelec p c x =
      c i • (lam p i x • gradLam p (i + 1) - lam p (i + 1) x • gradLam p i) +
      c (i + 1) • (lam p (i + 1) x • gradLam p (i + 2) - lam p (i + 2) x • gradLam p (i + 1)) +
      c (i + 2) • (lam p (i + 2) x • gradLam p i - lam p i x • gradLam p (i + 2)) := fun x => by
    rw [nedelec, Fin.sum_univ_three]
    fin_cases i <;> simp [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> abel
  rw [hs, h0, h1, h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination c i * (1 - s) * g1 - c i * s * g0 + c (i + 1) * s * g2 -
    c (i + 2) * (1 - s) * g2

/-- `∇λᵢ × ∇λᵢ₊₁ = 1/D`. -/
theorem gradLam_cross (hp : triDet p ≠ 0) (i : Fin 3) :
    gradLam p i 0 * gradLam p (i + 1) 1 - gradLam p i 1 * gradLam p (i + 1) 0 =
      1 / triDet p := by
  have hD : triDet p = (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := rfl
  fin_cases i <;>
    simp [gradLam, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> field_simp <;> rw [hD] <;> ring

theorem classical_lagrange (p : Fin 3 → Plane) (v : Fin 3 → ℝ) (x : Plane) :
    classical dir gradS (lagrange p v) x = ∑ i, v i • gradLam p i := by
  have h : HasFDerivAt (lagrange p v) (∑ i, v i • ((gradLam p i 0) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 + (gradLam p i 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_lam p i x).const_mul (v i)
  rw [classical, h.fderiv]
  ext k
  fin_cases k <;> simp [gradS, dir, Fin.sum_univ_two, Fin.sum_univ_three]

/-- The gradient of a Lagrange field is the Nédélec field of the vertex differences. -/
theorem grad_lagrange (hp : triDet p ≠ 0) (v : Fin 3 → ℝ) (x : Plane) :
    classical dir gradS (lagrange p v) x = nedelec p (fun i => v (i + 1) - v i) x := by
  rw [classical_lagrange, nedelec]
  simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  have h1 := sum_lam hp x
  have h2 := sum_gradLam p
  have e2 : gradLam p 2 = -(gradLam p 0 + gradLam p 1) := by
    rw [eq_neg_iff_add_eq_zero, ← h2]; abel
  have e1 : lam p 2 x = 1 - lam p 0 x - lam p 1 x := by linarith
  rw [e2, e1]
  module

/-- `curl` of the Nédélec field. -/
theorem curl_nedelec (hp : triDet p ≠ 0) (c : Fin 3 → ℝ) (x : Plane) :
    classical dir curl2S (nedelec p c) x = 2 * (∑ i, c i) / triDet p := by
  have hk : ∀ i, HasFDerivAt (fun x => c i • (lam p i x • gradLam p (i + 1) -
      lam p (i + 1) x • gradLam p i)) _ x := fun i =>
    (((hasFDerivAt_lam p i x).smul_const (gradLam p (i + 1))).sub
      ((hasFDerivAt_lam p (i + 1) x).smul_const (gradLam p i))).const_smul (c i)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hk i
  rw [classical, show nedelec p c = fun x => ∑ i, c i • (lam p i x • gradLam p (i + 1) -
      lam p (i + 1) x • gradLam p i) from rfl, h.fderiv]
  have g := fun i => gradLam_cross hp i
  simp [Fin.sum_univ_two, Fin.sum_univ_three, curl2S, dir]
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at g0 g1 g2 ⊢
  linear_combination 2 * c 0 * g0 + 2 * c 1 * g1 + 2 * c 2 * g2

/-- The divergence of the rotated field is the curl. -/
theorem div_rot90 {a : Plane → Vec 2} {x : Plane} (ha : DifferentiableAt ℝ a x) :
    classical dir divS (fun y => rot90 (a y)) x = classical dir curl2S a x := by
  have h : HasFDerivAt (fun y => rot90 (a y)) (rot90.comp (fderiv ℝ a x)) x :=
    rot90.hasFDerivAt.comp x ha.hasFDerivAt
  rw [classical, classical, h.fderiv]
  simp [Fin.sum_univ_two, divS, curl2S, rot90, sub_eq_add_neg]

/-- `div` of the Raviart–Thomas field, a constant on the triangle. -/
theorem div_raviartThomas (hp : triDet p ≠ 0) (c : Fin 3 → ℝ) (x : Plane) :
    classical dir divS (raviartThomas p c) x = 2 * (∑ i, c i) / triDet p := by
  rw [← curl_nedelec hp c x]
  exact div_rot90 ((contDiff_nedelec p c (n := 1)).differentiable one_ne_zero x)

end Local

namespace Mesh

variable {ι : Type*} [Fintype ι] {Ω : Set Plane} (m : Mesh ι Ω)

/-- Edge values that change sign with the orientation of an interior edge. -/
def IsCochain (c : ι × Fin 3 → ℝ) : Prop := ∀ h, m.twin h ≠ h → c (m.twin h) = -c h

theorem trace_curl2 (h : ι × Fin 3) (v : Vec 2) :
    m.trace curl2S h v = v 0 * (m.stop h - m.start h) 0 + v 1 * (m.stop h - m.start h) 1 := by
  simp [trace, curl2S, cross, dir, Fin.sum_univ_two]
  ring

theorem trace_div (h : ι × Fin 3) (v : Vec 2) :
    m.trace divS h v = v 0 * (m.stop h - m.start h) 1 - v 1 * (m.stop h - m.start h) 0 := by
  simp [trace, divS, cross, dir, Fin.sum_univ_two]
  ring

theorem trace_div_rot90 (h : ι × Fin 3) (v : Vec 2) :
    m.trace divS h (rot90 v) = m.trace curl2S h v := by
  rw [trace_div, trace_curl2]
  simp [rot90]
  ring

theorem pt_twin {h : ι × Fin 3} (hh : m.twin h ≠ h) (s : ℝ) :
    m.pt h s = m.pt (m.twin h) (1 - s) := by
  rw [pt, pt, m.start_twin hh, m.stop_twin hh]; module

/-- The tangential component of a Nédélec field on its own edges. -/
theorem trace_nedelec (c : ι × Fin 3 → ℝ) (h : ι × Fin 3) (s : ℝ) :
    m.trace curl2S h (nedelec (m.vert h.1) (fun i => c (h.1, i)) (m.pt h s)) = c h := by
  rw [trace_curl2]
  exact nedelec_edge (m.pos h.1).ne' _ h.2 s

theorem trace_nedelec_twin {c : ι × Fin 3 → ℝ} (hc : m.IsCochain c) {h : ι × Fin 3}
    (hh : m.twin h ≠ h) (s : ℝ) :
    m.trace curl2S h (nedelec (m.vert (m.twin h).1) (fun i => c ((m.twin h).1, i)) (m.pt h s)) =
      c h := by
  have h1 := m.trace_nedelec c (m.twin h) (1 - s)
  rw [← m.pt_twin hh, hc h hh, trace_curl2, m.start_twin hh, m.stop_twin hh] at h1
  rw [trace_curl2, ← neg_inj, ← h1]
  simp only [Pi.sub_apply]
  ring

/-- **Nédélec elements are conforming in `H(curl)`.** -/
theorem nedelec_isWeak {c : ι × Fin 3 → ℝ} (hc : m.IsCochain c) :
    IsWeak dir curl2S volume Ω (m.glue fun t => nedelec (m.vert t) fun i => c (t, i))
      (m.glue fun t _ => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) := by
  have h := m.glue_isWeak curl2S (u := fun t => nedelec (m.vert t) fun i => c (t, i))
    (fun t x _ => (contDiff_nedelec _ _).contDiffAt) fun h hh s _ => by
      rw [m.trace_nedelec, m.trace_nedelec_twin hc hh]
  have e : (fun t => classical dir curl2S (nedelec (m.vert t) fun i => c (t, i))) =
      fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t) := by
    funext t x
    exact curl_nedelec (m.pos t).ne' _ x
  rwa [e] at h

/-- **Raviart–Thomas elements are conforming in `H(div)`**, with constant divergence on each
triangle. -/
theorem raviartThomas_isWeak {c : ι × Fin 3 → ℝ} (hc : m.IsCochain c) :
    IsWeak dir divS volume Ω (m.glue fun t => raviartThomas (m.vert t) fun i => c (t, i))
      (m.glue fun t _ => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) := by
  have h := m.glue_isWeak divS (u := fun t => raviartThomas (m.vert t) fun i => c (t, i))
    (fun t x _ => (rot90.contDiff.comp (contDiff_nedelec _ _)).contDiffAt) fun h hh s _ => by
      simp only [raviartThomas]
      rw [trace_div_rot90, trace_div_rot90, m.trace_nedelec, m.trace_nedelec_twin hc hh]
  have e : (fun t => classical dir divS (raviartThomas (m.vert t) fun i => c (t, i))) =
      fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t) := by
    funext t x
    exact div_raviartThomas (m.pos t).ne' _ x
  rwa [e] at h

/-- Vertex differences along the half-edges, the discrete gradient. -/
def diff (v : Plane → ℝ) (h : ι × Fin 3) : ℝ := v (m.stop h) - v (m.start h)

theorem isCochain_diff (v : Plane → ℝ) : m.IsCochain (m.diff v) := fun h hh => by
  rw [diff, diff, m.start_twin hh, m.stop_twin hh]; ring

/-- `curl grad = 0` for the discrete operators. -/
theorem sum_diff (v : Plane → ℝ) (t : ι) : ∑ i, m.diff v (t, i) = 0 := by
  simp only [Fin.sum_univ_three, diff, start, stop, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  ring

/-- **Lagrange elements are conforming in `H¹`**, and their weak gradient is the Nédélec field of
the vertex differences. -/
theorem lagrange_isWeak (v : Plane → ℝ) :
    IsWeak dir gradS volume Ω (m.glue fun t => lagrange (m.vert t) fun i => v (m.vert t i))
      (m.glue fun t => nedelec (m.vert t) fun i => m.diff v (t, i)) := by
  have hval : ∀ h s, lagrange (m.vert h.1) (fun i => v (m.vert h.1 i)) (m.pt h s) =
      (1 - s) * v (m.start h) + s * v (m.stop h) := fun h s =>
    lagrange_edge (m.pos h.1).ne' _ h.2 s
  have h := m.glue_isWeak gradS (u := fun t => lagrange (m.vert t) fun i => v (m.vert t i))
    (fun t x _ => (contDiff_lagrange _ _).contDiffAt) fun h hh s _ => by
      congr 1
      rw [hval, m.pt_twin hh, hval, m.start_twin hh, m.stop_twin hh]
      ring
  have e : (fun t => classical dir gradS (lagrange (m.vert t) fun i => v (m.vert t i))) =
      fun t => nedelec (m.vert t) fun i => m.diff v (t, i) := by
    funext t x
    exact grad_lagrange (m.pos t).ne' _ x
  rwa [e] at h

/-- Sets of triangles assembled one by one: a new triangle is attached along one edge with a new
opposite vertex, or along two edges. Such a patch has no hole. -/
inductive Disk : Finset ι → Prop
  | single (t : ι) : Disk {t}
  | edge [DecidableEq ι] {S : Finset ι} (t : ι) (i : Fin 3) (hS : Disk S)
      (h1 : m.twin (t, i) ≠ (t, i)) (h2 : (m.twin (t, i)).1 ∈ S)
      (hnew : ∀ t' ∈ S, ∀ j, m.vert t' j ≠ m.vert t (i + 2)) : Disk (insert t S)
  | corner [DecidableEq ι] {S : Finset ι} (t : ι) (i : Fin 3) (hS : Disk S)
      (h1 : m.twin (t, i) ≠ (t, i)) (h2 : (m.twin (t, i)).1 ∈ S)
      (h3 : m.twin (t, i + 1) ≠ (t, i + 1)) (h4 : (m.twin (t, i + 1)).1 ∈ S) : Disk (insert t S)

/-- A closed cochain on a patch without hole is a vertex difference. -/
theorem Disk.exists_diff {c : ι × Fin 3 → ℝ} (hc : m.IsCochain c)
    (h0 : ∀ t, ∑ i, c (t, i) = 0) {S : Finset ι} (hS : m.Disk S) :
    ∃ v : Plane → ℝ, ∀ t ∈ S, ∀ i, c (t, i) = m.diff v (t, i) := by
  classical
  -- three edge conditions follow from two of them
  have third : ∀ (v : Plane → ℝ) t (i : Fin 3), c (t, i) = m.diff v (t, i) →
      c (t, i + 1) = m.diff v (t, i + 1) → ∀ j, c (t, j) = m.diff v (t, j) := by
    intro v t i h1 h2 j
    have e1 := h0 t
    have e2 := m.sum_diff v t
    rw [Fin.sum_univ_three] at e1 e2
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        zero_add] at * <;> linarith
  -- an edge glued to the patch satisfies its condition
  have glued : ∀ (v : Plane → ℝ) (S : Finset ι), (∀ t ∈ S, ∀ i, c (t, i) = m.diff v (t, i)) →
      ∀ h, m.twin h ≠ h → (m.twin h).1 ∈ S → c h = m.diff v h := by
    intro v S hv h hh hS
    have h1 := hv _ hS (m.twin h).2
    rw [Prod.mk.eta, hc h hh, m.isCochain_diff v h hh] at h1
    exact neg_injective h1
  induction hS with
  | single t =>
    let a := m.vert t 0
    let b := m.vert t 1
    let d := m.vert t 2
    have hab : a ≠ b := fun h => (m.pos t).ne' (by
      simp only [triDet, show m.vert t 1 = m.vert t 0 from h.symm]; simp [cross])
    have had : a ≠ d := fun h => (m.pos t).ne' (by
      simp only [triDet, show m.vert t 2 = m.vert t 0 from h.symm]; simp [cross])
    have hbd : b ≠ d := fun h => (m.pos t).ne' (by
      simp only [triDet, show m.vert t 2 = m.vert t 1 from h.symm]; simp [cross]; ring)
    refine ⟨fun x => if x = a then 0 else if x = b then c (t, 0) else c (t, 0) + c (t, 1), ?_⟩
    intro t' ht'
    rw [Finset.mem_singleton] at ht'
    subst ht'
    refine third _ _ 0 ?_ ?_
    · show _ = (if b = a then (0 : ℝ) else if b = b then _ else _) -
        (if a = a then 0 else _)
      simp [hab.symm]
    · show _ = (if d = a then (0 : ℝ) else if d = b then _ else _) -
        (if b = a then 0 else if b = b then _ else _)
      simp [hab.symm, had.symm, hbd.symm]
  | @edge _ S t i hS h1 h2 hnew ih =>
    obtain ⟨v, hv⟩ := ih
    let w : Plane → ℝ := Function.update v (m.vert t (i + 2)) (v (m.vert t (i + 1)) + c (t, i + 1))
    have hold : ∀ t' ∈ S, ∀ j, w (m.vert t' j) = v (m.vert t' j) := fun t' ht' j =>
      Function.update_of_ne (hnew t' ht' j) _ _
    have hw : ∀ t' ∈ S, ∀ j, c (t', j) = m.diff w (t', j) := fun t' ht' j => by
      rw [hv t' ht' j, diff, diff, start, stop, hold t' ht', hold t' ht']
    have e1 := glued w S hw (t, i) h1 h2
    have hmid : w (m.vert t (i + 1)) = v (m.vert t (i + 1)) := by
      have h3 : m.vert (m.twin (t, i)).1 (m.twin (t, i)).2 = m.vert t (i + 1) :=
        m.start_twin h1
      rw [← h3]
      exact hold _ h2 _
    refine ⟨w, fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · refine third w t' i e1 ?_
      have h4 : m.stop (t', i + 1) = m.vert t' (i + 2) := by
        rw [stop]; congr 1; rw [add_assoc]; rfl
      rw [diff, h4, show m.start (t', i + 1) = m.vert t' (i + 1) from rfl, hmid]
      simp [w]
    · exact hw t' ht'
  | @corner _ S t i hS h1 h2 h3 h4 ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v, fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact third v t' i (glued v S hv _ h1 h2) (glued v S hv _ h3 h4)
    · exact hv t' ht'

/-- **Exactness.** On a mesh without holes, a Nédélec field with vanishing curl is the gradient
of a Lagrange field. -/
theorem exact_of_disk {c : ι × Fin 3 → ℝ} (hc : m.IsCochain c) (hS : m.Disk Finset.univ)
    (h0 : ∀ t, 2 * (∑ i, c (t, i)) / triDet (m.vert t) = 0) :
    ∃ v : Plane → ℝ, IsWeak dir gradS volume Ω
      (m.glue fun t => lagrange (m.vert t) fun i => v (m.vert t i))
      (m.glue fun t => nedelec (m.vert t) fun i => c (t, i)) := by
  obtain ⟨v, hv⟩ := Disk.exists_diff m hc (fun t => by
    have h1 := h0 t
    rw [div_eq_zero_iff, or_iff_left (m.pos t).ne'] at h1
    linarith) hS
  refine ⟨v, ?_⟩
  have e : (fun t => nedelec (m.vert t) fun i => c (t, i)) =
      fun t => nedelec (m.vert t) fun i => m.diff v (t, i) := by
    funext t; congr 1; funext i; exact hv t (Finset.mem_univ t) i
  rw [e]
  exact m.lagrange_isWeak v

/-- The circulation `∫ a ⬝ dl` along a half-edge, the degrees of freedom of the Nédélec
interpolation. -/
noncomputable def circ (a : Plane → Vec 2) (h : ι × Fin 3) : ℝ :=
  (m.stop h - m.start h) 0 * edgeMean (fun x => a x 0) (m.start h) (m.stop h) +
    (m.stop h - m.start h) 1 * edgeMean (fun x => a x 1) (m.start h) (m.stop h)

theorem isCochain_circ (a : Plane → Vec 2) : m.IsCochain (m.circ a) := fun h hh => by
  rw [circ, circ, m.start_twin hh, m.stop_twin hh, edgeMean_symm (fun x => a x 0),
    edgeMean_symm (fun x => a x 1)]
  simp only [Pi.sub_apply]
  ring

/-- **Interpolation commutes with `grad`.** -/
theorem circ_grad {u : Plane → ℝ} {h : ι × Fin 3} (hu : ∀ x ∈ m.cell h.1, ContDiffAt ℝ 1 u x) :
    m.circ (classical dir gradS u) h = m.diff u h := by
  set a := m.start h
  set d := m.stop h - m.start h with hd
  have hcomp : ∀ x k, classical dir gradS u x k = fderiv ℝ u x (dir k) := fun x k => by
    fin_cases k <;> simp [classical, gradS, Fin.sum_univ_two]
  have hc : ∀ k, IntervalIntegrable (fun s : ℝ => fderiv ℝ u (a + s • d) (dir k)) volume 0 1 :=
    fun k => by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have h1 := (ContDiffAt.fderiv_right (m := 0) (hu _ (m.pt_mem_cell h hs))
        (by norm_num)).continuousAt
      exact ((ContinuousAt.comp (f := fun s : ℝ => a + s • d) h1
        (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => u (a + s • d)) (fderiv ℝ u (a + s • d) d) s :=
    fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      have h2 : HasDerivAt (fun s : ℝ => a + s • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add a
      exact ((hu _ (m.pt_mem_cell h hs)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        s h2
  have h3 : ∀ x, fderiv ℝ u x d = d 0 * fderiv ℝ u x (dir 0) + d 1 * fderiv ℝ u x (dir 1) :=
    fun x => by
      have : d = d 0 • dir 0 + d 1 • dir 1 := by ext i; fin_cases i <;> simp [dir]
      conv_lhs => rw [this]
      simp
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    h1 (by
      simp only [h3]
      exact ((hc 0).const_mul _).add ((hc 1).const_mul _))
  rw [circ, diff, ← hd]
  simp only [edgeMean, hcomp, ← hd]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun s => d 0 * fderiv ℝ u (a + s • d) (dir 0))
      (g := fun s => d 1 * fderiv ℝ u (a + s • d) (dir 1))
      ((hc 0).const_mul _) ((hc 1).const_mul _)]
  simp only [← h3]
  rw [h4]
  simp [hd, a]

/-- **Interpolation commutes with `curl`** (Stokes): the curl of the interpolant,
`2 ∑ᵢ circᵢ / D`, is the mean of `curl a` over the triangle. -/
theorem sum_circ {a : Plane → Vec 2} (t : ι) (ha : ∀ x ∈ m.cell t, ContDiffAt ℝ 1 a x) :
    ∑ i, m.circ a (t, i) = ∫ x in m.cell t, classical dir curl2S a x := by
  have hk : ∀ k, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (fun x => a x k) x := fun k x hx =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : Vec 2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (ha x hx)
  have hd : ∀ x ∈ m.cell t, classical dir curl2S a x =
      fderiv ℝ (fun x => a x 1) x (dir 0) - fderiv ℝ (fun x => a x 0) x (dir 1) := by
    intro x hx
    have h1 : ∀ k, HasFDerivAt (fun x => a x k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k : Vec 2 →L[ℝ] ℝ).comp (fderiv ℝ a x)) x := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k : Vec 2 →L[ℝ] ℝ).hasFDerivAt.comp x
        ((ha x hx).differentiableAt one_ne_zero).hasFDerivAt
    rw [(h1 0).fderiv, (h1 1).fderiv]
    simp [classical, curl2S, Fin.sum_univ_two, sub_eq_add_neg]
  have hi : ∀ k l, IntegrableOn (fun x => fderiv ℝ (fun x => a x k) x (dir l)) (m.cell t) :=
    fun k l => ContinuousOn.integrableOn_compact (isCompact_tri _) fun x hx =>
      ((ContDiffAt.fderiv_right (m := 0) (hk k x hx) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  rw [setIntegral_congr_fun (m.measurableSet_cell t) hd, integral_sub (hi 1 0) (hi 0 1)]
  have e1 : ∫ x in m.cell t, fderiv ℝ (fun x => a x 1) x (dir 0) = _ :=
    integral_fderiv_tri (m.pos t) (hk 1) (dir 0)
  have e2 : ∫ x in m.cell t, fderiv ℝ (fun x => a x 0) x (dir 1) = _ :=
    integral_fderiv_tri (m.pos t) (hk 0) (dir 1)
  rw [e1, e2]
  simp only [Fin.sum_univ_three, circ, start, stop, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  simp [cross, dir]
  ring

/-! ### The Nédélec space as a finite-dimensional subspace of `H(curl)` -/

theorem nedelec_memLp (c : ι × Fin 3 → ℝ) (p : ℝ≥0∞) :
    MemLp (m.glue fun t => nedelec (m.vert t) fun i => c (t, i)) p (volume.restrict Ω) :=
  m.glue_memLp (fun _ => (contDiff_nedelec (n := 0) _ _).continuous.continuousOn) p

theorem curl_memLp (c : ι × Fin 3 → ℝ) (p : ℝ≥0∞) :
    MemLp (m.glue fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) p
      (volume.restrict Ω) :=
  m.glue_memLp (fun _ => continuousOn_const) p

/-- The pair `(a, curl a)` of the Nédélec field with edge values `c`. -/
noncomputable def nedelecPair (c : ι × Fin 3 → ℝ) :
    WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) :=
  WithLp.toLp 2 ((m.nedelec_memLp c 2).toLp _, (m.curl_memLp c 2).toLp _)

theorem nedelec_add (p : Fin 3 → Plane) (c c' : Fin 3 → ℝ) (x : Plane) :
    nedelec p (fun i => c i + c' i) x = nedelec p c x + nedelec p c' x := by
  simp [nedelec, add_smul, Finset.sum_add_distrib]

theorem nedelec_smul (p : Fin 3 → Plane) (r : ℝ) (c : Fin 3 → ℝ) (x : Plane) :
    nedelec p (fun i => r * c i) x = r • nedelec p c x := by
  simp [nedelec, mul_smul, Finset.smul_sum]

/-- `c ↦ (a, curl a)` as a linear map. -/
noncomputable def nedelecMap : (ι × Fin 3 → ℝ) →ₗ[ℝ]
    WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) where
  toFun := m.nedelecPair
  map_add' c c' := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · refine (MemLp.toLp_congr (m.nedelec_memLp (c + c') 2)
        ((m.nedelec_memLp c 2).add (m.nedelec_memLp c' 2)) ?_).trans
        (MemLp.toLp_add (m.nedelec_memLp c 2) (m.nedelec_memLp c' 2))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [m.glue_ae (fun t => nedelec (m.vert t) fun i => (c + c') (t, i)) t,
        m.glue_ae (fun t => nedelec (m.vert t) fun i => c (t, i)) t,
        m.glue_ae (fun t => nedelec (m.vert t) fun i => c' (t, i)) t] with x h1 h2 h3
      rw [Pi.add_apply, h1, h2, h3]
      exact nedelec_add _ _ _ _
    · refine (MemLp.toLp_congr (m.curl_memLp (c + c') 2)
        ((m.curl_memLp c 2).add (m.curl_memLp c' 2)) ?_).trans
        (MemLp.toLp_add (m.curl_memLp c 2) (m.curl_memLp c' 2))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [
        m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, (c + c') (t, i)) / triDet (m.vert t)) t,
        m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) t,
        m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, c' (t, i)) / triDet (m.vert t)) t]
        with x h1 h2 h3
      rw [Pi.add_apply, h1, h2, h3]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      ring
  map_smul' r c := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · refine (MemLp.toLp_congr (m.nedelec_memLp (r • c) 2)
        ((m.nedelec_memLp c 2).const_smul r) ?_).trans
        (MemLp.toLp_const_smul r (m.nedelec_memLp c 2))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [m.glue_ae (fun t => nedelec (m.vert t) fun i => (r • c) (t, i)) t,
        m.glue_ae (fun t => nedelec (m.vert t) fun i => c (t, i)) t] with x h1 h2
      rw [Pi.smul_apply, h1, h2]
      exact nedelec_smul _ _ _ _
    · refine (MemLp.toLp_congr (m.curl_memLp (r • c) 2)
        ((m.curl_memLp c 2).const_smul r) ?_).trans
        (MemLp.toLp_const_smul r (m.curl_memLp c 2))
      refine m.ae_of_ae_cell fun t => ?_
      filter_upwards [
        m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, (r • c) (t, i)) / triDet (m.vert t)) t,
        m.glue_ae (fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) t] with x h1 h2
      rw [Pi.smul_apply, h1, h2]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring

/-- The cochains, optionally with zero values on the boundary edges. -/
def cochains (zeroBoundary : Prop) : Submodule ℝ (ι × Fin 3 → ℝ) where
  carrier := {c | m.IsCochain c ∧ (zeroBoundary → ∀ h, m.twin h = h → c h = 0)}
  add_mem' {a b} ha hb := by
    refine ⟨fun h hh => ?_, fun hz h hh => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, ha.1 h hh, hb.1 h hh]; ring
    · rw [Pi.add_apply, ha.2 hz h hh, hb.2 hz h hh, add_zero]
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' r a ha := by
    refine ⟨fun h hh => ?_, fun hz h hh => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, ha.1 h hh, smul_neg]
    · rw [Pi.smul_apply, ha.2 hz h hh, smul_zero]

/-- The lowest-order Nédélec space with its curls. For `zeroBoundary` the tangential component
vanishes on the boundary. -/
noncomputable def nedelecSpace (zeroBoundary : Prop) : Submodule ℝ
    (WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω))) :=
  (m.cochains zeroBoundary).map m.nedelecMap

instance (b : Prop) : FiniteDimensional ℝ (m.nedelecSpace b) := by
  unfold nedelecSpace; infer_instance

/-- The Nédélec space is a subspace of `H(curl)`. -/
theorem nedelecSpace_le_graph (b : Prop) : m.nedelecSpace b ≤ graph volume dir curl2S Ω := by
  rintro _ ⟨c, hc, rfl⟩
  exact mem_graph.2 ((m.nedelec_isWeak hc.1).congr (m.nedelec_memLp c 2).coeFn_toLp.symm
    (m.curl_memLp c 2).coeFn_toLp.symm)

/-- With zero boundary circulations it is a subspace of `H(curl)` with zero tangential trace. -/
theorem nedelecSpace_le_graphTrace : m.nedelecSpace True ≤ graphTrace volume dir curl2S Ω := by
  rintro _ ⟨c, hc, rfl⟩
  refine mem_graphTrace.2 fun φ h1 h2 => ?_
  have h := m.glue_green curl2S (u := fun t => nedelec (m.vert t) fun i => c (t, i))
    (fun t x _ => (contDiff_nedelec _ _).contDiffAt) (fun h hh s _ => by
      rw [m.trace_nedelec, m.trace_nedelec_twin hc.1 hh]) h1 h2 fun h hh s _ => by
        rw [m.trace_nedelec, hc.2 trivial h hh, smul_zero]
  have e : (fun t => classical dir curl2S (nedelec (m.vert t) fun i => c (t, i))) =
      fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t) := by
    funext t x
    exact curl_nedelec (m.pos t).ne' _ x
  rw [e] at h
  change ∫ x in Ω, φ x • ((m.curl_memLp c 2).toLp _) x =
    -∑ k, curl2S k (∫ x in Ω, fderiv ℝ φ x (dir k) • ((m.nedelec_memLp c 2).toLp _) x)
  rw [integral_congr_ae ((m.curl_memLp c 2).coeFn_toLp.mono fun x hx =>
    congrArg (φ x • ·) hx), h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  exact integral_congr_ae ((m.nedelec_memLp c 2).coeFn_toLp.mono fun x hx =>
    congrArg (fderiv ℝ φ x (dir k) • ·) hx.symm)

end Mesh

end Geomnum
