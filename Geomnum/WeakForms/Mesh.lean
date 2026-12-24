/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.DeRham
import Geomnum.WeakForms.Triangle

/-!
# Conforming triangular meshes and piecewise smooth fields

A mesh of a planar domain `Ω` is a finite family of counterclockwise triangles that overlap in
null sets and cover `Ω` up to a null set. Every triangle has three oriented edges (half-edges).
`twin` pairs the half-edges of neighbouring triangles, which run in opposite directions, and
fixes the half-edges on the boundary of `Ω`.

For a first-order operator `P u = ∑ₖ Pₖ ∂ₖu` and a half-edge with vector `d`, the trace
`∑ₖ νₖ Pₖ u` with `ν = (d₂, -d₁)` is the tangential component for `curl`, the normal
component for `div`, and `u` itself for `grad`.

* `sum_integral_div`: the divergence theorem on the mesh. The fluxes through interior edges
  cancel if they agree from both sides, and only boundary half-edges remain.
* `glue_isWeak` (conformity): a piecewise `C¹` field whose traces agree across the interior
  edges has the elementwise derivative as weak derivative on all of `Ω`. So it lies in
  `H¹`, `H(curl)` or `H(div)`.
* `sum_green`: Green's formula with boundary terms for piecewise `C¹` fields.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Geomnum

/-- A conforming triangular mesh of `Ω`, see the module description. -/
structure Mesh (ι : Type*) [Fintype ι] (Ω : Set Plane) where
  /-- The vertices of each triangle. -/
  vert : ι → Fin 3 → Plane
  pos : ∀ t, 0 < triDet (vert t)
  /-- The opposite half-edge, or the half-edge itself on the boundary. -/
  twin : ι × Fin 3 → ι × Fin 3
  twin_twin : ∀ h, twin (twin h) = h
  twin_start : ∀ h, twin h ≠ h → vert (twin h).1 (twin h).2 = vert h.1 (h.2 + 1)
  boundary : ∀ h, twin h = h → ∀ s ∈ Icc (0 : ℝ) 1,
    vert h.1 h.2 + s • (vert h.1 (h.2 + 1) - vert h.1 h.2) ∉ Ω
  cover : (Ω : Set Plane) =ᵐ[volume] ⋃ t, tri (vert t)
  disjoint : Pairwise fun s t => AEDisjoint volume (tri (vert s)) (tri (vert t))

namespace Mesh

variable {ι : Type*} [Fintype ι] {Ω : Set Plane} (m : Mesh ι Ω)

/-- The closed triangle `t`. -/
def cell (t : ι) : Set Plane := tri (m.vert t)

/-- Start of a half-edge. -/
def start (h : ι × Fin 3) : Plane := m.vert h.1 h.2

/-- End of a half-edge. -/
def stop (h : ι × Fin 3) : Plane := m.vert h.1 (h.2 + 1)

/-- The point `start + s (stop - start)`. -/
def pt (h : ι × Fin 3) (s : ℝ) : Plane := m.start h + s • (m.stop h - m.start h)

theorem start_twin {h : ι × Fin 3} (hh : m.twin h ≠ h) : m.start (m.twin h) = m.stop h :=
  m.twin_start h hh

theorem stop_twin {h : ι × Fin 3} (hh : m.twin h ≠ h) : m.stop (m.twin h) = m.start h := by
  have h1 := m.twin_start (m.twin h) (by rw [m.twin_twin]; exact hh.symm)
  rw [m.twin_twin] at h1
  exact h1.symm

theorem pt_mem_cell (h : ι × Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : m.pt h s ∈ m.cell h.1 := by
  obtain ⟨t, i⟩ := h
  have h0 := hs.1
  have h1 := hs.2
  fin_cases i
  · refine ⟨![s, 0], ⟨h0, le_rfl, by simpa using h1⟩, ?_⟩
    simp [pt, start, stop, triMap]
  · refine ⟨![1 - s, s], ⟨by simpa using h1, h0, by simp⟩, ?_⟩
    simp only [pt, start, stop, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    show _ = m.vert t 1 + s • (m.vert t 2 - m.vert t 1)
    module
  · refine ⟨![0, 1 - s], ⟨le_rfl, by simpa using h1, by simpa using h0⟩, ?_⟩
    simp only [pt, start, stop, triMap, Matrix.cons_val_zero, Matrix.cons_val_one]
    show _ = m.vert t 2 + s • (m.vert t 0 - m.vert t 2)
    module

variable {W F G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The flux of `f = (f₁, f₂)` through a half-edge, `∫₀¹ ∑ₖ νₖ fₖ` with `ν = (d₂, -d₁)`. -/
noncomputable def flux (f : Fin 2 → Plane → W) (h : ι × Fin 3) : W :=
  ∑ k, cross (dir k) (m.stop h - m.start h) • edgeMean (f k) (m.start h) (m.stop h)

/-- The divergence theorem, summed over the triangles. -/
theorem sum_integral_eq_sum_flux {f : ι → Fin 2 → Plane → W}
    (hf : ∀ t k, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (f t k) x) :
    ∑ t, ∫ x in m.cell t, ∑ k, fderiv ℝ (f t k) x (dir k) =
      ∑ h : ι × Fin 3, m.flux (f h.1) h := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hi : ∀ k, IntegrableOn (fun x => fderiv ℝ (f t k) x (dir k)) (m.cell t) := fun k =>
    ContinuousOn.integrableOn_compact (isCompact_tri _) fun x hx =>
      ((ContDiffAt.fderiv_right (m := 0) (hf t k x hx) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  rw [integral_finsetSum _ fun k _ => hi k]
  have h1 : ∀ k, ∫ x in m.cell t, fderiv ℝ (f t k) x (dir k) = _ := fun k =>
    integral_fderiv_tri (m.pos t) (hf t k) (dir k)
  simp only [h1, flux, Fin.sum_univ_two, Fin.sum_univ_three, start, stop]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  abel

theorem flux_eq (f : Fin 2 → Plane → W) (h : ι × Fin 3)
    (hf : ∀ k, ∀ x ∈ m.cell h.1, ContinuousAt (f k) x) :
    m.flux f h = ∫ s in (0 : ℝ)..1,
      ∑ k, cross (dir k) (m.stop h - m.start h) • f k (m.pt h s) := by
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_smul]; rfl
  · intro k _
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : ContinuousAt (m.pt h) s := by unfold pt; fun_prop
    exact (continuousAt_const.smul
      (ContinuousAt.comp (hf k _ (m.pt_mem_cell h hs)) h1)).continuousWithinAt

/-- Opposite half-edges have opposite fluxes if the flux densities agree. -/
theorem flux_twin {f : ι → Fin 2 → Plane → W}
    (hf : ∀ t k, ∀ x ∈ m.cell t, ContinuousAt (f t k) x) {h : ι × Fin 3} (hh : m.twin h ≠ h)
    (hcont : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ k, cross (dir k) (m.stop h - m.start h) • f h.1 k (m.pt h s) =
        ∑ k, cross (dir k) (m.stop h - m.start h) • f (m.twin h).1 k (m.pt h s)) :
    m.flux (f h.1) h + m.flux (f (m.twin h).1) (m.twin h) = 0 := by
  have h1 : m.flux (f h.1) h = ∑ k, cross (dir k) (m.stop h - m.start h) •
      edgeMean (f (m.twin h).1 k) (m.start h) (m.stop h) := by
    rw [m.flux_eq _ _ (hf _)]
    have h2 : ∀ s ∈ Icc (0 : ℝ) 1, m.pt h s ∈ m.cell (m.twin h).1 := fun s hs => by
      have h3 := m.pt_mem_cell (m.twin h) (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h4 : m.pt (m.twin h) (1 - s) = m.pt h s := by
        rw [pt, m.start_twin hh, m.stop_twin hh, pt]; module
      rwa [h4] at h3
    rw [intervalIntegral.integral_congr (g := fun s => ∑ k,
      cross (dir k) (m.stop h - m.start h) • f (m.twin h).1 k (m.pt h s)) fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs; exact hcont s hs]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_smul]; rfl
    · intro k _
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have h1 : ContinuousAt (m.pt h) s := by unfold pt; fun_prop
      exact (continuousAt_const.smul
        (ContinuousAt.comp (hf _ k _ (h2 s hs)) h1)).continuousWithinAt
  rw [h1, flux, m.start_twin hh, m.stop_twin hh, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [edgeMean_symm, ← add_smul]
  have : cross (dir k) (m.stop h - m.start h) + cross (dir k) (m.start h - m.stop h) = 0 := by
    simp [cross]; ring
  rw [this, zero_smul]

open scoped Classical in
/-- **Divergence theorem on the mesh.** If the flux densities agree across interior edges, only
the boundary half-edges contribute. -/
theorem sum_integral_div {f : ι → Fin 2 → Plane → W}
    (hf : ∀ t k, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (f t k) x)
    (hcont : ∀ h, m.twin h ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ k, cross (dir k) (m.stop h - m.start h) • f h.1 k (m.pt h s) =
        ∑ k, cross (dir k) (m.stop h - m.start h) • f (m.twin h).1 k (m.pt h s)) :
    ∑ t, ∫ x in m.cell t, ∑ k, fderiv ℝ (f t k) x (dir k) =
      ∑ h with m.twin h = h, m.flux (f h.1) h := by
  rw [m.sum_integral_eq_sum_flux hf, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h => m.twin h = h), add_eq_left]
  refine Finset.sum_involution (fun h _ => m.twin h) (fun h hh => ?_) (fun h hh _ => ?_)
    (fun h hh => ?_) (fun h _ => m.twin_twin h)
  · have hh' := (Finset.mem_filter.1 hh).2
    exact m.flux_twin (fun t k x hx => (hf t k x hx).continuousAt) hh' (hcont h hh')
  · exact (Finset.mem_filter.1 hh).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [m.twin_twin]
    exact fun h' => (Finset.mem_filter.1 hh).2 h'.symm

/-- The field that equals `u t` on the triangle `t`. -/
noncomputable def glue (u : ι → Plane → F) (x : Plane) : F :=
  ∑ t, (m.cell t).indicator (u t) x

theorem measurableSet_cell (t : ι) : MeasurableSet (m.cell t) := measurableSet_tri _

theorem glue_ae (u : ι → Plane → F) (t : ι) :
    ∀ᵐ x ∂volume.restrict (m.cell t), m.glue u x = u t x := by
  classical
  have h1 : ∀ᵐ x ∂volume.restrict (m.cell t), ∀ t' ≠ t, x ∉ m.cell t' := by
    refine ae_all_iff.2 fun t' => ?_
    by_cases h : t' = t
    · exact Eventually.of_forall fun x h' => absurd h h'
    · have h2 : volume (m.cell t' ∩ m.cell t) = 0 := m.disjoint h
      rw [ae_restrict_iff' (m.measurableSet_cell t)]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx hxt _ hxt'
      exact hx ⟨hxt', hxt⟩
  filter_upwards [h1, ae_restrict_mem (m.measurableSet_cell t)] with x hx hxt
  rw [glue, Finset.sum_eq_single t, indicator_of_mem hxt]
  · exact fun t' _ h => indicator_of_notMem (hx t' h) _
  · exact fun h => absurd (Finset.mem_univ t) h

/-- An integral over `Ω` is the sum of the integrals over the triangles. -/
theorem integral_eq_sum {U : Plane → W} {u : ι → Plane → W}
    (hU : ∀ t, ∀ᵐ x ∂volume.restrict (m.cell t), U x = u t x)
    (hu : ∀ t, IntegrableOn (u t) (m.cell t)) :
    ∫ x in Ω, U x = ∑ t, ∫ x in m.cell t, u t x := by
  have h1 : ∀ t, IntegrableOn U (m.cell t) := fun t =>
    (hu t).congr ((hU t).mono fun x hx => hx.symm)
  rw [setIntegral_congr_set m.cover]
  change ∫ x in ⋃ t, m.cell t, U x = _
  rw [integral_iUnion_ae
    (fun t => (m.measurableSet_cell t).nullMeasurableSet) m.disjoint
    (integrableOn_finite_iUnion.2 h1), tsum_fintype]
  exact Finset.sum_congr rfl fun t _ => integral_congr_ae (hU t)

theorem ae_of_ae_cell {p : Plane → Prop}
    (h : ∀ t, ∀ᵐ x ∂volume.restrict (m.cell t), p x) : ∀ᵐ x ∂volume.restrict Ω, p x := by
  rw [Measure.restrict_congr_set m.cover]
  exact (ae_restrict_iUnion_iff _ _).2 h

theorem glue_memLp {u : ι → Plane → F} (hu : ∀ t, ContinuousOn (u t) (m.cell t)) (p : ℝ≥0∞) :
    MemLp (m.glue u) p (volume.restrict Ω) := by
  refine (memLp_finsetSum Finset.univ fun t _ => ?_).restrict Ω
  rw [memLp_indicator_iff_restrict (m.measurableSet_cell t).nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (m.cell t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_tri _).measure_lt_top⟩
  obtain ⟨C, hC⟩ := ((isCompact_tri (m.vert t)).image_of_continuousOn (hu t)).isBounded.exists_norm_le
  refine MemLp.of_bound ((hu t).aestronglyMeasurable (m.measurableSet_cell t)) C ?_
  filter_upwards [ae_restrict_mem (m.measurableSet_cell t)] with x hx
  exact hC _ (mem_image_of_mem _ hx)

/-- The trace `∑ₖ νₖ Pₖ v` on a half-edge. -/
noncomputable def trace (P : Fin 2 → F →L[ℝ] G) (h : ι × Fin 3) (v : F) : G :=
  ∑ k, cross (dir k) (m.stop h - m.start h) • P k v

theorem continuousOn_classical (P : Fin 2 → F →L[ℝ] G) {u : Plane → F} {K : Set Plane}
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x) : ContinuousOn (classical dir P u) K := by
  intro x hx
  refine ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun k _ => ?_)
  exact (P k).continuous.continuousAt.comp
    ((ContDiffAt.fderiv_right (m := 0) (hu x hx) (by norm_num)).continuousAt.clm_apply
      continuousAt_const)

/-- Integration by parts for a piecewise `C¹` field with matching traces, tested with a smooth
`φ` such that `φ` times the trace vanishes on the boundary. -/
theorem glue_green (P : Fin 2 → F →L[ℝ] G) {u : ι → Plane → F}
    (hu : ∀ t, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (u t) x)
    (hcont : ∀ h, m.twin h ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      m.trace P h (u h.1 (m.pt h s)) = m.trace P h (u (m.twin h).1 (m.pt h s)))
    {φ : Plane → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ)
    (hb : ∀ h, m.twin h = h → ∀ s ∈ Icc (0 : ℝ) 1,
      φ (m.pt h s) • m.trace P h (u h.1 (m.pt h s)) = 0) :
    ∫ x in Ω, φ x • m.glue (fun t => classical dir P (u t)) x =
      -∑ k, P k (∫ x in Ω, fderiv ℝ φ x (dir k) • m.glue u x) := by
  classical
  have hφ : IsTest univ φ := ⟨h1, h2, subset_univ _⟩
  have hφ1 : ∀ x, ContDiffAt ℝ 1 φ x := fun x => (hφ.smooth.of_le (by simp)).contDiffAt
  have hf : ∀ t k, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (fun x => φ x • P k (u t x)) x :=
    fun t k x hx => (hφ1 x).smul ((P k).contDiff.contDiffAt.comp x (hu t x hx))
  have key := m.sum_integral_div hf fun h hh s hs => by
    have := congrArg (fun v => φ (m.pt h s) • v) (hcont h hh s hs)
    simp only [trace, Finset.smul_sum] at this
    simpa only [smul_comm (φ _)] using this
  -- the boundary terms vanish with `φ`
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun h => m.twin h = h)] at key
  swap
  · intro h hh
    rw [m.flux_eq _ _ fun k x hx => (hf h.1 k x hx).continuousAt]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : G)) fun s hs => ?_).trans
      (by simp)
    rw [uIcc_of_le zero_le_one] at hs
    have h0 := hb h (Finset.mem_filter.1 hh).2 s hs
    simp only [trace, Finset.smul_sum] at h0
    simpa only [smul_comm (φ _)] using h0
  have hder : ∀ t, ∀ x ∈ m.cell t, ∑ k, fderiv ℝ (fun x => φ x • P k (u t x)) x (dir k) =
      φ x • classical dir P (u t) x + ∑ k, P k (fderiv ℝ φ x (dir k) • u t x) := fun t x hx => by
    rw [classical, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hφ1 x).differentiableAt one_ne_zero |>.hasFDerivAt
    have h2 := (P k).hasFDerivAt.comp x ((hu t x hx).differentiableAt one_ne_zero).hasFDerivAt
    rw [show (fun x => φ x • P k (u t x)) = φ • (P k ∘ u t) from rfl, (h1.smul h2).fderiv]
    simp
  have hcφ : ∀ k, Continuous fun x => fderiv ℝ φ x (dir k) := fun k =>
    (hφ.deriv (dir k)).smooth.continuous
  have hcu : ∀ t, ContinuousOn (u t) (m.cell t) := fun t x hx =>
    (hu t x hx).continuousAt.continuousWithinAt
  have hcd := fun t => continuousOn_classical P (hu t)
  have i1 : ∀ t, IntegrableOn (fun x => φ x • classical dir P (u t) x) (m.cell t) := fun t =>
    (hφ.smooth.continuous.continuousOn.smul (hcd t)).integrableOn_compact (isCompact_tri _)
  have i2 : ∀ k t, IntegrableOn (fun x => fderiv ℝ φ x (dir k) • u t x) (m.cell t) :=
    fun k t => ((hcφ k).continuousOn.smul (hcu t)).integrableOn_compact (isCompact_tri _)
  have e1 := m.integral_eq_sum (U := fun x => φ x • m.glue (fun t => classical dir P (u t)) x)
    (fun t => (m.glue_ae (fun t => classical dir P (u t)) t).mono fun x hx =>
      congrArg (φ x • ·) hx) i1
  have e2 := fun k => m.integral_eq_sum (U := fun x => fderiv ℝ φ x (dir k) • m.glue u x)
    (fun t => (m.glue_ae u t).mono fun x hx =>
      congrArg (fderiv ℝ φ x (dir k) • ·) hx) (i2 k)
  rw [e1, eq_neg_iff_add_eq_zero, ← key]
  simp_rw [e2, map_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 2)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [setIntegral_congr_fun (m.measurableSet_cell t) (hder t), integral_add (i1 t)
    (integrable_finsetSum _ fun k _ => (P k).integrable_comp (i2 k t)),
    integral_finsetSum _ fun k _ => (P k).integrable_comp (i2 k t)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => ((P k).integral_comp_comm (i2 k t)).symm

/-- **Conformity.** A piecewise `C¹` field with matching traces has the elementwise derivative
as weak derivative on `Ω`. -/
theorem glue_isWeak (P : Fin 2 → F →L[ℝ] G) {u : ι → Plane → F}
    (hu : ∀ t, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (u t) x)
    (hcont : ∀ h, m.twin h ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      m.trace P h (u h.1 (m.pt h s)) = m.trace P h (u (m.twin h).1 (m.pt h s))) :
    IsWeak dir P volume Ω (m.glue u) (m.glue fun t => classical dir P (u t)) := fun φ hφ =>
  m.glue_green P hu hcont hφ.smooth hφ.compact fun h hh s hs => by
    have h0 : φ (m.pt h s) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      m.boundary h hh s hs (hφ.support h')
    rw [h0, zero_smul]

/-- The glued field with its derivative, as an element of the graph space. -/
theorem glue_mem_graph (P : Fin 2 → F →L[ℝ] G) {u : ι → Plane → F}
    (hu : ∀ t, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (u t) x)
    (hcont : ∀ h, m.twin h ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      m.trace P h (u h.1 (m.pt h s)) = m.trace P h (u (m.twin h).1 (m.pt h s)))
    (h1 : MemLp (m.glue u) 2 (volume.restrict Ω))
    (h2 : MemLp (m.glue fun t => classical dir P (u t)) 2 (volume.restrict Ω)) :
    (WithLp.toLp 2 (h1.toLp _, h2.toLp _) :
      WithLp 2 (Lp F 2 (volume.restrict Ω) × Lp G 2 (volume.restrict Ω))) ∈
      graph volume dir P Ω :=
  mem_graph.2 ((m.glue_isWeak P hu hcont).congr h1.coeFn_toLp.symm h2.coeFn_toLp.symm)

open scoped Classical in
/-- **Green's formula.** For piecewise `C¹` fields `w`, `y` with `⟨trace w, y⟩` matching across
the interior edges,

  `∑ₜ ∫ₜ ⟨P w, y⟩ = ∑ₜ ∫ₜ ⟨w, P* y⟩ + ∑_{boundary} ∫₀¹ ⟨trace w, y⟩`,  `P* y = -∑ₖ Pₖᵀ ∂ₖy`. -/
theorem sum_green (P : Fin 2 → F →L[ℝ] G) {w : ι → Plane → F} {y : ι → Plane → G}
    (hw : ∀ t, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (w t) x)
    (hy : ∀ t, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (y t) x)
    (hcont : ∀ h, m.twin h ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      ⟪m.trace P h (w h.1 (m.pt h s)), y h.1 (m.pt h s)⟫_ℝ =
        ⟪m.trace P h (w (m.twin h).1 (m.pt h s)), y (m.twin h).1 (m.pt h s)⟫_ℝ) :
    ∑ t, ∫ x in m.cell t, ⟪classical dir P (w t) x, y t x⟫_ℝ =
      (∑ t, ∫ x in m.cell t, ⟪w t x, classical dir (fun k => -(P k).adjoint) (y t) x⟫_ℝ) +
        ∑ h with m.twin h = h,
          ∫ s in (0 : ℝ)..1, ⟪m.trace P h (w h.1 (m.pt h s)), y h.1 (m.pt h s)⟫_ℝ := by
  have hf : ∀ t k, ∀ x ∈ m.cell t, ContDiffAt ℝ 1 (fun x => ⟪P k (w t x), y t x⟫_ℝ) x :=
    fun t k x hx => ((P k).contDiff.contDiffAt.comp x (hw t x hx)).inner ℝ (hy t x hx)
  have htr : ∀ h (a : F) (b : G), ∑ k, cross (dir k) (m.stop h - m.start h) • ⟪P k a, b⟫_ℝ =
      ⟪m.trace P h a, b⟫_ℝ := fun h a b => by
    rw [trace, sum_inner]
    exact Finset.sum_congr rfl fun k _ => (real_inner_smul_left _ _ _).symm
  have key := m.sum_integral_div hf fun h hh s hs => by
    rw [htr, htr]; exact hcont h hh s hs
  have hfl : ∀ h, m.flux (fun k x => ⟪P k (w h.1 x), y h.1 x⟫_ℝ) h =
      ∫ s in (0 : ℝ)..1, ⟪m.trace P h (w h.1 (m.pt h s)), y h.1 (m.pt h s)⟫_ℝ := fun h => by
    rw [m.flux_eq _ _ fun k x hx => (hf h.1 k x hx).continuousAt]
    simp only [htr]
  simp only [hfl] at key
  rw [← key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have cw : ContinuousOn (w t) (m.cell t) := fun x hx =>
    (hw t x hx).continuousAt.continuousWithinAt
  have cy : ContinuousOn (y t) (m.cell t) := fun x hx =>
    (hy t x hx).continuousAt.continuousWithinAt
  have i1 : IntegrableOn (fun x => ⟪w t x, classical dir (fun k => -(P k).adjoint) (y t) x⟫_ℝ)
      (m.cell t) := (cw.inner (𝕜 := ℝ) (continuousOn_classical _ (hy t))).integrableOn_compact (isCompact_tri _)
  have i2 : IntegrableOn (fun x => ∑ k, fderiv ℝ (fun x => ⟪P k (w t x), y t x⟫_ℝ) x (dir k))
      (m.cell t) := by
    refine integrable_finsetSum _ fun k _ => ?_
    refine ContinuousOn.integrableOn_compact (isCompact_tri _) fun x hx => ?_
    exact ((ContDiffAt.fderiv_right (m := 0) (hf t k x hx) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  rw [← integral_add i1 i2]
  refine setIntegral_congr_fun (m.measurableSet_cell t) fun x hx => ?_
  have h1 := ((hw t x hx).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((hy t x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hk : ∀ k, fderiv ℝ (fun x => ⟪P k (w t x), y t x⟫_ℝ) x (dir k) =
      ⟪P k (w t x), fderiv ℝ (y t) x (dir k)⟫_ℝ + ⟪P k (fderiv ℝ (w t) x (dir k)), y t x⟫_ℝ :=
    fun k => by
      have h3 : HasFDerivAt (fun x => P k (w t x)) ((P k).comp (fderiv ℝ (w t) x)) x :=
        (P k).hasFDerivAt.comp x h1
      rw [(h3.inner ℝ h2).fderiv]
      simp [fderivInnerCLM_apply]
  simp only [hk, classical, inner_sum, sum_inner, _root_.neg_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end Mesh

end Geomnum
