/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Elements

/-!
# Example: the unit square cut along its diagonal

A `Mesh` with two triangles that share the diagonal, `squareMesh`. It has no hole
(`squareMesh_disk`), so the Lagrange–Nédélec sequence is exact on it, and the edge element
problem `∫ curl a curl w + ∫ a ⬝ w = ∫ f ⬝ w` has exactly one solution
(`squareMesh_galerkin`).
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Geomnum.Examples

/-- Vertices of the lower right and the upper left triangle. -/
def sqVert : Fin 2 → Fin 3 → Plane :=
  ![![![0, 0], ![1, 0], ![1, 1]], ![![0, 0], ![1, 1], ![0, 1]]]

/-- The diagonal is shared, all other edges lie on the boundary. -/
def sqTwin (h : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  if h = (0, 2) then (1, 0) else if h = (1, 0) then (0, 2) else h

/-- The open unit square. -/
def sq : Set Plane := {x | (0 < x 0 ∧ x 0 < 1) ∧ 0 < x 1 ∧ x 1 < 1}

theorem mem_tri_zero {x : Plane} : x ∈ tri (sqVert 0) ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := by
  constructor
  · rintro ⟨y, ⟨h0, h1, h2⟩, rfl⟩
    simp [triMap, sqVert]
    exact ⟨h1, h0, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 0 - x 1, x 1], ⟨by simpa using h1, h0, by simpa using h2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [triMap, sqVert]

theorem mem_tri_one {x : Plane} : x ∈ tri (sqVert 1) ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  constructor
  · rintro ⟨y, ⟨h0, h1, h2⟩, rfl⟩
    simp [triMap, sqVert]
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 0, x 1 - x 0], ⟨h0, by simpa using h1, by simpa using h2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [triMap, sqVert]

/-- The diagonal is a null set. -/
theorem volume_diagonal : volume {x : Plane | x 0 = x 1} = 0 := by
  let L : Plane →ₗ[ℝ] ℝ := (LinearMap.proj 0 : Plane →ₗ[ℝ] ℝ) - LinearMap.proj 1
  have h1 : {x : Plane | x 0 = x 1} = (LinearMap.ker L : Set Plane) := by
    ext x; simp [L, sub_eq_zero]
  rw [h1]
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have h2 : (![1, 0] : Plane) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
  simp [L] at h2

/-- The lines `x k = c` are null sets. -/
theorem volume_line (k : Fin 2) (c : ℝ) : volume {x : Plane | x k = c} = 0 := by
  have h := Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) k c
  rwa [← volume_pi] at h

/-- The mesh of the unit square. -/
def squareMesh : Mesh (Fin 2) sq where
  vert := sqVert
  pos t := by fin_cases t <;> simp [triDet, cross, sqVert]
  twin := sqTwin
  twin_twin := by decide
  twin_start h hh := by
    obtain ⟨t, i⟩ := h
    fin_cases t <;> fin_cases i <;> first | exact absurd (by decide) hh | rfl
  boundary h hh s hs := by
    obtain ⟨t, i⟩ := h
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    fin_cases t <;> fin_cases i <;>
      first
        | exact absurd hh (by decide)
        | (simp [sqVert] at h1 h2 h3 h4)
  cover := by
    have hsub : sq ⊆ ⋃ t, tri (sqVert t) := by
      rintro x ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total (x 1) (x 0) with h | h
      · exact mem_iUnion.2 ⟨0, mem_tri_zero.2 ⟨h3.le, h, h2.le⟩⟩
      · exact mem_iUnion.2 ⟨1, mem_tri_one.2 ⟨h1.le, h, h4.le⟩⟩
    have hle : sq ≤ᵐ[volume] ⋃ t, tri (sqVert t) := Filter.Eventually.of_forall hsub
    refine hle.antisymm ?_
    have h0 : ∀ᵐ x : Plane, x 0 ≠ 0 ∧ x 0 ≠ 1 ∧ x 1 ≠ 0 ∧ x 1 ≠ 1 := by
      have := fun k c => measure_eq_zero_iff_ae_notMem.1 (volume_line k c)
      filter_upwards [this 0 0, this 0 1, this 1 0, this 1 1] with x a b c d
      exact ⟨a, b, c, d⟩
    filter_upwards [h0] with x ⟨a, b, c, d⟩ hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    fin_cases t
    · obtain ⟨h1, h2, h3⟩ := mem_tri_zero.1 ht
      exact ⟨⟨lt_of_le_of_ne (h1.trans h2) a.symm, lt_of_le_of_ne h3 b⟩,
        lt_of_le_of_ne h1 c.symm, lt_of_le_of_ne (h2.trans h3) d⟩
    · obtain ⟨h1, h2, h3⟩ := mem_tri_one.1 ht
      exact ⟨⟨lt_of_le_of_ne h1 a.symm, lt_of_le_of_ne (h2.trans h3) b⟩,
        lt_of_le_of_ne (h1.trans h2) c.symm, lt_of_le_of_ne h3 d⟩
  disjoint := by
    have h01 : AEDisjoint volume (tri (sqVert 0)) (tri (sqVert 1)) := by
      refine measure_mono_null (fun x hx => ?_) volume_diagonal
      exact le_antisymm (mem_tri_one.1 hx.2).2.1 (mem_tri_zero.1 hx.1).2.1
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact absurd rfl hst
    · exact h01
    · exact h01.symm
    · exact absurd rfl hst

/-- The two triangles form a patch without hole. -/
theorem squareMesh_disk : squareMesh.Disk Finset.univ := by
  have h := Mesh.Disk.edge (m := squareMesh) (S := {0}) 1 0 (Mesh.Disk.single 0) (by decide)
    (by decide) (by
      intro t' ht' j h
      rw [Finset.mem_singleton] at ht'
      subst ht'
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases j <;> simp [squareMesh, sqVert] at h0 h1)
  rwa [show (Finset.univ : Finset (Fin 2)) = insert 1 {0} by decide]

/-- The edge element problem on the square has exactly one solution. -/
theorem squareMesh_galerkin (f : Lp (Vec 2) 2 (volume.restrict sq)) :
    ∃! p, p ∈ squareMesh.nedelecSpace False ∧ ∀ q ∈ squareMesh.nedelecSpace False,
      (∫ x in sq, ⟪p.snd x, q.snd x⟫_ℝ) + ∫ x in sq, ⟪p.fst x, q.fst x⟫_ℝ = load f q := by
  have hfin : IsFiniteMeasure (volume.restrict sq) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine (measure_mono (t := Icc (0 : Plane) 1) ?_).trans_lt isCompact_Icc.measure_lt_top
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    exacts [h1.le, h3.le, h2.le, h4.le]
  have hN : IsElliptic volume sq (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 :=
    ⟨memLp_const _, one_pos, Filter.Eventually.of_forall fun x v => by simp [sq_abs]⟩
  have hM : IsElliptic volume sq (fun _ => ContinuousLinearMap.id ℝ (Vec 2)) 1 :=
    ⟨memLp_const _, one_pos, Filter.Eventually.of_forall fun x v => by simp⟩
  have : CompleteSpace (squareMesh.nedelecSpace False) := FiniteDimensional.completeSpace ℝ _
  exact exists_unique_weak hN hM (squareMesh.nedelecSpace False) (load f)

end Geomnum.Examples
