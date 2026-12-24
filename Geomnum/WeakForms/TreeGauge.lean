/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.WeakForms.Interpolation
import Geomnum.WeakForms.Coercive
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tree–cotree gauge of the Nédélec element

A finite graph has vertices `V` and oriented edges `E` from `src e` to `tgt e`. A set `T` of edges
is a spanning tree if it connects all vertices and has `|V| - 1` elements.

* `exists_isSpanningTree`: every connected graph has a spanning tree.
* `IsSpanningTree.exists_unique_potential`: differences `v (tgt e) - v (src e)` can be prescribed on
  a spanning tree, and determine `v` up to a constant.
* `Mesh.exists_unique_gauge`: every Nédélec field has exactly one representative modulo discrete
  gradients that vanishes on the edges of the tree.
* `Mesh.exists_unique_gauged`: on a mesh without holes the curl–curl system restricted to the
  remaining edges, the cotree, is uniquely solvable. If the ungauged system is solvable, this
  solution solves it.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Geomnum

section Graph

variable {V E : Type*} (src tgt : E → V)

/-- `T` connects all vertices and has one edge less than there are vertices. -/
structure IsSpanningTree [Fintype V] (T : Finset E) : Prop where
  conn : ∀ x y, Relation.EqvGen (fun x y => ∃ e ∈ T, src e = x ∧ tgt e = y) x y
  card : T.card + 1 = Fintype.card V

variable {src tgt}

theorem eq_of_eqvGen {T : Set E} {v : V → ℝ} (hv : ∀ e ∈ T, v (tgt e) = v (src e)) {x y : V}
    (h : Relation.EqvGen (fun x y => ∃ e ∈ T, src e = x ∧ tgt e = y) x y) : v x = v y := by
  induction h with
  | rel x y h => obtain ⟨e, he, rfl, rfl⟩ := h; exact (hv e he).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h1 h2 => exact h1.trans h2

/-- Differences along the edges of a spanning tree determine a potential with a given zero. -/
theorem IsSpanningTree.exists_unique_potential [Fintype V] {T : Finset E}
    (hT : IsSpanningTree src tgt T) (root : V) (t : E → ℝ) :
    ∃! v : V → ℝ, v root = 0 ∧ ∀ e ∈ T, v (tgt e) - v (src e) = t e := by
  let P : V → (V → ℝ) →ₗ[ℝ] ℝ := fun x => LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x
  let D : (V → ℝ) →ₗ[ℝ] (T → ℝ) × ℝ :=
    (LinearMap.pi fun e : T => P (tgt e.1) - P (src e.1)).prod (P root)
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : ∀ e ∈ T, v (tgt e) = v (src e) := fun e he =>
      sub_eq_zero.1 (congrFun (congrArg Prod.fst hv) ⟨e, he⟩)
    have h2 : v root = 0 := congrArg Prod.snd hv
    funext x
    rw [eq_of_eqvGen (T := (T : Set E)) h1 (hT.conn x root), h2]; rfl
  have hdim : Module.finrank ℝ (V → ℝ) = Module.finrank ℝ ((T → ℝ) × ℝ) := by
    simp [← hT.card]
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    (fun e => t e.1, 0)
  refine ⟨v, ⟨congrArg Prod.snd hv, fun e he => congrFun (congrArg Prod.fst hv) ⟨e, he⟩⟩, ?_⟩
  rintro w ⟨hw0, hw⟩
  refine hinj ?_
  rw [hv]
  exact Prod.ext (funext fun e => hw e.1 e.2) hw0

/-- **Existence of a spanning tree** in a connected finite graph. -/
theorem exists_isSpanningTree [Fintype V] [Nonempty V]
    (h : ∀ x y, Relation.EqvGen (fun x y => ∃ e, src e = x ∧ tgt e = y) x y) :
    ∃ T : Finset E, IsSpanningTree src tgt T := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ e, src e = x ∧ tgt e = y
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    induction h x y with
    | rel x y h =>
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, Or.inl h⟩)
    | refl x => exact SimpleGraph.Reachable.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  obtain ⟨S, hSG, hS⟩ := hG.exists_isTree_le
  have hch : ∀ s : S.edgeSet, ∃ e : E, s(src e, tgt e) = s.1 := by
    rintro ⟨s, hs⟩
    induction s with
    | _ x y =>
      obtain ⟨-, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (hSG hs)
      · exact ⟨e, rfl⟩
      · exact ⟨e, Sym2.eq_swap⟩
  choose f hf using hch
  have hfi : Function.Injective f := fun s s' h => Subtype.ext (by rw [← hf s, h, hf s'])
  refine ⟨Finset.univ.image f, ⟨fun x y => ?_, ?_⟩⟩
  · obtain ⟨w⟩ := hS.1.preconnected x y
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | @cons a b c hab _ ih =>
      refine Relation.EqvGen.trans _ _ _ ?_ ih
      have h1 := hf ⟨s(a, b), hab⟩
      have h2 : f ⟨s(a, b), hab⟩ ∈ Finset.univ.image f :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Relation.EqvGen.rel _ _ ⟨_, h2, h3, h4⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, h2, h3, h4⟩)
  · rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, ← hS.card_edgeFinset,
      SimpleGraph.edgeFinset, Set.toFinset_card]

end Graph

namespace Mesh

variable {ι : Type*} [Fintype ι] {Ω : Set Plane} (m : Mesh ι Ω)

/-- The vertices of the mesh. -/
def Vertex : Type := {x : Plane // x ∈ range m.start}

noncomputable instance : Fintype m.Vertex := by
  classical
  exact Fintype.ofFinite (range m.start)

/-- Start of a half-edge as a vertex. -/
def vsrc (h : ι × Fin 3) : m.Vertex := ⟨m.start h, h, rfl⟩

/-- End of a half-edge as a vertex. -/
def vtgt (h : ι × Fin 3) : m.Vertex := ⟨m.stop h, (h.1, h.2 + 1), rfl⟩

variable {m} {T : Finset (ι × Fin 3)}

theorem diff_eq_zero_of_tree (hT : IsSpanningTree m.vsrc m.vtgt T) {v : Plane → ℝ}
    (h : ∀ e ∈ T, m.diff v e = 0) : m.diff v = 0 := by
  have h1 : ∀ e ∈ T, (fun x : m.Vertex => v x.1) (m.vtgt e) = (fun x => v x.1) (m.vsrc e) :=
    fun e he => sub_eq_zero.1 (h e he)
  funext e
  exact sub_eq_zero.2 (eq_of_eqvGen (src := m.vsrc) (tgt := m.vtgt) (T := (T : Set (ι × Fin 3)))
    (v := fun x : m.Vertex => v x.1) h1 (hT.conn (m.vtgt e) (m.vsrc e)))

/-- **Tree–cotree gauge.** For a spanning tree `T` every Nédélec field with edge values `c` has
exactly one representative `c - diff v` with vanishing values on `T`. -/
theorem exists_unique_gauge (hT : IsSpanningTree m.vsrc m.vtgt T) (c : ι × Fin 3 → ℝ) :
    ∃! c' : ι × Fin 3 → ℝ, (∃ v, c' = c - m.diff v) ∧ ∀ e ∈ T, c' e = 0 := by
  classical
  have hex : ∃ v : Plane → ℝ, ∀ e ∈ T, m.diff v e = c e := by
    rcases isEmpty_or_nonempty m.Vertex with h | ⟨⟨root⟩⟩
    · exact ⟨0, fun e _ => (h.false (m.vsrc e)).elim⟩
    · obtain ⟨v, ⟨-, hv⟩, -⟩ := hT.exists_unique_potential root c
      refine ⟨fun x => if hx : x ∈ range m.start then v ⟨x, hx⟩ else 0, fun e he => ?_⟩
      have h1 : m.start e ∈ range m.start := ⟨e, rfl⟩
      have h2 : m.stop e ∈ range m.start := ⟨(e.1, e.2 + 1), rfl⟩
      rw [diff, dite_eq_left h1, dite_eq_left h2]
      exact hv e he
  obtain ⟨v, hv⟩ := hex
  refine ⟨c - m.diff v, ⟨⟨v, rfl⟩, fun e he => by simp [hv e he]⟩, ?_⟩
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  have h1 : m.diff (w - v) = m.diff w - m.diff v := by funext e; simp [diff]; ring
  have h2 := diff_eq_zero_of_tree hT (v := w - v) fun e he => by
    have := hw e he
    rw [h1, Pi.sub_apply, hv e he]
    simp only [Pi.sub_apply] at this
    linarith
  rw [h1, sub_eq_zero] at h2
  rw [h2]

variable (m T) in
/-- The Nédélec fields with vanishing values on the edges in `T`. -/
noncomputable def gaugedSpace : Submodule ℝ
    (WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω))) :=
  (m.cochains False ⊓ ⨅ e ∈ T, LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) e)).map
    m.nedelecMap

theorem mem_gaugedSpace {p : WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) ×
    Lp ℝ 2 (volume.restrict Ω))} : p ∈ m.gaugedSpace T ↔
      ∃ c, m.IsCochain c ∧ (∀ e ∈ T, c e = 0) ∧ m.nedelecPair c = p := by
  simp only [gaugedSpace, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1.1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨⟨h1, fun h => h.elim⟩, h2⟩, h3⟩

instance : FiniteDimensional ℝ (m.gaugedSpace T) := by
  unfold gaugedSpace; infer_instance

theorem gaugedSpace_le : m.gaugedSpace T ≤ m.nedelecSpace False := by
  intro p hp
  obtain ⟨c, h1, -, h3⟩ := mem_gaugedSpace.1 hp
  exact ⟨c, ⟨h1, fun h => h.elim⟩, h3⟩

/-- The curl in `L²` determines the sums of the edge values. -/
theorem sum_eq_zero_of_snd {c : ι × Fin 3 → ℝ} (h : (m.nedelecPair c).snd = 0) (t : ι) :
    ∑ i, c (t, i) = 0 := by
  have h1 : ∀ᵐ x ∂volume.restrict Ω,
      m.glue (fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) x = 0 := by
    have h2 : (m.nedelecPair c).snd =ᵐ[volume.restrict Ω] _ := (m.curl_memLp c 2).coeFn_toLp
    rw [h] at h2
    filter_upwards [h2, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hx'
    rw [← hx, hx']; rfl
  have h3 : ∀ᵐ x ∂volume.restrict (m.cell t),
      m.glue (fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) x = 0 := by
    refine ae_mono (Measure.restrict_mono_ae ?_) h1
    filter_upwards [m.cover] with x hx hxt
    exact hx.2 (mem_iUnion.2 ⟨t, hxt⟩)
  have h4 : ∀ᵐ _ ∂volume.restrict (m.cell t),
      2 * (∑ i, c (t, i)) / triDet (m.vert t) = 0 := by
    filter_upwards [h3, m.glue_ae
      (fun t (_ : Plane) => 2 * (∑ i, c (t, i)) / triDet (m.vert t)) t] with x hx hx'
    rw [← hx', hx]
  have h5 : volume.restrict (m.cell t) ≠ 0 := fun h0 => by
    have h6 := m.volume_cell t
    rw [h0, integral_zero_measure] at h6
    have := m.pos t
    linarith
  have : (ae (volume.restrict (m.cell t))).NeBot := ae_neBot.2 h5
  obtain ⟨_, h7⟩ := h4.exists
  rw [div_eq_zero_iff, or_iff_left (m.pos t).ne'] at h7
  linarith

/-- On a mesh without holes a gauged field with zero curl vanishes. -/
theorem gauged_eq_zero (hT : IsSpanningTree m.vsrc m.vtgt T) (hS : m.Disk Finset.univ)
    {p : WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω))}
    (hp : p ∈ m.gaugedSpace T) (h0 : p.snd = 0) : p = 0 := by
  obtain ⟨c, hc, hcT, rfl⟩ := mem_gaugedSpace.1 hp
  obtain ⟨v, hv⟩ := Disk.exists_diff m hc (sum_eq_zero_of_snd h0) hS
  have h1 : c = m.diff v := funext fun e => hv e.1 (Finset.mem_univ _) e.2
  have h2 : c = 0 := by
    rw [h1]; exact diff_eq_zero_of_tree hT fun e he => by rw [← h1]; exact hcT e he
  rw [h2]
  exact m.nedelecMap.map_zero

/-- **The gauged curl–curl system.** On a mesh without holes the system on the cotree edges has
exactly one solution for every load `ℓ`. If `ℓ` vanishes on the curl-free Nédélec fields, that is
if the ungauged system is solvable, then every solution of the gauged system solves the ungauged
system. -/
theorem exists_unique_gauged {N : Plane → ℝ →L[ℝ] ℝ} {cN : ℝ}
    (hN : IsElliptic volume Ω N cN) (hT : IsSpanningTree m.vsrc m.vtgt T)
    (hS : m.Disk Finset.univ)
    (ℓ : WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)) →L[ℝ] ℝ) :
    (∃! p, p ∈ m.gaugedSpace T ∧ ∀ q ∈ m.gaugedSpace T,
      ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ = ℓ q) ∧
    ∀ p : WithLp 2 (Lp (Vec 2) 2 (volume.restrict Ω) × Lp ℝ 2 (volume.restrict Ω)),
      (∀ q ∈ m.gaugedSpace T, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ = ℓ q) →
      (∀ q ∈ m.nedelecSpace False, q.snd = 0 → ℓ q = 0) →
        ∀ q ∈ m.nedelecSpace False, ∫ x in Ω, ⟪N x (p.snd x), q.snd x⟫_ℝ = ℓ q := by
  have : CompleteSpace (m.gaugedSpace T) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨C, hC⟩ := exists_poincare_of_finiteDimensional (m.gaugedSpace T)
  refine ⟨exists_unique_weak_of_poincare hN (m.gaugedSpace T)
    (fun p hp => hC p hp fun q hq h0 => by
      rw [gauged_eq_zero hT hS hq h0]; simp) ℓ, fun p hpe hℓ q hq => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨c', ⟨⟨v, rfl⟩, hc'⟩, -⟩ := exists_unique_gauge hT c
  have hd : m.IsCochain (m.diff v) := m.isCochain_diff v
  have h1 : m.nedelecMap c = m.nedelecMap (c - m.diff v) + m.nedelecMap (m.diff v) := by
    rw [← map_add, sub_add_cancel]
  have hsnd : (m.nedelecMap (m.diff v)).snd = 0 := by
    refine Lp.ext ?_
    refine (m.curl_memLp (m.diff v) 2).coeFn_toLp.trans ?_
    refine EventuallyEq.trans (m.ae_of_ae_cell fun t => ?_) (Lp.coeFn_zero ℝ 2 _).symm
    filter_upwards [m.glue_ae
      (fun t (_ : Plane) => 2 * (∑ i, m.diff v (t, i)) / triDet (m.vert t)) t] with x hx
    rw [hx, m.sum_diff]; simp
  have hg : m.nedelecMap (c - m.diff v) ∈ m.gaugedSpace T := by
    refine mem_gaugedSpace.2 ⟨_, fun h hh => ?_, hc', rfl⟩
    rw [Pi.sub_apply, Pi.sub_apply, hc.1 h hh, hd h hh]; ring
  rw [h1, map_add, WithLp.add_snd, hsnd, add_zero, hpe _ hg,
    hℓ _ ⟨_, ⟨hd, fun h => h.elim⟩, rfl⟩ hsnd, add_zero]

end Mesh

end Geomnum
