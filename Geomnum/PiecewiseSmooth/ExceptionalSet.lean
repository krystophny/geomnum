/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.PiecewiseSmooth.NullSet
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The exceptional orbits of a piecewise flow form a null set

Every cell `c` carries a global `C¹` flow `Φ_c(t, x)` with `Φ_c(0, x) = x` and
`Φ_c(s, Φ_c(t, x)) = Φ_c(s + t, x)` (`IsFlow`), for instance the flow of an affine cell
equation. Its field is `f_c(x) = ∂ₜΦ_c(0, x)`.

A chain from `z` runs through cells `c 0, …, c k`: `yᵢ₊₁ = Φ_{cᵢ}(sᵢ, yᵢ)` lies on the face
`nᵢ(y) = aᵢ` between `cᵢ` and `cᵢ₊₁` and is crossed transversally from both sides,
`nᵢ(f_{cᵢ}(yᵢ₊₁)) ≠ 0 ≠ nᵢ(f_{cᵢ₊₁}(yᵢ₊₁))`. It is bad if the last cell flow then reaches
an exceptional point. The exceptional points of each cell lie in countably many affine
subspaces of codimension two: edges and vertices times the remaining phase-space
directions, and the points of a face where a field is tangential to it.

`exceptional_null`: the initial points of all bad chains form a null set. No assumption
on the time spent in each cell, and none that the chain stays inside its cells, is made, so
the set contains the initial points of every piecewise orbit that reaches an exceptional
point after finitely many transversal crossings.
-/

open MeasureTheory Module Set Filter Topology

namespace Geomnum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global `C¹` flow. -/
structure IsFlow (Φ : ℝ × E → E) : Prop where
  smooth : ContDiff ℝ 1 Φ
  zero : ∀ x, Φ (0, x) = x
  add : ∀ s t x, Φ (s, Φ (t, x)) = Φ (s + t, x)

/-- The field `f(x) = ∂ₜΦ(0, x)` of a flow. -/
noncomputable def flowField (Φ : ℝ × E → E) (x : E) : E := fderiv ℝ Φ (0, x) (1, 0)

namespace IsFlow

variable {Φ : ℝ × E → E}

theorem hasDerivAt_time (hΦ : IsFlow Φ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => Φ (s, x)) (flowField Φ (Φ (t, x))) t := by
  -- `Φ(s, x) = Φ(s - t, Φ(t, x))`
  have hd : HasFDerivAt Φ (fderiv ℝ Φ (0, Φ (t, x))) (0, Φ (t, x)) :=
    ((hΦ.smooth.differentiable one_ne_zero) _).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((s - t : ℝ), Φ (t, x))) (1, 0) t :=
    ((hasDerivAt_id t).sub_const t).prodMk (hasDerivAt_const t _)
  have hd' : HasFDerivAt Φ (fderiv ℝ Φ (0, Φ (t, x))) ((t - t : ℝ), Φ (t, x)) := by
    simpa using hd
  have := hd'.comp_hasDerivAt t hl
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [hΦ.add]

theorem inv (hΦ : IsFlow Φ) (t : ℝ) (x : E) : Φ (-t, Φ (t, x)) = x := by
  rw [hΦ.add, neg_add_cancel, hΦ.zero]

/-- **Backward hitting time.** If the backward orbit from `x₀` meets the hyperplane `n = a`
at time `t₀` transversally, then near `(x₀, t₀)` the solutions of `n(Φ(-t, x)) = a` are the
graph of a `C¹` function `τ`. -/
theorem backward_hit [CompleteSpace E] (hΦ : IsFlow Φ) (n : E →L[ℝ] ℝ) (a : ℝ) {x₀ : E} {t₀ : ℝ}
    (hhit : n (Φ (-t₀, x₀)) = a) (htr : n (flowField Φ (Φ (-t₀, x₀))) ≠ 0) :
    ∃ τ : E → ℝ, τ x₀ = t₀ ∧ ContDiffAt ℝ 1 τ x₀ ∧
      ∀ᶠ p in 𝓝 (x₀, t₀), n (Φ (-p.2, p.1)) = a ↔ τ p.1 = p.2 := by
  set g : E × ℝ → ℝ := fun p => n (Φ (-p.2, p.1))
  have hswap : ContDiff ℝ 1 (fun p : E × ℝ => (-p.2, p.1)) :=
    contDiff_snd.neg.prodMk contDiff_fst
  have hg : ContDiff ℝ 1 g := n.contDiff.comp (hΦ.smooth.comp hswap)
  -- derivative in the time direction
  have ht : HasDerivAt (fun t => g (x₀, t)) (-n (flowField Φ (Φ (-t₀, x₀)))) t₀ := by
    have h := (hΦ.hasDerivAt_time (-t₀) x₀).scomp t₀ (hasDerivAt_neg t₀)
    have h2 := n.hasFDerivAt.comp_hasDerivAt t₀ h
    simpa [g, Function.comp_def] using h2
  have hgd : HasFDerivAt g (fderiv ℝ g (x₀, t₀)) (x₀, t₀) :=
    ((hg.differentiable one_ne_zero) _).hasFDerivAt
  have hinr : (fderiv ℝ g (x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ) 1 =
      -n (flowField Φ (Φ (-t₀, x₀))) := by
    have h1 : HasDerivAt (fun t => g (x₀, t)) ((fderiv ℝ g (x₀, t₀)) (0, 1)) t₀ := by
      have hl : HasDerivAt (fun t : ℝ => (x₀, t)) (0, 1) t₀ :=
        (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
      exact hgd.comp_hasDerivAt t₀ hl
    simpa using h1.unique ht
  set L := fderiv ℝ g (x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hL : L = (-n (flowField Φ (Φ (-t₀, x₀)))) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [hinr]
  have if₂ : L.IsInvertible := by
    rw [hL]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (-n (flowField Φ (Φ (-t₀, x₀))))⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
      ext <;> simp [htr]
  have cdf : ContDiffAt ℝ 1 g (x₀, t₀) := hg.contDiffAt
  refine ⟨cdf.implicitFunction one_ne_zero if₂, cdf.implicitFunction_apply_self one_ne_zero if₂,
    cdf.contDiffAt_implicitFunction one_ne_zero if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂] with p hp
  have : g (x₀, t₀) = a := hhit
  rw [← this]
  exact hp

end IsFlow

section Chains

variable {ι : Type*} (Φ : ι → ℝ × E → E) (n : ι → ι → E →L[ℝ] ℝ) (a : ι → ι → ℝ)

/-- Backward chain from `w`: `u₀ = w`, `u_{j+1} = Φ_{d j}(-t_j, u_j)`. Forward, the orbit runs
through `d k, …, d 0` and crosses from `d (j+1)` into `d j` at `u_{j+1}`. -/
def uRec (d : ℕ → ι) (t : ℕ → ℝ) (w : E) : ℕ → E
  | 0 => w
  | j + 1 => Φ (d j) (-t j, uRec d t w j)

/-- The first `m` crossings lie on their faces and are transversal for the field of the cell
that is entered. -/
def ChainCond (m : ℕ) (d : ℕ → ι) (t : ℕ → ℝ) (w : E) : Prop :=
  ∀ j < m, n (d (j + 1)) (d j) (uRec Φ d t w (j + 1)) = a (d (j + 1)) (d j) ∧
    n (d (j + 1)) (d j) (flowField (Φ (d j)) (uRec Φ d t w (j + 1))) ≠ 0

variable {Φ}

theorem continuous_uRec (hΦ : ∀ c, IsFlow (Φ c)) (d : ℕ → ι) (j : ℕ) :
    Continuous fun q : E × (ℕ → ℝ) => uRec Φ d q.2 q.1 j := by
  induction j with
  | zero => exact continuous_fst
  | succ j ih =>
    exact ((hΦ (d j)).smooth.continuous).comp
      (((continuous_apply j).comp continuous_snd).neg.prodMk ih)

/-- **Local reconstruction.** Near a chain that satisfies the first `j` crossing conditions,
the `j`-th point of every nearby chain that also satisfies them is a `C¹` function of its
end point `w` alone. -/
theorem reconstruct [CompleteSpace E] (hΦ : ∀ c, IsFlow (Φ c)) (d : ℕ → ι) {w₀ : E}
    {t₀ : ℕ → ℝ} : ∀ j, ChainCond Φ n a j d t₀ w₀ →
      ∃ R : E → E, R w₀ = uRec Φ d t₀ w₀ j ∧ ContDiffAt ℝ 1 R w₀ ∧
        ∀ᶠ q in 𝓝 (w₀, t₀), ChainCond Φ n a j d q.2 q.1 → uRec Φ d q.2 q.1 j = R q.1 := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨id, rfl, contDiffAt_id, Eventually.of_forall fun _ _ => rfl⟩
  | succ j ih =>
    intro hc
    obtain ⟨R, hR0, hRc, hRev⟩ := ih fun i hi => hc i (by omega)
    obtain ⟨hhit, htr⟩ := hc j (by omega)
    obtain ⟨τ, hτ0, hτc, hτev⟩ := (hΦ (d j)).backward_hit (n (d (j + 1)) (d j))
      (a (d (j + 1)) (d j)) (x₀ := uRec Φ d t₀ w₀ j) (t₀ := t₀ j) hhit htr
    refine ⟨fun w => Φ (d j) (-τ (R w), R w), ?_, ?_, ?_⟩
    · simp [uRec, hR0, hτ0]
    · have hτR : ContDiffAt ℝ 1 (fun w => τ (R w)) w₀ := by
        refine ContDiffAt.comp w₀ ?_ hRc
        rw [hR0]; exact hτc
      exact (hΦ (d j)).smooth.contDiffAt.comp w₀ (hτR.neg.prodMk hRc)
    · -- pull the implicit-function neighbourhood back along `q ↦ (u_j(q), t_j)`
      have hmap : Tendsto (fun q : E × (ℕ → ℝ) => (uRec Φ d q.2 q.1 j, q.2 j))
          (𝓝 (w₀, t₀)) (𝓝 (uRec Φ d t₀ w₀ j, t₀ j)) :=
        ((continuous_uRec hΦ d j).prodMk ((continuous_apply j).comp continuous_snd)).tendsto
          (w₀, t₀)
      filter_upwards [hRev, hmap.eventually hτev] with q hq hτq hcq
      have hj : uRec Φ d q.2 q.1 j = R q.1 := hq fun i hi => hcq i (by omega)
      have hface := (hcq j (by omega)).1
      have ht : τ (uRec Φ d q.2 q.1 j) = q.2 j := hτq.1 hface
      show Φ (d j) (-q.2 j, uRec Φ d q.2 q.1 j) = Φ (d j) (-τ (R q.1), R q.1)
      rw [← ht, hj]

end Chains

section Cover

variable [MeasurableSpace E] (μ : Measure E)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- If every point of `P` has an open neighbourhood whose points in `P` map into a null set,
then `F '' P` is null (second countability gives a countable subcover). -/
theorem null_of_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (P : Set X) (F : X → E)
    (h : ∀ q ∈ P, ∃ W : Set X, IsOpen W ∧ q ∈ W ∧ ∃ N : Set E, μ N = 0 ∧
      ∀ q' ∈ P ∩ W, F q' ∈ N) : μ (F '' P) = 0 := by
  choose! W hWo hqW N hN hFN using h
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : P => W q) (fun q => hWo q q.2)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff (hTc)).2 fun q _ => hN q q.2)
  rintro _ ⟨q', hq', rfl⟩
  have : q' ∈ ⋃ q : P, W q := mem_iUnion.2 ⟨⟨q', hq'⟩, hqW q' hq'⟩
  rw [← hT] at this
  obtain ⟨q, hqT, hq⟩ := mem_iUnion₂.1 this
  exact mem_iUnion₂.2 ⟨q, hqT, hFN q q.2 q' ⟨hq', hq⟩⟩

end Cover

section Exceptional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A direction `ν` outside a subspace `S` of codimension two and a functional `ℓ` with
`ℓ(S) = 0`, `ℓ ν = 1`; `S ⊔ ℝν` is still proper. -/
theorem exists_slice (S : Submodule ℝ E) (hS : finrank ℝ S + 2 ≤ finrank ℝ E) :
    ∃ (ν : E) (ℓ : E →L[ℝ] ℝ) (T : Submodule ℝ E), ℓ ν = 1 ∧ (∀ s ∈ S, ℓ s = 0) ∧
      T ≠ ⊤ ∧ S ≤ T ∧ ν ∈ T := by
  have hlt : S < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have : finrank ℝ S = finrank ℝ E := by rw [h, finrank_top]
    omega
  obtain ⟨ν, -, hν⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨f, hfν, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hν inferInstance
  set g : E →ₗ[ℝ] ℝ := (f ν)⁻¹ • f
  refine ⟨ν, LinearMap.toContinuousLinearMap g, S ⊔ Submodule.span ℝ {ν}, by simp [g, hfν],
    fun s hs => ?_, fun h => ?_, le_sup_left,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self ν)⟩
  · have : f s ∈ S.map f := Submodule.mem_map_of_mem hs
    rw [hfS, Submodule.mem_bot] at this
    simp [g, this]
  · have h1 : finrank ℝ (S ⊔ Submodule.span ℝ {ν} : Submodule ℝ E) ≤
        finrank ℝ S + finrank ℝ (Submodule.span ℝ {ν}) :=
      Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span ℝ {ν})
    have h2 : finrank ℝ (Submodule.span ℝ {ν}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({ν} : Set E)
    have : finrank ℝ (S ⊔ Submodule.span ℝ {ν} : Submodule ℝ E) = finrank ℝ E := by
      rw [h, finrank_top]
    omega

variable {ι : Type*} {Φ : ι → ℝ × E → E} {n : ι → ι → E →L[ℝ] ℝ} {a : ι → ι → ℝ}

/-- The bad chains of one shape: end points `w ∈ p + S` and crossing conditions. -/
def badChains (Φ : ι → ℝ × E → E) (n : ι → ι → E →L[ℝ] ℝ) (a : ι → ι → ℝ) (k : ℕ)
    (d : ℕ → ι) (p : E) (S : Submodule ℝ E) : Set (E × (ℕ → ℝ)) :=
  {q | (∃ s ∈ S, q.1 = p + s) ∧ ChainCond Φ n a k d q.2 q.1}

theorem chain_local (hΦ : ∀ c, IsFlow (Φ c)) (k : ℕ) (d : ℕ → ι) (p : E)
    (S : Submodule ℝ E) {ν : E} {ℓ : E →L[ℝ] ℝ} {T : Submodule ℝ E} (hℓν : ℓ ν = 1)
    (hℓS : ∀ s ∈ S, ℓ s = 0) (hT : T ≠ ⊤) (hST : S ≤ T) (hνT : ν ∈ T)
    {q : E × (ℕ → ℝ)} (hq : q ∈ badChains Φ n a k d p S) :
    ∃ W : Set (E × (ℕ → ℝ)), IsOpen W ∧ q ∈ W ∧ ∃ N : Set E, μ N = 0 ∧
      ∀ q' ∈ badChains Φ n a k d p S ∩ W, uRec Φ d q'.2 q'.1 (k + 1) ∈ N := by
  obtain ⟨R, -, hRc, hRev⟩ := reconstruct n a hΦ d k hq.2
  have hdiff : ∀ᶠ w in 𝓝 q.1, DifferentiableAt ℝ R w :=
    (hRc.eventually (by simp)).mono fun w hw => hw.differentiableAt one_ne_zero
  obtain ⟨V, hVsub, hVo, hqV⟩ := mem_nhds_iff.1 hdiff
  obtain ⟨W₁, hW₁sub, hW₁o, hqW₁⟩ := mem_nhds_iff.1 hRev
  refine ⟨W₁ ∩ Prod.fst ⁻¹' V, hW₁o.inter (hVo.preimage continuous_fst), ⟨hqW₁, hqV⟩, ?_⟩
  set Ψ : E → E := fun x => Φ (d k) (-ℓ (x - p), R (x - ℓ (x - p) • ν))
  set A : Set E := {x | x - p ∈ T ∧ x - ℓ (x - p) • ν ∈ V}
  have hA : μ A = 0 := by
    refine measure_mono_null (fun x hx => ?_) (show μ ((fun x => x + -p) ⁻¹' (T : Set E)) = 0 by
      rw [measure_preimage_add_right]; exact Measure.addHaar_submodule μ T hT)
    simpa [sub_eq_add_neg] using hx.1
  have hΨ : DifferentiableOn ℝ Ψ A := fun x hx => by
    have hw : DifferentiableAt ℝ (fun x => x - ℓ (x - p) • ν) x :=
      differentiableAt_id.sub ((ℓ.differentiableAt.comp x
        (differentiableAt_id.sub_const p)).smul_const ν)
    have hR : DifferentiableAt ℝ (fun x => R (x - ℓ (x - p) • ν)) x :=
      (hVsub hx.2).comp x hw
    have ht : DifferentiableAt ℝ (fun x => -ℓ (x - p)) x :=
      (ℓ.differentiableAt.comp x (differentiableAt_id.sub_const p)).neg
    exact ((((hΦ (d k)).smooth.differentiable one_ne_zero) _).comp x
      (ht.prodMk hR)).differentiableWithinAt
  refine ⟨Ψ '' A, addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hΨ hA, ?_⟩
  rintro ⟨w, t⟩ ⟨⟨⟨s₁, hs₁, hw⟩, hc⟩, hW₁, hV⟩
  simp only at hw hc hV
  have hℓ : ℓ (w + t k • ν - p) = t k := by
    rw [hw, show p + s₁ + t k • ν - p = s₁ + t k • ν by abel, map_add, map_smul, hℓS s₁ hs₁,
      hℓν, smul_eq_mul, mul_one, zero_add]
  have hx : w + t k • ν - ℓ (w + t k • ν - p) • ν = w := by rw [hℓ]; abel
  refine ⟨w + t k • ν, ⟨?_, by rw [hx]; exact hV⟩, ?_⟩
  · rw [hw, show p + s₁ + t k • ν - p = s₁ + t k • ν by abel]
    exact T.add_mem (hST hs₁) (T.smul_mem _ hνT)
  · simp only [Ψ, hℓ, add_sub_cancel_right]
    rw [show uRec Φ d t w (k + 1) = Φ (d k) (-t k, uRec Φ d t w k) from rfl,
      hW₁sub hW₁ hc]

/-- **Exceptional orbits of one shape.** The initial points of the chains through the cells
`d k, …, d 0` that reach `p + S` in the last cell form a null set. -/
theorem badChains_null (hΦ : ∀ c, IsFlow (Φ c)) (k : ℕ) (d : ℕ → ι) (p : E)
    (S : Submodule ℝ E) (hS : finrank ℝ S + 2 ≤ finrank ℝ E) :
    μ ((fun q : E × (ℕ → ℝ) => uRec Φ d q.2 q.1 (k + 1)) '' badChains Φ n a k d p S) = 0 := by
  obtain ⟨ν, ℓ, T, hℓν, hℓS, hT, hST, hνT⟩ := exists_slice S hS
  exact null_of_local μ _ _ fun q hq =>
    chain_local μ hΦ k d p S hℓν hℓS hT hST hνT hq

/-- Initial points of piecewise orbits that reach an exceptional point: after `k`
transversal crossings `yᵢ₊₁ = Φ_{cᵢ}(sᵢ, yᵢ)` on the faces `n_{cᵢ cᵢ₊₁} = a_{cᵢ cᵢ₊₁}`,
the last cell flow reaches one of the exceptional subspaces `bp (c k) m + bS (c k) m`. -/
def exceptionalSet (Φ : ι → ℝ × E → E) (n : ι → ι → E →L[ℝ] ℝ) (a : ι → ι → ℝ)
    (bp : ι → ℕ → E) (bS : ι → ℕ → Submodule ℝ E) : Set E :=
  {z | ∃ (k : ℕ) (c : ℕ → ι) (y : ℕ → E) (s : ℕ → ℝ) (σ : ℝ) (m : ℕ), y 0 = z ∧
    (∀ i < k, y (i + 1) = Φ (c i) (s i, y i) ∧
      n (c i) (c (i + 1)) (y (i + 1)) = a (c i) (c (i + 1)) ∧
      n (c i) (c (i + 1)) (flowField (Φ (c (i + 1))) (y (i + 1))) ≠ 0) ∧
    ∃ b ∈ bS (c k) m, Φ (c k) (σ, y k) = bp (c k) m + b}

/-- **The exceptional orbits form a null set.** With countably many cells, global `C¹` cell
flows and exceptional subspaces of codimension at least two, almost every initial point has
a piecewise orbit that meets no exceptional point after finitely many transversal
crossings. -/
theorem exceptional_null [Countable ι] (hΦ : ∀ c, IsFlow (Φ c)) (bp : ι → ℕ → E)
    (bS : ι → ℕ → Submodule ℝ E) (hS : ∀ c m, finrank ℝ (bS c m) + 2 ≤ finrank ℝ E) :
    μ (exceptionalSet Φ n a bp bS) = 0 := by
  -- the cells in reverse order, from the last one back to the first
  let dOf : (k : ℕ) → (Fin (k + 1) → ι) → ℕ → ι := fun k e j => e ⟨k - j, by omega⟩
  refine measure_mono_null ?_ (measure_iUnion_null fun k => measure_iUnion_null
    fun (e : Fin (k + 1) → ι) => measure_iUnion_null fun m =>
      badChains_null μ (n := n) (a := a) hΦ k (dOf k e) (bp (e (Fin.last k)) m)
        (bS (e (Fin.last k)) m) (hS _ _))
  rintro z ⟨k, c, y, s, σ, m, hy0, hch, b, hb, hend⟩
  set e : Fin (k + 1) → ι := fun i => c i
  have hd : ∀ j, dOf k e j = c (k - j) := fun j => rfl
  set t : ℕ → ℝ := fun j => if j = 0 then σ else s (k - j)
  set w := Φ (c k) (σ, y k)
  -- the backward chain retraces the forward one
  have hu : ∀ j, 1 ≤ j → j ≤ k + 1 → uRec Φ (dOf k e) t w j = y (k + 1 - j) := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [uRec, t, w, hd, (hΦ (c k)).inv]
      · have ih' := ih hj (by omega)
        have hstep := (hch (k - j) (by omega)).1
        rw [show k - j + 1 = k + 1 - j by omega] at hstep
        show Φ (dOf k e j) (-t j, uRec Φ (dOf k e) t w j) = y (k + 1 - (j + 1))
        rw [ih', hd, hstep, show t j = s (k - j) by simp [t, hj.ne'], (hΦ _).inv]
        congr 1
        omega
  refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨m, ⟨(w, t), ⟨⟨b, hb, ?_⟩, ?_⟩, ?_⟩⟩⟩⟩
  · simpa [e] using hend
  · intro j hj
    have h := hch (k - j - 1) (by omega)
    rw [show k - j - 1 + 1 = k - j by omega] at h
    rw [hu (j + 1) (by omega) (by omega), show k + 1 - (j + 1) = k - j by omega, hd, hd,
      show k - (j + 1) = k - j - 1 by omega]
    exact ⟨h.2.1, h.2.2⟩
  · simp only
    rw [hu (k + 1) (by omega) le_rfl, Nat.sub_self, hy0]

end Exceptional

end Geomnum
