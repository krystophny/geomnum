import Mathlib

/-!
# Nextcloud 5--8: exact boundary consumers

This scratch packet formalizes only the small, non-circular algebraic pieces
that are not already present in the repository's selector boundary:

* a derivation-compatible Krylov orbit cannot create a larger orbit;
* a strong-principal transport relation is monotone for Stafford goodness;
* a Stafford certificate for a smaller annihilator forces the translated term
  out of any proper right ideal containing that annihilator.

The Ore recurrence and all-degree corrected-pivot formulas in `5.md`/`7.md`
are intentionally not asserted here: their faithful coefficient-algebra
interfaces are not yet available in Lean.
-/

namespace Stafford.Nextcloud58

/-! ## The orbit monotonicity lemma from 6.md -/

section Orbit

variable {R M : Type*} [Ring R] [AddCommGroup M]
  [Module Rᵐᵒᵖ M]

def orbitSubmodule (Delta : M → M) (v : M) : Submodule Rᵐᵒᵖ M :=
  Submodule.span Rᵐᵒᵖ (Set.range (fun n : ℕ => (Delta^[n]) v))

theorem orbit_stable
    (delta : R → R) (Delta : M → M)
    (hDelta_zero : Delta 0 = 0)
    (hDelta_add : ∀ x y, Delta (x + y) = Delta x + Delta y)
    (hLeibniz : ∀ (a : Rᵐᵒᵖ) (z : M),
      Delta (a • z) = a • Delta z + MulOpposite.op (delta a.unop) • z)
    (v : M) (z : M) (hz : z ∈ orbitSubmodule (R := R) Delta v) :
    Delta z ∈ orbitSubmodule (R := R) Delta v := by
  refine Submodule.span_induction (p := fun z _ =>
    Delta z ∈ orbitSubmodule (R := R) Delta v) ?_ ?_ ?_ ?_ hz
  · rintro y ⟨n, rfl⟩
    apply Submodule.subset_span
    refine ⟨n + 1, ?_⟩
    simpa [Nat.succ_eq_add_one] using
      (Function.iterate_succ_apply' Delta n v)
  · simpa [hDelta_zero] using (orbitSubmodule (R := R) Delta v).zero_mem
  · intro x y _ _ hx hy
    rw [hDelta_add]
    exact (orbitSubmodule (R := R) Delta v).add_mem hx hy
  · intro a z hzmem hzDelta
    rw [hLeibniz]
    exact (orbitSubmodule (R := R) Delta v).add_mem
      ((orbitSubmodule (R := R) Delta v).smul_mem a hzDelta)
      ((orbitSubmodule (R := R) Delta v).smul_mem
        (MulOpposite.op (delta a.unop)) hzmem)

theorem orbit_no_creation
    (delta : R → R) (Delta : M → M)
    (hDelta_zero : Delta 0 = 0)
    (hDelta_add : ∀ x y, Delta (x + y) = Delta x + Delta y)
    (hLeibniz : ∀ (a : Rᵐᵒᵖ) (z : M),
      Delta (a • z) = a • Delta z + MulOpposite.op (delta a.unop) • z)
    (v w : M) (hw : w ∈ orbitSubmodule (R := R) Delta v) :
    orbitSubmodule (R := R) Delta w ≤ orbitSubmodule (R := R) Delta v := by
  have hstable : ∀ z, z ∈ orbitSubmodule (R := R) Delta v →
      Delta z ∈ orbitSubmodule (R := R) Delta v := fun z hz =>
    orbit_stable delta Delta hDelta_zero hDelta_add hLeibniz v z hz
  have hiter : ∀ n : ℕ, (Delta^[n]) w ∈ orbitSubmodule (R := R) Delta v := by
    intro n
    induction n with
    | zero => simpa using hw
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hstable _ ih
  refine Submodule.span_le.2 ?_
  rintro z ⟨n, rfl⟩
  exact hiter n

end Orbit

/-! ## The strong-principal consumer from 6.md -/

theorem principal_transport_monotone
    {A : Type*} [Ring A] (d F F' P C R S : A)
    (htransport : F' * d = F * d * P + d * C)
    (hgood : d * R + F' * d * S = 1) :
    ∃ R' S' : A, d * R' + F * d * S' = 1 := by
  refine ⟨R + C * S, P * S, ?_⟩
  rw [htransport] at hgood
  calc
    d * (R + C * S) + F * d * (P * S) =
        d * R + (F * d * P + d * C) * S := by
          noncomm_ring
    _ = 1 := hgood

/-! ## The right-ideal escape lemma from 8.md -/

theorem translated_term_escapes_proper_rightIdeal
    {A : Type*} [Ring A] (K : Submodule Aᵐᵒᵖ A)
    (h : A) (hproper : K ≠ ⊤) (hmem : h ∈ K)
    (G R S : A) (hcert : h * R + G * h * S = 1) :
    G * h ∉ K := by
  intro hGh
  have hhr : h * R ∈ K := by
    simpa [op_smul_eq_mul] using K.smul_mem (MulOpposite.op R) hmem
  have hghs : G * h * S ∈ K := by
    simpa [op_smul_eq_mul] using K.smul_mem (MulOpposite.op S) hGh
  have hone : (1 : A) ∈ K := by
    rw [← hcert]
    exact K.add_mem hhr hghs
  apply hproper
  refine eq_top_iff.2 ?_
  intro x _
  simpa [op_smul_eq_mul] using K.smul_mem (MulOpposite.op x) hone

end Stafford.Nextcloud58

#print axioms Stafford.Nextcloud58.orbit_stable
#print axioms Stafford.Nextcloud58.orbit_no_creation
#print axioms Stafford.Nextcloud58.principal_transport_monotone
#print axioms Stafford.Nextcloud58.translated_term_escapes_proper_rightIdeal
