/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Flows.ActionVariable

/-!
# The action variable is an adiabatic invariant

`Modulated ε c x x' s`: a motion `x` in `((q, p), (a, b))` with energy `H`, frozen fast motion and slow
`a`, `b`, up to errors with the constant `c`,

  `|ẋ - (∂_p H, -∂_q H, 0, 0)| ≤ c ε`,  `|dH(ẋ)| ≤ c ε²`,
  `|ȧ - ε (∂_b H + u̇)/w| ≤ c ε²`,  `|ḃ + ε (∂_a H + v̇)/w| ≤ c ε²`,

where `u̇ = du(frozen H)`, `v̇ = dv(frozen H)` are derivatives along the frozen motion and `w` is
constant along it. For `u = v = 0`, `w = 1` these are Hamilton's equations with `ε {a, b} = 1`.

Let the frozen orbits in `W` be closed with a `C¹` period (`PeriodicFlow`), and let `K ⊆ W` be compact.

* `action_adiabatic`: `|J(x t) - J(x 0)| ≤ C ε (1 + ε t)` while `x` stays in `K`, so
  `|J(x t) - J(x 0)| ≤ C (1 + τ) ε` for `0 ≤ t ≤ τ/ε`. `C` does not depend on `ε ∈ [0, 1]`, `t` and `x`.
* `action_adiabatic_steps`: for points `z n` that follow such motions over the time `h` with an error
  of at most `r` per step, `|J(z n) - J(z 0)| ≤ C ε + C n (ε² h + r)`.

Proof by one averaging step. `J̇ = ε dK(frozen H) + O(ε²)` with an explicit `C¹` function `K`, because
the mean of `J̇/ε` over a frozen orbit is `-(I_a I_b - I_b I_a)/(w T) = 0` with `I_a = ∮ ∂_a H dt`,
`I_b = ∮ ∂_b H dt`. So `J - ε K` changes by `O(ε²)` per unit of time.
-/

open Set Filter Topology

namespace Geomnum.FastSlow

variable {H u v w : FastSlow → ℝ} {W K : Set FastSlow} {φ : FastSlow → ℝ → FastSlow}
  {T : FastSlow → ℝ}

/-- One time of a motion with slowly varying `(a, b)`: point `x`, velocity `x'`. -/
structure Modulated (H u v w : FastSlow → ℝ) (ε c : ℝ) (x x' : FastSlow) : Prop where
  fast : ‖x' - frozen H x‖ ≤ c * ε
  energy : |fderiv ℝ H x x'| ≤ c * ε ^ 2
  slow_a : |x'.2.1 - ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x)| ≤ c * ε ^ 2
  slow_b : |x'.2.2 + ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x)| ≤ c * ε ^ 2

/-- The function `K` of the averaging step. -/
noncomputable def adiabaticCorrector (φ : FastSlow → ℝ → FastSlow) (T H u v w : FastSlow → ℝ)
    (x : FastSlow) : ℝ :=
  -((PeriodicFlow.orbitInt φ T (da H) x * (PeriodicFlow.corrector φ T (db H) x + u x) -
    PeriodicFlow.orbitInt φ T (db H) x * (PeriodicFlow.corrector φ T (da H) x + v x)) / w x)

theorem deriv_quotient {A B X Y U V w : ℝ → ℝ} {A' B' X' Y' U' V' w' : ℝ} (h0 : w 0 ≠ 0)
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) (hX : HasDerivAt X X' 0)
    (hY : HasDerivAt Y Y' 0) (hU : HasDerivAt U U' 0) (hV : HasDerivAt V V' 0)
    (hw : HasDerivAt w w' 0) (hA0 : A' = 0) (hB0 : B' = 0) (hw0 : w' = 0) :
    HasDerivAt (fun t => -((A t * (X t + U t) - B t * (Y t + V t)) / w t))
      (-((A 0 * (X' + U') - B 0 * (Y' + V')) / w 0)) 0 := by
  refine HasDerivAt.congr_deriv (HasDerivAt.neg (HasDerivAt.div (HasDerivAt.sub
    (HasDerivAt.mul hA (HasDerivAt.add hX hU)) (HasDerivAt.mul hB (HasDerivAt.add hY hV)))
    hw h0)) ?_
  subst hA0 hB0 hw0
  field_simp
  ring

section

variable (P : PeriodicFlow (frozen H) W φ T) (hH : ContDiffOn ℝ 2 H W)
  (hu : ContDiffOn ℝ 1 u W) (hv : ContDiffOn ℝ 1 v W) (hw : ContDiffOn ℝ 1 w W)
  (hw0 : ∀ x ∈ W, w x ≠ 0)
include P hH hu hv hw hw0

theorem contDiffOn_adiabaticCorrector :
    ContDiffOn ℝ 1 (adiabaticCorrector φ T H u v w) W := by
  have ha := contDiffOn_partial P.isOpen hH ((0, 0), (1, 0))
  have hb := contDiffOn_partial P.isOpen hH ((0, 0), (0, 1))
  exact ((((P.contDiffOn_orbitInt ha).mul ((P.contDiffOn_corrector hb).add hu)).sub
    ((P.contDiffOn_orbitInt hb).mul ((P.contDiffOn_corrector ha).add hv))).div hw hw0).neg

theorem fderiv_adiabaticCorrector (hwf : ∀ x ∈ W, fderiv ℝ w x (frozen H x) = 0) {x : FastSlow}
    (hx : x ∈ W) : fderiv ℝ (adiabaticCorrector φ T H u v w) x (frozen H x) =
      -((PeriodicFlow.orbitInt φ T (da H) x * (db H x + fderiv ℝ u x (frozen H x)) -
        PeriodicFlow.orbitInt φ T (db H) x * (da H x + fderiv ℝ v x (frozen H x))) / w x) := by
  have ha := contDiffOn_partial P.isOpen hH ((0, 0), (1, 0))
  have hb := contDiffOn_partial P.isOpen hH ((0, 0), (0, 1))
  have d : ∀ {F : FastSlow → ℝ}, ContDiffOn ℝ 1 F W → HasDerivAt (fun t => F (φ x t))
      (fderiv ℝ F x (frozen H x)) 0 := fun hF => by
    have h1 := ((hF.contDiffAt (P.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    rw [← P.zero x hx] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (P.deriv x hx 0)
    rwa [P.zero x hx] at h2
  have k := deriv_quotient (by simpa [P.zero x hx] using hw0 x hx) (d (P.contDiffOn_orbitInt ha))
    (d (P.contDiffOn_orbitInt hb)) (d (P.contDiffOn_corrector hb)) (d (P.contDiffOn_corrector ha))
    (d hu) (d hv) (d hw) (P.fderiv_orbitInt_field ha hx) (P.fderiv_orbitInt_field hb hx) (hwf x hx)
  rw [P.fderiv_field (contDiffOn_adiabaticCorrector P hH hu hv hw hw0) hx k,
    P.fderiv_corrector_field ha hx, P.fderiv_corrector_field hb hx, P.zero x hx]
  have hT := (P.pos x hx).ne'
  have := hw0 x hx
  change -((PeriodicFlow.orbitInt φ T (da H) x *
    (db H x - (T x)⁻¹ * PeriodicFlow.orbitInt φ T (db H) x + _) -
    PeriodicFlow.orbitInt φ T (db H) x *
    (da H x - (T x)⁻¹ * PeriodicFlow.orbitInt φ T (da H) x + _)) / w x) = _
  ring

/-- The averaging step at one point. -/
theorem action_step_bound (hwf : ∀ x ∈ W, fderiv ℝ w x (frozen H x) = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (c : ℝ) : ∃ C ≥ 0, ∀ x ∈ K, |adiabaticCorrector φ T H u v w x| ≤ C ∧
      ∀ ε, 0 ≤ ε → ∀ x', Modulated H u v w ε c x x' →
        |fderiv ℝ (action φ T H) x x' - ε * fderiv ℝ (adiabaticCorrector φ T H u v w) x x'| ≤
          C * ε ^ 2 := by
  have ha := P.contDiffOn_orbitInt (contDiffOn_partial P.isOpen hH ((0, 0), (1, 0)))
  have hb := P.contDiffOn_orbitInt (contDiffOn_partial P.isOpen hH ((0, 0), (0, 1)))
  have hc := contDiffOn_adiabaticCorrector P hH hu hv hw hw0
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKW)
  obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn
    ((hc.continuousOn_fderiv_of_isOpen P.isOpen le_rfl).mono hKW)
  obtain ⟨C₃, h3⟩ := hK.exists_bound_of_continuousOn (P.period.continuousOn.mono hKW)
  obtain ⟨C₄, h4⟩ := hK.exists_bound_of_continuousOn (ha.continuousOn.mono hKW)
  obtain ⟨C₅, h5⟩ := hK.exists_bound_of_continuousOn (hb.continuousOn.mono hKW)
  refine ⟨max C₁ 0 + (|C₂| + |C₃| + |C₄| + |C₅|) * |c|, by positivity, fun x hx =>
    ⟨(h1 x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))),
      fun ε hε x' hx' => ?_⟩⟩
  have hxW := hKW hx
  set A := PeriodicFlow.orbitInt φ T (da H) x
  set B := PeriodicFlow.orbitInt φ T (db H) x
  set D := fderiv ℝ (adiabaticCorrector φ T H u v w) x
  have e : fderiv ℝ (action φ T H) x x' - ε * D x' = T x * fderiv ℝ H x x' -
      A * (x'.2.1 - ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x)) -
      B * (x'.2.2 + ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x)) -
      ε * D (x' - frozen H x) := by
    rw [fderiv_action P hH hxW, map_sub,
      fderiv_adiabaticCorrector P hH hu hv hw hw0 hwf hxW]
    ring
  have b1 : |T x * fderiv ℝ H x x'| ≤ |C₃| * (|c| * ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul ((h3 x hx).trans (le_abs_self _)) (hx'.energy.trans (by
      gcongr; exact le_abs_self c)) (abs_nonneg _) (abs_nonneg _)
  have b2 : |A * (x'.2.1 - ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x))| ≤
      |C₄| * (|c| * ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul ((h4 x hx).trans (le_abs_self _)) (hx'.slow_a.trans (by
      gcongr; exact le_abs_self c)) (abs_nonneg _) (abs_nonneg _)
  have b3 : |B * (x'.2.2 + ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x))| ≤
      |C₅| * (|c| * ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul ((h5 x hx).trans (le_abs_self _)) (hx'.slow_b.trans (by
      gcongr; exact le_abs_self c)) (abs_nonneg _) (abs_nonneg _)
  have b4 : |ε * D (x' - frozen H x)| ≤ ε * (|C₂| * (|c| * ε)) := by
    rw [abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans ?_) hε
    exact mul_le_mul ((h2 x hx).trans (le_abs_self _)) (hx'.fast.trans (by
      gcongr; exact le_abs_self c)) (norm_nonneg _) (abs_nonneg _)
  rw [e]
  have t := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add b1 b2)) b3)) b4)
  refine t.trans ?_
  have : 0 ≤ max C₁ 0 * ε ^ 2 := by positivity
  nlinarith

/-- **Adiabatic invariance along steps.** -/
theorem action_adiabatic_steps (hwf : ∀ x ∈ W, fderiv ℝ w x (frozen H x) = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (c : ℝ) : ∃ C ≥ 0, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ h ≥ 0, ∀ r, ∀ (N : ℕ) (z : ℕ → FastSlow),
      (∀ n ≤ N, z n ∈ K) →
      (∀ n < N, ∃ x x' : ℝ → FastSlow, x 0 = z n ∧ ‖x h - z (n + 1)‖ ≤ r ∧ ∀ t ∈ Icc 0 h, x t ∈ K ∧
        HasDerivWithinAt x (x' t) (Icc 0 h) t ∧ Modulated H u v w ε c (x t) (x' t)) →
      ∀ n ≤ N, |action φ T H (z n) - action φ T H (z 0)| ≤ C * ε + C * n * (ε ^ 2 * h + r) := by
  obtain ⟨C, hC, hb⟩ := action_step_bound P hH hu hv hw hw0 hwf hK hKW c
  have hJ := contDiffOn_action P hH
  have hKc := contDiffOn_adiabaticCorrector P hH hu hv hw hw0
  obtain ⟨L₁, hL₁⟩ := ((locallyLipschitzOn_of_contDiffOn P.isOpen hJ).mono
    hKW).exists_lipschitzOnWith_of_compact hK
  obtain ⟨L₂, hL₂⟩ := ((locallyLipschitzOn_of_contDiffOn P.isOpen hKc).mono
    hKW).exists_lipschitzOnWith_of_compact hK
  refine ⟨2 * C + L₁ + L₂, by positivity, fun ε hε h hh r N z hzK hz => ?_⟩
  set F : FastSlow → ℝ := fun x => action φ T H x - ε * adiabaticCorrector φ T H u v w x with hF
  have hstep : ∀ n < N, |F (z (n + 1)) - F (z n)| ≤ C * ε ^ 2 * h + (L₁ + L₂) * r := by
    intro n hn
    obtain ⟨x, x', h0, hr, hx⟩ := hz n hn
    have hmem0 : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.2 hh
    have hmemh : h ∈ Icc (0 : ℝ) h := right_mem_Icc.2 hh
    have hd : ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => F (x t))
        (fderiv ℝ (action φ T H) (x t) (x' t) -
          ε * fderiv ℝ (adiabaticCorrector φ T H u v w) (x t) (x' t)) (Icc 0 h) t := fun t ht => by
      have hxW := P.isOpen.mem_nhds (hKW (hx t ht).1)
      exact HasDerivWithinAt.sub (((hJ.contDiffAt hxW).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2.1)
        ((((hKc.contDiffAt hxW).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2.1).const_mul ε)
    have h1 := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun t ht => (hb _ (hx t ht).1).2 ε hε.1 _ (hx t ht).2.2) hmem0 hmemh
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh, h0] at h1
    have h2 := hL₁.dist_le_mul _ (hzK (n + 1) hn) _ (hx h hmemh).1
    have h3 := hL₂.dist_le_mul _ (hzK (n + 1) hn) _ (hx h hmemh).1
    rw [Real.dist_eq, dist_comm, dist_eq_norm] at h2 h3
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hr L₁.2)
    have h3' := h3.trans (mul_le_mul_of_nonneg_left hr L₂.2)
    have h4 : |F (z (n + 1)) - F (x h)| ≤ (L₁ + L₂) * r := by
      have e : F (z (n + 1)) - F (x h) = (action φ T H (z (n + 1)) - action φ T H (x h)) -
          ε * (adiabaticCorrector φ T H u v w (z (n + 1)) -
            adiabaticCorrector φ T H u v w (x h)) := by simp only [hF]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hε.1, add_mul]
      exact add_le_add h2' ((mul_le_of_le_one_left (abs_nonneg _) hε.2).trans h3')
    calc _ ≤ |F (z (n + 1)) - F (x h)| + |F (x h) - F (z n)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  intro n hn
  have key : ∀ n ≤ N, |F (z n) - F (z 0)| ≤ n * (C * ε ^ 2 * h + (L₁ + L₂) * r) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have := abs_sub_le (F (z (n + 1))) (F (z n)) (F (z 0))
      push_cast
      linarith [ih (by omega), hstep n (by omega)]
  have k1 := (hb _ (hzK n hn)).1
  have k2 := (hb _ (hzK 0 (Nat.zero_le _))).1
  have e : action φ T H (z n) - action φ T H (z 0) = (F (z n) - F (z 0)) +
      ε * (adiabaticCorrector φ T H u v w (z n) - adiabaticCorrector φ T H u v w (z 0)) := by
    simp only [hF]; ring
  have k3 : |ε * (adiabaticCorrector φ T H u v w (z n) - adiabaticCorrector φ T H u v w (z 0))| ≤
      ε * (2 * C) := by
    rw [abs_mul, abs_of_nonneg hε.1]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hε.1
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (key n hn) k3).trans ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : 0 ≤ ((L₁ : ℝ) + L₂) * ε := mul_nonneg (by positivity) hε.1
    push_cast; nlinarith
  obtain ⟨x, x', -, hr, -⟩ := hz 0 (hpos.trans_le hn)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have i1 : 0 ≤ ((L₁ : ℝ) + L₂) * ε := mul_nonneg (by positivity) hε.1
  have i2 : 0 ≤ (n : ℝ) * ((C + L₁ + L₂) * (ε ^ 2 * h)) := by positivity
  have i3 : 0 ≤ (n : ℝ) * (2 * C * r) := by positivity
  linarith

/-- **Adiabatic invariance of the action.** -/
theorem action_adiabatic (hwf : ∀ x ∈ W, fderiv ℝ w x (frozen H x) = 0) (hK : IsCompact K)
    (hKW : K ⊆ W) (c : ℝ) : ∃ C ≥ 0, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ (L : ℝ) (x x' : ℝ → FastSlow),
      (∀ t ∈ Icc 0 L, x t ∈ K ∧ HasDerivWithinAt x (x' t) (Icc 0 L) t ∧
        Modulated H u v w ε c (x t) (x' t)) →
      ∀ t ∈ Icc 0 L, |action φ T H (x t) - action φ T H (x 0)| ≤ C * ε * (1 + ε * t) := by
  obtain ⟨C, hC, h⟩ := action_adiabatic_steps P hH hu hv hw hw0 hwf hK hKW c
  refine ⟨C, hC, fun ε hε L x x' hx t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht.2
  have := h ε hε t ht.1 0 1 (fun n => if n = 0 then x 0 else x t)
    (fun n _ => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using (hx 0 ⟨le_rfl, ht.1.trans ht.2⟩).1
      · simpa [hn.ne'] using (hx t ht).1)
    (fun n hn => by
      obtain rfl : n = 0 := by omega
      exact ⟨x, x', by simp, by simp, fun s hs => ⟨(hx s (hsub hs)).1,
        (hx s (hsub hs)).2.1.mono hsub, (hx s (hsub hs)).2.2⟩⟩) 1 le_rfl
  simp only [one_ne_zero, ite_false, ite_true, Nat.cast_one] at this
  linarith

end

/-- Equations of motion of the Lagrangian `(ε⁻¹ A(b) + V) ȧ + U ḃ + p q̇ - H` with `w = A'(b)`, the
Euler–Lagrange equations of `p`, `q`, `a` and `b` in this order. -/
structure SlowForm (H U V w : FastSlow → ℝ) (ε : ℝ) (x x' : FastSlow) : Prop where
  eq_p : x'.1.1 + dp V x * x'.2.1 + dp U x * x'.2.2 = dp H x
  eq_q : -x'.1.2 + dq V x * x'.2.1 + dq U x * x'.2.2 = dq H x
  eq_a : -(w x / ε * x'.2.2 + fderiv ℝ V x x') + da V x * x'.2.1 + da U x * x'.2.2 = da H x
  eq_b : w x / ε * x'.2.1 - fderiv ℝ U x x' + db V x * x'.2.1 + db U x * x'.2.2 = db H x

/-- For small `ε` the motions of `SlowForm` satisfy the hypotheses of `action_adiabatic`. -/
theorem modulated_of_slowForm (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hH : ContDiffOn ℝ 1 H W) (hu : ContDiffOn ℝ 1 u W) (hv : ContDiffOn ℝ 1 v W)
    (hw : ContinuousOn w W) (hw0 : ∀ x ∈ W, w x ≠ 0) :
    ∃ c, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ K, ∀ x', SlowForm H u v w ε x x' →
      Modulated H u v w ε c x x' := by
  have hbd : ∀ {F : FastSlow → ℝ}, ContDiffOn ℝ 1 F W → ∀ e : FastSlow,
      ∃ C, ∀ x ∈ K, |fderiv ℝ F x e| ≤ C := fun hF e =>
    hK.exists_bound_of_continuousOn
      (((hF.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).mono hKW)
  have hall : ∀ {F : FastSlow → ℝ}, ContDiffOn ℝ 1 F W → ∃ C ≥ (0 : ℝ), ∀ x ∈ K,
      |dq F x| ≤ C ∧ |dp F x| ≤ C ∧ |da F x| ≤ C ∧ |db F x| ≤ C := fun hF => by
    obtain ⟨C₁, h1⟩ := hbd hF ((1, 0), (0, 0))
    obtain ⟨C₂, h2⟩ := hbd hF ((0, 1), (0, 0))
    obtain ⟨C₃, h3⟩ := hbd hF ((0, 0), (1, 0))
    obtain ⟨C₄, h4⟩ := hbd hF ((0, 0), (0, 1))
    refine ⟨|C₁| + |C₂| + |C₃| + |C₄|, by positivity, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (h1 x hx).trans (by linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄])
    · exact (h2 x hx).trans (by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄])
    · exact (h3 x hx).trans (by linarith [le_abs_self C₃, abs_nonneg C₂, abs_nonneg C₁, abs_nonneg C₄])
    · exact (h4 x hx).trans (by linarith [le_abs_self C₄, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₁])
  obtain ⟨CH, hCH, bH⟩ := hall hH
  obtain ⟨CU, hCU, bU⟩ := hall hu
  obtain ⟨CV, hCV, bV⟩ := hall hv
  obtain ⟨Cw, hCw⟩ := hK.exists_bound_of_continuousOn ((hw.inv₀ hw0).mono hKW)
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + CH + CU + CV + |Cw| := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by have := abs_nonneg Cw; linarith
  have hB0 : 0 < B := by linarith
  have hCw0 := abs_nonneg Cw
  refine ⟨60 * B ^ 6, 1 / (20 * B ^ 3), by positivity, fun ε hε hε0 x hx x' h => ?_⟩
  obtain ⟨Hq, Hp, Ha, Hb⟩ := bH x hx
  obtain ⟨Uq, Up, Ua, Ub⟩ := bU x hx
  obtain ⟨Vq, Vp, Va, Vb⟩ := bV x hx
  have hwx := hw0 x (hKW hx)
  have hwi : |(w x)⁻¹| ≤ B := (hCw x hx).trans (by linarith [le_abs_self Cw])
  obtain ⟨a', ha'⟩ : ∃ a', x'.2.1 = a' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', x'.2.2 = b' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = |a'| + |b'| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hBsq : B ≤ B ^ 2 := by nlinarith
  -- products with the slow velocity
  have pr : ∀ {k l : ℝ}, |k| ≤ B → |l| ≤ B → |k * a' + l * b'| ≤ B * s := fun hk hl => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hs, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  have uB : ∀ {k : ℝ}, |k| ≤ CU → |k| ≤ B := fun h => by linarith
  have vB : ∀ {k : ℝ}, |k| ≤ CV → |k| ≤ B := fun h => by linarith
  have hhB : ∀ {k : ℝ}, |k| ≤ CH → |k| ≤ B := fun h => by linarith
  have e1 : x'.1.1 - dp H x = -(dp v x * a' + dp u x * b') := by linarith [ha' ▸ hb' ▸ h.eq_p]
  have e2 : x'.1.2 + dq H x = dq v x * a' + dq u x * b' := by linarith [ha' ▸ hb' ▸ h.eq_q]
  have b1 : |x'.1.1 - dp H x| ≤ B * s := by rw [e1, abs_neg]; exact pr (vB Vp) (uB Up)
  have b2 : |x'.1.2 + dq H x| ≤ B * s := by rw [e2]; exact pr (vB Vq) (uB Uq)
  have hsB : s ≤ B * s := le_mul_of_one_le_left hs0 hB1
  -- derivative along the difference to the frozen motion
  have hdiff : ∀ F : FastSlow → ℝ, |dq F x| ≤ B → |dp F x| ≤ B → |da F x| ≤ B → |db F x| ≤ B →
      |fderiv ℝ F x x' - fderiv ℝ F x (frozen H x)| ≤ 3 * B ^ 2 * s := fun F f1 f2 f3 f4 => by
    have e : fderiv ℝ F x x' - fderiv ℝ F x (frozen H x) = dq F x * (x'.1.1 - dp H x) +
        dp F x * (x'.1.2 + dq H x) + (da F x * a' + db F x * b') := by
      rw [fderiv_eq, fderiv_eq, ha', hb']; simp [frozen]; ring
    rw [e]
    have t1 := mul_le_mul f1 b1 (abs_nonneg _) hB0.le
    have t2 := mul_le_mul f2 b2 (abs_nonneg _) hB0.le
    have t3 := pr f3 f4
    rw [← abs_mul] at t1 t2
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    nlinarith
  have hfz : ∀ F : FastSlow → ℝ, |dq F x| ≤ B → |dp F x| ≤ B →
      |fderiv ℝ F x (frozen H x)| ≤ 2 * B ^ 2 := fun F f1 f2 => by
    have e : fderiv ℝ F x (frozen H x) = dq F x * dp H x - dp F x * dq H x := by
      rw [fderiv_eq]; simp [frozen]; ring
    rw [e]
    have t1 := mul_le_mul f1 (hhB Hp) (abs_nonneg _) hB0.le
    have t2 := mul_le_mul f2 (hhB Hq) (abs_nonneg _) hB0.le
    rw [← abs_mul] at t1 t2
    exact (abs_sub _ _).trans (by linarith)
  -- slow velocity
  have sa : a' - ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x) = ε * (w x)⁻¹ *
      ((fderiv ℝ u x x' - fderiv ℝ u x (frozen H x)) - (db v x * a' + db u x * b')) := by
    have := h.eq_b
    rw [ha', hb'] at this
    field_simp at this ⊢
    linarith
  have sb : b' + ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x) = ε * (w x)⁻¹ *
      ((da v x * a' + da u x * b') - (fderiv ℝ v x x' - fderiv ℝ v x (frozen H x))) := by
    have := h.eq_a
    rw [ha', hb'] at this
    field_simp at this ⊢
    linarith
  have hεB : ∀ {R : ℝ}, |R| ≤ 4 * B ^ 2 * s → |ε * (w x)⁻¹ * R| ≤ 4 * ε * B ^ 3 * s := fun hR => by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc _ ≤ ε * B * (4 * B ^ 2 * s) := by gcongr
      _ = _ := by ring
  have hBB : B * s ≤ B ^ 2 * s := by
    gcongr
  have ra : |a' - ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x)| ≤ 4 * ε * B ^ 3 * s := by
    rw [sa]
    refine hεB ((abs_sub _ _).trans ?_)
    linarith [hdiff u (uB Uq) (uB Up) (uB Ua) (uB Ub), pr (vB Vb) (uB Ub)]
  have rb : |b' + ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x)| ≤ 4 * ε * B ^ 3 * s := by
    rw [sb]
    refine hεB ((abs_sub _ _).trans ?_)
    linarith [hdiff v (vB Vq) (vB Vp) (vB Va) (vB Vb), pr (vB Va) (uB Ua)]
  have lead : ∀ {k l : ℝ}, |k| ≤ B → |l| ≤ 2 * B ^ 2 → |ε * ((k + l) / w x)| ≤ 3 * ε * B ^ 3 :=
    fun {k l} hk hl => by
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_pos hε]
      have : |k + l| ≤ 3 * B ^ 2 := (abs_add_le _ _).trans (by linarith)
      calc _ ≤ ε * (3 * B ^ 2 * B) := by gcongr
        _ = _ := by ring
  have la := lead (hhB Hb) (hfz u (uB Uq) (uB Up))
  have lb := lead (hhB Ha) (hfz v (vB Vq) (vB Vp))
  have hsb : s ≤ 12 * ε * B ^ 3 := by
    have a1 := abs_sub_abs_le_abs_sub a' (ε * ((db H x + fderiv ℝ u x (frozen H x)) / w x))
    have a2 := abs_sub_abs_le_abs_sub b' (-(ε * ((da H x + fderiv ℝ v x (frozen H x)) / w x)))
    rw [abs_neg, sub_neg_eq_add] at a2
    have hsm : ε * B ^ 3 ≤ 1 / 20 := by
      rw [le_div_iff₀ (by positivity)] at hε0
      linarith
    have : ε * B ^ 3 * s ≤ 1 / 20 * s := by gcongr
    linarith
  have herr : 4 * ε * B ^ 3 * s ≤ 60 * B ^ 6 * ε ^ 2 := by
    calc 4 * ε * B ^ 3 * s ≤ 4 * ε * B ^ 3 * (12 * ε * B ^ 3) := by gcongr
      _ = 48 * B ^ 6 * ε ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨?_, ?_, by rw [ha']; exact ra.trans herr, by rw [hb']; exact rb.trans herr⟩
  · have hBs : B * s ≤ 60 * B ^ 6 * ε := by
      calc B * s ≤ B * (12 * ε * B ^ 3) := by gcongr
        _ = 12 * ε * B ^ 4 := by ring
        _ ≤ 60 * ε * B ^ 6 := by
          have : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB1 (by norm_num)
          have : ε * B ^ 4 ≤ ε * B ^ 6 := by gcongr
          have : 0 ≤ ε * B ^ 6 := by positivity
          linarith
        _ = _ := by ring
    have ha1 : |a'| ≤ s := by linarith [abs_nonneg b']
    have hb1 : |b'| ≤ s := by linarith [abs_nonneg a']
    refine (norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
    · exact b1.trans hBs
    · have : (x' - frozen H x).1.2 = x'.1.2 + dq H x := by simp [frozen]
      rw [this]; exact b2.trans hBs
    · have : (x' - frozen H x).2.1 = a' := by simp [frozen, ha']
      rw [this]; exact ha1.trans (hsB.trans hBs)
    · have : (x' - frozen H x).2.2 = b' := by simp [frozen, hb']
      rw [this]; exact hb1.trans (hsB.trans hBs)
  · have h1 := h.eq_a
    have h2 := h.eq_b
    rw [fderiv_eq] at h1 h2
    have : fderiv ℝ H x x' = 0 := by
      rw [fderiv_eq]
      linear_combination -(x'.1.2) * h.eq_p - x'.1.1 * h.eq_q - x'.2.1 * h1 - x'.2.2 * h2
    rw [this, abs_zero]
    positivity

end Geomnum.FastSlow
