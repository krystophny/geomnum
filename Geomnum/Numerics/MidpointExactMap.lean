/-
Copyright (c) 2026 Christopher Albert.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Albert
-/
import Geomnum.Dynamics.TwistNewton
import Geomnum.Numerics.ImplicitMidpoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The implicit midpoint rule as an exact symplectic map of the complexified plane

`f = (∂H/∂p, -∂H/∂q)` is a holomorphic Hamiltonian field on an open set `W ⊆ ℂ²`, real on real points,
bounded by `B`, with `f` and `Df` Lipschitz with constant `B` (`HamTube`). If the balls of radius `R`
about the points of `V` lie in `W` and `h B ≤ min(1, R)`, the midpoint rule

  `F(z) = z + h f((z + F(z))/2)`

defines an `ExactMap` on `V` with `|DF - 1| ≤ 8 B h`. With the midpoint `m = (z + F(z))/2` the
primitive of `F₂ dF₁ - z₂ dz₁` is `P(z) = h (m₂ ∂H/∂p(m) - H(m))`.
-/

open Set Metric Filter Topology

namespace Geomnum

/-- Holomorphic Hamiltonian fields on an open set of `ℂ²` with uniform bounds. -/
structure HamTube (W : Set (ℂ × ℂ)) (H : ℂ × ℂ → ℂ) (f : ℂ × ℂ → ℂ × ℂ)
    (f' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (e : ℂ) (B : ℝ) : Prop where
  isOpen : IsOpen W
  smooth : ContDiffOn ℂ 2 f W
  deriv : ∀ z ∈ W, HasFDerivAt f (f' z) z
  ham : ∀ z ∈ W, HasFDerivAt H ((f z).1 • ContinuousLinearMap.snd ℂ ℂ ℂ -
    (f z).2 • ContinuousLinearMap.fst ℂ ℂ ℂ) z
  mem : ∀ z ∈ W, z + (e, 0) ∈ W
  per : ∀ z ∈ W, f (z + (e, 0)) = f z
  perH : ∀ z ∈ W, H (z + (e, 0)) = H z
  real : ∀ z ∈ W, IsReal z → IsReal (f z)
  bdd : ∀ z ∈ W, ‖f z‖ ≤ B
  lip : ∀ z ∈ W, ∀ w ∈ W, ‖f z - f w‖ ≤ B * ‖z - w‖
  lip' : ∀ z ∈ W, ∀ w ∈ W, ‖f' z - f' w‖ ≤ B * ‖z - w‖

variable {V W : Set (ℂ × ℂ)} {H : ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ × ℂ} {f' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ}
  {e : ℂ} {B R h : ℝ}

/-- `Df` is infinitesimally symplectic. -/
theorem HamTube.symp (T : HamTube W H f f' e B) {z : ℂ × ℂ} (hz : z ∈ W) (a b : ℂ × ℂ) :
    area (f' z a) b + area a (f' z b) = 0 := by
  have h1 : HasFDerivAt (fun z => (f z).1 • ContinuousLinearMap.snd ℂ ℂ ℂ -
      (f z).2 • ContinuousLinearMap.fst ℂ ℂ ℂ) _ z :=
    HasFDerivAt.sub ((T.deriv z hz).fst.smul_const (ContinuousLinearMap.snd ℂ ℂ ℂ))
      ((T.deriv z hz).snd.smul_const (ContinuousLinearMap.fst ℂ ℂ ℂ))
  have h2 := second_derivative_symmetric_of_eventually (𝕜 := ℂ)
    (by filter_upwards [T.isOpen.mem_nhds hz] with y hy using T.ham y hy) h1 a b
  simp [area] at h2 ⊢
  linear_combination h2

theorem HamTube.norm_deriv_le (T : HamTube W H f f' e B) (hB : 0 ≤ B) {z : ℂ × ℂ} (hz : z ∈ W) :
    ‖f' z‖ ≤ B := by
  refine (T.deriv z hz).le_of_lip' hB ?_
  filter_upwards [T.isOpen.mem_nhds hz] with w hw using T.lip w hw z hz

/-- Embedding of `ℝ²` in `ℂ²`. -/
def ofReal₂ (y : ℝ × ℝ) : ℂ × ℂ := (y.1, y.2)

theorem isReal_ofReal₂ (y : ℝ × ℝ) : IsReal (ofReal₂ y) :=
  ⟨Complex.conj_ofReal _, Complex.conj_ofReal _⟩

theorem IsReal.eq_ofReal₂ {z : ℂ × ℂ} (hz : IsReal z) : z = ofReal₂ (z.1.re, z.2.re) :=
  Prod.ext (Complex.conj_eq_iff_re.1 hz.1).symm (Complex.conj_eq_iff_re.1 hz.2).symm

theorem norm_ofReal₂ (y : ℝ × ℝ) : ‖ofReal₂ y‖ = ‖y‖ := by
  simp [ofReal₂, Prod.norm_def]

theorem ofReal₂_sub (y w : ℝ × ℝ) : ofReal₂ (y - w) = ofReal₂ y - ofReal₂ w := by
  simp [ofReal₂]

theorem ofReal₂_add_smul (y w : ℝ × ℝ) (c : ℝ) : ofReal₂ (y + c • w) = ofReal₂ y + c • ofReal₂ w := by
  ext <;> simp [ofReal₂]

/-- The midpoint of the step from a real point is real. -/
theorem HamTube.real_midpoint (T : HamTube W H f f' e B) (hB : 0 ≤ B) (hR : 0 ≤ R) {z : ℂ × ℂ}
    (hzW : closedBall z R ⊆ W) (hz : IsReal z) (hh : 0 ≤ h) (hB1 : h * B ≤ 1) (hBR : h * B ≤ R) :
    ∃ m, IsReal m ∧ m ∈ closedBall z R ∧ m = z + (h / 2) • f m := by
  obtain ⟨y, hy⟩ : ∃ y, z = ofReal₂ y := ⟨_, hz.eq_ofReal₂⟩
  have hb : ∀ w ∈ closedBall y R, ofReal₂ w ∈ closedBall z R := fun w hw => by
    rw [mem_closedBall, dist_eq_norm, hy, ← ofReal₂_sub, norm_ofReal₂, ← dist_eq_norm]; exact hw
  have hfr : ∀ w ∈ closedBall y R, f (ofReal₂ w) =
      ofReal₂ ((f (ofReal₂ w)).1.re, (f (ofReal₂ w)).2.re) := fun w hw =>
    (T.real _ (hzW (hb w hw)) (isReal_ofReal₂ w)).eq_ofReal₂
  obtain ⟨m, ⟨hm, hme⟩, -⟩ := exists_unique_midpoint (E := ℝ × ℝ)
    (f := fun w => ((f (ofReal₂ w)).1.re, (f (ofReal₂ w)).2.re)) (h := h) (r := R) (M := B) (L := B)
    (z := y) hR
    (fun w hw => by rw [← norm_ofReal₂, ← hfr w hw]; exact T.bdd _ (hzW (hb w hw)))
    (fun w hw w' hw' => by
      rw [← norm_ofReal₂, ofReal₂_sub, ← hfr w hw, ← hfr w' hw', ← norm_ofReal₂ (w - w'), ofReal₂_sub]
      exact T.lip _ (hzW (hb w hw)) _ (hzW (hb w' hw')))
    hB (by rw [abs_of_nonneg hh]; linarith) (by rw [abs_of_nonneg hh]; linarith)
  refine ⟨ofReal₂ m, isReal_ofReal₂ m, hb m hm, ?_⟩
  rw [hfr m hm, hy, ← ofReal₂_add_smul, ← hme]

/-- Derivatives of maps that are real on real points are real. -/
theorem isReal_fderiv {F : ℂ × ℂ → ℂ × ℂ} {L : ℂ × ℂ →L[ℂ] ℂ × ℂ} (hV : IsOpen V)
    (hr : ∀ z ∈ V, IsReal z → IsReal (F z)) {z : ℂ × ℂ} (hz : z ∈ V) (hF : HasFDerivAt F L z)
    (rz : IsReal z) {v : ℂ × ℂ} (rv : IsReal v) : IsReal (L v) := by
  have h1 : HasDerivAt (fun t : ℂ => z + t • v) v ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).smul_const v).const_add z
  have h2 : HasDerivAt (fun t : ℂ => F (z + t • v)) (L v) ((0 : ℝ) : ℂ) :=
    HasFDerivAt.comp_hasDerivAt ((0 : ℝ) : ℂ) (by simpa using hF) h1
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) • v ∈ V := by
    have hc : Continuous fun t : ℝ => z + (t : ℂ) • v := by fun_prop
    exact hc.continuousAt.eventually (hV.mem_nhds (by simpa using hz))
  have hre : ∀ t : ℝ, IsReal (z + (t : ℂ) • v) := fun t => by
    constructor
    · simp [rz.1, rv.1]
    · simp [rz.2, rv.2]
  have key : ∀ (g : ℂ → ℂ) (d : ℂ), HasDerivAt g d ((0 : ℝ) : ℂ) →
      (∀ᶠ t : ℝ in 𝓝 0, (starRingEnd ℂ) (g t) = g t) → (starRingEnd ℂ) d = d := fun g d hg hc => by
    have k1 := hg.comp_ofReal
    have k2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) k1
    exact (k2.congr_of_eventuallyEq (hc.mono fun t ht => ht.symm)).unique k1
  exact ⟨key _ _ h2.fst (hmem.mono fun t ht => (hr _ ht (hre t)).1),
    key _ _ h2.snd (hmem.mono fun t ht => (hr _ ht (hre t)).2)⟩

/-- **The midpoint rule is an exact map.** -/
theorem HamTube.exists_midpoint_exactMap (T : HamTube W H f f' e B) (hB : 0 < B) (hV : IsOpen V)
    (hVW : ∀ z ∈ V, closedBall z R ⊆ W) (hVe : ∀ z ∈ V, z + (e, 0) ∈ V) (hh : 0 < h)
    (hB1 : h * B ≤ 1) (hBR : h * B ≤ R) :
    ∃ (F : ℂ × ℂ → ℂ × ℂ) (F' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (P : ℂ × ℂ → ℂ),
      ExactMap V F F' P e h (8 * B) ∧ ∀ z ∈ V, IsMidpointStep f h z (F z) ∧
        (1 / 2 : ℝ) • (z + F z) ∈ W ∧ ‖F z - z‖ ≤ h * B ∧
        ∀ a, F' z a = a + h • f' ((1 / 2 : ℝ) • (z + F z)) ((1 / 2 : ℝ) • (a + F' z a)) := by
  have hR : 0 ≤ R := le_trans (by positivity) hBR
  have ex : ∀ z, ∃ m, z ∈ V → m ∈ closedBall z R ∧ m = z + (h / 2) • f m := fun z => by
    by_cases hz : z ∈ V
    · obtain ⟨m, hm, -⟩ := exists_unique_midpoint (f := f) (h := h) (r := R) (M := B) (L := B)
        (z := z) hR (fun w hw => T.bdd _ (hVW z hz hw))
        (fun w hw w' hw' => T.lip _ (hVW z hz hw) _ (hVW z hz hw')) hB.le
        (by rw [abs_of_pos hh]; linarith) (by rw [abs_of_pos hh]; linarith)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose m hm using ex
  have mW : ∀ z ∈ V, m z ∈ W := fun z hz => hVW z hz (hm z hz).1
  have nh : ‖h / 2‖ = h / 2 := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have nh1 : ‖h‖ = h := by rw [Real.norm_eq_abs, abs_of_pos hh]
  -- injectivity of `y - (h/2) f(y)`
  have inj : ∀ a ∈ W, ∀ b ∈ W, ‖a - b‖ ≤ 2 * ‖(a - (h / 2) • f a) - (b - (h / 2) • f b)‖ :=
    fun a ha b hb => by
      have e1 : a - b = ((a - (h / 2) • f a) - (b - (h / 2) • f b)) + (h / 2) • (f a - f b) := by module
      have e2 : ‖(h / 2) • (f a - f b)‖ ≤ 1 / 2 * ‖a - b‖ := by
        rw [norm_smul, nh]
        calc _ ≤ h / 2 * (B * ‖a - b‖) := by gcongr; exact T.lip a ha b hb
          _ = h * B * (1 / 2 * ‖a - b‖) := by ring
          _ ≤ 1 * (1 / 2 * ‖a - b‖) := by gcongr
          _ = _ := one_mul _
      have e3 := norm_add_le ((a - (h / 2) • f a) - (b - (h / 2) • f b)) ((h / 2) • (f a - f b))
      rw [← e1] at e3
      linarith
  have mG : ∀ z ∈ V, m z - (h / 2) • f (m z) = z := fun z hz =>
    sub_eq_iff_eq_add.2 (hm z hz).2
  have uniq : ∀ z ∈ V, ∀ w ∈ W, w - (h / 2) • f w = z → w = m z := fun z hz w hw hwe => by
    have := inj w hw (m z) (mW z hz)
    rw [hwe, mG z hz, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  -- smoothness of the midpoint
  have msm : ∀ z ∈ V, ContDiffAt ℂ 2 m z := fun z hz => by
    obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ × ℂ, G = fun y => y - ((h / 2 : ℝ) : ℂ) • f y := ⟨_, rfl⟩
    have hGc : ContDiffAt ℂ 2 G (m z) := by
      have := T.smooth.contDiffAt (T.isOpen.mem_nhds (mW z hz))
      rw [hG]; fun_prop
    have hu : IsUnit (1 - ((h / 2 : ℝ) : ℂ) • f' (m z)) := by
      refine isUnit_one_sub_of_norm_lt_one ?_
      rw [norm_smul, Complex.norm_real, nh]
      have := T.norm_deriv_le hB.le (mW z hz)
      calc _ ≤ h / 2 * B := by gcongr
        _ < 1 := by linarith
    obtain ⟨u, hu⟩ := hu
    let A' : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.unitsEquiv ℂ (ℂ × ℂ) u
    have hA' : (A' : ℂ × ℂ →L[ℂ] ℂ × ℂ) = 1 - ((h / 2 : ℝ) : ℂ) • f' (m z) := by rw [← hu]; rfl
    have hGd : HasFDerivAt G (A' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (m z) := by
      rw [hA', hG]
      exact HasFDerivAt.sub (hasFDerivAt_id (m z)) ((T.deriv _ (mW z hz)).fun_const_smul _)
    have hGm : G (m z) = z := by
      rw [hG]; show m z - ((h / 2 : ℝ) : ℂ) • f (m z) = z
      rw [Complex.coe_smul]; exact mG z hz
    have hinv := hGc.to_localInverse hGd two_ne_zero
    have hinvm := hGc.localInverse_apply_image hGd two_ne_zero
    have hright := (hGc.hasStrictFDerivAt hGd two_ne_zero).eventually_right_inverse
    rw [hGm] at hinv hinvm hright
    refine hinv.congr_of_eventuallyEq ?_
    have hW : ∀ᶠ y in 𝓝 z, hGc.localInverse hGd two_ne_zero y ∈ W :=
      hinv.continuousAt.eventually (by rw [hinvm]; exact T.isOpen.mem_nhds (mW z hz))
    filter_upwards [hW, hright, hV.mem_nhds hz] with y h1 h2 h3
    refine (uniq y h3 _ h1 ?_).symm
    have h4 : G (hGc.localInverse hGd two_ne_zero y) = y := h2
    clear h2
    generalize hGc.localInverse hGd two_ne_zero y = w at *
    rw [hG] at h4
    rw [← h4]; show _ = w - ((h / 2 : ℝ) : ℂ) • f w
    rw [Complex.coe_smul]
  obtain ⟨F, hF⟩ : ∃ F : ℂ × ℂ → ℂ × ℂ, F = fun z => (2 : ℂ) • m z - z := ⟨_, rfl⟩
  have hFm : ∀ z, (1 / 2 : ℝ) • (z + F z) = m z := fun z => by
    rw [hF]; ext <;> simp
  have hFs : ∀ z ∈ V, ContDiffAt ℂ 2 F z := fun z hz => by
    have := msm z hz
    rw [hF]; fun_prop
  have hFd : ∀ z ∈ V, HasFDerivAt F (fderiv ℂ F z) z := fun z hz =>
    ((hFs z hz).differentiableAt two_ne_zero).hasFDerivAt
  have hst : ∀ z ∈ V, IsMidpointStep f h z (F z) := fun z hz => by
    rw [isMidpointStep_iff, hFm]; exact (hm z hz).2
  have hst' : ∀ z ∈ V, F z = z + h • f (m z) := fun z hz => by
    have := hst z hz
    rwa [IsMidpointStep, hFm] at this
  have hbd : ∀ z ∈ V, ‖F z - z‖ ≤ h * B := fun z hz => by
    rw [hst' z hz, add_sub_cancel_left, norm_smul, nh1]
    gcongr; exact T.bdd _ (mW z hz)
  have hmd : ∀ z ∈ V, HasFDerivAt m ((1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (ℂ × ℂ) + fderiv ℂ F z)) z :=
    fun z hz => by
      have := ((hasFDerivAt_id z).add (hFd z hz)).const_smul (1 / 2 : ℂ)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      rw [← hFm y]
      ext <;> simp
  have cay : ∀ z ∈ V, ∀ a, fderiv ℂ F z a =
      a + h • f' (m z) ((1 / 2 : ℝ) • (a + fderiv ℂ F z a)) := fun z hz a => by
    have h1 : HasFDerivAt (fun y => y + (h : ℂ) • f (m y)) _ z :=
      (hasFDerivAt_id z).add ((HasFDerivAt.comp z (T.deriv _ (mW z hz)) (hmd z hz)).const_smul (h : ℂ))
    have h2 := (hFd z hz).unique (h1.congr_of_eventuallyEq (by
      filter_upwards [hV.mem_nhds hz] with y hy
      rw [hst' y hy, Complex.coe_smul]))
    have h3 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => L a) h2
    refine h3.trans ?_
    have e1 : ((1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (ℂ × ℂ) + fderiv ℂ F z)) a =
        (1 / 2 : ℝ) • (a + fderiv ℂ F z a) := by ext <;> simp
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 ⊢
    rw [e1, Complex.coe_smul]
  have nhalf : ∀ v : ℂ × ℂ, ‖(1 / 2 : ℝ) • v‖ = 1 / 2 * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have near : ∀ z ∈ V, ∀ a, ‖fderiv ℂ F z a - a‖ ≤ 2 * (h * B) * ‖a‖ := fun z hz a => by
    have h1 : ‖fderiv ℂ F z a - a‖ ≤ h * (B * (1 / 2 * (‖a‖ + ‖fderiv ℂ F z a‖))) := by
      nth_rewrite 1 [cay z hz a]
      rw [add_sub_cancel_left, norm_smul, nh1]
      gcongr
      refine (ContinuousLinearMap.le_of_opNorm_le _ (T.norm_deriv_le hB.le (mW z hz)) _).trans ?_
      gcongr
      rw [nhalf]; gcongr; exact norm_add_le _ _
    have h2 := norm_sub_norm_le (fderiv ℂ F z a) a
    have h3 : h * B * ‖fderiv ℂ F z a - a‖ ≤ 1 * ‖fderiv ℂ F z a - a‖ := by gcongr
    have h4 : h * B * ‖fderiv ℂ F z a‖ ≤ h * B * (‖fderiv ℂ F z a - a‖ + ‖a‖) := by
      gcongr; linarith
    linarith
  have mlip : ∀ z ∈ V, ∀ w ∈ V, ‖m z - m w‖ ≤ 2 * ‖z - w‖ := fun z hz w hw => by
    have := inj _ (mW z hz) _ (mW w hw)
    rwa [mG z hz, mG w hw] at this
  have hFr : ∀ z ∈ V, IsReal z → IsReal (F z) := fun z hz rz => by
    obtain ⟨m', r', hb', he'⟩ := T.real_midpoint hB.le hR (hVW z hz) rz hh.le hB1 hBR
    have := uniq z hz m' (hVW z hz hb') (sub_eq_iff_eq_add.2 he')
    rw [this] at r'
    rw [hF]
    exact ⟨by simp [r'.1, rz.1, Complex.conj_ofNat], by simp [r'.2, rz.2, Complex.conj_ofNat]⟩
  have hmp : ∀ z ∈ V, m (z + (e, 0)) = m z + (e, 0) := fun z hz => by
    refine (uniq _ (hVe z hz) _ (T.mem _ (mW z hz)) ?_).symm
    rw [T.per _ (mW z hz)]
    nth_rewrite 3 [← mG z hz]
    abel
  refine ⟨F, fderiv ℂ F, fun z => (h : ℂ) * ((m z).2 * (f (m z)).1 - H (m z)),
    ⟨hV, hFd, ?_, fun z hz => ?_, hVe, fun z hz => ?_, fun z hz => ?_, fun z hz a b => ?_,
      fun z hz => ?_, fun z hz w hw => ?_, fun z hz rz => ⟨hFr z hz rz, fun v rv =>
        isReal_fderiv hV hFr hz (hFd z hz) rz rv⟩⟩,
    fun z hz => ⟨hst z hz, by rw [hFm]; exact mW z hz, hbd z hz, fun a => by
      rw [hFm]; exact cay z hz a⟩⟩
  · intro z hz
    exact (((hFs z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).differentiableWithinAt
  · have h1 := T.deriv _ (mW z hz)
    have h2 := T.ham _ (mW z hz)
    have h3 := HasFDerivAt.comp z h1 (hmd z hz)
    have h4 := HasFDerivAt.comp z h2 (hmd z hz)
    refine ⟨_, (((hmd z hz).snd.mul h3.fst).sub h4).const_mul (h : ℂ), fun v => ?_⟩
    simp only [Function.comp_apply]
    have c := cay z hz v
    have s := hst' z hz
    have hmz := hFm z
    generalize hx : fderiv ℂ F z v = x at *
    have cm : ((1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (ℂ × ℂ) + fderiv ℂ F z)) v =
        (1 / 2 : ℝ) • (v + x) := by rw [← hx]; ext <;> simp
    have s1 := congrArg Prod.fst s
    have s2 := congrArg Prod.snd s
    have c1 := congrArg Prod.fst c
    have c2 := congrArg Prod.snd c
    have m1 := congrArg Prod.fst hmz
    have m2 := congrArg Prod.snd hmz
    have cm1 := congrArg Prod.fst cm
    have cm2 := congrArg Prod.snd cm
    generalize f' (m z) = A at *
    generalize f (m z) = φ at *
    generalize m z = μ at *
    generalize F z = z' at *
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      at s1 s2 c1 c2 m1 m2 cm1 cm2
    simp only [smul_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at cm cm1 cm2 ⊢
    rw [cm]
    generalize (A ((1 / 2 : ℝ) • (v + x))) = α at *
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.real_smul]
    push_cast at *
    rw [← m2]
    linear_combination (-(z'.2 + z.2) / 2) * c1 - ((v.1 + x.1) / 2) * s2
  · rw [hF]
    show (2 : ℂ) • m (z + (e, 0)) - (z + (e, 0)) = _
    rw [hmp z hz]; module
  · show (h : ℂ) * _ = _
    rw [hmp z hz, T.per _ (mW z hz), T.perH _ (mW z hz)]; simp
  · have c1 := cay z hz a
    have c2 := cay z hz b
    have s := T.symp (mW z hz) ((1 / 2 : ℝ) • (a + fderiv ℂ F z a)) ((1 / 2 : ℝ) • (b + fderiv ℂ F z b))
    generalize f' (m z) ((1 / 2 : ℝ) • (a + fderiv ℂ F z a)) = α at *
    generalize f' (m z) ((1 / 2 : ℝ) • (b + fderiv ℂ F z b)) = β at *
    generalize fderiv ℂ F z a = x at *
    generalize fderiv ℂ F z b = y at *
    rw [c1, c2] at s ⊢
    simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul] at s ⊢
    push_cast at s ⊢
    linear_combination (h : ℂ) * s
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    refine (near z hz a).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hh hB]) (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    have c1 := cay z hz a
    have c2 := cay w hw a
    have n2 : ‖fderiv ℂ F w a‖ ≤ 3 * ‖a‖ := by
      have := norm_sub_norm_le (fderiv ℂ F w a) a
      have := near w hw a
      have : 2 * (h * B) * ‖a‖ ≤ 2 * 1 * ‖a‖ := by gcongr
      linarith
    have l1 := T.norm_deriv_le hB.le (mW z hz)
    have l2 := (T.lip' _ (mW z hz) _ (mW w hw)).trans
      (mul_le_mul_of_nonneg_left (mlip z hz w hw) hB.le)
    rw [sub_apply]
    generalize fderiv ℂ F z a = x at *
    generalize fderiv ℂ F w a = y at *
    have e1 : x - y = h • (f' (m z) ((1 / 2 : ℝ) • (x - y)) +
        (f' (m z) - f' (m w)) ((1 / 2 : ℝ) • (a + y))) := by
      have : (1 / 2 : ℝ) • (x - y) = (1 / 2 : ℝ) • (a + x) - (1 / 2 : ℝ) • (a + y) := by module
      rw [this, map_sub, sub_apply]
      nth_rewrite 1 [c1, c2]
      module
    have e2 : ‖x - y‖ ≤ h * (B * (1 / 2 * ‖x - y‖) + B * (2 * ‖z - w‖) * (1 / 2 * (‖a‖ + 3 * ‖a‖))) := by
      nth_rewrite 1 [e1]
      rw [norm_smul, nh1]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.le_of_opNorm_le _ l1 _).trans ?_
        rw [nhalf]
      · refine (ContinuousLinearMap.le_of_opNorm_le _ l2 _).trans ?_
        gcongr
        rw [nhalf]; gcongr; exact (norm_add_le _ _).trans (by linarith)
    have e3 : h * B * ‖x - y‖ ≤ 1 * ‖x - y‖ := by gcongr
    linarith

end Geomnum
