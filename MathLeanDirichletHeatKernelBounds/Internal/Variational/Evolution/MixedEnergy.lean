/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyPath

/-! Energy estimates from the actual source pairing, rather than its L² dual norm.
These estimates apply to the bounded approximations of strict mixed sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
  {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {k : ℝ → H} {h₀ : H}
  {u : Lp V 2 (volume.restrict (Ioo a b))}
  {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h : ℝ → H}

/-- Gårding energy control on every ordered closed subinterval of an actual
form equation with an L¹ Hilbert source. The forcing appears only through
its total pairing with the solution; the initial datum may be arbitrary in H. -/
theorem IsParabolicSolutionL1H.garding (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖h t‖ ^ 2 + A.α * (∫ τ in r..t, ‖u τ‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖h r‖ ^ 2 + (∫ τ in r..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ) +
        A.ω * (∫ τ in r..t, ‖h τ‖ ^ 2) := by
  let μ := volume.restrict (Ioo a b)
  have hsub : Ioo r t ⊆ Ioo a b := fun τ hτ =>
    ⟨lt_of_le_of_lt hr.1 hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩
  have hV : Integrable (fun τ => ‖u τ‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hHp := T.inclusion.comp_memLp' (Lp.memLp u)
  have hH : Integrable (fun τ => ‖T.inclusion (u τ)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHp.aestronglyMeasurable).mp hHp
  have hform : (fun τ => (A.timeAction μ u) τ (u τ)) =ᵐ[μ]
      (fun τ => A.form τ (u τ) (u τ)) := by
    filter_upwards [A.timeAction_apply_ae u] with τ hτ
    exact congrArg (fun L : V →L[ℝ] ℝ => L (u τ)) hτ
  have hAi : Integrable (fun τ => A.form τ (u τ) (u τ)) μ :=
    (dualPair_integrable (A.timeAction μ u) u).congr hform
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hu.2.2.2.1.norm
  have hh : AEStronglyMeasurable h μ :=
    (hu.2.2.2.1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hM : ∀ᵐ τ ∂μ, ‖h τ‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => hm (Ioo_subset_Icc_self hτ)
  have hki : Integrable (fun τ => ⟪k τ, h τ⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ k h hu.1 hh ‖h c‖ hM).1
  have hgI : IntegrableOn (fun τ => g τ (u τ) + ⟪k τ, h τ⟫_ℝ) (Ioo r t) volume :=
    (show IntegrableOn _ (Ioo a b) volume from
      (dualPair_integrable g u).add hki).mono_set hsub
  have hAI : IntegrableOn (fun τ => A.form τ (u τ) (u τ)) (Ioo r t) volume :=
    (show IntegrableOn _ (Ioo a b) volume from hAi).mono_set hsub
  have heq : (fun τ => g τ (u τ) + A.form τ (u τ) (u τ)) =ᵐ[μ]
      (fun τ => F τ (u τ)) := by
    have hp := Lp.coeFn_add g (A.timeAction μ u)
    rw [hu.2.2.1] at hp
    filter_upwards [hp, hform] with τ hτ hAτ
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L (u τ)) hτ
    exact (congrArg (fun x : ℝ => g τ (u τ) + x) hAτ).symm.trans
      (by simpa only [Pi.add_apply, _root_.add_apply] using hv.symm)
  have hsum : (∫ τ in r..t, g τ (u τ) + ⟪k τ, h τ⟫_ℝ) +
      (∫ τ in r..t, A.form τ (u τ) (u τ)) = ∫ τ in r..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ := by
    simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    rw [← integral_add hgI hAI]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub heq] with τ hτ
    linarith
  have he := hu.energy_identity hab r t hr ht hrt
  have hvI : IntervalIntegrable (fun τ => A.α * ‖u τ‖ ^ 2) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      ((show IntegrableOn _ (Ioo a b) volume from hV.const_mul A.α).mono_set hsub)
  have hhI : IntervalIntegrable (fun τ => A.ω * ‖T.inclusion (u τ)‖ ^ 2) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      ((show IntegrableOn _ (Ioo a b) volume from hH.const_mul A.ω).mono_set hsub)
  have hfI : IntervalIntegrable (fun τ => A.form τ (u τ) (u τ)) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr hAI
  have hgard := intervalIntegral.integral_mono_on hrt (hvI.sub hhI) hfI
    (fun τ _ => A.garding τ (u τ))
  have hmass : (∫ τ in r..t, ‖T.inclusion (u τ)‖ ^ 2) =
      ∫ τ in r..t, ‖h τ‖ ^ 2 := by
    simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.2.2.1).mono
      (fun τ hτ => congrArg (fun y : H => ‖y‖ ^ 2) hτ.symm)
  rw [intervalIntegral.integral_sub hvI hhI,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmass] at hgard
  linarith

/-- The zero-Hilbert-source subinterval estimate used for differences of
bounded approximations with common L¹H forcing and initial data. -/
theorem IsParabolicSolutionL1H.garding_of_zero_hilbert_source (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F 0 h₀ u g h)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖h t‖ ^ 2 + A.α * (∫ τ in r..t, ‖u τ‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖h r‖ ^ 2 + (∫ τ in r..t, F τ (u τ)) +
        A.ω * (∫ τ in r..t, ‖h τ‖ ^ 2) := by
  simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hu.garding hab r t hr ht hrt

/-- A bound on the actual forcing pairing controls both energy components
on an arbitrary time interval, with explicit Gårding constants. No L² norm
of the forcing enters the bound, so this estimate can absorb strict mixed
approximation errors. -/
theorem IsParabolicSolutionL1H.energy_bound_of_pairing (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc a b, |∫ τ in a..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤ B) :
    let R := Real.exp (2 * A.ω * (b - a))
    let K := ‖h₀‖ ^ 2 + 2 * B
    A.α * ‖u‖ ^ 2 ≤ ((1 / 2 : ℝ) + A.ω * (b - a) * R) * K ∧
      ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ R * K := by
  intro R K
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hω : 0 ≤ 2 * A.ω := mul_nonneg (by norm_num) A.ω_nonneg
  let z : ℝ → ℝ := fun t => ‖h (projIcc a b hab.le t)‖ ^ 2
  have hz : Continuous z :=
    ((continuousOn_iff_continuous_domRestrict.mp hu.2.2.2.1).norm.pow 2).comp
      continuous_projIcc
  have hzeq : ∀ t ∈ Icc a b, z t = ‖h t‖ ^ 2 := by
    intro t ht
    simp only [z, projIcc_of_mem hab.le ht]
  have hpre : ∀ t ∈ Icc a b, z t ≤ K + (2 * A.ω) * ∫ τ in a..t, z τ := by
    intro t ht
    have hg := hu.garding hab a t ha ht ht.1
    have hm : (∫ τ in a..t, ‖h τ‖ ^ 2) = ∫ τ in a..t, z τ := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le ht.1] at hτ
      exact (hzeq τ ⟨hτ.1, hτ.2.trans ht.2⟩).symm
    rw [hu.2.2.2.2.2, hm] at hg
    have hp := (le_abs_self _).trans (hb t ht)
    have hpos : 0 ≤ ∫ τ in a..t, ‖u τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    rw [hzeq t ht]
    dsimp only [K]
    linarith [mul_nonneg A.α_pos.le hpos]
  have hgr := continuous_integral_gronwall z hz (fun _ => sq_nonneg _)
    a b K (2 * A.ω) hK hω hpre
  have hsup : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ R * K := by
    intro t ht
    have hg := hgr t ht
    rw [hzeq t ht] at hg
    have he : Real.exp (2 * A.ω * (t - a)) ≤ R :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hω)
    exact hg.trans ((mul_le_mul_of_nonneg_left he hK).trans_eq (mul_comm K R))
  refine ⟨?_, hsup⟩
  let μ := volume.restrict (Ioo a b)
  have hHp := T.inclusion.comp_memLp' (Lp.memLp u)
  have hHi : Integrable (fun τ => ‖T.inclusion (u τ)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHp.aestronglyMeasurable).mp hHp
  have hmass : (∫ τ in Ioo a b, ‖h τ‖ ^ 2) ≤ (b - a) * (R * K) := by
    have hm : (∫ τ in Ioo a b, ‖h τ‖ ^ 2) =
        ∫ τ in Ioo a b, ‖T.inclusion (u τ)‖ ^ 2 :=
      integral_congr_ae (hu.2.2.2.2.1.mono fun τ hτ =>
        congrArg (fun y : H => ‖y‖ ^ 2) hτ)
    rw [hm]
    have hp : (∫ τ, ‖T.inclusion (u τ)‖ ^ 2 ∂μ) ≤ ∫ _τ, R * K ∂μ := by
      apply integral_mono_ae hHi (integrable_const _)
      filter_upwards [hu.2.2.2.2.1, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
      simpa only [hτ] using hsup τ (Ioo_subset_Icc_self hτI)
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hp
  have hg := hu.garding hab a b ha hbI hab.le
  simp only [hu.2.2.2.2.2, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, energyTrace_integral_sq_norm] at hg
  have hp := (le_abs_self _).trans (hb b hbI)
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hp
  calc
    A.α * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖h₀‖ ^ 2 + B +
        A.ω * ((b - a) * (R * K)) := by
      nlinarith [sq_nonneg ‖h b‖, mul_le_mul_of_nonneg_left hmass A.ω_nonneg]
    _ = ((1 / 2 : ℝ) + A.ω * (b - a) * R) * K := by dsimp only [K]; ring

/-- Small forcing absorption controls both solution components on arbitrary
intervals. A source estimate against every finite bound for the H trace is
sufficient: compactness supplies the attained bound used in the proof.
The constant depends only on the Gårding data and interval, and is selected
before the source error and absorption parameter. -/
theorem IsParabolicSolutionL1H.energy_absorption (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h) :
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + ((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α + R
    ∀ (ε e : ℝ), 0 ≤ ε → 0 ≤ e → 4 * C * ε ≤ 1 →
      (∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc a b, ‖h t‖ ≤ M) →
        ∀ t ∈ Icc a b, |∫ τ in a..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤ ε * (‖u‖ ^ 2 + M ^ 2) + e) →
      0 < C ∧ ‖u‖ ^ 2 ≤ 4 * C * (‖h₀‖ ^ 2 + e) ∧
        ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ 4 * C * (‖h₀‖ ^ 2 + e) := by
  intro R C ε e hε he hsmall hpair
  have hR : 0 < R := Real.exp_pos _
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hω : 0 ≤ A.ω := A.ω_nonneg
  have hα : 0 < A.α := A.α_pos
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨c, hc, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hu.2.2.2.1.norm
  let E := ‖u‖ ^ 2 + ‖h c‖ ^ 2
  let B := ε * E + e
  have hE0 : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hε hE0) he
  have hb := hu.energy_bound_of_pairing hab B hB
    (hpair ‖h c‖ (norm_nonneg _) (fun t ht => hm ht))
  have hK : 0 ≤ ‖h₀‖ ^ 2 + 2 * B := by positivity
  have hU : ‖u‖ ^ 2 ≤
      (((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α) * (‖h₀‖ ^ 2 + 2 * B) := by
    calc
      ‖u‖ ^ 2 ≤ (((1 / 2 : ℝ) + A.ω * (b - a) * R) *
          (‖h₀‖ ^ 2 + 2 * B)) / A.α :=
        (le_div_iff₀ hα).mpr (by nlinarith [hb.1])
      _ = _ := by ring
  have hE : E ≤ C * (‖h₀‖ ^ 2 + 2 * B) := by
    calc
      E ≤ (((1 / 2 : ℝ) + A.ω * (b - a) * R) / A.α) * (‖h₀‖ ^ 2 + 2 * B) +
          R * (‖h₀‖ ^ 2 + 2 * B) := add_le_add hU (hb.2 c hc)
      _ = (C - 1) * (‖h₀‖ ^ 2 + 2 * B) := by dsimp only [C]; ring
      _ ≤ C * (‖h₀‖ ^ 2 + 2 * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
  have hfinal : E ≤ 4 * C * (‖h₀‖ ^ 2 + e) := by
    dsimp only [B] at hE
    nlinarith [mul_le_mul_of_nonneg_right hsmall hE0,
      mul_nonneg hC.le (sq_nonneg ‖h₀‖)]
  refine ⟨hC, ?_, ?_⟩
  · dsimp only [E] at hfinal
    nlinarith [sq_nonneg ‖h c‖]
  · intro t ht
    have hmax : ‖h t‖ ≤ ‖h c‖ := hm ht
    dsimp only [E] at hfinal
    nlinarith [norm_nonneg (h t), norm_nonneg (h c), sq_nonneg ‖u‖]

/-- Restrict an actual solution and restart with its actual H trace. Both
the energy path and dual forcing are genuine a.e. restrictions. -/
theorem IsParabolicSolutionL1H.restrict (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ∃ (u' : Lp V 2 (volume.restrict (Ioo c d)))
      (g' F' : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo c d))),
      IsParabolicSolutionL1H T A c d F' k (h c) u' g' h ∧
      (u' : ℝ → V) =ᵐ[volume.restrict (Ioo c d)] (u : ℝ → V) ∧
      (F' : ℝ → V →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo c d)]
        (F : ℝ → V →L[ℝ] ℝ) := by
  obtain ⟨u', g', F', hd, hsol, hk, hua, hFa, hc, hae⟩ :=
    energySolution_restrict_l1H T A a b c d hab hac hcd hdb u g F k
      hu.1 hu.2.1 hu.2.2.1 h hu.2.2.2.1 hu.2.2.2.2.1
  exact ⟨u', g', F', ⟨hk, hd, hsol, hc, hae, rfl⟩, hua, hFa⟩

private theorem restricted_pairing_interval_eq
    {c d : ℝ} (u' : Lp V 2 (volume.restrict (Ioo c d)))
    (F' : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo c d)))
    (hua : (u' : ℝ → V) =ᵐ[volume.restrict (Ioo c d)] (u : ℝ → V))
    (hFa : (F' : ℝ → V →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo c d)]
      (F : ℝ → V →L[ℝ] ℝ)) (t : ℝ) (ht : t ∈ Icc c d) :
    (∫ τ in c..t, F' τ (u' τ) + ⟪k τ, h τ⟫_ℝ) =
      ∫ τ in c..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ := by
  simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hsub : Ioo c t ⊆ Ioo c d := fun τ hτ => ⟨hτ.1, hτ.2.trans_le ht.2⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hua,
    ae_restrict_of_ae_restrict_of_subset hsub hFa] with τ huτ hFτ
  rw [huτ, hFτ]

omit [InnerProductSpace ℝ V] in
/-- The norm of a genuine restricted energy path is its actual subinterval
energy integral. This generic identity avoids concrete norm-instance rewrites. -/
theorem energyPath_sq_norm_eq_of_restriction [_innerV : InnerProductSpace ℝ V]
    {a b : ℝ} {u : Lp V 2 (volume.restrict (Ioo a b))}
    {c d : ℝ} (hcd : c ≤ d)
    (u' : Lp V 2 (volume.restrict (Ioo c d)))
    (hua : (u' : ℝ → V) =ᵐ[volume.restrict (Ioo c d)] (u : ℝ → V)) :
    ‖u'‖ ^ 2 = ∫ τ in c..d, ‖u τ‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  calc
    ‖u'‖ ^ 2 = ∫ τ in Ioo c d, ‖u' τ‖ ^ 2 := (energyTrace_integral_sq_norm u').symm
    _ = _ := integral_congr_ae (hua.mono fun τ hτ => congrArg (fun v : V => ‖v‖ ^ 2) hτ)

/-- A forcing-pairing bound on any positive closed subinterval controls its
actual L²V energy and H trace. The restart datum is h(c), and no norm of the
restricted dual forcing is used. -/
theorem IsParabolicSolutionL1H.short_energy_bound_of_pairing (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc c d, |∫ τ in c..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤ B) :
    let R := Real.exp (2 * A.ω * (d - c))
    let K := ‖h c‖ ^ 2 + 2 * B
    A.α * (∫ τ in c..d, ‖u τ‖ ^ 2) ≤
        ((1 / 2 : ℝ) + A.ω * (d - c) * R) * K ∧
      ∀ t ∈ Icc c d, ‖h t‖ ^ 2 ≤ R * K := by
  intro R K
  obtain ⟨u', g', F', hu', hua, hFa⟩ := hu.restrict hab c d hac hcd hdb
  have hp := hu'.energy_bound_of_pairing hcd B hB (by
    intro t ht
    rw [restricted_pairing_interval_eq u' F' hua hFa t ht]
    exact hb t ht)
  simpa only [energyPath_sq_norm_eq_of_restriction hcd.le u' hua] using hp

/-- Small forcing absorption on every positive closed subinterval. The
energy term is the actual restricted energy integral, and the H bound is
required only on that subinterval, with its own attained maximum. -/
theorem IsParabolicSolutionL1H.short_energy_absorption (hab : a < b)
    (hu : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    let R := Real.exp (2 * A.ω * (d - c))
    let C := 1 + ((1 / 2 : ℝ) + A.ω * (d - c) * R) / A.α + R
    ∀ (ε e : ℝ), 0 ≤ ε → 0 ≤ e → 4 * C * ε ≤ 1 →
      (∀ M : ℝ, 0 ≤ M → (∀ t ∈ Icc c d, ‖h t‖ ≤ M) →
        ∀ t ∈ Icc c d, |∫ τ in c..t, F τ (u τ) + ⟪k τ, h τ⟫_ℝ| ≤
          ε * ((∫ τ in c..d, ‖u τ‖ ^ 2) + M ^ 2) + e) →
      0 < C ∧ (∫ τ in c..d, ‖u τ‖ ^ 2) ≤ 4 * C * (‖h c‖ ^ 2 + e) ∧
        ∀ t ∈ Icc c d, ‖h t‖ ^ 2 ≤ 4 * C * (‖h c‖ ^ 2 + e) := by
  intro R C ε e hε he hsmall hpair
  obtain ⟨u', g', F', hu', hua, hFa⟩ := hu.restrict hab c d hac hcd hdb
  have hp := hu'.energy_absorption hcd ε e hε he hsmall (by
    intro M hM hh t ht
    rw [restricted_pairing_interval_eq u' F' hua hFa t ht,
      energyPath_sq_norm_eq_of_restriction hcd.le u' hua]
    exact hpair M hM hh t ht)
  simpa only [energyPath_sq_norm_eq_of_restriction hcd.le u' hua] using hp

end MathLeanDirichletHeatKernelBounds.Internal.Variational
