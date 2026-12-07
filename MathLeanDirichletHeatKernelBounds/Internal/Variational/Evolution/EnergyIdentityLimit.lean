/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.RestrictedPairingConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L1UniformPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyConvergence

/-! Conditional passage of actual approximating-solution energy identities to a limit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Interval ENNReal

private theorem energyIdentityLimit_inner_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a < b) (k : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b))) (h : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) :
    IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo a b) volume := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hmaxdata : ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, ‖h t‖ ≤ ‖h c‖ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hh.norm
  obtain ⟨c, _, hmax⟩ := hmaxdata
  have hmeas : AEStronglyMeasurable h μ :=
    (hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ s ∂μ, ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      hmax s (Ioo_subset_Icc_self hs)
  exact (energy_l1H_pairing_bound μ k h hk hmeas ‖h c‖ hbound).1

private theorem energyIdentityLimit_cutoff_pairing
    {V K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (Q : V →L[ℝ] K) {a b r t : ℝ}
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : EnergyIntersection Q (Ioo a b))
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, G s (U.val.1 s)) =
      ∫ s in Ioo a b,
        G s ((EnergyIntersection.timeIndicator U (Ioo r t) measurableSet_Ioo).val.1 s) := by
  let J : Set ℝ := Ioo r t
  let I : Set ℝ := Ioo a b
  have hsub : J ⊆ I := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hcut :
      (EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 =ᵐ[volume.restrict I]
        J.indicator U.val.1 := by
    exact EnergyIntersection.timeIndicator_fst_ae U J measurableSet_Ioo
  have hpoint :
      (fun s => G s ((EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 s)) =ᵐ[
        volume.restrict I]
      (fun s => J.indicator (fun s => G s (U.val.1 s)) s) := by
    filter_upwards [hcut] with s hs
    rw [hs]
    by_cases hsj : s ∈ J
    · simp only [Set.indicator_of_mem hsj]
    · simp only [Set.indicator_of_notMem hsj, map_zero]
  have hfull :
      (∫ s in I, G s ((EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 s)) =
        ∫ s in J, G s (U.val.1 s) := by
    calc
      _ = ∫ s in I, J.indicator (fun s => G s (U.val.1 s)) s :=
        integral_congr_ae hpoint
      _ = ∫ s in J, G s (U.val.1 s) := by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub]
  calc
    _ = ∫ s in J, G s (U.val.1 s) := by
      rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s in I, G s ((EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 s) :=
      hfull.symm

private theorem energyIdentityLimit_interval_form_split
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b r t : ℝ}
    (hsub : Ioo r t ⊆ Ioo a b) (hrt : r ≤ t)
    (u : Lp V 2 (volume.restrict (Ioo a b)))
    (g F₀ G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hgEq : g + A.timeAction (volume.restrict (Ioo a b)) u = F₀ + G) :
    (∫ s in r..t, g s (u s)) + (∫ s in r..t, A.formOperator s (u s) (u s)) =
      (∫ s in r..t, F₀ s (u s)) + (∫ s in r..t, G s (u s)) := by
  let J : Set ℝ := Ioo r t
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hgnJ : IntegrableOn (fun s => g s (u s)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable (g) u) hsub
  have hGnJ : IntegrableOn (fun s => G s (u s)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable (G) u) hsub
  have hformAEₙ :
      (fun s => A.timeAction μ u s (u s)) =ᵐ[μ]
        (fun s => A.formOperator s (u s) (u s)) := by
    filter_upwards [A.timeAction_apply_ae u] with s hs
    exact congrArg (fun D : V →L[ℝ] ℝ => D (u s)) hs
  have hformJₙ : IntegrableOn (fun s => A.formOperator s (u s) (u s)) J volume :=
    IntegrableOn.mono_set (s := J)
      ((dualPair_integrable (A.timeAction μ u) u).congr hformAEₙ) hsub
  have hpoint :
      (fun s => g s (u s) + A.formOperator s (u s) (u s)) =ᵐ[μ]
        (fun s => F₀ s (u s) + G s (u s)) := by
    have hgLp : g = F₀ + G - A.timeAction μ u := by
      calc
        g = (g + A.timeAction μ u) - A.timeAction μ u := by abel
        _ = _ := by rw [hgEq]
    have hrep : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[μ]
        (fun s => (F₀ + G) s - (A.timeAction μ u) s) :=
      (Lp.ext_iff.mp hgLp).trans (Lp.coeFn_sub (F₀ + G) (A.timeAction μ u))
    filter_upwards [hrep, Lp.coeFn_add F₀ (G), A.timeAction_apply_ae u]
      with s hg hs hform'
    have hv := congrArg (fun D : V →L[ℝ] ℝ => D (u s)) hg
    rw [hv, hs, hform']
    simp only [Pi.add_apply, sub_apply, add_apply]
    ring
  have hpointJ := ae_restrict_of_ae_restrict_of_subset hsub hpoint
  have hsumJ :
      (∫ s in J, g s (u s)) +
        (∫ s in J, A.formOperator s (u s) (u s)) =
      (∫ s in J, F₀ s (u s)) + (∫ s in J, G s (u s)) := by
    rw [← integral_add hgnJ hformJₙ, ← integral_add
      (IntegrableOn.mono_set (s := J) (dualPair_integrable F₀ u) hsub) hGnJ]
    exact integral_congr_ae hpointJ
  simpa only [intervalIntegral.integral_of_le hrt,
    integral_Ioc_eq_integral_Ioo] using hsumJ

/-- Every closed-subinterval identity passes from actual mixed solutions to a
strong energy limit, provided the actual source actions converge as functionals.
The assumptions are the approximation data; no energy identity is assumed for
the limit, and no convergence of the individual dual sources or derivatives is
required. The three returned integrands are explicitly integrable on the
subinterval. -/
theorem approximating_energy_identity_limit
    {V H K : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (Q : V →L[ℝ] K) (a b : ℝ) (hab : a < b)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H)
    (Gₙ : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (gₙ : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hₙ : ℕ → ℝ → H)
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (Fₙ : ℕ → EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (F : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + Gₙ n) k h₀
      (Uₙ n).val.1 (gₙ n) (hₙ n))
    (hlim : ℝ → H) (hlim_cont : ContinuousOn hlim (Icc a b))
    (htrace : TendstoUniformlyOn hₙ hlim atTop (Icc a b))
    (U : EnergyIntersection Q (Ioo a b))
    (hU : Tendsto Uₙ atTop (𝓝 U))
    (hF : Tendsto Fₙ atTop (𝓝 F))
    (hpair : ∀ n (W : EnergyIntersection Q (Ioo a b)),
      (∫ s in Ioo a b, Gₙ n s (W.val.1 s)) = Fₙ n W) :
    ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      IntegrableOn (fun s => F₀ s (U.val.1 s)) (Ioo r t) volume ∧
      IntegrableOn (fun s => A.formOperator s (U.val.1 s) (U.val.1 s))
        (Ioo r t) volume ∧
      IntegrableOn (fun s => ⟪k s, hlim s⟫_ℝ) (Ioo r t) volume ∧
      ((∫ s in r..t, F₀ s (U.val.1 s)) -
        (∫ s in r..t, A.formOperator s (U.val.1 s) (U.val.1 s)) +
        (∫ s in r..t, ⟪k s, hlim s⟫_ℝ) +
        F (EnergyIntersection.timeIndicator U (Ioo r t) measurableSet_Ioo) =
          (1 / 2 : ℝ) * ‖hlim t‖ ^ 2 - (1 / 2 : ℝ) * ‖hlim r‖ ^ 2) := by
  intro r t hr ht hrt
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo r t
  let μ : Measure ℝ := volume.restrict I
  have hsub : J ⊆ I := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hsubIcc : J ⊆ Icc a b := by
    intro s hs
    exact ⟨le_trans hr.1 hs.1.le, le_trans hs.2.le ht.2⟩
  have hF₀global : IntegrableOn (fun s => F₀ s (U.val.1 s)) I volume :=
    dualPair_integrable F₀ U.val.1
  have hformAE :
      (fun s => A.timeAction μ U.val.1 s (U.val.1 s)) =ᵐ[μ]
        (fun s => A.formOperator s (U.val.1 s) (U.val.1 s)) := by
    filter_upwards [A.timeAction_apply_ae U.val.1] with s hs
    exact congrArg (fun D : V →L[ℝ] ℝ => D (U.val.1 s)) hs
  have hformglobal :
      IntegrableOn (fun s => A.formOperator s (U.val.1 s) (U.val.1 s)) I volume :=
    (dualPair_integrable (A.timeAction μ U.val.1) U.val.1).congr hformAE
  have hkglobal : Integrable k μ := (hsol 0).1
  have hinnerglobal : IntegrableOn (fun s => ⟪k s, hlim s⟫_ℝ) I volume :=
    energyIdentityLimit_inner_integrable hab k hkglobal hlim hlim_cont
  have hF₀J := hF₀global.mono_set hsub
  have hformJ := hformglobal.mono_set hsub
  have hinnerJ := hinnerglobal.mono_set hsub
  let P : EnergyIntersection Q I →L[ℝ] Lp V 2 (volume.restrict I) :=
    (ContinuousLinearMap.fst ℝ (Lp V 2 (volume.restrict I))
      (Lp K ∞ (volume.restrict I))).comp (energyIntersection Q I).subtypeL
  have hUfst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U.val.1) := by
    exact (P.continuous.tendsto U).comp hU
  have hF₀nested : Tendsto
      (fun n => ∫ s, F₀ s ((Uₙ n).val.1 s) ∂((volume.restrict I).restrict J)) atTop
      (𝓝 (∫ s, F₀ s (U.val.1 s) ∂((volume.restrict I).restrict J))) :=
    dualPair_setIntegral_tendsto J (fun _ : ℕ => F₀)
      (fun n => (Uₙ n).val.1) F₀ U.val.1 tendsto_const_nhds hUfst
  rw [Measure.restrict_restrict_of_subset hsub] at hF₀nested
  have hF₀set : Tendsto
      (fun n => ∫ s in J, F₀ s ((Uₙ n).val.1 s)) atTop
      (𝓝 (∫ s in J, F₀ s (U.val.1 s))) := hF₀nested
  have hF₀interval : Tendsto
      (fun n => ∫ s in r..t, F₀ s ((Uₙ n).val.1 s)) atTop
      (𝓝 (∫ s in r..t, F₀ s (U.val.1 s))) := by
    simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] using hF₀set
  have hforminterval := measurableEnergyForm_quadratic_intervalIntegral_tendsto
    T A a b (fun n => (Uₙ n).val.1) U.val.1 hUfst r t hr ht hrt
  have hmaxdata : ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, ‖hlim t‖ ≤ ‖hlim c‖ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hlim_cont.norm
  obtain ⟨c, _, hmax⟩ := hmaxdata
  have hlim_bound : ∀ᵐ s ∂volume.restrict J, ‖hlim s‖ ≤ ‖hlim c‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hmax s (hsubIcc hs)
  have htraceJ : TendstoUniformlyOn hₙ hlim atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htrace ε hε] with n hn s hs
    exact hn s (hsubIcc hs)
  have hkJ : Integrable k (volume.restrict J) := by
    have hkJOn : IntegrableOn k J volume :=
      (show IntegrableOn k I volume from hkglobal).mono_set hsub
    exact hkJOn
  have hinnerSet : Tendsto
      (fun n => ∫ s in J, ⟪k s, hₙ n s⟫_ℝ) atTop
      (𝓝 (∫ s in J, ⟪k s, hlim s⟫_ℝ)) := by
    apply l1_inner_tendsto_of_tendstoUniformlyOn volume measurableSet_Ioo k
      hkJ hₙ hlim ?_ ‖hlim c‖ hlim_bound htraceJ
    intro n
    exact ((hsol n).2.2.2.1.mono hsubIcc).aestronglyMeasurable measurableSet_Ioo
  have hinnerinterval : Tendsto
      (fun n => ∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) atTop
      (𝓝 (∫ s in r..t, ⟪k s, hlim s⟫_ℝ)) := by
    simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] using hinnerSet
  have haction := timeIndicator_energyAction_tendsto J measurableSet_Ioo
    Fₙ F Uₙ U hF hU
  have hsum (n : ℕ) := energyIdentityLimit_interval_form_split T A hsub hrt
    (Uₙ n).val.1 (gₙ n) F₀ (Gₙ n) (hsol n).2.2.1
  have henergy : ∀ n,
      (∫ s in r..t, gₙ n s ((Uₙ n).val.1 s)) +
        (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) =
      (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2 := by
    intro n
    have hinnerJₙ : IntegrableOn (fun s => ⟪k s, hₙ n s⟫_ℝ) J volume :=
      (energyIdentityLimit_inner_integrable hab k (hsol n).1 (hₙ n)
        (hsol n).2.2.2.1).mono_set hsub
    have hgnJ : IntegrableOn
        (fun s => gₙ n s ((Uₙ n).val.1 s)) J volume :=
      IntegrableOn.mono_set (s := J) (dualPair_integrable (gₙ n) (Uₙ n).val.1) hsub
    have henergyJ := (hsol n).energy_identity hab r t hr ht hrt
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] at henergyJ
    have henergyJ' :
        (∫ s in J, gₙ n s ((Uₙ n).val.1 s)) +
          (∫ s in J, ⟪k s, hₙ n s⟫_ℝ) =
        (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2 := by
      rw [← integral_add hgnJ hinnerJₙ]
      exact henergyJ
    simpa only [intervalIntegral.integral_of_le hrt,
      integral_Ioc_eq_integral_Ioo] using henergyJ'
  have hsource : ∀ n,
      Fₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo) =
        ∫ s in r..t, Gₙ n s ((Uₙ n).val.1 s) := by
    intro n
    calc
      _ = ∫ s in I, Gₙ n s
          ((EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo).val.1 s) :=
        (hpair n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo)).symm
      _ = ∫ s in r..t, Gₙ n s ((Uₙ n).val.1 s) :=
        (energyIdentityLimit_cutoff_pairing Q (Gₙ n) (Uₙ n) hr ht hrt).symm
  have hidentity : ∀ n,
      (∫ s in r..t, F₀ s ((Uₙ n).val.1 s)) -
        (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s)) +
        (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) +
        Fₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo) =
      (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2 := by
    intro n
    rw [hsource n]
    calc
      _ = ((∫ s in r..t, F₀ s ((Uₙ n).val.1 s)) +
          (∫ s in r..t, Gₙ n s ((Uₙ n).val.1 s))) -
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) := by ring
      _ = ((∫ s in r..t, gₙ n s ((Uₙ n).val.1 s)) +
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s))) -
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) := by rw [← hsum n]
      _ = (∫ s in r..t, gₙ n s ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) := by ring
      _ = _ := henergy n
  have hscalar : Tendsto
      (fun n =>
        (∫ s in r..t, F₀ s ((Uₙ n).val.1 s)) -
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) +
          Fₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo)) atTop
      (𝓝 ((∫ s in r..t, F₀ s (U.val.1 s)) -
        (∫ s in r..t, A.formOperator s (U.val.1 s) (U.val.1 s)) +
        (∫ s in r..t, ⟪k s, hlim s⟫_ℝ) +
        F (EnergyIntersection.timeIndicator U J measurableSet_Ioo))) := by
    exact (((hF₀interval.sub hforminterval).add hinnerinterval).add haction)
  have hright : Tendsto
      (fun n => (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖hlim t‖ ^ 2 - (1 / 2 : ℝ) * ‖hlim r‖ ^ 2)) := by
    have htlim := htrace.tendsto_at ht
    have hrlim := htrace.tendsto_at hr
    exact (tendsto_const_nhds.mul (htlim.norm.pow 2)).sub
      (tendsto_const_nhds.mul (hrlim.norm.pow 2))
  have hevent :
      (fun n =>
        (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2) =ᶠ[atTop]
      (fun n =>
        (∫ s in r..t, F₀ s ((Uₙ n).val.1 s)) -
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪k s, hₙ n s⟫_ℝ) +
          Fₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo)) := by
    exact Filter.Eventually.of_forall fun n => (hidentity n).symm
  have hleft : Tendsto
      (fun n =>
        (1 / 2 : ℝ) * ‖hₙ n t‖ ^ 2 - (1 / 2 : ℝ) * ‖hₙ n r‖ ^ 2) atTop
      (𝓝 ((∫ s in r..t, F₀ s (U.val.1 s)) -
        (∫ s in r..t, A.formOperator s (U.val.1 s) (U.val.1 s)) +
        (∫ s in r..t, ⟪k s, hlim s⟫_ℝ) +
        F (EnergyIntersection.timeIndicator U J measurableSet_Ioo))) :=
    Filter.Tendsto.congr' hevent.symm hscalar
  have hlimit_eq := tendsto_nhds_unique hleft hright
  exact ⟨hF₀J, hformJ, hinnerJ, hlimit_eq⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
