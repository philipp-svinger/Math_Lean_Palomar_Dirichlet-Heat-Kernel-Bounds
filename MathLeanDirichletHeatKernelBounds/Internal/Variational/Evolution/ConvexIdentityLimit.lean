/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConvexIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L1UniformPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyConvergence

/-! Conditional passage of actual nonlinear potential balances to a strong
energy limit with convergent represented source functionals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Interval ENNReal

private theorem convexIdentityLimit_cutoff_pairing
    {V K : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {Q : V →L[ℝ] K} {a b r t : ℝ}
    (P : V → V) (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (R : EnergyIntersection Q (Ioo a b) → EnergyIntersection Q (Ioo a b))
    (hR : ∀ W, (R W).val.1 =ᵐ[volume.restrict (Ioo a b)]
      (fun s => P (W.val.1 s)))
    (F : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hpair : ∀ W : EnergyIntersection Q (Ioo a b),
      (∫ s in Ioo a b, G s (W.val.1 s)) = F W)
    (U : EnergyIntersection Q (Ioo a b))
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    F (EnergyIntersection.timeIndicator (R U) (Ioo r t) measurableSet_Ioo) =
      ∫ s in r..t, G s (P (U.val.1 s)) := by
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo r t
  let W := EnergyIntersection.timeIndicator (R U) J measurableSet_Ioo
  have hsub : J ⊆ I := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hcut : W.val.1 =ᵐ[volume.restrict I] J.indicator (R U).val.1 := by
    exact EnergyIntersection.timeIndicator_fst_ae (R U) J measurableSet_Ioo
  have hpoint :
      (fun s => G s (W.val.1 s)) =ᵐ[volume.restrict I]
        (fun s => J.indicator (fun s => G s (P (U.val.1 s))) s) := by
    filter_upwards [hcut, hR U] with s hcut hRU
    rw [hcut]
    by_cases hs : s ∈ J
    · simp only [Set.indicator_of_mem hs, hRU]
    · simp only [Set.indicator_of_notMem hs, map_zero]
  have hfull :
      (∫ s in I, G s (W.val.1 s)) = ∫ s in J, G s (P (U.val.1 s)) := by
    calc
      _ = ∫ s in I, J.indicator (fun s => G s (P (U.val.1 s))) s :=
        integral_congr_ae hpoint
      _ = ∫ s in J, G s (P (U.val.1 s)) := by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub]
  have hinterval :
      (∫ s in r..t, G s (P (U.val.1 s))) =
        ∫ s in J, G s (P (U.val.1 s)) := by
    simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo, J]
  calc
    _ = ∫ s in I, G s (W.val.1 s) := (hpair W).symm
    _ = ∫ s in J, G s (P (U.val.1 s)) := hfull
    _ = ∫ s in r..t, G s (P (U.val.1 s)) := hinterval.symm

/-- Every ordered-subinterval nonlinear potential balance passes from actual
mixed solutions to a strong energy limit when their represented source
functionals converge in operator norm. The transform `R` records the actual
energy-intersection realization of the nonlinear test. No convergence of the
approximating dual sources or their auxiliary traces is assumed. -/
theorem approximating_convex_identity_limit
    {V H K : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (Q : V →L[ℝ] K) (a b : ℝ) (hab : a < b)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (Ψ : H → ℝ) (hΨcont : Continuous Ψ)
    (hΨ : ∀ x, HasFDerivAt Ψ (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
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
    (R : EnergyIntersection Q (Ioo a b) → EnergyIntersection Q (Ioo a b))
    (hRcont : Continuous R)
    (hR : ∀ W, (R W).val.1 =ᵐ[volume.restrict (Ioo a b)]
      (fun s => P (W.val.1 s)))
    (hF : Tendsto Fₙ atTop (𝓝 F))
    (hpair : ∀ n (W : EnergyIntersection Q (Ioo a b)),
      (∫ s in Ioo a b, Gₙ n s (W.val.1 s)) = Fₙ n W) :
    ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      IntegrableOn (fun s => F₀ s (P (U.val.1 s))) (Ioo r t) volume ∧
      IntegrableOn (fun s => A.formOperator s (U.val.1 s) (P (U.val.1 s)))
        (Ioo r t) volume ∧
      IntegrableOn (fun s => ⟪k s, PH (hlim s)⟫_ℝ) (Ioo r t) volume ∧
      (Ψ (hlim t) - Ψ (hlim r) +
        (∫ s in r..t, A.formOperator s (U.val.1 s) (P (U.val.1 s))) =
        (∫ s in r..t, F₀ s (P (U.val.1 s))) +
          F (EnergyIntersection.timeIndicator (R U) (Ioo r t) measurableSet_Ioo) +
          (∫ s in r..t, ⟪k s, PH (hlim s)⟫_ℝ)) := by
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
  have hkglobal : Integrable k μ := (hsol 0).1
  have hpotentialIntegrable := energy_potential_chain_rule_l1H_pair_integrable
    a b P hP hbound PH hPH hPH0 U.val.1 F₀ k hkglobal hlim hlim_cont
  have hF₀global : IntegrableOn
      (fun s => F₀ s (P (U.val.1 s))) I volume := hpotentialIntegrable.1
  have hformglobal : IntegrableOn
      (fun s => A.formOperator s (U.val.1 s) (P (U.val.1 s))) I volume :=
    measurableEnergyForm_nonlinear_pair_integrable T A μ P hP hbound U.val.1
  have hinnerglobal : IntegrableOn
      (fun s => ⟪k s, PH (hlim s)⟫_ℝ) I volume := hpotentialIntegrable.2
  have hF₀J := hF₀global.mono_set hsub
  have hformJ := hformglobal.mono_set hsub
  have hinnerJ := hinnerglobal.mono_set hsub
  let first : EnergyIntersection Q I →L[ℝ] Lp V 2 μ :=
    (ContinuousLinearMap.fst ℝ (Lp V 2 μ) (Lp K ∞ μ)).comp
      (energyIntersection Q I).subtypeL
  have hUfst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U.val.1) := by
    exact (first.continuous.tendsto U).comp hU
  have hF₀interval := normDecreasingComposition_pair_intervalIntegral_tendsto
    a b P hP hbound (fun _ : ℕ => F₀) (fun n => (Uₙ n).val.1) F₀ U.val.1
    tendsto_const_nhds hUfst r t hr ht hrt
  have hforminterval := measurableEnergyForm_nonlinear_intervalIntegral_tendsto
    T A a b P hP hbound (fun n => (Uₙ n).val.1) U.val.1 hUfst r t hr ht hrt
  have hmaxdata : ∃ c ∈ Icc a b, ∀ s ∈ Icc a b,
      ‖PH (hlim s)‖ ≤ ‖PH (hlim c)‖ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
      (hPH.continuous.comp_continuousOn hlim_cont).norm
  obtain ⟨c, _, hmax⟩ := hmaxdata
  have hPHbound : ∀ᵐ s ∂volume.restrict J, ‖PH (hlim s)‖ ≤ ‖PH (hlim c)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hmax s (hsubIcc hs)
  have htraceJ : TendstoUniformlyOn
      (fun n s => PH (hₙ n s)) (fun s => PH (hlim s)) atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htrace ε hε] with n hn s hs
    calc
      dist (PH (hlim s)) (PH (hₙ n s)) ≤
          (1 : ℝ) * dist (hlim s) (hₙ n s) := hPH.dist_le_mul _ _
      _ < ε := by simpa only [one_mul] using hn s (hsubIcc hs)
  have hkJ : Integrable k (volume.restrict J) := by
    have hkJOn : IntegrableOn k J volume :=
      (show IntegrableOn k I volume from hkglobal).mono_set hsub
    exact hkJOn
  have hinnerSet : Tendsto
      (fun n => ∫ s in J, ⟪k s, PH (hₙ n s)⟫_ℝ) atTop
      (𝓝 (∫ s in J, ⟪k s, PH (hlim s)⟫_ℝ)) := by
    apply l1_inner_tendsto_of_tendstoUniformlyOn volume measurableSet_Ioo
      k hkJ (fun n s => PH (hₙ n s)) (fun s => PH (hlim s)) ?_
      ‖PH (hlim c)‖ hPHbound htraceJ
    intro n
    exact ((hPH.continuous.comp_continuousOn (hsol n).2.2.2.1).mono
      hsubIcc).aestronglyMeasurable measurableSet_Ioo
  have hinnerinterval : Tendsto
      (fun n => ∫ s in r..t, ⟪k s, PH (hₙ n s)⟫_ℝ) atTop
      (𝓝 (∫ s in r..t, ⟪k s, PH (hlim s)⟫_ℝ)) := by
    simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
      using hinnerSet
  have hRU : Tendsto (fun n => R (Uₙ n)) atTop (𝓝 (R U)) :=
    (hRcont.tendsto U).comp hU
  have haction := timeIndicator_energyAction_tendsto J measurableSet_Ioo
    Fₙ F (fun n => R (Uₙ n)) (R U) hF hRU
  have hF₀nJ : ∀ n, IntegrableOn
      (fun s => F₀ s (P ((Uₙ n).val.1 s))) J volume := by
    intro n
    exact IntegrableOn.mono_set (s := J)
      (normDecreasingComposition_pair_integrable P hP hbound (Uₙ n).val.1 F₀) hsub
  have hGₙJ : ∀ n, IntegrableOn
      (fun s => Gₙ n s (P ((Uₙ n).val.1 s))) J volume := by
    intro n
    exact IntegrableOn.mono_set (s := J)
      (normDecreasingComposition_pair_integrable P hP hbound (Uₙ n).val.1 (Gₙ n)) hsub
  have hsplit : ∀ n,
      (∫ s in r..t, (F₀ + Gₙ n) s (P ((Uₙ n).val.1 s))) =
        (∫ s in r..t, F₀ s (P ((Uₙ n).val.1 s))) +
          (∫ s in r..t, Gₙ n s (P ((Uₙ n).val.1 s))) := by
    intro n
    have hpoint :
        (fun s => (F₀ + Gₙ n) s (P ((Uₙ n).val.1 s))) =ᵐ[μ]
          (fun s => F₀ s (P ((Uₙ n).val.1 s)) +
            Gₙ n s (P ((Uₙ n).val.1 s))) := by
      filter_upwards [Lp.coeFn_add F₀ (Gₙ n)] with s hs
      rw [hs]
      simp only [Pi.add_apply, add_apply]
    have hpointJ := ae_restrict_of_ae_restrict_of_subset hsub hpoint
    have hsplitJ :
        (∫ s in J, (F₀ + Gₙ n) s (P ((Uₙ n).val.1 s))) =
          (∫ s in J, F₀ s (P ((Uₙ n).val.1 s))) +
            (∫ s in J, Gₙ n s (P ((Uₙ n).val.1 s))) := by
      rw [← integral_add (hF₀nJ n) (hGₙJ n)]
      exact integral_congr_ae hpointJ
    simpa only [intervalIntegral.integral_of_le hrt,
      integral_Ioc_eq_integral_Ioo] using hsplitJ
  have hsource : ∀ n,
      Fₙ n (EnergyIntersection.timeIndicator (R (Uₙ n)) J measurableSet_Ioo) =
        ∫ s in r..t, Gₙ n s (P ((Uₙ n).val.1 s)) := by
    intro n
    exact convexIdentityLimit_cutoff_pairing P (Gₙ n) R hR (Fₙ n)
      (hpair n) (Uₙ n) hr ht hrt
  have hidentity : ∀ n,
      Ψ (hₙ n t) - Ψ (hₙ n r) +
        (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s)
          (P ((Uₙ n).val.1 s))) =
        (∫ s in r..t, F₀ s (P ((Uₙ n).val.1 s))) +
          Fₙ n (EnergyIntersection.timeIndicator (R (Uₙ n)) J measurableSet_Ioo) +
          (∫ s in r..t, ⟪k s, PH (hₙ n s)⟫_ℝ) := by
    intro n
    have hb := (hsol n).potential_balance hab P hP hbound PH hPH hPH0
      Ψ hΨcont hΨ hcompat r t hr ht hrt
    rw [hsplit n, ← hsource n] at hb
    exact hb
  have hΨt : Tendsto (fun n => Ψ (hₙ n t)) atTop (𝓝 (Ψ (hlim t))) :=
    (hΨcont.tendsto (hlim t)).comp (htrace.tendsto_at ht)
  have hΨr : Tendsto (fun n => Ψ (hₙ n r)) atTop (𝓝 (Ψ (hlim r))) :=
    (hΨcont.tendsto (hlim r)).comp (htrace.tendsto_at hr)
  have hleft : Tendsto
      (fun n => Ψ (hₙ n t) - Ψ (hₙ n r) +
        (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s)
          (P ((Uₙ n).val.1 s)))) atTop
      (𝓝 (Ψ (hlim t) - Ψ (hlim r) +
        (∫ s in r..t, A.formOperator s (U.val.1 s) (P (U.val.1 s))))) := by
    exact ((hΨt.sub hΨr).add hforminterval)
  have hright : Tendsto
      (fun n => (∫ s in r..t, F₀ s (P ((Uₙ n).val.1 s))) +
        Fₙ n (EnergyIntersection.timeIndicator (R (Uₙ n)) J measurableSet_Ioo) +
        (∫ s in r..t, ⟪k s, PH (hₙ n s)⟫_ℝ)) atTop
      (𝓝 ((∫ s in r..t, F₀ s (P (U.val.1 s))) +
        F (EnergyIntersection.timeIndicator (R U) J measurableSet_Ioo) +
        (∫ s in r..t, ⟪k s, PH (hlim s)⟫_ℝ))) := by
    exact ((hF₀interval.add haction).add hinnerinterval)
  have hevent :
      (fun n => Ψ (hₙ n t) - Ψ (hₙ n r) +
        (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s)
          (P ((Uₙ n).val.1 s)))) =ᶠ[atTop]
      (fun n => (∫ s in r..t, F₀ s (P ((Uₙ n).val.1 s))) +
        Fₙ n (EnergyIntersection.timeIndicator (R (Uₙ n)) J measurableSet_Ioo) +
        (∫ s in r..t, ⟪k s, PH (hₙ n s)⟫_ℝ)) :=
    Filter.Eventually.of_forall hidentity
  have hleft' := Filter.Tendsto.congr' hevent.symm hright
  have hlimit_eq := tendsto_nhds_unique hleft hleft'
  exact ⟨hF₀J, hformJ, hinnerJ, hlimit_eq⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
