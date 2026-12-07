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

/-! A conditional two-family limit for actual mixed-solution integration by
parts identities. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Interval ENNReal

private theorem crossEnergyIdentityLimit_compact_norm_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a < b) (h : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) :
    ∃ M : ℝ, ∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖h s‖ ≤ M := by
  have hmaxdata : ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, ‖h t‖ ≤ ‖h c‖ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hh.norm
  obtain ⟨c, _, hmax⟩ := hmaxdata
  refine ⟨‖h c‖, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hmax s (Ioo_subset_Icc_self hs)

private theorem crossEnergyIdentityLimit_trace_bound
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (u : Lp V 2 (volume.restrict (Ioo a b))) (h : ℝ → H)
    (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)] (fun s => T.inclusion (u s))) :
    ∃ M : ℝ,
      (∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖h s‖ ≤ M) ∧
      (∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖T.inclusion (u s)‖ ≤ M) ∧
      AEStronglyMeasurable h (volume.restrict (Ioo a b)) := by
  obtain ⟨M, hM⟩ := crossEnergyIdentityLimit_compact_norm_bound hab h hc
  have hinclusion : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M := by
    filter_upwards [hae, hM] with s hs hh
    rw [← hs]
    exact hh
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  exact ⟨M, hM, hinclusion, hmeas⟩

private theorem crossEnergyIdentityLimit_inner_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a < b) (k : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b))) (h : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) :
    IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo a b) volume := by
  obtain ⟨M, hM⟩ := crossEnergyIdentityLimit_compact_norm_bound hab h hh
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    (hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  exact (energy_l1H_pairing_bound (volume.restrict (Ioo a b)) k h hk hmeas M hM).1

private theorem crossEnergyIdentityLimit_cutoff_pairing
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
        J.indicator U.val.1 :=
    EnergyIntersection.timeIndicator_fst_ae U J measurableSet_Ioo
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
      _ = ∫ s in I, J.indicator (fun s => G s (U.val.1 s)) s := integral_congr_ae hpoint
      _ = ∫ s in J, G s (U.val.1 s) := by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub]
  calc
    _ = ∫ s in J, G s (U.val.1 s) := by
      rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s in I, G s ((EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 s) :=
      hfull.symm

private theorem crossEnergyIdentityLimit_dualPair_interval_tendsto
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {l : Filter ι} {a b : ℝ}
    (Fₙ : ι → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (Uₙ : ι → Lp V 2 (volume.restrict (Ioo a b)))
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : Lp V 2 (volume.restrict (Ioo a b)))
    (hF : Tendsto Fₙ l (𝓝 F)) (hU : Tendsto Uₙ l (𝓝 U))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    Tendsto (fun n => ∫ s in r..t, Fₙ n s (Uₙ n s)) l
      (𝓝 (∫ s in r..t, F s (U s))) := by
  let J : Set ℝ := Ioo r t
  have hsub : J ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hpair := dualPair_setIntegral_tendsto J Fₙ Uₙ F U hF hU
  have hpair' :
      Tendsto (fun n => ∫ s, Fₙ n s (Uₙ n s) ∂
        ((volume.restrict (Ioo a b)).restrict J)) l
        (𝓝 (∫ s, F s (U s) ∂((volume.restrict (Ioo a b)).restrict J))) := hpair
  rw [Measure.restrict_restrict_of_subset hsub] at hpair'
  have hset : Tendsto (fun n => ∫ s in J, Fₙ n s (Uₙ n s)) l
      (𝓝 (∫ s in J, F s (U s))) := hpair'
  have hinterval (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))
      ) (W : Lp V 2 (volume.restrict (Ioo a b))) :
      (∫ s in r..t, G s (W s)) = ∫ s in J, G s (W s) := by
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  simpa only [hinterval] using hset

private theorem crossEnergyIdentityLimit_form_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (μ : Measure ℝ) (u v : Lp V 2 μ) :
    Integrable (fun s => A.formOperator s (u s) (v s)) μ := by
  have hrep : (fun s => A.timeAction μ u s (v s)) =ᵐ[μ]
      (fun s => A.formOperator s (u s) (v s)) := by
    filter_upwards [A.timeAction_apply_ae u] with s hs
    exact congrArg (fun D : V →L[ℝ] ℝ => D (v s)) hs
  exact (dualPair_integrable (A.timeAction μ u) v).congr hrep

private theorem crossEnergyIdentityLimit_form_setIntegral_tendsto
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {μ : Measure ℝ} {l : Filter ℕ}
    (S : Set ℝ) (Uₙ Wₙ : ℕ → Lp V 2 μ) (U W : Lp V 2 μ)
    (hU : Tendsto Uₙ l (𝓝 U)) (hW : Tendsto Wₙ l (𝓝 W)) :
    Tendsto (fun n => ∫ s in S, A.formOperator s (Uₙ n s) (Wₙ n s) ∂μ) l
      (𝓝 (∫ s in S, A.formOperator s (U s) (W s) ∂μ)) := by
  have htime : Tendsto (fun n => A.timeAction μ (Uₙ n)) l
      (𝓝 (A.timeAction μ U)) :=
    ((A.timeAction μ).continuous.tendsto U).comp hU
  have hpair := dualPair_setIntegral_tendsto S
    (fun n => A.timeAction μ (Uₙ n)) Wₙ (A.timeAction μ U) W htime hW
  have heq (u v : Lp V 2 μ) :
      (∫ s in S, A.timeAction μ u s (v s) ∂μ) =
        ∫ s in S, A.formOperator s (u s) (v s) ∂μ := by
    apply integral_congr_ae
    exact (A.timeAction_apply_ae u).filter_mono
      (ae_mono Measure.restrict_le_self) |>.mono fun s hs =>
        congrArg (fun D : V →L[ℝ] ℝ => D (v s)) hs
  simpa only [heq] using hpair

private theorem crossEnergyIdentityLimit_form_interval_tendsto
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ}
    (Uₙ Wₙ : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
    (U W : Lp V 2 (volume.restrict (Ioo a b)))
    (hU : Tendsto Uₙ atTop (𝓝 U)) (hW : Tendsto Wₙ atTop (𝓝 W))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    Tendsto (fun n => ∫ s in r..t, A.formOperator s (Uₙ n s) (Wₙ n s)) atTop
      (𝓝 (∫ s in r..t, A.formOperator s (U s) (W s))) := by
  let J : Set ℝ := Ioo r t
  have hsubset : J ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hset := crossEnergyIdentityLimit_form_setIntegral_tendsto T A J
    Uₙ Wₙ U W hU hW
  have hset' :
      Tendsto (fun n => ∫ s, A.formOperator s (Uₙ n s) (Wₙ n s) ∂
        ((volume.restrict (Ioo a b)).restrict J)) atTop
        (𝓝 (∫ s, A.formOperator s (U s) (W s) ∂
          ((volume.restrict (Ioo a b)).restrict J))) := hset
  rw [Measure.restrict_restrict_of_subset hsubset] at hset'
  have hset'' : Tendsto
      (fun n => ∫ s in J, A.formOperator s (Uₙ n s) (Wₙ n s)) atTop
      (𝓝 (∫ s in J, A.formOperator s (U s) (W s))) := hset'
  have hinterval (u v : Lp V 2 (volume.restrict (Ioo a b))) :
      (∫ s in r..t, A.formOperator s (u s) (v s)) =
        ∫ s in J, A.formOperator s (u s) (v s) := by
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  simpa only [hinterval] using hset''

private theorem crossEnergyIdentityLimit_source_balance
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {I J : Set ℝ} (hJ : J ⊆ I)
    (g F₀ G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (u v : Lp V 2 (volume.restrict I))
    (heq : g + A.timeAction (volume.restrict I) u = F₀ + G) :
    IntegrableOn (fun s => g s (v s)) J volume ∧
      IntegrableOn (fun s => A.formOperator s (u s) (v s)) J volume ∧
      IntegrableOn (fun s => F₀ s (v s)) J volume ∧
      IntegrableOn (fun s => G s (v s)) J volume ∧
      ((∫ s in J, g s (v s)) +
          (∫ s in J, A.formOperator s (u s) (v s)) =
        (∫ s in J, F₀ s (v s)) + (∫ s in J, G s (v s))) := by
  let μ : Measure ℝ := volume.restrict I
  have hgLp : g = F₀ + G - A.timeAction μ u := by
    calc
      g = (g + A.timeAction μ u) - A.timeAction μ u := by abel
      _ = _ := by rw [heq]
  have hrep : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[μ]
      (fun s => (F₀ + G) s - (A.timeAction μ u) s) :=
    (Lp.ext_iff.mp hgLp).trans (Lp.coeFn_sub (F₀ + G) (A.timeAction μ u))
  have hpoint :
      (fun s => g s (v s) + A.formOperator s (u s) (v s)) =ᵐ[μ]
        (fun s => F₀ s (v s) + G s (v s)) := by
    filter_upwards [hrep, Lp.coeFn_add F₀ G, A.timeAction_apply_ae u]
      with s hg hsum htime
    have hev := congrArg (fun D : V →L[ℝ] ℝ => D (v s)) hg
    rw [hev, hsum, htime]
    simp only [Pi.add_apply, sub_apply, add_apply]
    ring
  have hpointJ := ae_restrict_of_ae_restrict_of_subset hJ hpoint
  have hformAE : (fun s => A.timeAction μ u s (v s)) =ᵐ[μ]
      (fun s => A.formOperator s (u s) (v s)) := by
    filter_upwards [A.timeAction_apply_ae u] with s hs
    exact congrArg (fun D : V →L[ℝ] ℝ => D (v s)) hs
  have hgJ : IntegrableOn (fun s => g s (v s)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable g v) hJ
  have hformJ : IntegrableOn (fun s => A.formOperator s (u s) (v s)) J volume :=
    IntegrableOn.mono_set (s := J)
      ((dualPair_integrable (A.timeAction μ u) v).congr hformAE) hJ
  have hF₀J : IntegrableOn (fun s => F₀ s (v s)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable F₀ v) hJ
  have hGJ : IntegrableOn (fun s => G s (v s)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable G v) hJ
  refine ⟨hgJ, hformJ, hF₀J, hGJ, ?_⟩
  calc
    (∫ s in J, g s (v s)) + (∫ s in J, A.formOperator s (u s) (v s)) =
        ∫ s in J, (g s (v s) + A.formOperator s (u s) (v s)) :=
      (integral_add hgJ hformJ).symm
    _ = ∫ s in J, (F₀ s (v s) + G s (v s)) := integral_congr_ae hpointJ
    _ = (∫ s in J, F₀ s (v s)) + (∫ s in J, G s (v s)) := integral_add hF₀J hGJ

private theorem crossEnergyIdentityLimit_inner_interval_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b r t : ℝ} (hab : a < b) (hrt : r ≤ t)
    (hsub : Ioo r t ⊆ Ioo a b) (hsubIcc : Ioo r t ⊆ Icc a b)
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hn : ℕ → ℝ → H) (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hcont : ∀ n, ContinuousOn (hn n) (Icc a b))
    (htrace : TendstoUniformlyOn hn h atTop (Icc a b)) :
    IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo r t) volume ∧
      Tendsto (fun n => ∫ s in r..t, ⟪k s, hn n s⟫_ℝ) atTop
        (𝓝 (∫ s in r..t, ⟪k s, h s⟫_ℝ)) := by
  obtain ⟨M, hbound⟩ := crossEnergyIdentityLimit_compact_norm_bound hab h hh
  have hboundJ := ae_restrict_of_ae_restrict_of_subset hsub hbound
  have hkJ : Integrable k (volume.restrict (Ioo r t)) :=
    (show IntegrableOn k (Ioo a b) volume from hk).mono_set hsub
  have htraceJ : TendstoUniformlyOn hn h atTop (Ioo r t) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htrace ε hε] with n hn s hs
    exact hn s (hsubIcc hs)
  have hinner := l1_inner_tendsto_of_tendstoUniformlyOn volume measurableSet_Ioo
    k hkJ hn h (fun n =>
      ((hcont n).mono hsubIcc).aestronglyMeasurable measurableSet_Ioo) M hboundJ htraceJ
  refine ⟨(crossEnergyIdentityLimit_inner_integrable hab k hk h hh).mono_set hsub, ?_⟩
  simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] using hinner

private theorem crossEnergyIdentityLimit_solution_identity
    {E H K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple E H) (A B : MeasurableEnergyForm T) (Q : E →L[ℝ] K)
    {a b : ℝ} (hab : a < b) {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t)
    (hsub : Ioo r t ⊆ Ioo a b)
    (Fᵤ₀ Fᵥ₀ G J₀ g j : Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (kᵤ kᵥ : ℝ → H) (h₀ q₀ : H) (h q : ℝ → H)
    (U V : EnergyIntersection Q (Ioo a b))
    (F P : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hsolᵤ : IsParabolicSolutionL1H T A a b (Fᵤ₀ + G) kᵤ h₀ U.val.1 g h)
    (hsolᵥ : IsParabolicSolutionL1H T B a b (Fᵥ₀ + J₀) kᵥ q₀ V.val.1 j q)
    (hpairᵤ : ∀ W : EnergyIntersection Q (Ioo a b),
      (∫ s in Ioo a b, G s (W.val.1 s)) = F W)
    (hpairᵥ : ∀ W : EnergyIntersection Q (Ioo a b),
      (∫ s in Ioo a b, J₀ s (W.val.1 s)) = P W) :
    (∫ s in r..t, Fᵤ₀ s (V.val.1 s)) +
      (∫ s in r..t, Fᵥ₀ s (U.val.1 s)) -
      (∫ s in r..t, A.formOperator s (U.val.1 s) (V.val.1 s)) -
      (∫ s in r..t, B.formOperator s (V.val.1 s) (U.val.1 s)) +
      (∫ s in r..t, ⟪kᵤ s, q s⟫_ℝ) +
      (∫ s in r..t, ⟪kᵥ s, h s⟫_ℝ) +
      F (EnergyIntersection.timeIndicator V (Ioo r t) measurableSet_Ioo) +
      P (EnergyIntersection.timeIndicator U (Ioo r t) measurableSet_Ioo) =
      ⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ := by
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo r t
  let μ : Measure ℝ := volume.restrict I
  obtain ⟨Mu, hhnorm, hMu, hhmeas⟩ := crossEnergyIdentityLimit_trace_bound T hab
    U.val.1 h hsolᵤ.2.2.2.1 hsolᵤ.2.2.2.2.1
  obtain ⟨Mv, hqnorm, hMv, hqmeas⟩ := crossEnergyIdentityLimit_trace_bound T hab
    V.val.1 q hsolᵥ.2.2.2.1 hsolᵥ.2.2.2.2.1
  let u := U.val.1
  let v := V.val.1
  have hIBP := energy_integration_by_parts_l1H T a b hab u v g j
    kᵤ kᵥ hsolᵤ.1 hsolᵥ.1 hsolᵤ.2.1 hsolᵥ.2.1
    Mu Mv hMu hMv h q hsolᵤ.2.2.2.1
    hsolᵥ.2.2.2.1 hsolᵤ.2.2.2.2.1 hsolᵥ.2.2.2.2.1
    r t hr ht hrt
  have hIBPJ :
      (∫ s in J,
        (g s (v s) + j s (u s) +
          ⟪kᵤ s, q s⟫_ℝ + ⟪kᵥ s, h s⟫_ℝ)) =
        ⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ := by
    simpa only [intervalIntegral.integral_of_le hrt,
      integral_Ioc_eq_integral_Ioo] using hIBP
  have hbalanceU := crossEnergyIdentityLimit_source_balance T A hsub
    g Fᵤ₀ G u v (hsolᵤ.2.2.1)
  have hbalanceV := crossEnergyIdentityLimit_source_balance T B hsub
    j Fᵥ₀ J₀ v u (hsolᵥ.2.2.1)
  have hsourceU :
      F (EnergyIntersection.timeIndicator V J measurableSet_Ioo) =
        ∫ s in J, G s (v s) := by
    calc
      _ = ∫ s in I, G s
          ((EnergyIntersection.timeIndicator V J measurableSet_Ioo).val.1 s) :=
        (hpairᵤ (EnergyIntersection.timeIndicator V J measurableSet_Ioo)).symm
      _ = ∫ s in r..t, G s (v s) :=
        (crossEnergyIdentityLimit_cutoff_pairing Q G V hr ht hrt).symm
      _ = ∫ s in J, G s (v s) := by
        rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  have hsourceV :
      P (EnergyIntersection.timeIndicator U J measurableSet_Ioo) =
        ∫ s in J, J₀ s (u s) := by
    calc
      _ = ∫ s in I, J₀ s
          ((EnergyIntersection.timeIndicator U J measurableSet_Ioo).val.1 s) :=
        (hpairᵥ (EnergyIntersection.timeIndicator U J measurableSet_Ioo)).symm
      _ = ∫ s in r..t, J₀ s (u s) :=
        (crossEnergyIdentityLimit_cutoff_pairing Q J₀ U hr ht hrt).symm
      _ = ∫ s in J, J₀ s (u s) := by
        rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  have hguJ : IntegrableOn (fun s => g s (v s)) J volume := hbalanceU.1
  have hjvJ : IntegrableOn (fun s => j s (u s)) J volume := hbalanceV.1
  have hkuqJ : IntegrableOn (fun s => ⟪kᵤ s, q s⟫_ℝ) J volume :=
    IntegrableOn.mono_set (s := J)
      ((energy_l1H_pairing_bound μ kᵤ q hsolᵤ.1 hqmeas Mv hqnorm).1)
      hsub
  have hkvhJ : IntegrableOn (fun s => ⟪kᵥ s, h s⟫_ℝ) J volume :=
    IntegrableOn.mono_set (s := J)
      ((energy_l1H_pairing_bound μ kᵥ h hsolᵥ.1 hhmeas Mu hhnorm).1)
      hsub
  have hgfJ : IntegrableOn (fun s =>
      (g s (v s) + j s (u s))) J volume := hguJ.add hjvJ
  have hinnerJ : IntegrableOn (fun s =>
      (⟪kᵤ s, q s⟫_ℝ + ⟪kᵥ s, h s⟫_ℝ)) J volume := hkuqJ.add hkvhJ
  have hsplit :
      (∫ s in J,
        (g s (v s) + j s (u s) +
          ⟪kᵤ s, q s⟫_ℝ + ⟪kᵥ s, h s⟫_ℝ)) =
        ((∫ s in J, g s (v s)) + (∫ s in J, j s (u s)) +
          (∫ s in J, ⟪kᵤ s, q s⟫_ℝ) +
          (∫ s in J, ⟪kᵥ s, h s⟫_ℝ)) := by
    calc
      _ = ∫ s in J,
          ((g s (v s) + j s (u s)) +
            (⟪kᵤ s, q s⟫_ℝ + ⟪kᵥ s, h s⟫_ℝ)) := by
        apply integral_congr_ae
        filter_upwards [] with s
        ring
      _ = (∫ s in J, (g s (v s) + j s (u s))) +
          (∫ s in J, (⟪kᵤ s, q s⟫_ℝ + ⟪kᵥ s, h s⟫_ℝ)) :=
        integral_add hgfJ hinnerJ
      _ = _ := by
        rw [integral_add hguJ hjvJ, integral_add hkuqJ hkvhJ]
        ring
  have hwhole := hsplit.symm.trans hIBPJ
  have hbalanced :
      (∫ s in J, Fᵤ₀ s (v s)) + (∫ s in J, Fᵥ₀ s (u s)) -
        (∫ s in J, A.formOperator s (u s) (v s)) -
        (∫ s in J, B.formOperator s (v s) (u s)) +
        (∫ s in J, ⟪kᵤ s, q s⟫_ℝ) +
        (∫ s in J, ⟪kᵥ s, h s⟫_ℝ) +
        F (EnergyIntersection.timeIndicator V J measurableSet_Ioo) +
        P (EnergyIntersection.timeIndicator U J measurableSet_Ioo) =
        ⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ := by
    calc
      _ = ((∫ s in J, Fᵤ₀ s (v s)) + (∫ s in J, G s (v s)) -
            (∫ s in J, A.formOperator s (u s) (v s))) +
          ((∫ s in J, Fᵥ₀ s (u s)) + (∫ s in J, J₀ s (u s)) -
            (∫ s in J, B.formOperator s (v s) (u s))) +
          (∫ s in J, ⟪kᵤ s, q s⟫_ℝ) +
          (∫ s in J, ⟪kᵥ s, h s⟫_ℝ) := by
        rw [hsourceU, hsourceV]
        ring
      _ = ((∫ s in J, g s (v s)) +
            (∫ s in J, A.formOperator s (u s) (v s)) -
            (∫ s in J, A.formOperator s (u s) (v s))) +
          ((∫ s in J, j s (u s)) +
            (∫ s in J, B.formOperator s (v s) (u s)) -
            (∫ s in J, B.formOperator s (v s) (u s))) +
          (∫ s in J, ⟪kᵤ s, q s⟫_ℝ) +
          (∫ s in J, ⟪kᵥ s, h s⟫_ℝ) := by
        rw [← hbalanceU.2.2.2.2, ← hbalanceV.2.2.2.2]
      _ = (∫ s in J, g s (v s)) + (∫ s in J, j s (u s)) +
            (∫ s in J, ⟪kᵤ s, q s⟫_ℝ) +
            (∫ s in J, ⟪kᵥ s, h s⟫_ℝ) := by ring
      _ = _ := hwhole
  simpa only [intervalIntegral.integral_of_le hrt,
    integral_Ioc_eq_integral_Ioo] using hbalanced

/-- A generic two-family limit of the actual mixed-solution integration by
parts identity. Each approximating path is an `IsParabolicSolutionL1H`; the
only forcing convergence used is the operator-norm convergence of the actual
energy functionals in `Fₙ` and `Pₙ`. No identity is postulated for the limit,
and no convergence of the individual dual derivatives is assumed. The returned
conjuncts explicitly certify integrability of all six limit integrands. -/
theorem approximating_energy_integration_by_parts_limit
    {E H K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple E H) (A B : MeasurableEnergyForm T)
    (Q : E →L[ℝ] K) (a b : ℝ) (hab : a < b)
    (Fᵤ₀ Fᵥ₀ : Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (kᵤ kᵥ : ℝ → H) (h₀ q₀ : H)
    (Gₙ Jₙ : ℕ → Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (gₙ jₙ : ℕ → Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hₙ qₙ : ℕ → ℝ → H)
    (Uₙ Vₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (Fₙ Pₙ : ℕ → EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (F P : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hsolᵤ : ∀ n, IsParabolicSolutionL1H T A a b (Fᵤ₀ + Gₙ n) kᵤ h₀
      (Uₙ n).val.1 (gₙ n) (hₙ n))
    (hsolᵥ : ∀ n, IsParabolicSolutionL1H T B a b (Fᵥ₀ + Jₙ n) kᵥ q₀
      (Vₙ n).val.1 (jₙ n) (qₙ n))
    (hpairᵤ : ∀ n (W : EnergyIntersection Q (Ioo a b)),
      (∫ s in Ioo a b, Gₙ n s (W.val.1 s)) = Fₙ n W)
    (hpairᵥ : ∀ n (W : EnergyIntersection Q (Ioo a b)),
      (∫ s in Ioo a b, Jₙ n s (W.val.1 s)) = Pₙ n W)
    (U V : EnergyIntersection Q (Ioo a b))
    (hU : Tendsto Uₙ atTop (𝓝 U)) (hV : Tendsto Vₙ atTop (𝓝 V))
    (hF : Tendsto Fₙ atTop (𝓝 F)) (hP : Tendsto Pₙ atTop (𝓝 P))
    (h : ℝ → H) (q : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (htrace : TendstoUniformlyOn hₙ h atTop (Icc a b))
    (qtrace : TendstoUniformlyOn qₙ q atTop (Icc a b)) :
    ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      IntegrableOn (fun s => Fᵤ₀ s (V.val.1 s)) (Ioo r t) volume ∧
      IntegrableOn (fun s => Fᵥ₀ s (U.val.1 s)) (Ioo r t) volume ∧
      IntegrableOn (fun s => A.formOperator s (U.val.1 s) (V.val.1 s))
        (Ioo r t) volume ∧
      IntegrableOn (fun s => B.formOperator s (V.val.1 s) (U.val.1 s))
        (Ioo r t) volume ∧
      IntegrableOn (fun s => ⟪kᵤ s, q s⟫_ℝ) (Ioo r t) volume ∧
      IntegrableOn (fun s => ⟪kᵥ s, h s⟫_ℝ) (Ioo r t) volume ∧
      ((∫ s in r..t, Fᵤ₀ s (V.val.1 s)) +
        (∫ s in r..t, Fᵥ₀ s (U.val.1 s)) -
        (∫ s in r..t, A.formOperator s (U.val.1 s) (V.val.1 s)) -
        (∫ s in r..t, B.formOperator s (V.val.1 s) (U.val.1 s)) +
        (∫ s in r..t, ⟪kᵤ s, q s⟫_ℝ) +
        (∫ s in r..t, ⟪kᵥ s, h s⟫_ℝ) +
        F (EnergyIntersection.timeIndicator V (Ioo r t) measurableSet_Ioo) +
        P (EnergyIntersection.timeIndicator U (Ioo r t) measurableSet_Ioo) =
        ⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ) := by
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
  let first : EnergyIntersection Q I →L[ℝ] Lp E 2 μ :=
    (ContinuousLinearMap.fst ℝ (Lp E 2 μ) (Lp K ∞ μ)).comp
      (energyIntersection Q I).subtypeL
  have hUfst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U.val.1) := by
    exact (first.continuous.tendsto U).comp hU
  have hVfst : Tendsto (fun n => (Vₙ n).val.1) atTop (𝓝 V.val.1) := by
    exact (first.continuous.tendsto V).comp hV
  have hFᵤV := crossEnergyIdentityLimit_dualPair_interval_tendsto
    (fun _ : ℕ => Fᵤ₀) (fun n => (Vₙ n).val.1) Fᵤ₀ V.val.1
    tendsto_const_nhds hVfst r t hr ht hrt
  have hFᵥU := crossEnergyIdentityLimit_dualPair_interval_tendsto
    (fun _ : ℕ => Fᵥ₀) (fun n => (Uₙ n).val.1) Fᵥ₀ U.val.1
    tendsto_const_nhds hUfst r t hr ht hrt
  have hformA := crossEnergyIdentityLimit_form_interval_tendsto
    T A (fun n => (Uₙ n).val.1) (fun n => (Vₙ n).val.1) U.val.1 V.val.1
    hUfst hVfst r t hr ht hrt
  have hformB := crossEnergyIdentityLimit_form_interval_tendsto
    T B (fun n => (Vₙ n).val.1) (fun n => (Uₙ n).val.1) V.val.1 U.val.1
    hVfst hUfst r t hr ht hrt
  obtain ⟨hinnerᵤJ, hinnerᵤinterval⟩ := crossEnergyIdentityLimit_inner_interval_tendsto
    hab hrt hsub hsubIcc kᵤ (hsolᵤ 0).1 qₙ q hq (fun n => (hsolᵥ n).2.2.2.1) qtrace
  obtain ⟨hinnerᵥJ, hinnerᵥinterval⟩ := crossEnergyIdentityLimit_inner_interval_tendsto
    hab hrt hsub hsubIcc kᵥ (hsolᵥ 0).1 hₙ h hh (fun n => (hsolᵤ n).2.2.2.1) htrace
  have hactionF := timeIndicator_energyAction_tendsto J measurableSet_Ioo
    Fₙ F Vₙ V hF hV
  have hactionP := timeIndicator_energyAction_tendsto J measurableSet_Ioo
    Pₙ P Uₙ U hP hU
  have hscalar : Tendsto
      (fun n =>
        (∫ s in r..t, Fᵤ₀ s ((Vₙ n).val.1 s)) +
          (∫ s in r..t, Fᵥ₀ s ((Uₙ n).val.1 s)) -
          (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Vₙ n).val.1 s)) -
          (∫ s in r..t, B.formOperator s ((Vₙ n).val.1 s) ((Uₙ n).val.1 s)) +
          (∫ s in r..t, ⟪kᵤ s, qₙ n s⟫_ℝ) +
          (∫ s in r..t, ⟪kᵥ s, hₙ n s⟫_ℝ) +
          Fₙ n (EnergyIntersection.timeIndicator (Vₙ n) J measurableSet_Ioo) +
          Pₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo)) atTop
      (𝓝 (
        (∫ s in r..t, Fᵤ₀ s (V.val.1 s)) +
          (∫ s in r..t, Fᵥ₀ s (U.val.1 s)) -
          (∫ s in r..t, A.formOperator s (U.val.1 s) (V.val.1 s)) -
          (∫ s in r..t, B.formOperator s (V.val.1 s) (U.val.1 s)) +
          (∫ s in r..t, ⟪kᵤ s, q s⟫_ℝ) +
          (∫ s in r..t, ⟪kᵥ s, h s⟫_ℝ) +
          F (EnergyIntersection.timeIndicator V J measurableSet_Ioo) +
          P (EnergyIntersection.timeIndicator U J measurableSet_Ioo))) := by
    exact ((((((hFᵤV.add hFᵥU).sub hformA).sub hformB).add hinnerᵤinterval).add
      hinnerᵥinterval).add hactionF).add hactionP
  have hidentity (n : ℕ) := crossEnergyIdentityLimit_solution_identity T A B Q
    hab hr ht hrt hsub Fᵤ₀ Fᵥ₀ (Gₙ n) (Jₙ n) (gₙ n) (jₙ n)
    kᵤ kᵥ h₀ q₀ (hₙ n) (qₙ n) (Uₙ n) (Vₙ n) (Fₙ n) (Pₙ n)
    (hsolᵤ n) (hsolᵥ n) (hpairᵤ n) (hpairᵥ n)
  have hright : Tendsto
      (fun n => ⟪hₙ n t, qₙ n t⟫_ℝ - ⟪hₙ n r, qₙ n r⟫_ℝ) atTop
      (𝓝 (⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ)) := by
    have htt := htrace.tendsto_at ht
    have hqt := qtrace.tendsto_at ht
    have htr := htrace.tendsto_at hr
    have hqr := qtrace.tendsto_at hr
    exact (htt.inner hqt).sub (htr.inner hqr)
  have hevent :
      (fun n => ⟪hₙ n t, qₙ n t⟫_ℝ - ⟪hₙ n r, qₙ n r⟫_ℝ) =ᶠ[atTop]
        (fun n =>
          (∫ s in r..t, Fᵤ₀ s ((Vₙ n).val.1 s)) +
            (∫ s in r..t, Fᵥ₀ s ((Uₙ n).val.1 s)) -
            (∫ s in r..t, A.formOperator s ((Uₙ n).val.1 s) ((Vₙ n).val.1 s)) -
            (∫ s in r..t, B.formOperator s ((Vₙ n).val.1 s) ((Uₙ n).val.1 s)) +
            (∫ s in r..t, ⟪kᵤ s, qₙ n s⟫_ℝ) +
            (∫ s in r..t, ⟪kᵥ s, hₙ n s⟫_ℝ) +
            Fₙ n (EnergyIntersection.timeIndicator (Vₙ n) J measurableSet_Ioo) +
            Pₙ n (EnergyIntersection.timeIndicator (Uₙ n) J measurableSet_Ioo)) :=
    Filter.Eventually.of_forall fun n => (hidentity n).symm
  have hleft : Tendsto
      (fun n => ⟪hₙ n t, qₙ n t⟫_ℝ - ⟪hₙ n r, qₙ n r⟫_ℝ) atTop
      (𝓝 (
        (∫ s in r..t, Fᵤ₀ s (V.val.1 s)) +
          (∫ s in r..t, Fᵥ₀ s (U.val.1 s)) -
          (∫ s in r..t, A.formOperator s (U.val.1 s) (V.val.1 s)) -
          (∫ s in r..t, B.formOperator s (V.val.1 s) (U.val.1 s)) +
          (∫ s in r..t, ⟪kᵤ s, q s⟫_ℝ) +
          (∫ s in r..t, ⟪kᵥ s, h s⟫_ℝ) +
          F (EnergyIntersection.timeIndicator V J measurableSet_Ioo) +
          P (EnergyIntersection.timeIndicator U J measurableSet_Ioo))) :=
    Filter.Tendsto.congr' hevent.symm hscalar
  have hlimit_eq := tendsto_nhds_unique hleft hright
  have hFᵤglobal : IntegrableOn (fun s => Fᵤ₀ s (V.val.1 s)) I volume :=
    dualPair_integrable Fᵤ₀ V.val.1
  have hFᵥglobal : IntegrableOn (fun s => Fᵥ₀ s (U.val.1 s)) I volume :=
    dualPair_integrable Fᵥ₀ U.val.1
  have hformAglobal : IntegrableOn
      (fun s => A.formOperator s (U.val.1 s) (V.val.1 s)) I volume :=
    crossEnergyIdentityLimit_form_integrable T A μ U.val.1 V.val.1
  have hformBglobal : IntegrableOn
      (fun s => B.formOperator s (V.val.1 s) (U.val.1 s)) I volume :=
    crossEnergyIdentityLimit_form_integrable T B μ V.val.1 U.val.1
  exact ⟨IntegrableOn.mono_set (s := J) hFᵤglobal hsub,
    IntegrableOn.mono_set (s := J) hFᵥglobal hsub,
    IntegrableOn.mono_set (s := J) hformAglobal hsub,
    IntegrableOn.mono_set (s := J) hformBglobal hsub,
    hinnerᵤJ, hinnerᵥJ, hlimit_eq⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
