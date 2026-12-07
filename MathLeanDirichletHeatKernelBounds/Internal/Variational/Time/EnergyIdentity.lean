/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace

/-! W energy identities and integration by parts for the Hilbert triple. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The energy balance for the full time interval, with both original endpoints. -/
theorem energy_identity_full (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    (∫ s in Ioo a b, g s (u s)) =
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ b‖ ^ 2 -
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ a‖ ^ 2 := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, hu₀, _, hs, hd, hconv, hcauchy⟩ :=
    energyApprox_uniform_cauchy T a b hab u g hw
  let U (n : ℕ) : ℝ → V :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (u₀ : ℝ → V)
  let G (n : ℕ) : ℝ → V →L[ℝ] ℝ :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (g₀ : ℝ → V →L[ℝ] ℝ)
  let p : energyTimeSubmodule T a b := ⟨(u, g), hw⟩
  have hgraph := energyApprox_graph_tendsto T a b u g U G
    (fun n => (hs n).2.2.1) (fun n => (hs n).2.2.2) hconv
  obtain ⟨h, hcont, hunif⟩ := energyApprox_continuous_limit T a b U
    (fun n => (hs n).1.continuous) hcauchy
  have hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s)) := by
    have hae₀ := ae_restrict_of_ae (s := Ioo a b) (timeMollify_ae_tendsto u₀)
    filter_upwards [hae₀, hu₀, ae_restrict_mem measurableSet_Ioo] with t ht htu htJ
    have hpt : Tendsto (fun n => T.inclusion (U n t)) atTop (nhds (h t)) :=
      hunif.tendsto_at (Ioo_subset_Icc_self htJ)
    have hpt' := T.inclusion.continuous.tendsto (u₀ t) |>.comp ht
    exact (tendsto_nhds_unique hpt hpt').trans (congrArg T.inclusion htu)
  have heq : EqOn h (energyTraceRep T a b hab p) (Icc a b) :=
    energyTrace_unique T a b hab u h (energyTraceRep T a b hab p)
      hcont (energyTraceRep_spec T a b hab p).1 hae
      (energyTraceRep_spec T a b hab p).2
  have hpairLp := dualPair_integral_tendsto
    (fun n => ((hs n).2.2.2).toLp (G n))
    (fun n => ((hs n).2.2.1).toLp (U n)) g u hgraph.2 hgraph.1
  have hpair : Tendsto (fun n => ∫ s in Ioo a b, G n s (U n s))
      atTop (nhds (∫ s in Ioo a b, g s (u s))) := by
    apply hpairLp.congr
    intro n
    apply integral_congr_ae
    filter_upwards [((hs n).2.2.1).coeFn_toLp,
      ((hs n).2.2.2).coeFn_toLp] with t hu' hg'
    rw [hu', hg']
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have hsmooth (n : ℕ) (hn : N ≤ n) :
      (∫ s in Ioo a b, G n s (U n s)) =
        (1 / 2 : ℝ) * ‖T.inclusion (U n b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (U n a)‖ ^ 2 := by
    have hi := smooth_energy_identity_local T a b (U n) (G n)
      (hs n).1 (hs n).2.1.continuous (hN n hn)
      a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    simpa only [intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] using hi
  have hb : Tendsto (fun n => T.inclusion (U n b)) atTop
      (nhds (energyTraceRep T a b hab p b)) := by
    simpa only [heq ⟨hab.le, le_rfl⟩] using
      hunif.tendsto_at ⟨hab.le, le_rfl⟩
  have ha : Tendsto (fun n => T.inclusion (U n a)) atTop
      (nhds (energyTraceRep T a b hab p a)) := by
    simpa only [heq ⟨le_rfl, hab.le⟩] using
      hunif.tendsto_at ⟨le_rfl, hab.le⟩
  have hrhs : Tendsto
      (fun n => (1 / 2 : ℝ) * ‖T.inclusion (U n b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (U n a)‖ ^ 2)
      atTop (nhds ((1 / 2 : ℝ) * ‖energyTraceRep T a b hab p b‖ ^ 2 -
        (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p a‖ ^ 2)) := by
    exact ((tendsto_const_nhds.mul (hb.norm.pow 2)).sub
      (tendsto_const_nhds.mul (ha.norm.pow 2)))
  have hev : (fun n => ∫ s in Ioo a b, G n s (U n s)) =ᶠ[atTop]
      (fun n => (1 / 2 : ℝ) * ‖T.inclusion (U n b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (U n a)‖ ^ 2) := by
    exact eventually_atTop.2 ⟨N, fun n hn => hsmooth n hn⟩
  simpa only [p] using tendsto_nhds_unique hpair (Filter.Tendsto.congr' hev.symm hrhs)

/-- The exact W energy balance on every closed subinterval, including endpoints. -/
theorem energy_identity (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, g s (u s)) =
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ t‖ ^ 2 -
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ r‖ ^ 2 := by
  rcases eq_or_lt_of_le hrt with heq | hlt
  · subst t
    simp
  · obtain ⟨u', g', hw', hue, hge, hEq⟩ :=
      energyTrace_restrict T a b r t hab hr.1 hlt ht.2 u g hw
    have hInt : (∫ s in r..t, g s (u s)) =
        (∫ s in Ioo r t, g' s (u' s)) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [hue, hge] with s hu' hg'
      rw [hu', hg']
    rw [hInt]
    have hFull := energy_identity_full T r t hlt u' g' hw'
    rw [hFull, ← hEq ⟨hlt.le, le_rfl⟩,
      ← hEq ⟨le_rfl, hlt.le⟩]

set_option maxHeartbeats 1000000 in
-- The proof elaborates several Hilbert-space pairings and interval integrals.
/-- Two W paths satisfy integration by parts on every closed subinterval. -/
theorem energy_integration_by_parts (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (p q : energyTimeSubmodule T a b)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (p.val.2 s (q.val.1 s) + q.val.2 s (p.val.1 s))) =
      ⟪energyTraceRep T a b hab p t, energyTraceRep T a b hab q t⟫_ℝ -
      ⟪energyTraceRep T a b hab p r, energyTraceRep T a b hab q r⟫_ℝ := by
  let J : Set ℝ := Ioo r t
  have hsub : J ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hip := energy_identity T a b hab p.val.1 p.val.2 p.property r t hr ht hrt
  have hiq := energy_identity T a b hab q.val.1 q.val.2 q.property r t hr ht hrt
  have hipq := energy_identity T a b hab (p + q).val.1 (p + q).val.2
    (p + q).property r t hr ht hrt
  have htrace (s : ℝ) (hs : s ∈ Icc a b) :
      energyTraceRep T a b hab (p + q) s =
        energyTraceRep T a b hab p s + energyTraceRep T a b hab q s := by
    exact (energyTraceAtLinear T a b hab s hs).map_add p q
  have hpoint :
      (fun s => (p + q).val.2 s ((p + q).val.1 s)) =ᵐ[
        (volume : Measure ℝ).restrict J]
      (fun s => p.val.2 s (p.val.1 s) + p.val.2 s (q.val.1 s) +
        q.val.2 s (p.val.1 s) + q.val.2 s (q.val.1 s)) := by
    have hu := ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add p.val.1 q.val.1)
    have hg := ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add p.val.2 q.val.2)
    filter_upwards [hu, hg] with s hus hgs
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add] at hus hgs ⊢
    rw [hus, hgs]
    simp only [Pi.add_apply, add_apply, map_add]
    ring
  have hpInt : IntegrableOn (fun s => p.val.2 s (p.val.1 s)) J :=
    (show IntegrableOn (fun s => p.val.2 s (p.val.1 s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable p.val.2 p.val.1).mono_set hsub
  have hqInt : IntegrableOn (fun s => q.val.2 s (q.val.1 s)) J :=
    (show IntegrableOn (fun s => q.val.2 s (q.val.1 s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable q.val.2 q.val.1).mono_set hsub
  have hpqInt : IntegrableOn (fun s => p.val.2 s (q.val.1 s)) J :=
    (show IntegrableOn (fun s => p.val.2 s (q.val.1 s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable p.val.2 q.val.1).mono_set hsub
  have hqpInt : IntegrableOn (fun s => q.val.2 s (p.val.1 s)) J :=
    (show IntegrableOn (fun s => q.val.2 s (p.val.1 s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable q.val.2 p.val.1).mono_set hsub
  rw [intervalIntegral.integral_of_le hrt,
    integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le hrt,
    integral_Ioc_eq_integral_Ioo] at hip hiq hipq
  change (∫ s in J, p.val.2 s (q.val.1 s) + q.val.2 s (p.val.1 s)) = _
  have hsum : (∫ s in J, (p + q).val.2 s ((p + q).val.1 s)) =
      (∫ s in J, p.val.2 s (p.val.1 s)) +
      (∫ s in J, p.val.2 s (q.val.1 s)) +
      (∫ s in J, q.val.2 s (p.val.1 s)) +
      (∫ s in J, q.val.2 s (q.val.1 s)) := by
    rw [integral_congr_ae hpoint]
    convert (integral_add ((hpInt.add hpqInt).add hqpInt) hqInt).trans
      (congrArg (fun z : ℝ => z + ∫ s in J, q.val.2 s (q.val.1 s))
        ((integral_add (hpInt.add hpqInt) hqpInt).trans
          (congrArg (fun z : ℝ => z + ∫ s in J, q.val.2 s (p.val.1 s))
            (integral_add hpInt hpqInt)))) using 1
  rw [integral_add hpqInt hqpInt]
  rw [htrace t ht, htrace r hr] at hipq
  rw [norm_add_sq_real, norm_add_sq_real] at hipq
  rw [hsum, hip, hiq] at hipq
  linarith

end MathLeanDirichletHeatKernelBounds.Internal.Variational
