/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.ODE.Gronwall

/-! Energy-path completeness and scalar Gårding mass estimates.
No time derivative or dual-source convergence is required for completeness. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology

/-- Scalar integral Grönwall, with constants chosen before the time variable.
This is used for the Gårding mass term, independently of source regularity. -/
theorem continuous_integral_gronwall
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    (a b C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc a b, f t ≤ C + K * ∫ s in a..t, f s) :
    ∀ t ∈ Icc a b, f t ≤ C * Real.exp (K * (t - a)) := by
  let P : ℝ → ℝ := fun t => C + K * ∫ s in a..t, f s
  have hd : ∀ t, HasDerivAt P (K * f t) t := by
    intro t
    exact ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul K).const_add C
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := P) (f' := fun t => K * f t) (δ := C) (K := K) (ε := 0) (a := a) (b := b)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [P, abs_of_nonneg hC])
    (by
      intro t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hf0 t)), add_zero]
      exact mul_le_mul_of_nonneg_left ((hbound t ⟨ht.1, ht.2.le⟩).trans
        (le_abs_self (P t))) hK)
  intro t ht
  exact (hbound t ht).trans ((le_abs_self (P t)).trans (by
    simpa only [Real.norm_eq_abs, gronwallBound_ε0] using hb t ht))

/-- A vanishing two-index squared-energy remainder makes paths Cauchy in
their energy norm and uniformly Cauchy in their Hilbert traces. -/
theorem energy_cauchy_of_vanishing_remainder
    {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
    {S : Set ℝ} (U : ℕ → V) (h : ℕ → ℝ → H) (e : ℕ × ℕ → ℝ)
    (he : Tendsto e (atTop ×ˢ atTop) (𝓝 0))
    (hb : ∀ n m, ‖U n - U m‖ ^ 2 ≤ e (n, m) ∧
      ∀ t ∈ S, ‖h n t - h m t‖ ^ 2 ≤ e (n, m)) :
    CauchySeq U ∧ UniformCauchySeqOn h atTop S := by
  have he' : Tendsto e atTop (𝓝 0) := by
    simpa only [prod_atTop_atTop_eq] using he
  constructor
  · apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      (he'.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N, ?_⟩
    intro n hn m hm
    have hlt := (hb n m).1.trans_lt (hN n m hn hm)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (U n - U m)]
  · apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      (he'.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N, ?_⟩
    intro n hn m hm t ht
    have hlt := ((hb n m).2 t ht).trans_lt (hN n m hn hm)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (h n t - h m t)]

/-- Completeness of compatible L²V paths and continuous H traces. This
closedness statement requires neither convergence of dual time derivatives
nor convergence of source paths in L²V*. The prescribed initial trace is
retained by uniform convergence. -/
theorem energyPath_limit_of_cauchy
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (U : ℕ → Lp V 2 (volume.restrict (Ioo a b))) (h : ℕ → ℝ → H)
    (hc : ∀ n, ContinuousOn (h n) (Icc a b))
    (hae : ∀ n, h n =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (U n t)))
    (hUc : CauchySeq U) (hhc : UniformCauchySeqOn h atTop (Icc a b))
    (h₀ : H) (hic : Tendsto (fun n => h n a) atTop (𝓝 h₀)) :
    ∃ (u : Lp V 2 (volume.restrict (Ioo a b))) (q : ℝ → H),
      Tendsto U atTop (𝓝 u) ∧ TendstoUniformlyOn h q atTop (Icc a b) ∧
      ContinuousOn q (Icc a b) ∧
      q =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (u t)) ∧ q a = h₀ := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hUc
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ y : H, Tendsto (fun n => h n t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hhc.cauchySeq ht)
  choose q hq using hpoint
  let q' : ℝ → H := fun t => if ht : t ∈ Icc a b then q t ht else 0
  have hlim : ∀ t ∈ Icc a b, Tendsto (fun n => h n t) atTop (𝓝 (q' t)) := by
    intro t ht
    simpa only [q', dite_eq_left ht] using hq t ht
  have hunif := hhc.tendstoUniformlyOn_of_tendsto hlim
  have hcont : ContinuousOn q' (Icc a b) :=
    hunif.continuousOn (Frequently.of_forall hc)
  have hqa : q' =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (u t)) := by
    obtain ⟨ns, hns, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
    filter_upwards [hpt, ae_all_iff.mpr hae, ae_restrict_mem measurableSet_Ioo]
      with t ht htn htJ
    have hp := (hlim t (Ioo_subset_Icc_self htJ)).comp hns.tendsto_atTop
    have hp' := (T.inclusion.continuous.tendsto (u t)).comp ht
    have heq : (fun n => T.inclusion (U (ns n) t)) = (fun n => h (ns n) t) :=
      funext fun n => (htn (ns n)).symm
    change Tendsto (fun n => T.inclusion (U (ns n) t)) atTop (𝓝 (T.inclusion (u t))) at hp'
    rw [heq] at hp'
    exact tendsto_nhds_unique hp hp'
  exact ⟨u, q', hu, hunif, hcont, hqa,
    tendsto_nhds_unique (hlim a ⟨le_rfl, hab.le⟩) hic⟩

/-- Restricting an L²-Cauchy sequence to a measurable subset constructs an
L²-Cauchy sequence of genuine a.e. restrictions. No derivative is involved. -/
theorem energyPath_restrict_cauchy {V : Type*} [NormedAddCommGroup V]
    {I J : Set ℝ} (hJI : J ⊆ I)
    (u : ℕ → Lp V 2 (volume.restrict I)) (hu : CauchySeq u) :
    ∃ u' : ℕ → Lp V 2 (volume.restrict J), CauchySeq u' ∧
      ∀ n, (u' n : ℝ → V) =ᵐ[volume.restrict J] (u n : ℝ → V) := by
  have hμ : volume.restrict J ≤ volume.restrict I := Measure.restrict_mono hJI le_rfl
  let hm (n : ℕ) := (Lp.memLp (u n)).mono_measure hμ
  let u' (n : ℕ) : Lp V 2 (volume.restrict J) := (hm n).toLp (u n : ℝ → V)
  have hae (n : ℕ) : (u' n : ℝ → V) =ᵐ[volume.restrict J] (u n : ℝ → V) :=
    (hm n).coeFn_toLp
  have hn (n m : ℕ) : ‖u' n - u' m‖ ≤ ‖u n - u m‖ := by
    have hd : ((u' n - u' m : Lp V 2 (volume.restrict J)) : ℝ → V)
        =ᵐ[volume.restrict J] ((u n - u m : Lp V 2 (volume.restrict I)) : ℝ → V) := by
      filter_upwards [Lp.coeFn_sub (u' n) (u' m), hae n, hae m,
        ae_restrict_of_ae_restrict_of_subset hJI (Lp.coeFn_sub (u n) (u m))]
        with t ht hn hm ho
      simp only [Pi.sub_apply] at ht ho
      rw [ht, hn, hm, ho]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hd]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (u n - u m))
      (eLpNorm_mono_measure _ hμ)
  refine ⟨u', Metric.cauchySeq_iff.mpr ?_, hae⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N, ?_⟩
  intro n hnN m hmN
  have hdist : dist (u' n) (u' m) ≤ dist (u n) (u m) := by
    simpa only [dist_eq_norm] using hn n m
  exact hdist.trans_lt (hN n hnN m hmN)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
