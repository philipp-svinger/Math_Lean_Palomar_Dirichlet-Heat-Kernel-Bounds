/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChain
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing

/-! Nonlinear potential chain rules for actual mixed weak derivatives with an
L¹ Hilbert-valued part. The nonlinear energy-space test and pivot map are
provided by an adapter; no commutation with time mollification is assumed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval RealInnerProductSpace InnerProductSpace

/-- L¹ Hilbert pairings converge when the paths converge uniformly on a set
of full measure and the approximating paths are consequently bounded on a
tail. This is the full-interval limit used by the mixed nonlinear chain rule. -/
theorem l1H_pairing_tendsto_uniformlyOn
    {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace α] (μ : Measure α) (s : Set α)
    (k : ℕ → α → H) (k₀ : α → H) (h : ℕ → α → H) (h₀ : α → H)
    (hk : ∀ n, Integrable (k n) μ) (hk₀ : Integrable k₀ μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ)
    (M : ℝ) (hM₀ : ∀ x, x ∈ s → ‖h₀ x‖ ≤ M)
    (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hlim : TendstoUniformlyOn h h₀ atTop s)
    (hkc : Tendsto (fun n => ∫ x, ‖k n x - k₀ x‖ ∂μ)
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => ∫ x, ⟪k n x, h n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪k₀ x, h₀ x⟫_ℝ ∂μ)) := by
  have hMseq : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖h n x‖ ≤ M + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn
    filter_upwards [hμs] with x hx
    have hdist := hn x hx
    rw [dist_eq_norm, norm_sub_rev] at hdist
    calc
      ‖h n x‖ = ‖(h n x - h₀ x) + h₀ x‖ := by congr 1; abel
      _ ≤ ‖h n x - h₀ x‖ + ‖h₀ x‖ := norm_add_le _ _
      _ ≤ M + 1 := by linarith [hM₀ x hx]
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => h n x) atTop (𝓝 (h₀ x)) := by
    filter_upwards [hμs] with x hx
    exact hlim.tendsto_at hx
  have hfixed : Tendsto (fun n => ∫ x, ⟪k₀ x, h n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪k₀ x, h₀ x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (M + 1) * ‖k₀ x‖)
    · exact Filter.Eventually.of_forall fun n => hk₀.aestronglyMeasurable.inner (hh n)
    · filter_upwards [hMseq] with n hn
      filter_upwards [hn] with x hx
      calc
        ‖⟪k₀ x, h n x⟫_ℝ‖ ≤ ‖k₀ x‖ * ‖h n x‖ := norm_inner_le_norm _ _
        _ ≤ (M + 1) * ‖k₀ x‖ := by
          nlinarith [norm_nonneg (k₀ x), norm_nonneg (h n x)]
    · exact hk₀.norm.const_mul (M + 1)
    · filter_upwards [hpoint] with x hx
      exact tendsto_const_nhds.inner hx
  have herr : Tendsto
      (fun n => ∫ x, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have hsmall : Tendsto
        (fun n => |∫ x, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ|) atTop (𝓝 (0 : ℝ)) := by
      apply squeeze_zero' (Filter.Eventually.of_forall fun n => abs_nonneg _)
        (g := fun n => (M + 1) * ∫ x, ‖k n x - k₀ x‖ ∂μ)
      · filter_upwards [hMseq] with n hn
        exact (energy_l1H_pairing_bound μ (k n - k₀) (h n)
          ((hk n).sub hk₀) (hh n) (M + 1) hn).2
      · simpa using hkc.const_mul (M + 1)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.norm_eq_abs] using hsmall
  have heq : (fun n => ∫ x, ⟪k n x, h n x⟫_ℝ ∂μ) =ᶠ[atTop]
      (fun n => (∫ x, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ) +
        ∫ x, ⟪k₀ x, h n x⟫_ℝ ∂μ) := by
    filter_upwards [hMseq] with n hn
    have hi := (energy_l1H_pairing_bound μ (k n - k₀) (h n)
      ((hk n).sub hk₀) (hh n) (M + 1) hn).1
    have hj := (energy_l1H_pairing_bound μ k₀ (h n) hk₀ (hh n) (M + 1) hn).1
    change Integrable (fun x => ⟪k n x - k₀ x, h n x⟫_ℝ) μ at hi
    rw [← integral_add hi hj]
    congr 1
    ext x
    simp [inner_sub_left]
  have hsum := herr.add hfixed
  simp only [zero_add] at hsum
  exact hsum.congr' heq.symm

/-- A continuous Hilbert path pairs integrably with an L¹ forcing on a finite
closed time interval. -/
theorem continuousOn_l1H_pairing_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (k h : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hh : ContinuousOn h (Icc a b)) :
    Integrable (fun s => ⟪k s, h s⟫_ℝ)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hh).isBounded
  have hM' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      hM _ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  exact (energy_l1H_pairing_bound _ k h hk
    ((hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M hM').1

/-- Integrability of the dual and Hilbert pairings for a norm-decreasing
nonlinear energy test and its compatible pivot test. -/
theorem energy_potential_chain_rule_l1H_pair_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖) (PH : H → H)
    (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b)) :
    Integrable (fun s => g s (P (u s)))
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      Integrable (fun s => ⟪k s, PH (h s)⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo a b)) := by
  have hPHbound (x : H) : ‖PH x‖ ≤ ‖x‖ := by
    calc
      ‖PH x‖ = dist (PH x) (PH 0) := by simp [hPH0]
      _ ≤ (1 : ℝ) * dist x 0 := hPH.dist_le_mul x 0
      _ = ‖x‖ := by simp
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hh).isBounded
  have hM' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖PH (h s)‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hPHbound (h s)).trans (hM _ ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  refine ⟨normDecreasingComposition_pair_integrable P hP hbound u g, ?_⟩
  have hmeas : AEStronglyMeasurable (fun s => PH (h s))
      (volume.restrict (Ioo a b)) :=
    ((hPH.continuous.comp_continuousOn hh).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo
  exact (energy_l1H_pairing_bound _ k (fun s => PH (h s)) hk hmeas M hM').1

section ChainRule

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The nonlinear potential identity on the full interval for an actual weak
mixed derivative. The supplied continuous representative is identified with
the approximation trace before evaluating either endpoint. -/
theorem energy_potential_chain_rule_l1H_full
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s))) :
    (∫ s in Ioo a b, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ)) =
      J (h b) - J (h a) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  obtain ⟨v, U, G, K, hv, hK, hU, hd, hUc, hGc, hKc⟩ :=
    mixedEnergyTime_smooth_approximation T a b hab u g k hk hw M hM
  obtain ⟨h₀, hc₀, hae₀, htrace⟩ := mixedEnergyApprox_continuous_trace
    T a b hab v hv U G K hK hU hd u g k hk hUc hGc hKc
  have heq : EqOn h₀ h (Icc a b) :=
    energyTrace_unique T a b hab u h₀ h hc₀ hh hae₀ hae
  have hUmem (n : ℕ) : MemLp (U n : ℝ → V) 2 μ := Lp.memLp (U n)
  have hGmem (n : ℕ) : MemLp (G n : ℝ → V →L[ℝ] ℝ) 2 μ := Lp.memLp (G n)
  have hUrep (n : ℕ) : (hUmem n).toLp (U n : ℝ → V) = U n := by
    apply Lp.ext
    exact (hUmem n).coeFn_toLp
  have hGrep (n : ℕ) : (hGmem n).toLp (G n : ℝ → V →L[ℝ] ℝ) = G n := by
    apply Lp.ext
    exact (hGmem n).coeFn_toLp
  have hUconv : Tendsto (fun n => (hUmem n).toLp (U n : ℝ → V)) atTop (𝓝 u) := by
    simpa only [hUrep] using hUc
  have hGconv : Tendsto (fun n => (hGmem n).toLp (G n : ℝ → V →L[ℝ] ℝ)) atTop (𝓝 g) := by
    simpa only [hGrep] using hGc
  have hdual := normDecreasingComposition_pair_tendsto P hP hbound u g
    (fun n s => U n s) (fun n s => G n s) hUmem hGmem hUconv hGconv
  let Hn : ℕ → ℝ → H := fun n s => PH (T.inclusion (v n s))
  let H₀ : ℝ → H := fun s => PH (h₀ s)
  have hHn (n : ℕ) : AEStronglyMeasurable (Hn n) μ :=
    (hPH.continuous.comp (T.inclusion.continuous.comp (hv n).continuous)).aestronglyMeasurable
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn (hPH.continuous.comp_continuousOn hc₀)).isBounded
  have hH₀bound (s : ℝ) (hs : s ∈ Icc a b) : ‖H₀ s‖ ≤ M₀ :=
    hM₀ _ ⟨s, hs, rfl⟩
  have hμIcc : ∀ᵐ s ∂μ, s ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => Ioo_subset_Icc_self hs
  have hHlim : TendstoUniformlyOn Hn H₀ atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htrace ε hε] with n hn
    intro s hs
    calc
      dist (H₀ s) (Hn n s) ≤ (1 : ℝ) *
          dist (h₀ s) (T.inclusion (v n s)) := hPH.dist_le_mul _ _
      _ < ε := by simpa [Hn, H₀] using hn s hs
  have hL1 := l1H_pairing_tendsto_uniformlyOn μ (Icc a b) K k Hn H₀
    hK hk (fun n => hHn n) M₀ hH₀bound hμIcc hHlim hKc
  have hdualInt (n : ℕ) : Integrable (fun s => G n s (P (U n s))) μ :=
    normDecreasingComposition_pair_integrable P hP hbound (U n) (G n)
  have hL1Int (n : ℕ) : Integrable (fun s => ⟪K n s, Hn n s⟫_ℝ) μ := by
    exact continuousOn_l1H_pairing_integrable a b (K n) (Hn n) (hK n)
      ((hPH.continuous.comp (T.inclusion.continuous.comp (hv n).continuous)).continuousOn)
  have hTargetInt := energy_potential_chain_rule_l1H_pair_integrable
    a b P hP hbound PH hPH hPH0 u g k hk h hh
  have hH₀eq : H₀ =ᵐ[μ] (fun s => PH (h s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact congrArg PH (heq (Ioo_subset_Icc_self hs))
  have hTargetL1 :
      (∫ s, ⟪k s, H₀ s⟫_ℝ ∂μ) =
        ∫ s, ⟪k s, PH (h s)⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hH₀eq] with s hs
    exact congrArg (fun x => ⟪k s, x⟫_ℝ) hs
  have hPairConv : Tendsto
      (fun n => ∫ s, (G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ) ∂μ)
      atTop (𝓝 (∫ s, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ) ∂μ)) := by
    have hseq : (fun n => ∫ s,
        (G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ) ∂μ) =
        (fun n => (∫ s, G n s (P (U n s)) ∂μ) +
          ∫ s, ⟪K n s, Hn n s⟫_ℝ ∂μ) := by
      funext n
      exact integral_add (hdualInt n) (hL1Int n)
    have htarget : (∫ s, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ) ∂μ) =
        (∫ s, g s (P (u s)) ∂μ) + ∫ s, ⟪k s, H₀ s⟫_ℝ ∂μ := by
      rw [integral_add hTargetInt.1 hTargetInt.2, ← hTargetL1]
    rw [hseq, htarget]
    exact hdual.add hL1
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := T.pivotCLM.comp T.inclusion
  let D (n : ℕ) : ℝ → V →L[ℝ] ℝ := fun s => L (deriv (v n) s)
  have hDcont (n : ℕ) : Continuous (D n) :=
    L.continuous.comp ((hv n).continuous_deriv (by simp))
  have hDderiv (n : ℕ) (s : ℝ) :
      HasDerivAt (fun x => T.pivot (T.inclusion (v n x))) (D n s) s := by
    exact L.hasFDerivAt.comp_hasDerivAt s
      (((hv n).differentiable (by simp) s).hasDerivAt)
  have hsplit (n : ℕ) : (fun s => D n s (P (v n s))) =ᵐ[μ]
      (fun s => G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ) := by
    filter_upwards [hd n, hU n] with s hs hUs
    calc
      D n s (P (v n s)) = (G n s + T.pivot (K n s)) (P (v n s)) := by
        exact congrArg (fun f : V →L[ℝ] ℝ => f (P (v n s))) hs
      _ = G n s (P (v n s)) + ⟪K n s, Hn n s⟫_ℝ := by
        simp only [add_apply, T.pivot_apply, hcompat, Hn]
      _ = G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ := by rw [hUs]
  have hsmooth (n : ℕ) :
      (∫ s, D n s (P (v n s)) ∂μ) =
        J (T.inclusion (v n b)) - J (T.inclusion (v n a)) := by
    have hlocal := smooth_potential_chain_rule_local T P hP PH J hJcont hJ hcompat
      a b (v n) (D n) (hv n) (hDcont n) (fun s _ => hDderiv n s)
      a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    simpa only [μ, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] using hlocal
  have htotal (n : ℕ) :
      (∫ s, (G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ) ∂μ) =
        J (T.inclusion (v n b)) - J (T.inclusion (v n a)) := by
    exact (integral_congr_ae (hsplit n).symm).trans (hsmooth n)
  have hb : Tendsto (fun n => T.inclusion (v n b)) atTop (𝓝 (h₀ b)) :=
    htrace.tendsto_at ⟨hab.le, le_rfl⟩
  have ha : Tendsto (fun n => T.inclusion (v n a)) atTop (𝓝 (h₀ a)) :=
    htrace.tendsto_at ⟨le_rfl, hab.le⟩
  have hrhs : Tendsto
      (fun n => J (T.inclusion (v n b)) - J (T.inclusion (v n a))) atTop
      (𝓝 (J (h₀ b) - J (h₀ a))) :=
    ((hJcont.tendsto _).comp hb).sub ((hJcont.tendsto _).comp ha)
  have hev : (fun n => ∫ s,
      (G n s (P (U n s)) + ⟪K n s, Hn n s⟫_ℝ) ∂μ) =ᶠ[atTop]
      (fun n => J (T.inclusion (v n b)) - J (T.inclusion (v n a))) :=
    Filter.Eventually.of_forall htotal
  have hlim := tendsto_nhds_unique hPairConv (Filter.Tendsto.congr' hev.symm hrhs)
  have hTarget :
      (∫ s, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ) ∂μ) =
        J (h b) - J (h a) := by
    simpa only [heq ⟨hab.le, le_rfl⟩, heq ⟨le_rfl, hab.le⟩] using hlim
  simpa only [μ] using hTarget

/-- The nonlinear potential identity for an actual weak mixed derivative, on
every ordered closed subinterval, with the supplied continuous H trace. -/
theorem energy_potential_chain_rule_l1H
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ)) =
      J (h t) - J (h r) := by
  rcases eq_or_lt_of_le hrt with heq | hlt
  · subst t
    simp only [intervalIntegral.integral_same, sub_self]
  · obtain ⟨u', g', hw', hk', hM', hu', hg', h', hh', hae', heqh⟩ :=
      energyTrace_l1H_restrict T a b r t hab hr.1 hlt ht.2 u g k hk hw M hM h hh hae
    have hfull := energy_potential_chain_rule_l1H_full T P hP hbound PH hPH hPH0
      J hJcont hJ hcompat r t hlt u' g' k hk' hw' M hM' h' hh' hae'
    have hint :
        (∫ s in Ioo r t, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ)) =
          ∫ s in Ioo r t, (g' s (P (u' s)) + ⟪k s, PH (h' s)⟫_ℝ) := by
      apply integral_congr_ae
      filter_upwards [hu', hg', ae_restrict_mem measurableSet_Ioo] with s hus hgs hs
      have hhs := heqh (Ioo_subset_Icc_self hs)
      simp only [hus, hgs, hhs]
    calc
      (∫ s in r..t, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ)) =
          ∫ s in Ioo r t, (g s (P (u s)) + ⟪k s, PH (h s)⟫_ℝ) := by
        simp only [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      _ = ∫ s in Ioo r t, (g' s (P (u' s)) + ⟪k s, PH (h' s)⟫_ℝ) := hint
      _ = J (h' t) - J (h' r) := by simpa only [intervalIntegral.integral_of_le hlt.le,
        integral_Ioc_eq_integral_Ioo] using hfull
      _ = J (h t) - J (h r) := by
        rw [heqh ⟨hlt.le, le_rfl⟩, heqh ⟨le_rfl, hlt.le⟩]

end ChainRule

end MathLeanDirichletHeatKernelBounds.Internal.Variational
