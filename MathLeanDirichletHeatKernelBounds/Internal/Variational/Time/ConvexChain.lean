/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormDominatedConvergence

/-! Nonlinear time testing in a real Hilbert triple.

The derivative of the original path is dual valued. Only the smooth graph
approximants are differentiated in the pivot space. Continuity and a bound
on the value norm of the nonlinear test give strong temporal L² convergence;
no Lipschitz estimate on differences of energy tests is needed.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval RealInnerProductSpace InnerProductSpace

section Composition

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α}

/-- The temporal L² realization of a continuous norm-decreasing map. -/
def normDecreasingCompositionLp (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖) (u : Lp V 2 μ) : Lp V 2 μ :=
  (memLp_comp_of_continuous_norm_le (Lp.memLp u) hP hbound).toLp (P ∘ u)

theorem normDecreasingCompositionLp_ae (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖) (u : Lp V 2 μ) :
    (normDecreasingCompositionLp P hP hbound u : α → V) =ᵐ[μ]
      (fun x => P (u x)) :=
  (memLp_comp_of_continuous_norm_le (Lp.memLp u) hP hbound).coeFn_toLp

theorem normDecreasingCompositionLp_continuous (P : V → V)
    (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖) :
    Continuous (normDecreasingCompositionLp (μ := μ) P hP hbound) :=
  continuous_l2_composition_of_norm_le (μ := μ) hP hbound

end Composition

section DualPairing

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure α}

/-- The L² composition represents the literal nonlinear dual pairing. -/
theorem normDecreasingComposition_pair_integrable (P : V → V)
    (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ) :
    Integrable (fun x => g x (P (u x))) μ := by
  apply (dualPair_integrable g (normDecreasingCompositionLp P hP hbound u)).congr
  filter_upwards [normDecreasingCompositionLp_ae P hP hbound u] with x hx
  exact congrArg (g x) hx

/-- Strong convergence of both graph factors passes the literal nonlinear
pairing to the limit, with all representative conversions kept generic. -/
theorem normDecreasingComposition_pair_tendsto (P : V → V)
    (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (U : ℕ → α → V) (G : ℕ → α → V →L[ℝ] ℝ)
    (hU : ∀ n, MemLp (U n) 2 μ) (hG : ∀ n, MemLp (G n) 2 μ)
    (hu : Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => (hG n).toLp (G n)) atTop (𝓝 g)) :
    Tendsto (fun n => ∫ x, G n x (P (U n x)) ∂μ) atTop
      (𝓝 (∫ x, g x (P (u x)) ∂μ)) := by
  let A (n : ℕ) : Lp V 2 μ := (hU n).toLp (U n)
  have hp := ((normDecreasingCompositionLp_continuous (μ := μ) P hP hbound).tendsto u).comp hu
  have hi := dualPair_integral_tendsto
    (fun n => (hG n).toLp (G n))
    (fun n => normDecreasingCompositionLp P hP hbound (A n))
    g (normDecreasingCompositionLp P hP hbound u) hg hp
  have hlim : (∫ x, g x (normDecreasingCompositionLp P hP hbound u x) ∂μ) =
      (∫ x, g x (P (u x)) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [normDecreasingCompositionLp_ae P hP hbound u] with x hx
    exact congrArg (g x) hx
  rw [hlim] at hi
  apply hi.congr
  intro n
  apply integral_congr_ae
  filter_upwards [normDecreasingCompositionLp_ae P hP hbound (A n),
    (hU n).coeFn_toLp, (hG n).coeFn_toLp] with x hp hux hgx
  exact (congrArg₂ (fun (f : V →L[ℝ] ℝ) (v : V) => f v) hgx hp).trans
    (congrArg (fun v : V => G n x (P v)) hux)

end DualPairing

section ChainRule

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth nonlinear testing uses the proved Fréchet derivative of the pivot
potential and the compatibility of its gradient with the energy test. -/
theorem smooth_potential_chain_rule_local
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (PH : H → H) (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (a b : ℝ) (U : ℝ → V) (G : ℝ → V →L[ℝ] ℝ)
    (hU : ContDiff ℝ ∞ U) (hG : Continuous G)
    (hderiv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (U x))) (G s) s)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, G s (P (U s))) = J (T.inclusion (U t)) - J (T.inclusion (U r)) := by
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := T.pivotCLM.comp T.inclusion
  have hglobal (s : ℝ) :
      HasDerivAt (fun x => T.pivot (T.inclusion (U x))) (L (deriv U s)) s :=
    L.hasFDerivAt.comp_hasDerivAt s
      ((hU.differentiable (by simp) s).hasDerivAt)
  have hpoint (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun x => J (T.inclusion (U x))) (G s (P (U s))) s := by
    have heq : L (deriv U s) = G s :=
      (hglobal s).deriv.symm.trans (hderiv s hs).deriv
    have hUH := T.inclusion.hasFDerivAt.comp_hasDerivAt s
      ((hU.differentiable (by simp) s).hasDerivAt)
    have hchain : HasDerivAt (fun x => J (T.inclusion (U x)))
        ⟪PH (T.inclusion (U s)), T.inclusion (deriv U s)⟫_ℝ s := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hJ (T.inclusion (U s))).comp_hasDerivAt s hUH
    have hpair : G s (P (U s)) =
        ⟪PH (T.inclusion (U s)), T.inclusion (deriv U s)⟫_ℝ := by
      calc
        G s (P (U s)) = L (deriv U s) (P (U s)) :=
          congrArg (fun f : V →L[ℝ] ℝ => f (P (U s))) heq.symm
        _ = ⟪T.inclusion (deriv U s), T.inclusion (P (U s))⟫_ℝ := rfl
        _ = ⟪T.inclusion (deriv U s), PH (T.inclusion (U s))⟫_ℝ :=
          congrArg (fun v : H => ⟪T.inclusion (deriv U s), v⟫_ℝ) (hcompat (U s))
        _ = _ := real_inner_comm _ _
    rw [hpair]
    exact hchain
  have hcont : Continuous (fun s => G s (P (U s))) :=
    hG.clm_apply (hP.comp hU.continuous)
  have hpotential : Continuous (fun x => J (T.inclusion (U x))) :=
    hJcont.comp (T.inclusion.continuous.comp hU.continuous)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt
    hpotential.continuousOn _ (hcont.intervalIntegrable r t)
  intro s hs
  exact hpoint s ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩

/-- The weak nonlinear potential identity, including the original endpoints.
The norm bound concerns values of `P`, not differences of its values. -/
theorem energy_potential_chain_rule_full
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    (∫ τ in Ioo a b, g τ (P (u τ))) =
      J (energyTraceRep T a b hab ⟨(u, g), hw⟩ b) -
        J (energyTraceRep T a b hab ⟨(u, g), hw⟩ a) := by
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
      (fun τ => T.inclusion (u τ)) := by
    have hae₀ := ae_restrict_of_ae (s := Ioo a b) (timeMollify_ae_tendsto u₀)
    filter_upwards [hae₀, hu₀, ae_restrict_mem measurableSet_Ioo] with τ hτ hτu hτJ
    have hpt : Tendsto (fun n => T.inclusion (U n τ)) atTop (𝓝 (h τ)) :=
      hunif.tendsto_at (Ioo_subset_Icc_self hτJ)
    have hpt' := T.inclusion.continuous.tendsto (u₀ τ) |>.comp hτ
    exact (tendsto_nhds_unique hpt hpt').trans (congrArg T.inclusion hτu)
  have heq : EqOn h (energyTraceRep T a b hab p) (Icc a b) :=
    energyTrace_unique T a b hab u h (energyTraceRep T a b hab p)
      hcont (energyTraceRep_spec T a b hab p).1 hae
      (energyTraceRep_spec T a b hab p).2
  have hpair := normDecreasingComposition_pair_tendsto P hP hbound u g U G
    (fun n => (hs n).2.2.1) (fun n => (hs n).2.2.2) hgraph.1 hgraph.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have hsmooth (n : ℕ) (hn : N ≤ n) :
      (∫ τ in Ioo a b, G n τ (P (U n τ))) =
        J (T.inclusion (U n b)) - J (T.inclusion (U n a)) := by
    have hi := smooth_potential_chain_rule_local T P hP PH J hJcont hJ hcompat
      a b (U n) (G n) (hs n).1 (hs n).2.1.continuous (hN n hn)
      a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    simpa only [intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] using hi
  have hb : Tendsto (fun n => T.inclusion (U n b)) atTop
      (𝓝 (energyTraceRep T a b hab p b)) := by
    simpa only [heq ⟨hab.le, le_rfl⟩] using hunif.tendsto_at ⟨hab.le, le_rfl⟩
  have ha : Tendsto (fun n => T.inclusion (U n a)) atTop
      (𝓝 (energyTraceRep T a b hab p a)) := by
    simpa only [heq ⟨le_rfl, hab.le⟩] using hunif.tendsto_at ⟨le_rfl, hab.le⟩
  have hrhs := ((hJcont.tendsto _).comp hb).sub ((hJcont.tendsto _).comp ha)
  have hev : (fun n => ∫ τ in Ioo a b, G n τ (P (U n τ))) =ᶠ[atTop]
      (fun n => J (T.inclusion (U n b)) - J (T.inclusion (U n a))) :=
    eventually_atTop.2 ⟨N, fun n hn => hsmooth n hn⟩
  exact tendsto_nhds_unique hpair (Filter.Tendsto.congr' hev.symm hrhs)

/-- The weak potential identity on every closed subinterval, with the same
genuine trace representative as on the original interval. -/
theorem energy_potential_chain_rule
    (T : HilbertTriple V H) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (P (u τ))) =
      J (energyTraceRep T a b hab ⟨(u, g), hw⟩ t) -
        J (energyTraceRep T a b hab ⟨(u, g), hw⟩ r) := by
  rcases eq_or_lt_of_le hrt with heq | hlt
  · subst t
    simp only [intervalIntegral.integral_same, sub_self]
  · obtain ⟨u', g', hw', hue, hge, hEq⟩ :=
      energyTrace_restrict T a b r t hab hr.1 hlt ht.2 u g hw
    have hInt : (∫ τ in r..t, g τ (P (u τ))) =
        (∫ τ in Ioo r t, g' τ (P (u' τ))) := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      filter_upwards [hue, hge] with τ hu' hg'
      exact (congrArg₂ (fun (f : V →L[ℝ] ℝ) (v : V) => f (P v)) hg' hu').symm
    have hFull := energy_potential_chain_rule_full T P hP hbound PH J hJcont hJ
      hcompat r t hlt u' g' hw'
    have heqt := congrArg J (hEq ⟨hlt.le, le_rfl⟩)
    have heqr := congrArg J (hEq ⟨le_rfl, hlt.le⟩)
    exact hInt.trans (hFull.trans (congrArg₂ (fun x y : ℝ => x - y) heqt.symm heqr.symm))

end ChainRule

end MathLeanDirichletHeatKernelBounds.Internal.Variational
