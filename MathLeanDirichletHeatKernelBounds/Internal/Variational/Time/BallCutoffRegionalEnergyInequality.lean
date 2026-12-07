/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffEnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalWeightedBalance

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional

/-! The raw signed regional cutoff energy inequality. The original forcing
pairing is retained; absorption and level testing are downstream obligations. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

/-- The raw signed Caccioppoli preparation at the exact outer radius. The
constant is selected from `d,s` before the domain, radius, kernel, ellipticity
coefficients, time interval, forcing data, or exponent data. The original
strict-mixed forcing pairing remains explicit. The ordinary tail is required
in finite `L²` time; the original weighted-tail hypothesis is used to ensure
that the actual tail is finite almost everywhere before taking `toReal`. -/
theorem publicWeak_mixed_ballCutoff_signed_energy_inequality_exactRadius
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
        {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
        (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
        (a b : ℝ) (_hab : a < b)
        (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (x₀ : Space d)
        (R : ℝ) (hR : 0 < R) (K : Kernel d)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
        (u f : SpaceTime d → ℝ)
        (_hu : IsWeakSolution s K (Ioo a b)
          (Ω ∩ Metric.ball x₀ R) u f)
        (_hzero : u =ᵐ[volume.restrict
          (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
        (_hfnorm : mixedLpNorm q r (Ioo a b)
          (Ω ∩ Metric.ball x₀ R) f < ∞)
        (_htail : MemLp
          (fun t => (tail s (R / 2) x₀ u t).toReal) 2
          (volume.restrict (Ioo a b))),
    let I : Set ℝ := Ioo a b
    let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let B : Set (Space d) := Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    let cutEnergy : ℝ → ℝ := fun t =>
      energyForm K t (fun x => ξ x * u (t, x)) (fun x => ξ x * u (t, x))
    let errorDensity : ℝ → ℝ := fun t =>
      (∫ x in B, (u (t, x)) ^ 2) +
        R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (h : ℝ → Lp ℝ 2 (volume.restrict E))
        (U : ParabolicEnergy d s E I),
        ParabolicEnergy.Represents U (fun z => ξ z.2 * u z) ∧
        ContinuousOn h (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (h t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => ξ x * u (t, x))) ∧
        IntegrableOn
          (fun t => energyForm K t (fun x => u (t, x))
            (fun x => ξ x ^ 2 * u (t, x))) I volume ∧
        IntegrableOn cutEnergy I volume ∧
        IntegrableOn errorDensity I volume ∧
        Integrable (fun z => f z * (ξ z.2 ^ 2 * u z))
          (volume.restrict (I ×ˢ D)) ∧
        ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
            (∀ t ∈ Icc c e, 0 ≤ η t) →
            Integrable (fun z : SpaceTime d =>
              η z.1 * (f z * (ξ z.2 ^ 2 * u z)))
                (volume.restrict (Ioo c e ×ˢ D)) ∧
            η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) +
                (∫ t in c..e, η t * cutEnergy t) ≤
              η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                (∫ z in Ioo c e ×ˢ D,
                  η z.1 * (f z * (ξ z.2 ^ 2 * u z))) +
                C * Lambda * R ^ (-2 * s) *
                  (∫ t in c..e, η t * errorDensity t) := by
  obtain ⟨C, hC, hLower⟩ :=
    ballCutoff_energy_lower_bound_exactRadius hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro hds lambda Lambda q r hq hr hgap a b hab Ω hΩ x₀ R hR K hK
    hlambda hLambda u f hu hzero hfnorm htail
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let cutEnergy : ℝ → ℝ := fun t =>
    energyForm K t (fun x => ξ x * u (t, x)) (fun x => ξ x * u (t, x))
  let rawEnergy : ℝ → ℝ := fun t =>
    energyForm K t (fun x => u (t, x)) (fun x => ξ x ^ 2 * u (t, x))
  let errorDensity : ℝ → ℝ := fun t =>
    (∫ x in B, (u (t, x)) ^ 2) +
      R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hzeroRegional :
      u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    have hsets : B \ D = B \ Ω := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, B, D]
      tauto
    simpa only [hsets, I, B] using hzero
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have hweightedTail :
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  obtain ⟨hL2, hregionalEnergy, _⟩ :=
    publicWeak_localZero_regionalData hd hs0 a b K D B u f hu hB hzeroRegional
  have hBalanceData := publicWeak_mixed_ballCutoff_weighted_balance_exactRadius
    hd hs0 hs1 hds hq hr hgap hab Ω hΩ x₀ hR hK hlambda hLambda hu hzero hfnorm
  obtain ⟨h, U, hUrep, hcont, htrace, _, hrawIntegrable, hsourceIntegrable,
    hBalance⟩ := hBalanceData
  have hGood := localEnergy_tail_ae s I B B u hum hL2 hregionalEnergy hweightedTail
  have hMassIntegrable :
      Integrable (fun t => ∫ x in B, (u (t, x)) ^ 2)
        (volume.restrict I) := by
    have hsq := hL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hsq
    have htime := hsq.integral_prod_left
    simpa only [Real.norm_eq_abs, sq_abs, I, B] using htime
  have htailSqIntegrable :
      Integrable (fun t => (tail s (R / 2) x₀ u t).toReal ^ 2)
        (volume.restrict I) := by
    simpa only [Real.norm_eq_abs, sq_abs, I] using htail.integrable_sq
  have herrorIntegrable : Integrable errorDensity (volume.restrict I) := by
    dsimp [errorDensity]
    exact hMassIntegrable.add (htailSqIntegrable.const_mul (R ^ (d : ℝ)))
  have hsourceUpper : 0 ≤ Lambda := le_trans hlambda.le hLambda
  let cut : SpaceTime d → ℝ := fun z => ξ z.2 * u z
  have hUrep' :
      EnergyIntersection.Represents (parabolicEnergyInclusion d s E) U cut := hUrep
  let w : ℝ → Hs d s := fun t => (U.val.1 t : Hs d s)
  have hw : MemLp w 2 (volume.restrict I) := by
    change MemLp (fun t => (U.val.1 t : Hs d s)) 2 (volume.restrict I)
    exact (HsZero d s E).subtypeL.comp_memLp' (Lp.memLp U.val.1)
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (w t) : Space d → ℝ) =ᵐ[volume] (fun x => cut (t, x)) := by
    have hrepr := hUrep'.2
    change ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (w t) : Space d → ℝ) =ᵐ[volume] (fun x => cut (t, x)) at hrepr
    exact hrepr
  have hcutGlobal := energyRepresentative_integratedEnergy w hw cut hUrep.1
    (hsections.mono (fun _ ht => ht.symm))
  have hcutGlobalL2 : MemLp cut 2 (volume.restrict (I ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hcutGlobal.1
  have hcutL2 : MemLp cut 2 (volume.restrict (I ×ˢ E)) :=
    hcutGlobalL2.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl)
  have hcutEnergyFinite :
      (∫⁻ t in I, fractionalEnergy s E univ
        (fun x => cut (t, x))) < ∞ := by
    calc
      _ ≤ ∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => cut (t, x)) :=
        lintegral_mono fun t =>
          fractionalEnergy_mono s (fun x => cut (t, x))
            (subset_univ E) (subset_univ univ)
      _ < ∞ := hcutGlobal.2
  have hKernelUpper : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    fun t x y hxy => (hK.2.2 t x y hxy).2
  obtain ⟨G, _, _, _, hGpoint, _⟩ :=
    interactionLift_timeFunctional_upper hsourceUpper hK.1 hKernelUpper
      I E (hΩ.inter Metric.isOpen_ball).measurableSet
      cut hUrep.1 hcutL2 hcutEnergyFinite
  have hdualIntegrable := dualPair_integrable G U.val.1
  have hpairEq :
      (fun t => G t (U.val.1 t)) =ᵐ[volume.restrict I]
        (fun t => cutEnergy t) := by
    filter_upwards [hGpoint, hsections] with t hGt hwt
    calc
      G t (U.val.1 t) =
          energyForm K t (fun x => cut (t, x))
            (Hs.toL2 s (U.val.1 t : Hs d s)) := hGt.1 (U.val.1 t)
      _ = cutEnergy t := by
        exact energyForm_congr_ae K t Filter.EventuallyEq.rfl hwt
  have hcutEnergyIntegrable : IntegrableOn cutEnergy I volume :=
    hdualIntegrable.congr hpairEq
  have hLowerPoint :
      ∀ᵐ t ∂volume.restrict I,
        rawEnergy t ≥ cutEnergy t - C * Lambda * R ^ (-2 * s) * errorDensity t := by
    filter_upwards [hGood] with t ht
    have htailFinite : tail s (R / 2) x₀ u t < ∞ := by
      have hwrapped := tail_lt_top_of_weightedTailNorm_lt_top hd s hs0
        (v := fun y => u (t, y)) ht.2.2.2 x₀ (R / 2) (by linarith [hR])
      simpa only [tail] using hwrapped
    have hlocal : MemLocalEnergy s B B (fun x => u (t, x)) :=
      ⟨ht.1.aemeasurable.restrict, ht.2.1, ht.2.2.1⟩
    have hlower := hLower x₀ R hR hlambda hLambda hK t u hlocal
      ht.1.aemeasurable.restrict ht.2.2.2 htailFinite
    simpa only [rawEnergy, cutEnergy, errorDensity, B, ξ] using hlower
  refine ⟨h, U, hUrep, hcont, htrace, hrawIntegrable, hcutEnergyIntegrable,
    herrorIntegrable, hsourceIntegrable, ?_⟩
  intro c e hc he hce η hη hηnonneg
  have hsubset : Ioo c e ⊆ I := Ioo_subset_Ioo hc.1 he.2
  obtain ⟨hηrawInterval, _, hηsource, hbalance⟩ :=
    hBalance c e hc he hce η hη
  have hmonoInterval := weighted_energy_integral_le hce hsubset hη.continuous.continuousOn
    hηnonneg hcutEnergyIntegrable herrorIntegrable hηrawInterval hLowerPoint
  refine ⟨hηsource, ?_⟩
  have hbalance' := hbalance
  linarith [hmonoInterval, hbalance']

end MathLeanDirichletHeatKernelBounds.Internal.Variational
