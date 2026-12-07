/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelEnergyInequality
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelWeightedBalance

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

/-! The raw strict-mixed positive-level regional cutoff energy inequality. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem levelPositivePart_abs_le (κ a : ℝ) (hκ : 0 ≤ κ) :
    |levelPositivePart κ a| ≤ |a| := by
  have hnonneg : 0 ≤ levelPositivePart κ a := by
    unfold levelPositivePart
    exact le_max_right _ _
  rw [abs_of_nonneg hnonneg]
  unfold levelPositivePart
  apply max_le
  · exact (sub_le_self a hκ).trans (le_abs_self a)
  · exact abs_nonneg a

private theorem levelEnergy_combine {A B F G X Y Z : ℝ}
    (henergy : X ≤ Y + Z) (hbalance : A - B + Y = F + G) :
    A + X ≤ B + F + G + Z := by
  linarith only [henergy, hbalance]

/-- The raw strict-mixed positive-level Caccioppoli preparation at the exact
outer radius. The constant is chosen from `d,s` before the exponent data,
geometry, coefficients, original solution data, or level. Its endpoints are
the genuine continuous positive-part trace of the shifted cutoff path, and
the physical forcing and original form remain explicit. -/
theorem publicWeak_mixed_ballCutoff_positiveLevel_energy_inequality_exactRadius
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
          (volume.restrict (Ioo a b)))
        (κ : ℝ) (_hκ : 0 ≤ κ),
    let I : Set ℝ := Ioo a b
    let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let B : Set (Space d) := Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
    let rawEnergy : ℝ → ℝ := fun t =>
      energyForm K t (fun x => u (t, x))
        (fun x => ξ x ^ 2 * v (t, x))
    let cutEnergy : ℝ → ℝ := fun t =>
      energyForm K t (fun x => ξ x * v (t, x))
        (fun x => ξ x * v (t, x))
    let errorDensity : ℝ → ℝ := fun t =>
      (∫ x in B, (v (t, x)) ^ 2) +
        R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (h : ℝ → Lp ℝ 2 (volume.restrict E))
        (U : ParabolicEnergy d s E I),
        ParabolicEnergy.Represents U (fun z => ξ z.2 * v z) ∧
        ContinuousOn h (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (h t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => ξ x * v (t, x))) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (U.val.1 t) = h t) ∧
        IntegrableOn rawEnergy I volume ∧
        IntegrableOn cutEnergy I volume ∧
        IntegrableOn errorDensity I volume ∧
        Integrable (fun z => f z * (ξ z.2 ^ 2 * v z))
          (volume.restrict (I ×ˢ D)) ∧
        ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
            (∀ t ∈ Icc c e, 0 ≤ η t) →
            Integrable (fun z : SpaceTime d =>
              η z.1 * (f z * (ξ z.2 ^ 2 * v z)))
                (volume.restrict (Ioo c e ×ˢ D)) ∧
            η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) +
                (∫ t in c..e, η t * cutEnergy t) ≤
              η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                (∫ z in Ioo c e ×ˢ D,
                  η z.1 * (f z * (ξ z.2 ^ 2 * v z))) +
                C * Lambda * R ^ (-2 * s) *
                  (∫ t in c..e, η t * errorDensity t) := by
  classical
  let lowerData := ballCutoff_level_energy_lower_bound_exactRadius hd hs0 hs1
  let C : ℝ := Classical.choose lowerData
  have hC : 0 < C := (Classical.choose_spec lowerData).1
  have hLower := (Classical.choose_spec lowerData).2
  refine ⟨C, hC, ?_⟩
  intro hds lambda Lambda q r hq hr hgap a b hab Ω hΩ x₀ R hR K hK
    hlambda hLambda u f hu hzero hfnorm htail κ hκ
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
  let rawEnergy : ℝ → ℝ := fun t =>
    energyForm K t (fun x => u (t, x))
      (fun x => ξ x ^ 2 * v (t, x))
  let cutEnergy : ℝ → ℝ := fun t =>
    energyForm K t (fun x => ξ x * v (t, x))
      (fun x => ξ x * v (t, x))
  let errorDensity : ℝ → ℝ := fun t =>
    (∫ x in B, (v (t, x)) ^ 2) +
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
  have huRegional : IsWeakSolution s K (Ioo a b) D u f := hu
  have regionalData := publicWeak_localZero_regionalData hd hs0 a b K D B
    u f huRegional hB hzeroRegional
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ B)) := regionalData.1
  have hregionalEnergy :
      (∫⁻ t in I, fractionalEnergy s B B (fun x => u (t, x))) < ∞ :=
    regionalData.2.1
  have hBalanceData :=
    publicWeak_mixed_ballCutoff_positiveLevel_weighted_balance_exactRadius
      hd hs0 hs1 hds hq hr hgap hab Ω hΩ x₀ hR hK hlambda hLambda
      hu hzero hfnorm κ hκ
  let hlevel : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hBalanceData
  have hBalanceData₁ := Classical.choose_spec hBalanceData
  let U : ParabolicEnergy d s E I := Classical.choose hBalanceData₁
  have hLevelData := Classical.choose_spec hBalanceData₁
  have hlevelCont : ContinuousOn hlevel (Icc a b) := hLevelData.1
  have hUrep' : ParabolicEnergy.Represents U (fun z => ξ z.2 * v z) :=
    hLevelData.2.2.2.1
  have hrawIntegrable : IntegrableOn rawEnergy I volume :=
    hLevelData.2.2.2.2.2.1
  have hsourceOriginal : Integrable (fun z => f z * (ξ z.2 ^ 2 * v z))
      (volume.restrict (I ×ˢ D)) := hLevelData.2.2.2.2.2.2.1
  have hweighted := hLevelData.2.2.2.2.2.2.2.2
  let h : ℝ → Lp ℝ 2 (volume.restrict E) :=
    fun t => positivePartL2 (hlevel t)
  have hcont : ContinuousOn h (Icc a b) := by
    change ContinuousOn (fun t => positivePartL2 (hlevel t)) (Icc a b)
    exact positivePartL2_continuous.comp_continuousOn hlevelCont
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ξ x * v (t, x)) := hLevelData.2.2.1
  have hcanonicalPath : ∀ᵐ t ∂volume.restrict I,
      HsZero.toL2Domain s E (U.val.1 t) = h t := hLevelData.2.2.2.2.1
  have hlevelMeas : AEMeasurable v (volume.restrict (I ×ˢ B)) := by
    exact (levelPositivePart_lipschitz κ).continuous.measurable.comp_aemeasurable
      hL2.aestronglyMeasurable.aemeasurable
  have hlevelL2 : MemLp v 2 (volume.restrict (I ×ˢ B)) := by
    apply MemLp.of_le_mul (c := 1) hL2 hlevelMeas.aestronglyMeasurable
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul, v] using
      levelPositivePart_abs_le κ (u z) hκ
  have hMassIntegrable :
      Integrable (fun t => ∫ x in B, (v (t, x)) ^ 2)
        (volume.restrict I) := by
    have hsq := hlevelL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hsq
    have htime := hsq.integral_prod_left
    simpa only [Real.norm_eq_abs, sq_abs, I, B] using htime
  have htailSqIntegrable :
      Integrable (fun t => (tail s (R / 2) x₀ u t).toReal ^ 2)
        (volume.restrict I) := by
    simpa only [Real.norm_eq_abs, sq_abs, I] using htail.integrable_sq
  have herrorIntegrable : IntegrableOn errorDensity I volume := by
    change Integrable errorDensity (volume.restrict I)
    dsimp [errorDensity]
    exact hMassIntegrable.add
      (htailSqIntegrable.const_mul (R ^ (d : ℝ)))
  let cut : SpaceTime d → ℝ := fun z => ξ z.2 * v z
  have hcutData := parabolicEnergy_weighted_energy_data
    (D := E) (I := I) (K := K)
    hd hs0 hs1 (hΩ.inter Metric.isOpen_ball)
    (Metric.isBounded_ball.subset inter_subset_right) hK hlambda hLambda
    U cut hUrep' (fun _ => (1 : ℝ)) measurable_const
      (fun _ => zero_le_one) (fun _ => le_rfl)
  have hcutIntegrable : IntegrableOn cutEnergy I volume := hcutData.1
  have hGood := localEnergy_tail_ae s I B B u hum hL2 hregionalEnergy
    hweightedTail
  have hLowerPoint :
      ∀ᵐ t ∂volume.restrict I,
        rawEnergy t ≥ cutEnergy t -
          C * Lambda * R ^ (-2 * s) * errorDensity t := by
    filter_upwards [hGood] with t ht
    have htailFinite : tail s (R / 2) x₀ u t < ∞ := by
      have hwrapped := tail_lt_top_of_weightedTailNorm_lt_top hd s hs0
        (v := fun y => u (t, y)) ht.2.2.2 x₀ (R / 2) (by linarith [hR])
      simpa only [tail] using hwrapped
    have hlocal : MemLocalEnergy s B B (fun x => u (t, x)) :=
      ⟨ht.1.aemeasurable.restrict, ht.2.1, ht.2.2.1⟩
    have hlower := hLower x₀ R hR hlambda hLambda hK t u κ hκ hlocal
      ht.1.aemeasurable.restrict ht.2.2.2 htailFinite
    exact hlower.2.2
  refine ⟨h, U, hUrep', hcont, htrace, hcanonicalPath, hrawIntegrable,
    hcutIntegrable, herrorIntegrable, ?_, ?_⟩
  · exact hsourceOriginal
  · intro c e hc he hce η hη hηnonneg
    have hsubset : Ioo c e ⊆ I := Ioo_subset_Ioo hc.1 he.2
    have hw := hweighted c e hc he hce η hη
    have hmonoInterval := weighted_energy_integral_le hce hsubset hη.continuous.continuousOn
      hηnonneg hcutIntegrable herrorIntegrable hw.1 hLowerPoint
    exact ⟨hw.2.2.1, levelEnergy_combine hmonoInterval hw.2.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
