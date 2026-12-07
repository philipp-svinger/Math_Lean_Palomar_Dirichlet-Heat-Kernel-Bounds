/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedPositiveTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Physical data and trace transformations for a nonnegative constant level.
The constant is represented only in the finite-measure space `L²(D)`; no global
`L²` membership is used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

/-- A constant represented in `L²(D)` using boundedness of `D`. -/
noncomputable def boundedDomainConstantL2 {d : ℕ} (D : Set (Space d))
    (hDbounded : Bornology.IsBounded D) (c : ℝ) :
    Lp ℝ 2 (volume.restrict D) := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  exact (memLp_const c).toLp (fun _ => c)

/-- The domain constant represents its literal scalar value almost everywhere. -/
theorem boundedDomainConstantL2_ae {d : ℕ} (D : Set (Space d))
    (hDbounded : Bornology.IsBounded D) (c : ℝ) :
    (boundedDomainConstantL2 D hDbounded c : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun _ => c) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  exact (memLp_const c).coeFn_toLp

/-- The fractional interaction energy is unchanged by subtracting a spatial
constant. -/
theorem fractionalEnergy_sub_const_eq {d : ℕ} (s c : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ) :
    fractionalEnergy s D U (fun x => v x - c) = fractionalEnergy s D U v := by
  unfold fractionalEnergy
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  congr 1; ring

/-- Subtracting a nonnegative constant preserves the physical measurable,
interior `L²`, full interaction-energy, tail, and exterior-order data. -/
theorem orderedLevelShift_physicalData {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs : 0 < s) (D : Set (Space d))
    (hDbounded : Bornology.IsBounded D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    AEStronglyMeasurable (fun z => u z - κ)
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo a b ×ˢ (Set.univ : Set (Space d)))) ∧
    MemLp (fun z => u z - κ) 2
        ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) ∧
    (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x) - κ)) < (∞ : ℝ≥0∞) ∧
    (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x) - κ)) < (∞ : ℝ≥0∞) ∧
    (fun z => u z - κ) ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0 := by
  let I : Set ℝ := Ioo a b
  have hDfinite : (volume : Measure (Space d)) D < (∞ : ℝ≥0∞) := hDbounded.measure_lt_top
  have hIfinite : (volume : Measure ℝ) I < (∞ : ℝ≥0∞) := by
    simpa only [I] using (measure_Ioo_lt_top : volume (Ioo a b) < (∞ : ℝ≥0∞))
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  have hconstantST : MemLp (fun _ : SpaceTime d => κ) 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact memLp_const κ
  have hmeas : AEStronglyMeasurable (fun z => u z - κ)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) :=
    hu.sub aestronglyMeasurable_const
  have hL2shift : MemLp (fun z => u z - κ) 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := hL2.sub hconstantST
  have hEnergyEq : (∫⁻ τ in I,
      fractionalEnergy s D univ (fun x => u (τ, x) - κ)) =
      ∫⁻ τ in I, fractionalEnergy s D univ (fun x => u (τ, x)) := by
    apply lintegral_congr
    intro τ
    exact fractionalEnergy_sub_const_eq s κ D univ (fun x => u (τ, x))
  have huProd : AEStronglyMeasurable u
      ((volume.restrict I).prod (volume : Measure (Space d))) := by
    have hu' := hu
    rw [spacetime_restrict_eq_prod I univ, Measure.restrict_univ] at hu'
    exact hu'
  let u₀ : SpaceTime d → ℝ := huProd.mk u
  have hu₀meas : Measurable u₀ := by
    dsimp [u₀]
    exact huProd.measurable_mk
  have hu₀ae : u =ᵐ[((volume.restrict I).prod (volume : Measure (Space d)))] u₀ :=
    huProd.ae_eq_mk
  have hsections : ∀ᵐ τ ∂(volume.restrict I),
      (fun x => u (τ, x)) =ᵐ[volume] (fun x => u₀ (τ, x)) :=
    Measure.ae_ae_of_ae_prod hu₀ae
  have hu₀section_meas (τ : ℝ) : Measurable (fun x : Space d => u₀ (τ, x)) :=
    hu₀meas.comp (Measurable.prodMk measurable_const measurable_id)
  have htailRepEq : (fun τ => weightedTailNorm s (fun x => u₀ (τ, x))) =ᵐ[
      volume.restrict I] (fun τ => weightedTailNorm s (fun x => u (τ, x))) := by
    filter_upwards [hsections] with τ hτ
    exact weightedTailNorm_congr_ae s hτ.symm
  have htailRep : (∫⁻ τ in I,
      weightedTailNorm s (fun x => u₀ (τ, x))) < (∞ : ℝ≥0∞) := by
    rw [lintegral_congr_ae htailRepEq]
    exact hTail
  have hconstantTail : weightedTailNorm s (fun _ : Space d => -κ) =
      ENNReal.ofReal |κ| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
    simpa only [mul_one, abs_neg] using
      (weightedTailNorm_smul s (-κ) (fun _ : Space d => (1 : ℝ)))
  have hconstantTailFinite : weightedTailNorm s (fun _ : Space d => -κ) < (∞ : ℝ≥0∞) := by
    rw [hconstantTail]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedTailNorm_one_lt_top hd hs)
  have htailPoint : ∀ᵐ τ ∂(volume.restrict I),
      weightedTailNorm s (fun x => u (τ, x) - κ) ≤
        weightedTailNorm s (fun x => u₀ (τ, x)) +
          weightedTailNorm s (fun _ : Space d => -κ) := by
    filter_upwards [hsections] with τ hτ
    have hshift : (fun x => u (τ, x) - κ) =ᵐ[volume]
        (fun x => u₀ (τ, x) - κ) := by
      filter_upwards [hτ] with x hx
      rw [hx]
    have hbound : weightedTailNorm s (fun x => u₀ (τ, x) - κ) ≤
        weightedTailNorm s (fun x => u₀ (τ, x)) +
          weightedTailNorm s (fun _ : Space d => -κ) :=
      weightedTailNorm_add_le s (v := fun x => u₀ (τ, x))
        (w := fun _ => -κ) (hu₀section_meas τ)
    exact (weightedTailNorm_congr_ae s hshift).trans_le hbound
  have hconstantTime : (∫⁻ τ in I,
      weightedTailNorm s (fun _ : Space d => -κ)) < (∞ : ℝ≥0∞) := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hconstantTailFinite (by
      simpa only [Measure.restrict_apply_univ] using hIfinite)
  have hrepTailMeas : Measurable
      (fun τ => weightedTailNorm s (fun x => u₀ (τ, x))) :=
    measurable_weightedTailNorm_time s hu₀meas
  have hsumTail : (∫⁻ τ in I,
      weightedTailNorm s (fun x => u₀ (τ, x)) +
        weightedTailNorm s (fun _ : Space d => -κ)) < (∞ : ℝ≥0∞) := by
    rw [lintegral_add_left hrepTailMeas]
    exact ENNReal.add_lt_top.mpr ⟨htailRep, hconstantTime⟩
  have htailShift : (∫⁻ τ in I,
      weightedTailNorm s (fun x => u (τ, x) - κ)) < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt (lintegral_mono_ae htailPoint) hsumTail
  have hExteriorShift : (fun z => u z - κ) ≤ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr ((show u z ≤ 0 from hz).trans hκ)
  refine ⟨hmeas, hL2shift, ?_, htailShift, hExteriorShift⟩
  rw [hEnergyEq]
  exact hEnergy

/-- The actual continuous trace after subtracting a level. Its every-time
positive part is the `L²(D)` level contraction of the original trace, and the
literal compact-time tensor derivative integral is unchanged. -/
theorem orderedLevelShift_trace {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (κ : ℝ) (hκ : 0 ≤ κ)
    {u : SpaceTime d → ℝ}
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x))) :
    ∃ hsTrace : ℝ → Lp ℝ 2 (volume.restrict D),
      hsTrace = (fun τ => h τ - boundedDomainConstantL2 D hDbounded κ) ∧
      ContinuousOn hsTrace (Icc a b) ∧
      (∀ᵐ τ ∂(volume.restrict (Ioo a b)),
        (hsTrace τ : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => u (τ, x) - κ)) ∧
      (∀ τ, positivePartL2 (hsTrace τ) =
        levelPositivePartL2 hκ (h τ)) ∧
      (∀ τ, positivePartPotential (hsTrace τ) =
        levelPositivePartPotential hκ (h τ)) ∧
      (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η),
        tsupport η ⊆ Ioo a b →
        ∀ v : HsZero d s D,
          -(∫ τ in Ioo a b, deriv η τ *
            (energyTriple hd s hs hs1 D hD).pivot (hsTrace τ) v) =
          -(∫ τ in Ioo a b, deriv η τ *
            (energyTriple hd s hs hs1 D hD).pivot (h τ) v)) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  let cD : Lp ℝ 2 (volume.restrict D) :=
    boundedDomainConstantL2 D hDbounded κ
  have hcD : (cD : Space d → ℝ) =ᵐ[volume.restrict D] fun _ => κ :=
    boundedDomainConstantL2_ae D hDbounded κ
  let hsTrace : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => h τ - cD
  have hcontShift : ContinuousOn hsTrace (Icc a b) := by
    dsimp [hsTrace]
    exact hcont.sub continuousOn_const
  have htraceShift : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hsTrace τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x) - κ) := by
    filter_upwards [htrace] with τ hτ
    filter_upwards [Lp.coeFn_sub (h τ) cD, hcD, hτ] with x hsub hconst hu
    rw [hsub, Pi.sub_apply, hconst, hu]
  have hpositive (τ : ℝ) : positivePartL2 (hsTrace τ) =
      levelPositivePartL2 hκ (h τ) := by
    apply Lp.ext
    filter_upwards [positivePartL2_ae (hsTrace τ),
      levelPositivePartL2_ae hκ (h τ), Lp.coeFn_sub (h τ) cD, hcD]
      with x hpos hlevel hsub hconst
    rw [hpos, hlevel, hsub, Pi.sub_apply, hconst]
    rfl
  have hpotential (τ : ℝ) : positivePartPotential (hsTrace τ) =
      levelPositivePartPotential hκ (h τ) := by
    exact congrArg (fun w : Lp ℝ 2 (volume.restrict D) => (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (hpositive τ)
  refine ⟨hsTrace, ?_, hcontShift, htraceShift, hpositive, hpotential, ?_⟩
  · rfl
  · intro η hη hηI v
    let T := energyTriple hd s hs hs1 D hD
    have hηderiv : Continuous (deriv η) :=
      (contDiff_infty_iff_deriv.mp hη).2.continuous
    have horigPair : ContinuousOn (fun τ => T.pivot (h τ) v) (Icc a b) := by
      exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
        (T.pivotCLM.continuous.comp_continuousOn hcont)
    have hconstantPair : ContinuousOn (fun _ : ℝ => T.pivot cD v) (Icc a b) :=
      continuousOn_const
    have horigInt : Integrable
        (fun τ => deriv η τ * T.pivot (h τ) v) (volume.restrict (Ioo a b)) :=
      (hηderiv.continuousOn.mul horigPair).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hconstantInt : Integrable
        (fun τ => deriv η τ * T.pivot cD v) (volume.restrict (Ioo a b)) :=
      (hηderiv.continuousOn.mul hconstantPair).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have haη : η a = 0 := by
      by_contra hne
      exact (lt_irrefl a) (hηI (subset_tsupport η hne)).1
    have hbη : η b = 0 := by
      by_contra hne
      exact (lt_irrefl b) (hηI (subset_tsupport η hne)).2
    have hderivIoc : (∫ τ in Ioc a b, deriv η τ) = 0 := by
      rw [← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hη.of_le (m := 1) (by simp)).contDiffOn hab.le,
        hbη, haη]
      simp
    have hderivIoo : (∫ τ in Ioo a b, deriv η τ) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo]
      exact hderivIoc
    have hpoint (τ : ℝ) : T.pivot (hsTrace τ) v =
        T.pivot (h τ) v - T.pivot cD v :=
      congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v)
        (T.pivotCLM.map_sub (h τ) cD)
    have hintegral : (∫ τ in Ioo a b,
        deriv η τ * T.pivot (hsTrace τ) v) =
        ∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v := by
      calc
        _ = ∫ τ in Ioo a b,
            (deriv η τ * T.pivot (h τ) v - deriv η τ * T.pivot cD v) :=
          integral_congr_ae (Filter.Eventually.of_forall fun τ =>
            (congrArg (fun x : ℝ => deriv η τ * x) (hpoint τ)).trans (mul_sub _ _ _))
        _ = (∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v) -
              ∫ τ in Ioo a b, deriv η τ * T.pivot cD v :=
          integral_sub horigInt hconstantInt
        _ = (∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v) -
              (∫ τ in Ioo a b, deriv η τ) * T.pivot cD v := by
          exact congrArg (fun x : ℝ =>
            (∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v) - x)
            (integral_mul_const (T.pivot cD v) (deriv η))
        _ = ∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v := by
          exact (congrArg (fun x : ℝ =>
            (∫ τ in Ioo a b, deriv η τ * T.pivot (h τ) v) - x * T.pivot cD v)
            hderivIoo).trans (by simp only [zero_mul, sub_zero])
    exact congrArg Neg.neg hintegral

end MathLeanDirichletHeatKernelBounds.Internal.Variational
