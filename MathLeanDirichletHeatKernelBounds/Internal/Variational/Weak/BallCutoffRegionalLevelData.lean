/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDifferenceData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.CutoffAlgebra

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Physical data and a genuine shifted trace for a localized level. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

private theorem ballCutoff_level_restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict
        (univ ×ˢ D) = volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact and_comm

private theorem ballCutoff_level_positivePart_mul (α y : ℝ) (hα : 0 ≤ α) :
    positivePart (α * y) = α * positivePart y := by
  unfold positivePart
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy, max_eq_left (mul_nonneg hα hy)]
  · have hy' : y ≤ 0 := le_of_not_ge hy
    rw [max_eq_right hy', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hα hy')]
    simp

/-- The actual cutoff times a constant, represented in `L²` on a bounded set. -/
theorem ballCutoffDomainL2_memLp {d : ℕ} (E : Set (Space d))
    (hEbounded : Bornology.IsBounded E) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (κ : ℝ) :
    MemLp (fun x => ballCutoff x₀ R hR x * κ) 2 (volume.restrict E) := by
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr hEbounded.measure_lt_top.ne
  have hmeas : AEStronglyMeasurable
      (fun x => ballCutoff x₀ R hR x * κ) (volume.restrict E) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.aestronglyMeasurable.mul
      aestronglyMeasurable_const
  apply MemLp.of_le_mul (c := 1) (memLp_const κ) hmeas
  filter_upwards [] with x
  have hb := ballCutoff_mem_Icc x₀ R hR x
  simpa only [Real.norm_eq_abs, abs_mul, one_mul, abs_of_nonneg hb.1] using
    mul_le_of_le_one_left (abs_nonneg κ) hb.2

/-- The fixed `L²(E)` representative of the level increment `κξ`. -/
noncomputable def ballCutoffDomainL2 {d : ℕ} (E : Set (Space d))
    (hEbounded : Bornology.IsBounded E) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (κ : ℝ) : Lp ℝ 2 (volume.restrict E) :=
  (ballCutoffDomainL2_memLp E hEbounded x₀ R hR κ).toLp
    (fun x => ballCutoff x₀ R hR x * κ)

/-- The fixed representative has the intended scalar value almost everywhere. -/
theorem ballCutoffDomainL2_ae {d : ℕ} (E : Set (Space d))
    (hEbounded : Bornology.IsBounded E) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (κ : ℝ) :
    (ballCutoffDomainL2 E hEbounded x₀ R hR κ : Space d → ℝ) =ᵐ[
      volume.restrict E] (fun x => κ * ballCutoff x₀ R hR x) := by
  have hcoe := (ballCutoffDomainL2_memLp E hEbounded x₀ R hR κ).coeFn_toLp
  filter_upwards [hcoe] with x hx
  exact hx.trans (mul_comm _ _)

/-- Regional data on exactly `B(x₀,R)` produce the actual global cutoff
`ξ(x)(u(t,x)-κ)`, including its full energy, tail and exterior order. The
constructed `Hs` path represents that same physical function. -/
theorem ballCutoff_level_physicalData_exactRadius
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))))
    (hL2 : MemLp u 2 (volume.restrict
      (Ioo a b ×ˢ Metric.ball x₀ R)))
    (hEnergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
        (fun x => u (t, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < (∞ : ℝ≥0∞))
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ W : Lp (Hs d s) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) ∧
      AEStronglyMeasurable
        (fun z => ballCutoff x₀ R hR z.2 * (u z - κ))
        (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ∧
      MemLp (fun z => ballCutoff x₀ R hR z.2 * (u z - κ)) 2
        (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) < (∞ : ℝ≥0∞) ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s
        (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) < (∞ : ℝ≥0∞) ∧
      (fun z => ballCutoff x₀ R hR z.2 * (u z - κ)) ≤ᵐ[
        volume.restrict (Ioo a b ×ˢ
          (Ω ∩ Metric.ball x₀ (7 * R / 8))ᶜ)] 0 ∧
      ∀ z, positivePart (ballCutoff x₀ R hR z.2 * (u z - κ)) =
        ballCutoff x₀ R hR z.2 * levelPositivePart κ (u z) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
  have hIfinite : (volume : Measure ℝ) I < (∞ : ℝ≥0∞) := by
    simpa only [I] using (measure_Ioo_lt_top : volume (Ioo a b) < (∞ : ℝ≥0∞))
  have hNfinite : (volume : Measure (Space d)) N < (∞ : ℝ≥0∞) := by
    exact measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr hNfinite.ne
  have hconstant : MemLp (fun _ : SpaceTime d => κ) 2
      (volume.restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    exact memLp_const κ
  have hshiftL2 : MemLp (fun z => u z - κ) 2
      (volume.restrict (I ×ˢ N)) := by
    exact hL2.sub hconstant
  have hshiftEnergy : (∫⁻ t in I, fractionalEnergy s N N
      (fun x => u (t, x) - κ)) < (∞ : ℝ≥0∞) := by
    have heq : (∫⁻ t in I, fractionalEnergy s N N
        (fun x => u (t, x) - κ)) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x)) := by
      apply lintegral_congr
      intro t
      exact fractionalEnergy_sub_const_eq s κ N N (fun x => u (t, x))
    rw [heq]
    exact hEnergy
  have hshiftMeas : AEStronglyMeasurable (fun z => u z - κ)
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.sub aestronglyMeasurable_const
  obtain ⟨W, hWrep⟩ := ballCutoff_energyPath_of_exactRegional
    hd hs0 hs1 I x₀ R hR (fun z => u z - κ) hshiftMeas hshiftL2 hshiftEnergy
  have hwMeas : AEStronglyMeasurable w
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := by
    dsimp [w, ξ]
    exact ((ballCutoff_contDiff x₀ R hR).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable.mul
        (hu.sub aestronglyMeasurable_const)
  have hrepReverse : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (Hs.toL2 s (W t) : Space d → ℝ) := by
    filter_upwards [hWrep] with t ht
    exact ht.symm
  have hglobal := energyRepresentative_integratedEnergy
    (fun t => (W t : Hs d s)) (Lp.memLp W) w hwMeas hrepReverse
  have hwL2 : MemLp w 2
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hglobal.1
  have hconstantTail : weightedTailNorm s (fun _ : Space d => κ) < (∞ : ℝ≥0∞) := by
    have heq : weightedTailNorm s (fun _ : Space d => κ) =
        ENNReal.ofReal |κ| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
      simpa only [mul_one] using
        (weightedTailNorm_smul s κ (fun _ : Space d => (1 : ℝ)))
    rw [heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (weightedTailNorm_one_lt_top hd hs0)
  have hconstantTailTime : (∫⁻ t in I, weightedTailNorm s
      (fun _ : Space d => κ)) < (∞ : ℝ≥0∞) := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hconstantTail
      (by simpa only [Measure.restrict_apply_univ] using hIfinite)
  have hshiftTailBound := integrated_weightedTailNorm_sub_le s I u
    (fun _ : SpaceTime d => κ) hu aestronglyMeasurable_const
  have hshiftTail : (∫⁻ t in I, weightedTailNorm s
      (fun x => u (t, x) - κ)) < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt hshiftTailBound
      (ENNReal.add_lt_top.mpr ⟨hTail, hconstantTailTime⟩)
  have htailPoint (t : ℝ) : weightedTailNorm s
      (fun x => ξ x * (u (t, x) - κ)) ≤
      weightedTailNorm s (fun x => u (t, x) - κ) := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hξ := ballCutoff_mem_Icc x₀ R hR x
    have hnum : |ξ x * (u (t, x) - κ)| ≤ |u (t, x) - κ| := by
      rw [abs_mul, abs_of_nonneg hξ.1]
      exact mul_le_of_le_one_left (abs_nonneg (u (t, x) - κ)) hξ.2
    have hden : 0 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (by positivity) _
    exact div_le_div_of_nonneg_right hnum hden
  have hwTail : (∫⁻ t in I, weightedTailNorm s
      (fun x => ξ x * (u (t, x) - κ))) < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt
    · exact lintegral_mono_ae (Filter.Eventually.of_forall htailPoint)
    · exact hshiftTail
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hEset : MeasurableSet E := hΩ.inter Metric.isOpen_ball.measurableSet
  have hzrestr : u =ᵐ[
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict
        (univ ×ˢ (N \ Ω))] 0 := by
    rw [ballCutoff_level_restrict_spatial_set I (N \ Ω) (hN.diff hΩ)]
    exact hzero
  have hzcond : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ univ), z.2 ∈ N \ Ω → u z = 0 := by
    have hz' := (ae_restrict_iff'
      (MeasurableSet.univ.prod (hN.diff hΩ))).1 hzrestr
    simpa only [Set.mem_prod, Set.mem_univ, true_and, Pi.zero_apply] using hz'
  have hwExterior : w ≤ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    rw [← ballCutoff_level_restrict_spatial_set I Eᶜ hEset.compl]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hEset.compl),
      hzcond.filter_mono (ae_mono Measure.restrict_le_self)] with z hz hcond
    by_cases hξ : ξ z.2 = 0
    · simp [w, hξ]
    · have hxB : z.2 ∈ Metric.ball x₀ (3 * R / 4) := by
        rw [← ballCutoff_support x₀ R hR]
        exact Function.mem_support.mpr hξ
      have hxN : z.2 ∈ N := by
        change dist z.2 x₀ < R
        have hxB' : dist z.2 x₀ < 3 * R / 4 := hxB
        linarith
      have hxEball : z.2 ∈ Metric.ball x₀ (7 * R / 8) := by
        change dist z.2 x₀ < 7 * R / 8
        have hxB' : dist z.2 x₀ < 3 * R / 4 := hxB
        linarith
      have hxΩ : z.2 ∉ Ω := by
        intro hxΩ
        exact hz.2 ⟨hxΩ, hxEball⟩
      have hzu := hcond ⟨hxN, hxΩ⟩
      change ξ z.2 * (u z - κ) ≤ 0
      rw [hzu]
      exact mul_nonpos_of_nonneg_of_nonpos
        (ballCutoff_mem_Icc x₀ R hR z.2).1 (sub_nonpos.mpr hκ)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [I, ξ] using hWrep
  · simpa only [I, w, ξ] using hwMeas
  · simpa only [I, w, ξ] using hwL2
  · simpa only [I, w, ξ] using hglobal.2
  · simpa only [I, ξ] using hwTail
  · simpa only [I, E, w, ξ] using hwExterior
  · intro z
    simpa only [positivePart, levelPositivePart] using
      (ballCutoff_level_positivePart_mul
        (ballCutoff x₀ R hR z.2) (u z - κ)
        (ballCutoff_mem_Icc x₀ R hR z.2).1)

/-- A genuine continuous trace of `ξu` on the localized domain can be shifted
by the actual fixed `L²(E)` representative of `κξ`. Its positive part is the
actual weighted positive level, and compact-time tensor derivatives are
unchanged because the fixed increment pairs with the zero integral of `η'`. -/
theorem ballCutoff_level_trace
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (κ : ℝ) (_hκ : 0 ≤ κ)
    (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict
      (Ω ∩ Metric.ball x₀ (7 * R / 8))))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict
        (Ω ∩ Metric.ball x₀ (7 * R / 8))]
        (fun x => ballCutoff x₀ R hR x * u (t, x))) :
    ∃ hsTrace : ℝ → Lp ℝ 2
        (volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))),
      hsTrace = (fun t => h t - ballCutoffDomainL2
        (Ω ∩ Metric.ball x₀ (7 * R / 8))
        (Metric.isBounded_ball.subset inter_subset_right) x₀ R hR κ) ∧
      ContinuousOn hsTrace (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (hsTrace t : Space d → ℝ) =ᵐ[volume.restrict
          (Ω ∩ Metric.ball x₀ (7 * R / 8))]
          (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (positivePartL2 (hsTrace t) : Space d → ℝ) =ᵐ[
          volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))]
          (fun x => ballCutoff x₀ R hR x *
            levelPositivePart κ (u (t, x)))) ∧
      (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η),
        tsupport η ⊆ Ioo a b →
        ∀ v : HsZero d s (Ω ∩ Metric.ball x₀ (7 * R / 8)),
          -(∫ t in Ioo a b, deriv η t *
            ((energyTriple hd s hs0 hs1
              (Ω ∩ Metric.ball x₀ (7 * R / 8))
              (hΩ.inter Metric.isOpen_ball)).pivot (hsTrace t) v)) =
          -(∫ t in Ioo a b, deriv η t *
            ((energyTriple hd s hs0 hs1
              (Ω ∩ Metric.ball x₀ (7 * R / 8))
              (hΩ.inter Metric.isOpen_ball)).pivot (h t) v))) := by
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let hbE : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  let cE : Lp ℝ 2 (volume.restrict E) :=
    ballCutoffDomainL2 E hbE x₀ R hR κ
  have hcE : (cE : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => κ * ballCutoff x₀ R hR x) :=
    ballCutoffDomainL2_ae E hbE x₀ R hR κ
  let hsTrace : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => h t - cE
  have hcontShift : ContinuousOn hsTrace (Icc a b) := by
    dsimp [hsTrace]
    exact hcont.sub continuousOn_const
  have htraceShift : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hsTrace t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ)) := by
    filter_upwards [htrace] with t ht
    filter_upwards [Lp.coeFn_sub (h t) cE, hcE, ht] with x hsub hc hu
    rw [hsub, Pi.sub_apply, hc, hu]
    ring
  have hpositive : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (positivePartL2 (hsTrace t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ballCutoff x₀ R hR x * levelPositivePart κ (u (t, x))) := by
    filter_upwards [htrace] with t ht
    filter_upwards [positivePartL2_ae (hsTrace t), Lp.coeFn_sub (h t) cE,
      hcE, ht] with x hp hsub hc hu
    rw [hp, hsub, Pi.sub_apply, hc, hu]
    rw [show ballCutoff x₀ R hR x * u (t, x) -
      κ * ballCutoff x₀ R hR x =
      ballCutoff x₀ R hR x * (u (t, x) - κ) by ring]
    simpa only [positivePart, levelPositivePart] using
      (ballCutoff_level_positivePart_mul (ballCutoff x₀ R hR x)
        (u (t, x) - κ) (ballCutoff_mem_Icc x₀ R hR x).1)
  have hderivative : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η),
      tsupport η ⊆ Ioo a b →
      ∀ v : HsZero d s E,
        -(∫ t in Ioo a b, deriv η t *
          ((energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)).pivot
            (hsTrace t) v)) =
        -(∫ t in Ioo a b, deriv η t *
          ((energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)).pivot
            (h t) v)) := by
    intro η hη hηI v
    let T := energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)
    have hηderiv : Continuous (deriv η) :=
      (contDiff_infty_iff_deriv.mp hη).2.continuous
    have horigPair : ContinuousOn (fun t => T.pivot (h t) v) (Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
        (T.pivotCLM.continuous.comp_continuousOn hcont)
    have hconstantPair : ContinuousOn (fun _ : ℝ => T.pivot cE v) (Icc a b) :=
      continuousOn_const
    have horigInt : Integrable
        (fun t => deriv η t * T.pivot (h t) v) (volume.restrict (Ioo a b)) :=
      (hηderiv.continuousOn.mul horigPair).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hconstantInt : Integrable
        (fun t => deriv η t * T.pivot cE v) (volume.restrict (Ioo a b)) :=
      (hηderiv.continuousOn.mul hconstantPair).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have haη : η a = 0 := by
      by_contra hne
      exact (lt_irrefl a) (hηI (subset_tsupport η hne)).1
    have hbη : η b = 0 := by
      by_contra hne
      exact (lt_irrefl b) (hηI (subset_tsupport η hne)).2
    have hderivIoc : (∫ t in Ioc a b, deriv η t) = 0 := by
      rw [← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hη.of_le (m := 1) (by simp)).contDiffOn hab.le,
        hbη, haη]
      simp
    have hderivIoo : (∫ t in Ioo a b, deriv η t) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo]
      exact hderivIoc
    have hpoint (t : ℝ) : T.pivot (hsTrace t) v =
        T.pivot (h t) v - T.pivot cE v :=
      congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v)
        (T.pivotCLM.map_sub (h t) cE)
    have hintegral : (∫ t in Ioo a b,
        deriv η t * T.pivot (hsTrace t) v) =
        ∫ t in Ioo a b, deriv η t * T.pivot (h t) v := by
      calc
        _ = ∫ t in Ioo a b,
            (deriv η t * T.pivot (h t) v - deriv η t * T.pivot cE v) :=
          integral_congr_ae (Filter.Eventually.of_forall fun t =>
            (congrArg (fun x : ℝ => deriv η t * x) (hpoint t)).trans
              (mul_sub _ _ _))
        _ = (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) -
              ∫ t in Ioo a b, deriv η t * T.pivot cE v :=
          integral_sub horigInt hconstantInt
        _ = (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) -
              (∫ t in Ioo a b, deriv η t) * T.pivot cE v :=
          congrArg (fun x : ℝ =>
            (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) - x)
            (integral_mul_const (T.pivot cE v) (deriv η))
        _ = ∫ t in Ioo a b, deriv η t * T.pivot (h t) v := by
          exact (congrArg (fun x : ℝ =>
            (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) -
              x * T.pivot cE v) hderivIoo).trans (by simp only [zero_mul, sub_zero])
    exact congrArg Neg.neg hintegral
  refine ⟨hsTrace, ?_, hcontShift, htraceShift, hpositive, hderivative⟩
  rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
