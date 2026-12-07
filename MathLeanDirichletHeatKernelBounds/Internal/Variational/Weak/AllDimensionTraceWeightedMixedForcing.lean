/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy

/-! Mixed-forcing bound for a time-restricted, trace-weighted parabolic-energy test in every
positive dimension. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The strict mixed forcing bound applies to the actual trace-weighted test
on every closed endpoint interval. Its constant is fixed before the geometry,
data, energy path, trace, or time weight. The represented path supplies the
finite full-space mixed norm and fractional energy required by the generic
forcing estimate. -/
theorem all_dimension_mixedForcing_traceWeightedTestRepresentative_scaled_bound
    {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), MeasurableSet D → D ⊆ Metric.ball x₀ R →
      let a : ℝ := t₀ - R ^ (2 * s)
      let I : Set ℝ := Ioo a t₀
      ∀ (f : SpaceTime d → ℝ),
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ →
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (U : ParabolicEnergy d s D I) (v : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U v →
      (h : ℝ → Lp ℝ 2 (volume.restrict D)) →
      ContinuousOn h (Icc a t₀) →
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s D (U.val.1 t) = h t) →
      ∀ (χ : ℝ → ℝ), Continuous χ → (∀ t, 0 ≤ χ t) → (∀ t, χ t ≤ 1) →
      ∀ e : ℝ, e ∈ Icc a t₀ →
      Integrable
        (fun z => f z * traceWeightedTestRepresentative a e χ v z)
        (volume.restrict (I ×ˢ D)) ∧
      Integrable (fun z => f z * ((χ z.1) ^ 2 * v z))
        (volume.restrict (Ioo a e ×ˢ D)) ∧
      (∫ z in I ×ˢ D, f z * traceWeightedTestRepresentative a e χ v z) =
        ∫ z in (Ioo a e ×ˢ D), f z * ((χ z.1) ^ 2 * v z) ∧
      |∫ z in I ×ˢ D, f z * traceWeightedTestRepresentative a e χ v z| ≤
        ε * (2 * traceWeightedSup a t₀ χ h +
          (traceWeightedEnergy s a t₀ χ v).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  have hdata := all_dimension_mixedForcing_representative_scaled_bound
    hs hdNat q q' r r' hforcing ε hε
  let C : ℝ := Classical.choose hdata
  have hC : 0 < C := (Classical.choose_spec hdata).1
  have hbound := (Classical.choose_spec hdata).2
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB a I f hf hfN
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U v hv h hh htrace χ hχ hχ0 hχ1 e he
  let θ : ℝ → ℝ := fun t => (χ t) ^ 2
  have hθ : Measurable θ := (hχ.pow 2).measurable
  have hθb : ∀ t, |θ t| ≤ 1 := by
    intro t
    have hsq : (χ t) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (hχ0 t) (sub_nonneg.mpr (hχ1 t))]
    change |(χ t) ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  let Uχ : ParabolicEnergy d s D I :=
    EnergyIntersection.timeScalar U θ hθ hθb
  let Ue : ParabolicEnergy d s D I :=
    EnergyIntersection.timeIndicator Uχ (Ioo a e) measurableSet_Ioo
  let ψ : SpaceTime d → ℝ := traceWeightedTestRepresentative a e χ v
  have hweighted : ParabolicEnergy.Represents Uχ
      (fun z => (χ z.1) ^ 2 * v z) := by
    exact EnergyIntersection.represents_timeScalar
      (parabolicEnergyInclusion d s D) U v hv θ hθ hθb
  have htest : ParabolicEnergy.Represents Ue ψ := by
    simpa only [Ue, Uχ, ψ, θ] using
      (parabolicEnergy_represents_traceWeightedTestIndicator
        (U := U) (v := v) hv χ hχ hχ0 hχ1)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hab : a ≤ t₀ := by
    dsimp [a]
    linarith
  have hNweighted := parabolicEnergy_traceWeighted_mixedLpNorm_sq_le
    (d := d) (s := s) (a := a) (b := t₀) (D := D) hD hab
    U v hv h hh htrace χ hχ hχ0 hχ1
  have hNle : mixedLpNorm ∞ 2 I univ ψ ≤
      mixedLpNorm ∞ 2 I univ (fun z => (χ z.1) ^ 2 * v z) := by
    calc
      mixedLpNorm ∞ 2 I univ ψ = ‖Ue.val.2‖ₑ :=
        EnergyIntersection.mixedNorm_eq (parabolicEnergyInclusion d s D) Ue htest
      _ ≤ ‖Uχ.val.2‖ₑ := by
        apply ENNReal.coe_le_coe.mpr
        apply NNReal.coe_le_coe.mpr
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards
          [EnergyIntersection.timeIndicator_snd_ae Uχ (Ioo a e) measurableSet_Ioo]
          with t ht
        exact (congrArg norm ht).le.trans (norm_indicator_le_norm_self _ _)
      _ = mixedLpNorm ∞ 2 I univ (fun z => (χ z.1) ^ 2 * v z) :=
        (EnergyIntersection.mixedNorm_eq (parabolicEnergyInclusion d s D)
          Uχ hweighted).symm
  have hNtest : (mixedLpNorm ∞ 2 I univ ψ) ^ 2 ≤
      ENNReal.ofReal (2 * traceWeightedSup a t₀ χ h) := by
    calc
      _ ≤ (mixedLpNorm ∞ 2 I univ
          (fun z => (χ z.1) ^ 2 * v z)) ^ 2 := by gcongr
      _ ≤ ENNReal.ofReal (2 * traceWeightedSup a t₀ χ h) := hNweighted
  have hNtestFinite : mixedLpNorm ∞ 2 I univ ψ < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have hbad : (⊤ : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * traceWeightedSup a t₀ χ h) := by
      simpa [htop] using hNtest
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hbad
  have hYfinite := traceWeightedEnergy_lt_top_of_represents
    (d := d) (s := s) (a := a) (b := t₀) (D := D) U v hv χ hχ0 hχ1
  have hEtestLe := traceWeightedTestIndicator_fullEnergy_le
    (s := s) (a := a) (b := t₀) (e := e) χ hχ0 hχ1 v
  have hEtestFinite :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => ψ (t, x))) < ∞ := hEtestLe.trans_lt hYfinite
  have hzeroTest : ψ =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 :=
    all_dimension_parabolicEnergy_representative_zero_exterior Ue ψ htest x₀ R hDB
  have hforcingResult := hbound R hR t₀ x₀ D hDB f ψ hf htest.1 hfN
    hNtestFinite hEtestFinite hzeroTest
  have htraceSup := traceWeightedSup_spec hab χ hχ h hh
  have hX : 0 ≤ traceWeightedSup a t₀ χ h := htraceSup.1
  have hNreal : (mixedLpNorm ∞ 2 I univ ψ).toReal ^ 2 ≤
      2 * traceWeightedSup a t₀ χ h := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNtest
    have h2X : 0 ≤ 2 * traceWeightedSup a t₀ χ h :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hX
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal h2X] using hreal
  have hEreal :
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => ψ (t, x))).toReal ≤
        (traceWeightedEnergy s a t₀ χ v).toReal :=
    ENNReal.toReal_mono hYfinite.ne hEtestLe
  have hboundReal :
      ε * ((mixedLpNorm ∞ 2 I univ ψ).toReal ^ 2 +
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => ψ (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 ≤
      ε * (2 * traceWeightedSup a t₀ χ h +
        (traceWeightedEnergy s a t₀ χ v).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hNreal hEreal) hε.le) le_rfl
  let S : Set (SpaceTime d) := Ioo a e ×ˢ D
  have hTmeas : MeasurableSet (I ×ˢ D) := measurableSet_Ioo.prod hD
  have hSmeas : MeasurableSet S := measurableSet_Ioo.prod hD
  have hST : S ⊆ I ×ˢ D := by
    intro z hz
    exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 he.2⟩, hz.2⟩
  have hmeasure : volume.restrict S ≤ volume.restrict (I ×ˢ D) :=
    Measure.restrict_mono hST le_rfl
  have hphysicalBase : Integrable (fun z => f z * ψ z) (volume.restrict S) :=
    hforcingResult.1.mono_measure hmeasure
  have htestPoint (z : SpaceTime d) :
      ψ z = if z.1 ∈ Ioo a e then (χ z.1) ^ 2 * v z else 0 :=
    traceWeightedTestRepresentative_apply χ v z.1 z.2
  have hphysicalEq : (fun z => f z * ψ z) =ᵐ[volume.restrict S]
      (fun z => f z * ((χ z.1) ^ 2 * v z)) := by
    filter_upwards [ae_restrict_mem hSmeas] with z hz
    exact congrArg (fun r : ℝ => f z * r)
      ((htestPoint z).trans (ite_eq_left hz.1))
  have hphysical : Integrable (fun z => f z * ((χ z.1) ^ 2 * v z))
      (volume.restrict S) := hphysicalBase.congr hphysicalEq
  have hindicatorEq : (fun z => f z * ψ z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => S.indicator (fun z => f z * ((χ z.1) ^ 2 * v z)) z) := by
    filter_upwards [ae_restrict_mem hTmeas] with z hz
    by_cases ht : z.1 ∈ Ioo a e
    · have hzS : z ∈ S := ⟨ht, hz.2⟩
      calc
        f z * ψ z = f z * ((χ z.1) ^ 2 * v z) :=
          congrArg (fun r : ℝ => f z * r) ((htestPoint z).trans (ite_eq_left ht))
        _ = _ := by simp only [Set.indicator_of_mem hzS]
    · have hzS : z ∉ S := fun hzS => ht hzS.1
      calc
        f z * ψ z = f z * 0 :=
          congrArg (fun r : ℝ => f z * r) ((htestPoint z).trans (ite_eq_right ht))
        _ = 0 := mul_zero _
        _ = _ := by simp only [Set.indicator_of_notMem hzS]
  have hintegral :
      (∫ z in I ×ˢ D, f z * ψ z) =
        ∫ z in S, f z * ((χ z.1) ^ 2 * v z) := by
    calc
      (∫ z in I ×ˢ D, f z * ψ z) =
          ∫ z in I ×ˢ D, S.indicator
            (fun z => f z * ((χ z.1) ^ 2 * v z)) z := integral_congr_ae hindicatorEq
      _ = ∫ z in S, f z * ((χ z.1) ^ 2 * v z)
          ∂(volume.restrict (I ×ˢ D)) := by
        rw [← integral_indicator hSmeas]
      _ = ∫ z in S, f z * ((χ z.1) ^ 2 * v z) := by
        rw [Measure.restrict_restrict_of_subset hST]
  refine ⟨hforcingResult.1, hphysical, hintegral, ?_⟩
  exact hforcingResult.2.trans hboundReal

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
