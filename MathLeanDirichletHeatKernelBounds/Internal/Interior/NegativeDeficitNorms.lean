/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual inner-cylinder norm data from a positive-part trace bound and an
actual global energy integral. This is a quadratic auxiliary for Liao2022,
Lemma DG1, lines 506--690; it does not assert nonlinear source closure.

-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal InnerProductSpace

private theorem negativeDeficit_mixed_eq_pivot {d : ℕ}
    (J : Set ℝ) (w : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hh : AEStronglyMeasurable h (volume.restrict J))
    (hsections : ∀ᵐ t ∂volume.restrict J,
      (h t : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)))
    (q : ℝ≥0∞) :
    mixedLpNorm q 2 J univ w = eLpNorm h q (volume.restrict J) := by
  calc
    _ = eLpNorm (fun t => ‖h t‖ₑ) q (volume.restrict J) := by
      apply eLpNorm_congr_ae
      filter_upwards [hsections] with t ht
      rw [Measure.restrict_univ, ← eLpNorm_congr_ae ht, ← Lp.eNorm_def]
    _ = _ := eLpNorm_eNorm h hh

/-- Convert the actual positive trace and real global energy bounds on an
inner interval of length at most one into the three extended norm bounds.
Continuity of the trace is unnecessary once its pointwise bound is supplied.
All norm and extended energy finiteness follows from these data and `P`. -/
theorem negativeDeficit_inner_norm_data
    {d : ℕ} {s a b c : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hac : a ≤ c)
    (hwidth : b - c ≤ 1) (A : ℝ) (hA : 0 ≤ A) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (P : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ)
    (_hRep : ParabolicEnergy.Represents P w)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict D))
    (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 t) = positivePartL2 (hlevel t))
    (_hpotential : ∀ t ∈ Icc c b, positivePartPotential (hlevel t) ≤ A)
    (_henergyInt : Integrable
      (fun t => (fractionalEnergy s univ univ (fun x => w (t, x))).toReal)
      (volume.restrict (Ioo c b)))
    (_henergyReal : (∫ t in Ioo c b,
      (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) ≤ A),
    AEStronglyMeasurable w
        (volume.restrict (Ioo c b ×ˢ (univ : Set (Space d)))) ∧
    (mixedLpNorm ∞ 2 (Ioo c b) univ w) ^ 2 ≤ ENNReal.ofReal (2 * A) ∧
    (mixedLpNorm 2 2 (Ioo c b) univ w) ^ 2 ≤ ENNReal.ofReal (2 * A) ∧
    (∫⁻ t in Ioo c b, fractionalEnergy s univ univ
      (fun x => w (t, x))) ≤ ENNReal.ofReal A := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro P w hRep hlevel htrace hpotential henergyInt henergyReal
  have hJI : Ioo c b ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hac ht.1, ht.2⟩
  have hμ : volume.restrict (Ioo c b) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono_set volume hJI
  have hw : AEStronglyMeasurable w
      (volume.restrict (Ioo c b ×ˢ (univ : Set (Space d)))) :=
    hRep.1.mono_measure (Measure.restrict_mono_set volume
      (fun z hz => ⟨hJI hz.1, hz.2⟩))
  have htr := ae_restrict_of_ae_restrict_of_subset hJI htrace
  have hcompat := ae_restrict_of_ae_restrict_of_subset hJI P.property
  have hsections := ae_restrict_of_ae_restrict_of_subset hJI hRep.2
  have hpivot : AEStronglyMeasurable
      (fun t => P.val.2 t) (volume.restrict (Ioo c b)) :=
    (Lp.aestronglyMeasurable P.val.2).mono_measure hμ
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo c b),
      ‖P.val.2 t‖ ≤ Real.sqrt (2 * A) := by
    filter_upwards [htr, hcompat, ae_restrict_mem measurableSet_Ioo]
      with t ht hc hmem
    have hn : ‖positivePartL2 (hlevel t)‖ = ‖P.val.2 t‖ := by
      calc
        ‖positivePartL2 (hlevel t)‖ =
            ‖HsZero.toL2Domain s D (P.val.1 t)‖ := congrArg norm ht.symm
        _ = ‖Hs.toL2 s (P.val.1 t : Hs d s)‖ :=
          (HsZero.norm_toL2_eq_norm_toL2Domain s D hD (P.val.1 t)).symm
        _ = ‖parabolicEnergyInclusion d s D (P.val.1 t)‖ := rfl
        _ = ‖P.val.2 t‖ := congrArg norm hc
    have hb := hpotential t (Ioo_subset_Icc_self hmem)
    change (1 / 2 : ℝ) * ‖positivePartL2 (hlevel t)‖ ^ 2 ≤ A at hb
    rw [hn] at hb
    apply Real.le_sqrt_of_sq_le
    linarith only [hb]
  have hPsections : ∀ᵐ t ∂volume.restrict (Ioo c b),
      (P.val.2 t : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) := by
    filter_upwards [hsections, hcompat] with t ht hc
    rw [hc] at ht
    exact ht
  have hmix (q : ℝ≥0∞) : mixedLpNorm q 2 (Ioo c b) univ w =
      eLpNorm (fun t => P.val.2 t) q (volume.restrict (Ioo c b)) :=
    negativeDeficit_mixed_eq_pivot (Ioo c b) w _ hpivot hPsections q
  have hinfty : mixedLpNorm ∞ 2 (Ioo c b) univ w ≤
      ENNReal.ofReal (Real.sqrt (2 * A)) := by
    rw [hmix]
    have hn := eLpNorm_le_of_ae_bound (p := ∞) hpivot hbound
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hn
  have hvol : (volume.restrict (Ioo c b)) univ ≤ (1 : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hwidth
  have htwo : mixedLpNorm 2 2 (Ioo c b) univ w ≤
      ENNReal.ofReal (Real.sqrt (2 * A)) := by
    rw [hmix]
    have hn := eLpNorm_le_of_ae_bound (p := 2) hpivot hbound
    have hf : (volume.restrict (Ioo c b)) univ ^
        ((2 : ℝ≥0∞).toReal)⁻¹ ≤ 1 :=
      ENNReal.rpow_le_one hvol (by norm_num)
    exact hn.trans (calc
      _ ≤ 1 * ENNReal.ofReal (Real.sqrt (2 * A)) := mul_le_mul' hf le_rfl
      _ = _ := one_mul _)
  have hsquare : (ENNReal.ofReal (Real.sqrt (2 * A))) ^ 2 =
      ENNReal.ofReal (2 * A) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (by norm_num) hA)]
  have houter := parabolicEnergy_fractionalEnergy_lintegral_lt_top P w hRep
  have hfinite : (∫⁻ t in Ioo c b,
      fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ :=
    lt_of_le_of_lt (lintegral_mono_set hJI) houter
  -- Obtain measurable extended energy from the actual spacetime representative.
  let W : SpaceTime d → ℝ := hw.mk w
  have hW : Measurable W := hw.measurable_mk
  have hwslices : ∀ᵐ t ∂volume.restrict (Ioo c b),
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have henergyMeas : AEMeasurable
      (fun t => fractionalEnergy s univ univ (fun x => w (t, x)))
      (volume.restrict (Ioo c b)) := by
    apply (measurable_global_energy_sections s W hW).aemeasurable.congr
    filter_upwards [hwslices] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht.symm
  have hfiniteAE := ae_lt_top' henergyMeas hfinite.ne
  have henergyEq : ENNReal.ofReal (∫ t in Ioo c b,
      (fractionalEnergy s univ univ (fun x => w (t, x))).toReal) =
      ∫⁻ t in Ioo c b, fractionalEnergy s univ univ (fun x => w (t, x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal henergyInt
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    apply lintegral_congr_ae
    filter_upwards [hfiniteAE] with t ht
    exact ENNReal.ofReal_toReal ht.ne
  refine ⟨hw, ?_, ?_, ?_⟩
  · exact (pow_le_pow_left₀ zero_le hinfty 2).trans_eq hsquare
  · exact (pow_le_pow_left₀ zero_le htwo 2).trans_eq hsquare
  · rw [← henergyEq]
    exact ENNReal.ofReal_le_ofReal henergyReal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
