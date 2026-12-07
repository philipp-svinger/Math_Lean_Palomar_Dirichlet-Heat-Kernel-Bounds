/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicDiagonalGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SliceMassNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual parabolic Sobolev gain expressed using spatial square mass
and actual fractional energy. These are analytic inputs, to be produced by
power testing in PDE applications. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Actual square-mass and energy bounds produce a data-only parabolic gain.
The exponent and constant precede the function, time set and mass bounds. -/
theorem parabolic_mass_energy_gain_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ q C : ℝ, 2 < q ∧ q < 4 ∧ 0 < C ∧
      ∀ (I : Set ℝ) (w : SpaceTime d → ℝ), Measurable w →
      (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => w (t, x))) →
      ∀ S L E : ℝ, 0 ≤ S → 0 ≤ L → 0 ≤ E →
      (∀ᵐ t ∂volume.restrict I, (∫ x : Space d, w (t, x) ^ 2) ≤ S) →
      Integrable (fun t => ∫ x : Space d, w (t, x) ^ 2) (volume.restrict I) →
      (∫ t in I, ∫ x : Space d, w (t, x) ^ 2) ≤ L →
      Integrable (fun t =>
        (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal)
        (volume.restrict I) →
      (∫ t in I,
        (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal) ≤ E →
      eLpNorm w (ENNReal.ofReal q) (volume.restrict (I ×ˢ Set.univ)) < ∞ ∧
        eLpNorm w (ENNReal.ofReal q) (volume.restrict (I ×ˢ Set.univ)) ^ q ≤
          ENNReal.ofReal (C * S ^ ((q - 2) / 2) * (E + L)) := by
  obtain ⟨q, C, hq2, hq4, hC, hgain⟩ := parabolic_diagonal_gain_exists hd s hs0 hs1
  refine ⟨q, C, hq2, hq4, hC, ?_⟩
  intro I w hw hslices S L E hS hL hE hmass hmassInt hmassBound henergyInt henergyBound
  have hLpSlices := hslices.mono fun _ ht => ht.1
  obtain ⟨hInf, hInfSq⟩ :=
    mixedLpNorm_top_two_sq_le_of_ae_slice_mass_le I w hw hLpSlices hS hmass
  obtain ⟨hTwo, hTwoSq⟩ :=
    mixedLpNorm_two_two_sq_eq_of_integrable_slice_mass I w hw hLpSlices hmassInt
  have henergyEq :
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) =
        ENNReal.ofReal (∫ t in I,
          (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal) := by
    calc
      _ = ∫⁻ t in I, ENNReal.ofReal
          (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal := by
        apply lintegral_congr_ae
        filter_upwards [hslices] with t ht
        exact (ENNReal.ofReal_toReal ht.2.ne).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal henergyInt
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
  have henergyFinite :
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) < ∞ := by
    rw [henergyEq]
    exact ENNReal.ofReal_lt_top
  have hwAE := hw.aestronglyMeasurable.mono_measure
    (Measure.restrict_le_self (μ := (volume : Measure (SpaceTime d)))
      (s := I ×ˢ Set.univ))
  obtain ⟨_hMixed, hJoint, _hEq, hEstimate⟩ := hgain I w hwAE hInf hTwo henergyFinite
  have hexp : 0 ≤ (q - 2) / 2 := by linarith
  have hInfPower : mixedLpNorm ∞ 2 I Set.univ w ^ (q - 2) ≤
      ENNReal.ofReal S ^ ((q - 2) / 2) := by
    calc
      mixedLpNorm ∞ 2 I Set.univ w ^ (q - 2) =
          (mixedLpNorm ∞ 2 I Set.univ w ^ (2 : ℕ)) ^ ((q - 2) / 2) := by
        rw [← ENNReal.rpow_natCast_mul]
        congr 1
        ring
      _ ≤ _ := ENNReal.rpow_le_rpow hInfSq hexp
  have hMassLe : mixedLpNorm 2 2 I Set.univ w ^ (2 : ℕ) ≤ ENNReal.ofReal L := by
    rw [hTwoSq]
    exact ENNReal.ofReal_le_ofReal hmassBound
  have hEnergyLe :
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ≤
        ENNReal.ofReal E := by
    rw [henergyEq]
    exact ENNReal.ofReal_le_ofReal henergyBound
  refine ⟨hJoint, hEstimate.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal S ^ ((q - 2) / 2) *
        (ENNReal.ofReal E + ENNReal.ofReal L) := by gcongr
    _ = ENNReal.ofReal (C * S ^ ((q - 2) / 2) * (E + L)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hS hexp, ← ENNReal.ofReal_add hE hL,
        ← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hS _))]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
