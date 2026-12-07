/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import Mathlib.MeasureTheory.Integral.Prod

/-! Local bounds for negative-level traces and their spatial integrals. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

theorem negative_level_trace_upper {d : ℕ} {a b M : ℝ} {E : Set (Space d)}
    (hab : a < b) (hM : 0 ≤ M) (hE : volume E < ∞)
    (eta : Space d → ℝ) (hEtaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hcont : ContinuousOn hlevel (Icc a b))
    (hNonnegE : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ E), 0 ≤ u z)
    (hshiftActual : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => eta x * (M - u (t, x))) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, (hlevel t : Space d → ℝ) x ≤ M := by
  let I := Ioo a b
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hE.ne
  have hNonnegEProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict E)),
      0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod]
    exact hNonnegE
  have hNonnegSlices := Measure.ae_ae_of_ae_prod hNonnegEProd
  have hUpperAE : ∀ᵐ t ∂volume.restrict I,
      ∀ᵐ x ∂volume.restrict E, (hlevel t : Space d → ℝ) x ≤ M := by
    filter_upwards [hshiftActual, hNonnegSlices] with t ht hn
    filter_upwards [ht, hn] with x hx hux
    rw [hx]
    calc
      eta x * (M - u (t, x)) ≤ eta x * M :=
        mul_le_mul_of_nonneg_left (sub_le_self M hux) (hEtaRange x).1
      _ ≤ M := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hEtaRange x).2 hM
  exact continuousOn_lp_ae_upper_bound (volume.restrict E) hab hlevel hcont hUpperAE

theorem negative_level_density_bounds {d : ℕ} {s rTail M T : ℝ} {I : Set ℝ}
    (x₀ : Space d) (N : Set (Space d)) (hN : volume N < ∞)
    (hrTail : 0 ≤ rTail) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (w : SpaceTime d → ℝ) (hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ))) :
    let v := fun z => levelPositivePart (-M) (w z)
    let parentFactor := rTail ^ (-2 * s)
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let far := fun t => (∫ x in N, |v (t, x)|) *
      (parentFactor * (tail s rTail x₀ v t).toReal)
    (∀ᵐ z ∂volume.restrict (I ×ˢ N), v z ≤ M) →
    (∀ᵐ t ∂volume.restrict I, tail s rTail x₀ v t ≤ ENNReal.ofReal T) →
    ∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N ∧
      far t ≤ M * (volume : Measure (Space d)).real N * (parentFactor * T) := by
  intro v parentFactor mass far hBound hTailHeight
  let : IsFiniteMeasure (volume.restrict N) := isFiniteMeasure_restrict.mpr hN.ne
  have hRadius0 : 0 ≤ parentFactor := Real.rpow_nonneg hrTail _
  have hVolN0 : 0 ≤ (volume : Measure (Space d)).real N := ENNReal.toReal_nonneg
  have hv0 (z : SpaceTime d) : 0 ≤ v z := le_max_right _ _
  have hvMeas : AEStronglyMeasurable v ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact ((levelPositivePart_lipschitz (-M)).continuous.comp_aestronglyMeasurable
      hwMeas).mono_measure
        (Measure.restrict_mono
          (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl)
  have hBoundProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)), v z ≤ M := by
    rw [← spacetime_restrict_eq_prod]
    exact hBound
  have hBoundSlices := Measure.ae_ae_of_ae_prod hBoundProd
  have hSliceMeas := hvMeas.prodMk_left
  filter_upwards [hSliceMeas, hBoundSlices, hTailHeight] with t hmeas hbound htail
  have hvLp : MemLp (fun x => v (t, x)) 2 (volume.restrict N) := by
    apply MemLp.of_bound hmeas M
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hv0 (t, x))] using hx
  have hvSq : Integrable (fun x => v (t, x) ^ 2) (volume.restrict N) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hvLp.integrable_sq
  have hvOne : Integrable (fun x => v (t, x)) (volume.restrict N) :=
    memLp_one_iff_integrable.mp (hvLp.mono_exponent (by norm_num))
  have hvAbs : Integrable (fun x => |v (t, x)|) (volume.restrict N) := by
    simpa only [Real.norm_eq_abs] using hvOne.norm
  have hMassBound : mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N := by
    have hi := integral_mono_ae hvSq (integrable_const (M ^ 2))
      (hbound.mono (fun x hx => pow_le_pow_left₀ (hv0 (t, x)) hx 2))
    apply hi.trans_eq
    rw [setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  have hL1Bound : (∫ x in N, |v (t, x)|) ≤ M *
      (volume : Measure (Space d)).real N := by
    have hi := integral_mono_ae hvAbs (integrable_const M)
      (hbound.mono (fun x hx => by
        simpa only [abs_of_nonneg (hv0 (t, x))] using hx))
    apply hi.trans_eq
    rw [setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  have htailFinite : tail s rTail x₀ v t < ∞ :=
    htail.trans_lt ENNReal.ofReal_lt_top
  have htailReal : (tail s rTail x₀ v t).toReal ≤ T := by
    have ht :=
      (ENNReal.toReal_le_toReal htailFinite.ne ENNReal.ofReal_ne_top).2 htail
    simpa only [ENNReal.toReal_ofReal hT] using ht
  refine ⟨hMassBound, ?_⟩
  exact mul_le_mul hL1Bound
    (mul_le_mul_of_nonneg_left htailReal hRadius0)
    (mul_nonneg hRadius0 ENNReal.toReal_nonneg)
    (mul_nonneg hM hVolN0)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
