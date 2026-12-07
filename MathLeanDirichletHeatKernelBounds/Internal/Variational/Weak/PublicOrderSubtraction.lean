/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
import Mathlib.MeasureTheory.Integral.Prod
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPositiveEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSubtraction

/-! Subtracting a public weak supersolution from a public weak subsolution
preserves the literal buffered public class when their sources are ordered. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem publicOrderSub_sections_eq_mk {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
  have h := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    hu.ae_eq_mk
  filter_upwards [h] with t ht
  simpa only [Filter.EventuallyEq, Measure.restrict_univ] using ht

private theorem publicOrderSub_sections_aemeasurable {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      AEMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  filter_upwards [publicOrderSub_sections_eq_mk hu] with t ht
  exact (hV.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr ht.symm

private theorem publicOrderSub_tail_time_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  have htime := measurable_weightedTailNorm_time s hV
  have hsections := publicOrderSub_sections_eq_mk hu
  have heq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => weightedTailNorm s (fun x => hu.mk u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact weightedTailNorm_congr_ae s ht
  exact (htime.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

private theorem publicOrderSub_mixedLpNorm_sub_le {d : ℕ}
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) {u v : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D))) :
    mixedLpNorm q r I D (fun z => u z - v z) ≤
      mixedLpNorm q r I D u + mixedLpNorm q r I D v := by
  have hU : Measurable (hu.mk u) := hu.measurable_mk
  have hV : Measurable (hv.mk v) := hv.measurable_mk
  have hUV : Measurable (fun z => hu.mk u z - hv.mk v z) := hU.sub hV
  have hsub : (fun z => u z - v z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hu.mk u z - hv.mk v z) := hu.ae_eq_mk.sub hv.ae_eq_mk
  have hUeq : mixedLpNorm q r I D u = mixedLpNorm q r I D (hu.mk u) :=
    mixedLpNorm_congr_ae q r I D hu.ae_eq_mk
  have hVeq : mixedLpNorm q r I D v = mixedLpNorm q r I D (hv.mk v) :=
    mixedLpNorm_congr_ae q r I D hv.ae_eq_mk
  have htriangle :
      mixedLpNorm q r I D (fun z => hu.mk u z - hv.mk v z) ≤
        mixedLpNorm q r I D (hu.mk u) + mixedLpNorm q r I D (hv.mk v) := by
    unfold mixedLpNorm
    calc
      _ ≤ eLpNorm (fun t =>
          eLpNorm (fun x => hu.mk u (t, x)) r (volume.restrict D) +
            eLpNorm (fun x => hv.mk v (t, x)) r (volume.restrict D)) q
            (volume.restrict I) := by
        apply eLpNorm_mono_eNorm
          (measurable_spatial_eLpNorm r D
            (fun z => hu.mk u z - hv.mk v z) hUV).aestronglyMeasurable
        intro t
        simp only [eNorm_eq_self]
        exact eLpNorm_sub_le hr
      _ ≤ eLpNorm (fun t => eLpNorm (fun x => hu.mk u (t, x)) r
            (volume.restrict D)) q (volume.restrict I) +
          eLpNorm (fun t => eLpNorm (fun x => hv.mk v (t, x)) r
            (volume.restrict D)) q (volume.restrict I) := eLpNorm_add_le hq
  calc
    mixedLpNorm q r I D (fun z => u z - v z) =
        mixedLpNorm q r I D (fun z => hu.mk u z - hv.mk v z) :=
      mixedLpNorm_congr_ae q r I D hsub
    _ ≤ mixedLpNorm q r I D (hu.mk u) + mixedLpNorm q r I D (hv.mk v) := htriangle
    _ = mixedLpNorm q r I D u + mixedLpNorm q r I D v := by rw [← hUeq, ← hVeq]

private theorem publicOrderSub_integral_prod_eq_iterated {d : ℕ} {I : Set ℝ}
    {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hg : Integrable g (volume.restrict (I ×ˢ D))) :
    (∫ z, g z ∂volume.restrict (I ×ˢ D)) = ∫ t in I, ∫ x in D, g (t, x) := by
  rw [spacetime_restrict_eq_prod I D]
  have hp : Integrable g ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hg
  exact integral_prod _ hp

/-- Subtracting an actual public weak supersolution from an actual public weak
subsolution preserves every clause of the buffered public predicate. The
source order is used only after restricting the test's actual nonnegativity
to the physical interior. -/
theorem weakSubsolution_sub_supersolution_of_source_le {d : ℕ} {s : ℝ}
    {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u v f_u f_v : SpaceTime d → ℝ}
    (hu : IsWeakSubsolution s K I D u f_u)
    (hv : IsWeakSupersolution s K I D v f_v)
    (hsource : f_u ≤ᵐ[volume.restrict (I ×ˢ D)] f_v) :
    IsWeakSubsolution s K I D (fun z => u z - v z) (fun _ => 0) := by
  rcases hu with ⟨hI, hD, hDbounded, huMeas, _hfuMeas, huInf, huL2,
    ⟨U, hUopen, hDU, hUEnergy⟩, huTail, huTests⟩
  rcases hv with ⟨_, _, _, hvMeas, _hfvMeas, hvInf, hvL2,
    ⟨V, hVopen, hDV, hVEnergy⟩, hvTail, hvTests⟩
  let W : Set (Space d) := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hDW : closure D ⊆ W := subset_inter hDU hDV
  have hUenergyW_le :
      (∫⁻ t in I, fractionalEnergy s D W (fun x => u (t, x))) ≤
        ∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x)) :=
    lintegral_mono fun t => fractionalEnergy_mono s (fun x => u (t, x))
      (Subset.refl D) inter_subset_left
  have hVenergyW_le :
      (∫⁻ t in I, fractionalEnergy s D W (fun x => v (t, x))) ≤
        ∫⁻ t in I, fractionalEnergy s D V (fun x => v (t, x)) :=
    lintegral_mono fun t => fractionalEnergy_mono s (fun x => v (t, x))
      (Subset.refl D) inter_subset_right
  have hWenergyBound := integrated_fractionalEnergy_sub_le s I D W u v huMeas hvMeas
  have hWenergy :
      (∫⁻ t in I, fractionalEnergy s D W
        (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWenergyBound
    calc
      2 * (∫⁻ t in I, fractionalEnergy s D W (fun x => u (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D W (fun x => v (t, x))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D V (fun x => v (t, x))) := by
            gcongr
      _ < ∞ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) hUEnergy,
          ENNReal.mul_lt_top (by norm_num) hVEnergy⟩
  have hWtailBound := integrated_weightedTailNorm_sub_le s I u v huMeas hvMeas
  have hWtail :
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWtailBound
    exact ENNReal.add_lt_top.mpr ⟨huTail, hvTail⟩
  refine ⟨hI, hD, hDbounded, huMeas.sub hvMeas,
    (measurable_const : Measurable (fun _ : SpaceTime d => (0 : ℝ))).aestronglyMeasurable,
    ?_, ?_, ⟨W, hWopen, hDW, hWenergy⟩, hWtail, ?_⟩
  · apply lt_of_le_of_lt
      (publicOrderSub_mixedLpNorm_sub_le ∞ 2 (by simp) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huInf, hvInf⟩
  · apply lt_of_le_of_lt
      (publicOrderSub_mixedLpNorm_sub_le 2 2 (by norm_num) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huL2, hvL2⟩
  · intro φ φt hφ hφnonneg
    obtain ⟨huTime, huSource, huTriple, huWeak⟩ := huTests φ φt hφ hφnonneg
    obtain ⟨hvTime, hvSource, hvTriple, hvWeak⟩ := hvTests φ φt hφ hφnonneg
    have hnonnegD :
        (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ D)] φ :=
      Filter.Eventually.filter_mono
        (ae_mono (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)) hφnonneg
    have hsourcePoint : (fun z => f_u z * φ z) ≤ᵐ[
        volume.restrict (I ×ˢ D)] (fun z => f_v z * φ z) := by
      filter_upwards [hsource, hnonnegD] with z hfu_v hφz
      exact mul_le_mul_of_nonneg_right hfu_v hφz
    have hsourceIntegralLe :
        (∫ z, f_u z * φ z ∂volume.restrict (I ×ˢ D)) ≤
          ∫ z, f_v z * φ z ∂volume.restrict (I ×ˢ D) :=
      integral_mono_ae huSource hvSource hsourcePoint
    have hsourceIteratedLe :
        (∫ t in I, ∫ x in D, f_u (t, x) * φ (t, x)) ≤
          ∫ t in I, ∫ x in D, f_v (t, x) * φ (t, x) := by
      rw [← publicOrderSub_integral_prod_eq_iterated huSource,
        ← publicOrderSub_integral_prod_eq_iterated hvSource]
      exact hsourceIntegralLe
    have hTimeAlgebra : (fun z => u z * φt z - v z * φt z) =
        (fun z => (u z - v z) * φt z) := by
      funext z
      ring
    have hWtime : Integrable (fun z => (u z - v z) * φt z)
        (volume.restrict (I ×ˢ D)) :=
      (huTime.sub hvTime).congr (Eventually.of_forall fun z => congrFun hTimeAlgebra z)
    have hTripleAlgebra :
        (fun z : ℝ × Space d × Space d =>
          (u (z.1, z.2.1) - u (z.1, z.2.2)) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal -
          (v (z.1, z.2.1) - v (z.1, z.2.2)) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal) =
        (fun z =>
          ((u (z.1, z.2.1) - v (z.1, z.2.1)) -
              (u (z.1, z.2.2) - v (z.1, z.2.2))) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal) := by
      funext z
      ring
    have hWtriple : Integrable
        (fun z : ℝ × Space d × Space d =>
          ((u (z.1, z.2.1) - v (z.1, z.2.1)) -
              (u (z.1, z.2.2) - v (z.1, z.2.2))) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
              (K z.1 z.2.1 z.2.2).toReal)
        (volume.restrict (I ×ˢ univ)) :=
      (huTriple.sub hvTriple).congr
        (Eventually.of_forall fun z => congrFun hTripleAlgebra z)
    have hUform := energyForm_integrable_of_fullPair huTriple
    have hVform := energyForm_integrable_of_fullPair hvTriple
    have hWform := energyForm_integrable_of_fullPair
      (u := fun z => u z - v z) (v := φ) hWtriple
    have hTimeProduct :
        (∫ t in I, ∫ x in D, (u (t, x) - v (t, x)) * φt (t, x)) =
          (∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) -
            (∫ t in I, ∫ x in D, v (t, x) * φt (t, x)) := by
      rw [← publicOrderSub_integral_prod_eq_iterated hWtime,
        ← publicOrderSub_integral_prod_eq_iterated huTime,
        ← publicOrderSub_integral_prod_eq_iterated hvTime]
      calc
        _ = ∫ z, (u z * φt z - v z * φt z)
            ∂volume.restrict (I ×ˢ D) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => (congrFun hTimeAlgebra z).symm
        _ = _ := integral_sub huTime hvTime
    have hTripleIntegral :
        (∫ z : ℝ × Space d × Space d,
          ((u (z.1, z.2.1) - v (z.1, z.2.1)) -
              (u (z.1, z.2.2) - v (z.1, z.2.2))) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
              (K z.1 z.2.1 z.2.2).toReal ∂volume.restrict (I ×ˢ univ)) =
          (∫ z : ℝ × Space d × Space d,
            (u (z.1, z.2.1) - u (z.1, z.2.2)) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
                (K z.1 z.2.1 z.2.2).toReal ∂volume.restrict (I ×ˢ univ)) -
            (∫ z : ℝ × Space d × Space d,
              (v (z.1, z.2.1) - v (z.1, z.2.2)) *
                (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
                  (K z.1 z.2.1 z.2.2).toReal ∂volume.restrict (I ×ˢ univ)) := by
      calc
        _ = ∫ z : ℝ × Space d × Space d,
            ((u (z.1, z.2.1) - u (z.1, z.2.2)) *
                (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
                  (K z.1 z.2.1 z.2.2).toReal -
              (v (z.1, z.2.1) - v (z.1, z.2.2)) *
                (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
                  (K z.1 z.2.1 z.2.2).toReal) ∂volume.restrict (I ×ˢ univ) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => (congrFun hTripleAlgebra z).symm
        _ = _ := integral_sub huTriple hvTriple
    have hEnergy :
        (∫ t in I, energyForm K t (fun x => u (t, x) - v (t, x))
          (fun x => φ (t, x))) =
          (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) -
            (∫ t in I, energyForm K t (fun x => v (t, x)) (fun x => φ (t, x))) := by
      rw [hWform.2, hUform.2, hVform.2, hTripleIntegral]
      ring
    have hWeakDifference :
        -(∫ t in I, ∫ x in D, (u (t, x) - v (t, x)) * φt (t, x)) +
            (∫ t in I, energyForm K t (fun x => u (t, x) - v (t, x))
              (fun x => φ (t, x))) ≤ 0 := by
      calc
        _ = (-(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
                (∫ t in I, energyForm K t (fun x => u (t, x))
                  (fun x => φ (t, x)))) -
              (-(∫ t in I, ∫ x in D, v (t, x) * φt (t, x)) +
                (∫ t in I, energyForm K t (fun x => v (t, x))
                  (fun x => φ (t, x)))) := by
          rw [hTimeProduct, hEnergy]
          ring
        _ ≤ (∫ t in I, ∫ x in D, f_u (t, x) * φ (t, x)) -
              (∫ t in I, ∫ x in D, f_v (t, x) * φ (t, x)) :=
          sub_le_sub huWeak hvWeak
        _ ≤ 0 := sub_nonpos.mpr hsourceIteratedLe
    refine ⟨hWtime, ?_, hWtriple, ?_⟩
    · simp only [zero_mul]
      exact integrable_zero _ _ _
    · simpa only [zero_mul, integral_zero] using hWeakDifference

end MathLeanDirichletHeatKernelBounds.Internal.Variational
