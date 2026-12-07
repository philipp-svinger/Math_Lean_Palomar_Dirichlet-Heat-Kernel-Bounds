/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Integral.Prod
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPositiveEnergy

/-! Subtraction of public weak solutions with a common source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem publicSub_sections_eq_mk {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
  have h := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    hu.ae_eq_mk
  filter_upwards [h] with t ht
  simpa only [Filter.EventuallyEq, Measure.restrict_univ] using ht

private theorem publicSub_sections_aemeasurable {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      AEMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  filter_upwards [publicSub_sections_eq_mk hu] with t ht
  exact (hV.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr ht.symm

private theorem publicSub_measurable_energy_time {d : ℕ} (s : ℝ)
    (D U : Set (Space d)) {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (fun t => fractionalEnergy s D U (fun x => u (t, x))) := by
  have hinner : Measurable (fun z : ℝ × (Space d × Space d) =>
      ENNReal.ofReal (((u (z.1, z.2.1) - u (z.1, z.2.2)) ^ 2) /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  have h := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d × Space d)).restrict (energyInteraction D U))
    hinner
  change Measurable (fun t => ∫⁻ z in energyInteraction D U,
    ENNReal.ofReal (((u (t, z.1) - u (t, z.2)) ^ 2) /
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) at h
  exact h

private theorem publicSub_energy_time_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) (D U : Set (Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      (volume.restrict I) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  have htime := publicSub_measurable_energy_time s D U hV
  have hsections := publicSub_sections_eq_mk hu
  have heq : (fun t => fractionalEnergy s D U (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => fractionalEnergy s D U (fun x => hu.mk u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact fractionalEnergy_congr_ae s D U ht
  exact (htime.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

private theorem publicSub_tail_time_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  have htime := measurable_weightedTailNorm_time s hV
  have hsections := publicSub_sections_eq_mk hu
  have heq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => weightedTailNorm s (fun x => hu.mk u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact weightedTailNorm_congr_ae s ht
  exact (htime.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

private theorem publicSub_mixedLpNorm_sub_le {d : ℕ}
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

private theorem publicSub_integral_prod_eq_iterated {d : ℕ} {I : Set ℝ}
    {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hg : Integrable g (volume.restrict (I ×ˢ D))) :
    (∫ z, g z ∂volume.restrict (I ×ˢ D)) = ∫ t in I, ∫ x in D, g (t, x) := by
  rw [spacetime_restrict_eq_prod I D]
  have hp : Integrable g ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hg
  exact integral_prod _ hp

/-- The integrated weighted tail of a difference is bounded by the two
original integrated tails on the same interval. -/
theorem integrated_weightedTailNorm_sub_le {d : ℕ} (s : ℝ) (I : Set ℝ)
    (u v : SpaceTime d → ℝ)
    (huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ))) :
    (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) ≤
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) +
        (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) := by
  have hUsections := publicSub_sections_aemeasurable huMeas
  have hVsections := publicSub_sections_aemeasurable hvMeas
  have hUTailTime := publicSub_tail_time_aemeasurable s I huMeas
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => u (t, x) - v (t, x)) ≤
        weightedTailNorm s (fun x => u (t, x)) +
          weightedTailNorm s (fun x => v (t, x)) := by
    filter_upwards [hUsections, hVsections] with t hUt hVt
    have hneg : weightedTailNorm s (fun x => -v (t, x)) =
        weightedTailNorm s (fun x => v (t, x)) := by
      unfold weightedTailNorm
      apply lintegral_congr
      intro x
      simp
    simpa only [Pi.sub_apply, sub_eq_add_neg, hneg] using
      weightedTailNorm_add_le_ae s (w := fun x => -v (t, x)) hUt
        (measurable_neg.comp_aemeasurable hVt)
  calc
    _ ≤ ∫⁻ t in I,
        weightedTailNorm s (fun x => u (t, x)) +
          weightedTailNorm s (fun x => v (t, x)) := lintegral_mono_ae hpoint
    _ = _ := lintegral_add_left' hUTailTime _

/-- The difference of two public weak solutions with the same source is a
public weak solution with zero source. The local energy uses the intersection
of the original buffers, and the public equation is verified for every public
test from its three actual integrability clauses. -/
theorem publicWeakSolution_sub_sameSource {d : ℕ} {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f)
    (hv : IsWeakSolution s K I D v f) :
    IsWeakSolution s K I D (fun z => u z - v z) (fun _ => 0) := by
  rcases hu with ⟨hI, hD, hDbounded, huMeas, _hfMeas, huInf, huL2,
    ⟨U, hUopen, hDU, hUEnergy⟩, huTail, huTests⟩
  rcases hv with ⟨_, _, _, hvMeas, _, hvInf, hvL2,
    ⟨V, hVopen, hDV, hVEnergy⟩, hvTail, hvTests⟩
  let W : Set (Space d) := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hDW : closure D ⊆ W := subset_inter hDU hDV
  have hUenergyW :
      (∫⁻ t in I, fractionalEnergy s D W (fun x => u (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ hUEnergy
    exact lintegral_mono fun t => fractionalEnergy_mono s (fun x => u (t, x))
      (Subset.refl D) inter_subset_left
  have hVenergyW :
      (∫⁻ t in I, fractionalEnergy s D W (fun x => v (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ hVEnergy
    exact lintegral_mono fun t => fractionalEnergy_mono s (fun x => v (t, x))
      (Subset.refl D) inter_subset_right
  have hWenergyBound := integrated_fractionalEnergy_sub_le s I D W u v huMeas hvMeas
  have hWenergy :
      (∫⁻ t in I, fractionalEnergy s D W
        (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWenergyBound
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hUenergyW,
        ENNReal.mul_lt_top (by norm_num) hVenergyW⟩
  have hWtailBound := integrated_weightedTailNorm_sub_le s I u v huMeas hvMeas
  have hWtail :
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWtailBound
    exact ENNReal.add_lt_top.mpr ⟨huTail, hvTail⟩
  refine ⟨hI, hD, hDbounded, huMeas.sub hvMeas,
    (measurable_const : Measurable (fun _ : SpaceTime d => (0 : ℝ))).aestronglyMeasurable,
    ?_, ?_, ⟨W, hWopen, hDW, hWenergy⟩, hWtail, ?_⟩
  · apply lt_of_le_of_lt
      (publicSub_mixedLpNorm_sub_le ∞ 2 (by simp) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huInf, hvInf⟩
  · apply lt_of_le_of_lt
      (publicSub_mixedLpNorm_sub_le 2 2 (by norm_num) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huL2, hvL2⟩
  · intro φ φt hφ
    obtain ⟨huTime, _, huTriple, huWeak⟩ := huTests φ φt hφ
    obtain ⟨hvTime, _, hvTriple, hvWeak⟩ := hvTests φ φt hφ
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
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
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
      rw [← publicSub_integral_prod_eq_iterated hWtime,
        ← publicSub_integral_prod_eq_iterated huTime,
        ← publicSub_integral_prod_eq_iterated hvTime]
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
              (fun x => φ (t, x))) = 0 := by
      calc
        _ =
            (-(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
                (∫ t in I, energyForm K t (fun x => u (t, x))
                  (fun x => φ (t, x)))) -
              (-(∫ t in I, ∫ x in D, v (t, x) * φt (t, x)) +
                (∫ t in I, energyForm K t (fun x => v (t, x))
                  (fun x => φ (t, x)))) := by
          rw [hTimeProduct, hEnergy]
          ring
        _ = _ := by rw [huWeak, hvWeak]; ring
    refine ⟨hWtime, ?_, hWtriple, ?_⟩
    · simp only [zero_mul]
      exact ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩
    · calc
        _ = 0 := hWeakDifference
        _ = ∫ t in I, ∫ x in D, (0 : ℝ) * φ (t, x) := by simp only [zero_mul, integral_zero]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
