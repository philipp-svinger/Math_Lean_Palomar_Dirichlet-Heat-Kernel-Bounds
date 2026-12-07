/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenResidualSolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ComparisonKernelTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicTestingLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTraceRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InitialTraceSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ShiftedPublicUniqueness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicConstant
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Homogeneous replacement for the frozen kernel with the canonical localized trace and pointwise
exterior values. The input representative need not attain the trace on exceptional time slices.
See `DirichletHeatKernelBounds.tex`, lines 1125–1155. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem frozenReplacement_sections_eq_mk {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
  have h := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    hu.ae_eq_mk
  filter_upwards [h] with t ht
  simpa only [Filter.EventuallyEq, Measure.restrict_univ] using ht

private theorem frozenReplacement_sections_aemeasurable {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      AEMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  filter_upwards [frozenReplacement_sections_eq_mk hu] with t ht
  exact (hV.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr ht.symm

private theorem frozenReplacement_measurable_energy_time {d : ℕ} (s : ℝ)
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

private theorem frozenReplacement_energy_time_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) (D U : Set (Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      (volume.restrict I) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  have htime := frozenReplacement_measurable_energy_time s D U hV
  have hsections := frozenReplacement_sections_eq_mk hu
  have heq : (fun t => fractionalEnergy s D U (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => fractionalEnergy s D U (fun x => hu.mk u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact fractionalEnergy_congr_ae s D U ht
  exact (htime.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

private theorem frozenReplacement_tail_time_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
  have hV : Measurable (hu.mk u) := hu.measurable_mk
  have htime := measurable_weightedTailNorm_time s hV
  have hsections := frozenReplacement_sections_eq_mk hu
  have heq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => weightedTailNorm s (fun x => hu.mk u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact weightedTailNorm_congr_ae s ht
  exact (htime.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

private theorem frozenReplacement_mixedLpNorm_sub_le {d : ℕ}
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

private theorem frozenReplacement_integral_prod_eq_iterated {d : ℕ} {I : Set ℝ}
    {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hg : Integrable g (volume.restrict (I ×ˢ D))) :
    (∫ z, g z ∂volume.restrict (I ×ˢ D)) = ∫ t in I, ∫ x in D, g (t, x) := by
  rw [spacetime_restrict_eq_prod I D]
  have hp : Integrable g ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hg
  exact integral_prod _ hp

/-- Internal data assembly: subtract a finite full-energy path, then use the
already established physical homogeneous identity for every public test. -/
private theorem frozenReplacement_sub_public
    {d : ℕ} {s : ℝ} {K K₀ : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f)
    (hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hvInf : mixedLpNorm ∞ 2 I D v < ∞)
    (hvL2 : mixedLpNorm 2 2 I D v < ∞)
    (hvEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞)
    (hvTail : (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) < ∞)
    (htests : ∀ φ φt, IsWeakTestFunction s I D φ φt →
      Integrable (fun z => (u z - v z) * φt z) (volume.restrict (I ×ˢ D)) ∧
      Integrable (fun z => (0 : ℝ) * φ z) (volume.restrict (I ×ˢ D)) ∧
      Integrable (fun z : ℝ × Space d × Space d =>
        ((u (z.1, z.2.1) - v (z.1, z.2.1)) -
          (u (z.1, z.2.2) - v (z.1, z.2.2))) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K₀ z.1 z.2.1 z.2.2).toReal)
        (volume.restrict (I ×ˢ univ)) ∧
      -(∫ t in I, ∫ x in D, (u (t, x) - v (t, x)) * φt (t, x)) +
        (∫ t in I, energyForm K₀ t (fun x => u (t, x) - v (t, x))
          (fun x => φ (t, x))) = ∫ t in I, ∫ x in D, (0 : ℝ) * φ (t, x)) :
    IsWeakSolution s K₀ I D (fun z => u z - v z) 0 := by
  rcases hu with ⟨hI, hD, hDbounded, huMeas, hfMeas, huInf, huL2,
    ⟨U, hUopen, hDU, hUEnergy⟩, huTail, huTests⟩
  let V : Set (Space d) := univ
  have hVopen : IsOpen V := isOpen_univ
  have hDV : closure D ⊆ V := subset_univ _
  have hVEnergy : (∫⁻ t in I, fractionalEnergy s D V (fun x => v (t, x))) < ∞ :=
    lt_of_le_of_lt (lintegral_mono fun t =>
      fractionalEnergy_mono s (fun x => v (t, x)) (subset_univ D) Subset.rfl) hvEnergy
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
  have hUsections := frozenReplacement_sections_aemeasurable huMeas
  have hVsections := frozenReplacement_sections_aemeasurable hvMeas
  have hUenergyTime := frozenReplacement_energy_time_aemeasurable s I D W huMeas
  have hVenergyTime := frozenReplacement_energy_time_aemeasurable s I D W hvMeas
  have hWenergyBound :
      (∫⁻ t in I, fractionalEnergy s D W
        (fun x => u (t, x) - v (t, x))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D W (fun x => u (t, x))) +
        2 * (∫⁻ t in I, fractionalEnergy s D W (fun x => v (t, x))) := by
    have hpoint : ∀ᵐ t ∂volume.restrict I,
        fractionalEnergy s D W (fun x => u (t, x) - v (t, x)) ≤
          2 * fractionalEnergy s D W (fun x => u (t, x)) +
            2 * fractionalEnergy s D W (fun x => v (t, x)) := by
      filter_upwards [hUsections, hVsections] with t hUt hVt
      have hneg : fractionalEnergy s D W (fun x => -v (t, x)) =
          fractionalEnergy s D W (fun x => v (t, x)) := by
        have hfun : (fun x => -v (t, x)) = (fun x => (-1 : ℝ) * v (t, x)) := by
          funext x
          ring
        rw [hfun, fractionalEnergy_smul]
        norm_num
      calc
        _ ≤ 2 * fractionalEnergy s D W (fun x => u (t, x)) +
            2 * fractionalEnergy s D W (fun x => -v (t, x)) := by
          simpa only [Pi.sub_apply, sub_eq_add_neg] using
            fractionalEnergy_add_le_ae s D W (w := fun x => -v (t, x)) hUt
              (measurable_neg.comp_aemeasurable hVt)
        _ = _ := by rw [hneg]
    calc
      _ ≤ ∫⁻ t in I,
          2 * fractionalEnergy s D W (fun x => u (t, x)) +
            2 * fractionalEnergy s D W (fun x => v (t, x)) := lintegral_mono_ae hpoint
      _ = _ := by
        rw [lintegral_add_left' (hUenergyTime.const_mul (2 : ℝ≥0∞)),
          lintegral_const_mul'' (2 : ℝ≥0∞) hUenergyTime,
          lintegral_const_mul'' (2 : ℝ≥0∞) hVenergyTime]
  have hWenergy :
      (∫⁻ t in I, fractionalEnergy s D W
        (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWenergyBound
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hUenergyW,
        ENNReal.mul_lt_top (by norm_num) hVenergyW⟩
  have hUTailTime := frozenReplacement_tail_time_aemeasurable s I huMeas
  have hVTailTime := frozenReplacement_tail_time_aemeasurable s I hvMeas
  have hWtailBound :
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) ≤
        (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) +
          (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) := by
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
  have hWtail :
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) < ∞ := by
    apply lt_of_le_of_lt hWtailBound
    exact ENNReal.add_lt_top.mpr ⟨huTail, hvTail⟩
  refine ⟨hI, hD, hDbounded, huMeas.sub hvMeas, (by fun_prop),
    ?_, ?_, ⟨W, hWopen, hDW, hWenergy⟩, hWtail, ?_⟩
  · apply lt_of_le_of_lt
      (frozenReplacement_mixedLpNorm_sub_le ∞ 2 (by simp) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huInf, hvInf⟩
  · apply lt_of_le_of_lt
      (frozenReplacement_mixedLpNorm_sub_le 2 2 (by norm_num) (by norm_num) I D
        (huMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl))
        (hvMeas.mono_measure (Measure.restrict_mono
          (prod_mono_right (subset_univ D)) le_rfl)))
    exact ENNReal.add_lt_top.mpr ⟨huL2, hvL2⟩
  · exact htests

/-- Reconstruct the abstract tensor equation from the physical raw residual.
All paths and forms are explicit parameters, so form application cannot unfold
existence witnesses while comparing the two integrands. -/
-- Cache the existing concrete structures before elaborating energy-path types.
local instance {d : ℕ} {s : ℝ} {E : Set (Space d)} :
    NormedAddCommGroup (HsZero d s E) := inferInstance

local instance {d : ℕ} {s : ℝ} {E : Set (Space d)} :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

private theorem frozenReplacement_add_zero_congr {a b c p : ℝ}
    (hab : a = b) (hc : c = 0) : a + c + p = b + p := by
  rw [hab, hc, add_zero]

private theorem frozenReplacement_tensor_identity
    {d : ℕ} {s : ℝ} {I : Set ℝ} {E : Set (Space d)}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (A : MeasurableEnergyForm T) (K K₀ : Kernel d) (u : SpaceTime d → ℝ)
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (Gdiff : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (P : ParabolicEnergy d s E I →L[ℝ] ℝ)
    (hA : ∀ t (v z : HsZero d s E), A.formOperator t v z =
      energyForm K₀ t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
    (hraw : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      Gdiff t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (htensor : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : HsZero d s E,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in I, η t * energyForm K₀ t
          (Hs.toL2 s ((W t) : Hs d s)) (Hs.toL2 s (v : Hs d s))) =
        (∫ t in I, η t * (energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
          energyForm K t (fun x => u (t, x)) (energyTestRep v))) +
        P (EnergyIntersection.smoothTensor (V := HsZero d s E)
          (parabolicEnergyInclusion d s E) I η hη.continuous hc v)) :
    ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : HsZero d s E,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in I, η t * A.formOperator t (W t) v) =
        (∫ t in I, η t * Gdiff t v) +
        (∫ t in I, η t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) +
        P (EnergyIntersection.smoothTensor (V := HsZero d s E)
          (parabolicEnergyInclusion d s E) I η hη.continuous hc v) := by
  intro η hη hc hηI v
  have hf : (∫ t in I, η t * A.formOperator t (W t) v) =
      ∫ t in I, η t * energyForm K₀ t
        (Hs.toL2 s ((W t) : Hs d s)) (Hs.toL2 s (v : Hs d s)) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrArg (fun c : ℝ => η t * c) (hA t (W t) v)
  have hg : (∫ t in I, η t * Gdiff t v) =
      ∫ t in I, η t * (energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v)) := by
    apply integral_congr_ae
    filter_upwards [hraw] with t ht
    exact congrArg (fun c : ℝ => η t * c) (ht v)
  have hz : (∫ t in I, η t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) = 0 := by
    simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
  have hleft := congrArg (fun c : ℝ =>
    -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) + c) hf
  have hright := frozenReplacement_add_zero_congr
    (p := P (EnergyIntersection.smoothTensor (V := HsZero d s E)
      (parabolicEnergyInclusion d s E) I η hη.continuous hc v)) hg hz
  exact hleft.trans ((htensor η hη hc hηI v).trans hright.symm)

/-- Physical cancellation for an explicitly supplied correction path. This is
private assembly machinery: the public existence theorem constructs every
input with the actual frozen residual producer. -/
private theorem frozenReplacement_physical_sub
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D E : Set (Space d)} (hE : IsOpen E) (hbE : Bornology.IsBounded E)
    (hED : E ⊆ D) (K K₀ : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hK₀ : IsEllipticKernel s lambda Lambda K₀)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f w : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u f)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (A : MeasurableEnergyForm T)
    (hA : ∀ t (v z : HsZero d s E), A.formOperator t v z =
      energyForm K₀ t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
    (GK G₀ Gdiff : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    (P : ParabolicEnergy d s E (Ioo a b) →L[ℝ] ℝ)
    (hDiff : Gdiff = G₀ - GK)
    (hraw : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) ∧
      G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) ∧
      Gdiff t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (hP : ∀ (U : ParabolicEnergy d s E (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ E)) ∧
      P U = ∫ z in Ioo a b ×ˢ E, f z * φ z)
    (htensor : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s E,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in Ioo a b, η t * energyForm K₀ t
          (Hs.toL2 s ((W t) : Hs d s)) (Hs.toL2 s (v : Hs d s))) =
        (∫ t in Ioo a b, η t *
          (energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
            energyForm K t (fun x => u (t, x)) (energyTestRep v))) +
        P (EnergyIntersection.smoothTensor (V := HsZero d s E)
          (parabolicEnergyInclusion d s E) (Ioo a b) η hη.continuous hc v))
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioo a b ×ˢ univ)))
    (hwrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => w (t, x)) =ᵐ[volume] ⇑(Hs.toL2 s ((W t) : Hs d s)))
    (hwEnergy : (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
      (fun x => w (t, x))) < ∞)
    (hwinf : mixedLpNorm ∞ 2 (Ioo a b) E w < ∞)
    (hwtwo : mixedLpNorm 2 2 (Ioo a b) E w < ∞)
    (hwtail : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => w (t, x))) < ∞) :
    IsWeakSolution s K₀ (Ioo a b) E (fun z => u z - w z) 0 := by
  let I := Ioo a b
  let V := HsZero d s E
  let k : ℝ → Lp ℝ 2 (volume.restrict E) := fun _ => 0
  have hk : Integrable k (volume.restrict I) := integrable_zero _ _ _
  have huE := IsWeakSolution.restrict_space s K I D E u f hu hE hED
  have hrawDiff : ∀ᵐ t ∂volume.restrict I, ∀ v : V,
      Gdiff t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hraw] with t ht v
    exact (ht v).2.2.2.2
  have htensor' := frozenReplacement_tensor_identity T A K K₀ u W Gdiff P
    hA hrawDiff htensor
  have hWHs : MemLp (fun t => (W t : Hs d s)) 2 (volume.restrict I) :=
    (Lp.memLp W).of_le
      (continuous_subtypeVal.comp_aestronglyMeasurable (Lp.memLp W).aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_rfl)
  have hwL2 : MemLp w 2 (volume.restrict (I ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (energyRepresentative_integratedEnergy (fun t => (W t : Hs d s)) hWHs w hwm hwrep).1
  have hwL2E : MemLp w 2 (volume.restrict (I ×ˢ E)) :=
    hwL2.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl)
  apply frozenReplacement_sub_public huE hwm hwinf hwtwo hwEnergy hwtail
  intro φ φt hφ
  obtain ⟨huTime, hfTime, huTripleK, huEquation⟩ :=
    huE.2.2.2.2.2.2.2.2.2 φ φt hφ
  have huTriple := publicWeak_comparisonKernel_test_integrable hK hlambda hLambda
    hK₀ hlambda hLambda I D E hE hED u f hu φ φt hφ
  have huForm₀ := publicWeak_comparisonKernel_test_form_integrable hK hlambda hLambda
    hK₀ hlambda hLambda I D E hE hED u f hu φ φt hφ
  have huFormK := energyForm_integrable_of_fullPair huTripleK
  have hwTime := (publicTest_l2Pair_integrable hwL2E hwL2E hφ).1
  have hwTriple := publicTest_fullPair_integrable (hlambda.le.trans hLambda)
    hK₀.1 (fun t x y hxy => (hK₀.2.2 t x y hxy).2) hwm hwEnergy hφ
  have hwForm := energyForm_integrable_of_fullPair hwTriple
  have htests := mixedTensor_publicTest_variational_identity hd hs0 hs1 hab hE hbE
    T hT A W Gdiff k hk P htensor' φ φt hφ
  obtain ⟨v, z, U, hUv, hUrep, hzrep, _, _, _, _, hidentity⟩ := htests
  let Q := parabolicEnergyInclusion d s E
  have hvrep : ∀ᵐ t ∂volume.restrict I,
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
    simpa only [hUv] using hUrep.2
  have hwQ : ∀ᵐ t ∂volume.restrict I,
      (Q (W t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) := by
    filter_upwards [hwrep] with t ht
    exact ht.symm
  have htime := representedTest_timePair_eq T Q hT W z w φt hwQ hzrep
  have hform := representedTest_formPair_eq T A Q K₀ hA W v w φ hwQ hvrep
  have hGK : ∀ᵐ t ∂volume.restrict I, ∀ v : V,
      GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hraw] with t ht v
    exact (ht v).2.2.1
  have hG₀ : ∀ᵐ t ∂volume.restrict I, ∀ v : V,
      G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hraw] with t ht v
    exact (ht v).2.2.2.1
  have hGKpair := kernelDual_pairing_eq_energyForm_ae I E hE.measurableSet K u GK hGK U φ hUrep
  have hG₀pair := kernelDual_pairing_eq_energyForm_ae I E hE.measurableSet K₀ u G₀ hG₀ U φ hUrep
  have hdiffPair : (fun t => Gdiff t (v t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => φ (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) := by
    have hdLp : ∀ᵐ t ∂volume.restrict I, Gdiff t = G₀ t - GK t := by
      rw [hDiff]
      exact Lp.coeFn_sub G₀ GK
    filter_upwards [hdLp, hGKpair, hG₀pair] with t hdt hKt h₀t
    have hdtv := congrArg (fun L : V →L[ℝ] ℝ => L (v t)) hdt
    change Gdiff t (v t) = G₀ t (v t) - GK t (v t) at hdtv
    have hKarg := congrArg
      (fun Z : Lp V 2 (volume.restrict I) => GK t (Z t)) hUv
    have h₀arg := congrArg
      (fun Z : Lp V 2 (volume.restrict I) => G₀ t (Z t)) hUv
    exact hdtv.trans (congrArg₂ (fun c e : ℝ => c - e)
      (h₀arg.symm.trans h₀t) (hKarg.symm.trans hKt))
  have hdiffIntegral : (∫ t in I, Gdiff t (v t)) =
      (∫ t in I, energyForm K₀ t (fun x => u (t, x)) (fun x => φ (t, x))) -
      (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) :=
    (integral_congr_ae hdiffPair).trans (integral_sub huForm₀.1 huFormK.1)
  have hphysical := hP U φ hUrep
  have hsource := frozenReplacement_integral_prod_eq_iterated hphysical.1
  have hkzero : (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) = 0 := by
    simp only [k, inner_zero_left, integral_zero]
  have hwEquation :
      -(∫ t in I, ∫ x in E, w (t, x) * φt (t, x)) +
        (∫ t in I, energyForm K₀ t (fun x => w (t, x)) (fun x => φ (t, x))) =
      (∫ t in I, energyForm K₀ t (fun x => u (t, x)) (fun x => φ (t, x))) -
        (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) +
        (∫ t in I, ∫ x in E, f (t, x) * φ (t, x)) := by
    have hleft := congrArg₂ (fun c e : ℝ => -c + e) htime hform.2
    have hright := (frozenReplacement_add_zero_congr (p := P U)
      hdiffIntegral hkzero).trans
      (congrArg (fun c : ℝ =>
        ((∫ t in I, energyForm K₀ t (fun x => u (t, x)) (fun x => φ (t, x))) -
          (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)))) + c)
        (hphysical.2.trans hsource))
    exact hleft.symm.trans (hidentity.trans hright)
  have hTimeAlgebra : (fun z => u z * φt z - w z * φt z) =
      (fun z => (u z - w z) * φt z) := by
    funext z
    ring
  have hvTime : Integrable (fun z => (u z - w z) * φt z)
      (volume.restrict (I ×ˢ E)) :=
    (huTime.sub hwTime).congr (Eventually.of_forall fun z => congrFun hTimeAlgebra z)
  let Qpair (g : SpaceTime d → ℝ) (z : ℝ × Space d × Space d) :=
    energyIntegrand K₀ z.1 (fun x => g (z.1, x)) (fun x => φ (z.1, x)) z.2
  let μpair : Measure (ℝ × Space d × Space d) := volume.restrict (I ×ˢ univ)
  have hTripleAlgebra : (fun z => Qpair u z - Qpair w z) =ᵐ[μpair]
      Qpair (fun z => u z - w z) :=
    Eventually.of_forall fun z => by dsimp [Qpair, energyIntegrand]; ring
  have hvTriple : Integrable (Qpair (fun z => u z - w z)) μpair :=
    (huTriple.sub hwTriple).congr hTripleAlgebra
  have hvForm := energyForm_integrable_of_fullPair
    (K := K₀) (I := I) (u := fun z => u z - w z) (v := φ) hvTriple
  have hTimeProduct :
      (∫ t in I, ∫ x in E, (u (t, x) - w (t, x)) * φt (t, x)) =
        (∫ t in I, ∫ x in E, u (t, x) * φt (t, x)) -
          (∫ t in I, ∫ x in E, w (t, x) * φt (t, x)) := by
    rw [← frozenReplacement_integral_prod_eq_iterated hvTime,
      ← frozenReplacement_integral_prod_eq_iterated huTime,
      ← frozenReplacement_integral_prod_eq_iterated hwTime]
    calc
      _ = ∫ z, (u z * φt z - w z * φt z)
          ∂volume.restrict (I ×ˢ E) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => (congrFun hTimeAlgebra z).symm
      _ = _ := integral_sub huTime hwTime
  have hTripleIntegral : (∫ z, Qpair (fun z => u z - w z) z ∂μpair) =
      (∫ z, Qpair u z ∂μpair) - (∫ z, Qpair w z ∂μpair) :=
    (integral_congr_ae hTripleAlgebra.symm).trans (integral_sub huTriple hwTriple)
  have hEnergy :
      (∫ t in I, energyForm K₀ t (fun x => u (t, x) - w (t, x))
        (fun x => φ (t, x))) =
        (∫ t in I, energyForm K₀ t (fun x => u (t, x)) (fun x => φ (t, x))) -
          (∫ t in I, energyForm K₀ t (fun x => w (t, x)) (fun x => φ (t, x))) := by
    rw [hvForm.2, huForm₀.2, hwForm.2]
    change (1 / 2 : ℝ) * (∫ z, Qpair (fun z => u z - w z) z ∂μpair) =
      (1 / 2 : ℝ) * (∫ z, Qpair u z ∂μpair) - (1 / 2 : ℝ) * (∫ z, Qpair w z ∂μpair)
    rw [hTripleIntegral]
    ring
  refine ⟨hvTime, ?_, hvTriple, ?_⟩
  · simpa only [zero_mul] using hfTime.const_mul (0 : ℝ)
  · rw [hTimeProduct, hEnergy]
    simp only [zero_mul, integral_zero]
    linarith only [huEquation, hwEquation]


/-- Uniqueness of the homogeneous replacement among public solutions with the
same exterior values AE and the same actual compact-subset initial trace.
The competitor supplies no energy estimate or canonical-trace hypothesis. -/
theorem frozenReplacement_unique
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (tstar : ℝ) (xstar : Space d) (E : Set (Space d))
    (u v v' : SpaceTime d → ℝ) (g : Space d → ℝ)
    (hv : IsWeakSolution s (frozenKernel K tstar xstar) (Ioo a b) E v 0)
    (hv' : IsWeakSolution s (frozenKernel K tstar xstar) (Ioo a b) E v' 0)
    (hvExterior : v =ᵐ[volume.restrict (Ioo a b ×ˢ Eᶜ)] u)
    (hv'Exterior : v' =ᵐ[volume.restrict (Ioo a b ×ˢ Eᶜ)] u)
    (hvInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => v (t, x) - g x) 2
        (volume.restrict A)) (𝓝[>] a) (𝓝 0))
    (hv'Initial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => v' (t, x) - g x) 2
        (volume.restrict A)) (𝓝[>] a) (𝓝 0)) :
    v' =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v := by
  let I := Ioo a b
  let K₀ := frozenKernel K tstar xstar
  let δ : SpaceTime d → ℝ := fun z => v' z - v z
  have hδ : IsWeakSolution s K₀ I E δ 0 := by
    have h := publicWeakSolution_sub_sources hv' hv
    have hz : (fun z : SpaceTime d => (0 : SpaceTime d → ℝ) z -
        (0 : SpaceTime d → ℝ) z) = (0 : SpaceTime d → ℝ) := by
      funext z
      simp only [Pi.zero_apply, sub_self]
    rw [hz] at h
    exact h
  have hδzero : δ =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    filter_upwards [hvExterior, hv'Exterior] with z hz hz'
    change v' z - v z = 0
    rw [hz, hz', sub_self]
  have hδInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => δ (t, x) - (0 : ℝ)) 2
        (volume.restrict A)) (𝓝[>] a) (𝓝 0) := by
    intro A hA hAE
    have h := eLpNorm_sub_tendsto_zero_of_common_limit (volume.restrict A)
      (𝓝[>] a) 2 (by norm_num) (fun t x => v' (t, x))
      (fun t x => v (t, x)) g (hv'Initial A hA hAE) (hvInitial A hA hAE)
    simpa only [δ, sub_zero] using h
  have hzero : IsWeakSolution s K₀ I E (fun _ => (0 : ℝ)) 0 :=
    boundedConstant_isWeakSolution hd hs0 hs1 hab E hv.2.1 hv.2.2.1 0 K₀
  have hzeroInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm (fun _ : Space d => (0 : ℝ) - 0) 2
        (volume.restrict A)) (𝓝[>] a) (𝓝 0) := by
    intro A _ _
    simpa only [sub_self, eLpNorm_fun_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] a) (𝓝 0))
  have hδAE : δ =ᵐ[volume.restrict (I ×ˢ univ)] 0 :=
    public_commonSource_dirichlet_unique_shifted hd hs0 hs1 hab
      (frozenKernel_isElliptic hK tstar xstar) hlambda hLambda
      (g := (0 : Space d → ℝ)) MemLp.zero hzero EventuallyEq.rfl
      hzeroInitial hδ hδzero hδInitial
  filter_upwards [hδAE] with z hz
  exact sub_eq_zero.mp hz


/-- The actual frozen homogeneous replacement on the quarter-radius domain.
The literal difference solves the public equation. A representative in its AE
class retains original exterior values and attains its canonical localized
trace at every time, including genuine right initial convergence. The original
function is only asserted to equal its trace-attaining representative AE. -/
theorem frozenReplacement_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (tstar : ℝ) (xstar : Space d) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (hN : mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞) :
    let I := Ioo a b
    let E := Ω ∩ Metric.ball x₀ (R / 4)
    let K₀ := frozenKernel K tstar xstar
    ∃ (w vGood uGood : SpaceTime d → ℝ)
      (hU hw hV : ℝ → Lp ℝ 2 (volume.restrict E)) (g : Space d → ℝ),
      IsWeakSolution s K₀ I E (fun z => u z - w z) 0 ∧
      IsWeakSolution s K₀ I E vGood 0 ∧
      IsWeakSolution s K I (Ω ∩ Metric.ball x₀ R) uGood f ∧
      vGood =ᵐ[volume.restrict (I ×ˢ univ)] (fun z => u z - w z) ∧
      uGood =ᵐ[volume.restrict (I ×ˢ univ)] u ∧
      (∀ t x, x ∉ E → w (t, x) = 0) ∧
      (∀ t x, x ∉ E → vGood (t, x) = u (t, x)) ∧
      (∀ t x, x ∉ E → uGood (t, x) = u (t, x)) ∧
      (∀ z, uGood z = vGood z + w z) ∧
      (∀ z, w z = uGood z - vGood z) ∧
      ContinuousOn hU (Icc a b) ∧ ContinuousOn hw (Icc a b) ∧
      ContinuousOn hV (Icc a b) ∧ (∀ t, hV t = hU t - hw t) ∧ hw a = 0 ∧
      (∀ᵐ t ∂volume.restrict I,
        (hU t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hV t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => u (t, x) - w (t, x))) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => w (t, x)) = hw t) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => vGood (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => vGood (t, x)) = hV t) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => uGood (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => uGood (t, x)) = hU t) ∧
      MemLp g 2 (volume.restrict E) ∧
      (∃ hg : MemLp g 2 (volume.restrict E), hg.toLp g = hU a) ∧
      hV a = hU a ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => vGood (t, x) - g x) 2
          (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => uGood (t, x) - g x) 2
          (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
          (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
      (∀ v' : SpaceTime d → ℝ,
        IsWeakSolution s K₀ I E v' 0 →
        v' =ᵐ[volume.restrict (I ×ˢ Eᶜ)] u →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm (fun x => v' (t, x) - g x) 2
            (volume.restrict A)) (𝓝[>] a) (𝓝 0)) →
        v' =ᵐ[volume.restrict (I ×ˢ univ)] vGood) := by
  let I := Ioo a b
  let E := Ω ∩ Metric.ball x₀ (R / 4)
  let V := HsZero d s E
  let K₀ := frozenKernel K tstar xstar
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ Ω ∩ Metric.ball x₀ R :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  have hK₀ : IsEllipticKernel s lambda Lambda K₀ :=
    frozenKernel_isElliptic hK tstar xstar
  let T : HilbertTriple V (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  have hA : ∀ t (v z : V), A.formOperator t v z =
      energyForm K₀ t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) :=
    kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  -- Consume the correction producer here, including its raw dual construction.
  obtain ⟨Cs, hCs, hproducerGeometry⟩ :=
    frozenResidual_zeroData_tensor_solution hd hs0 hs1 hds q r hq hr hgap
  obtain ⟨ρ, hρ, hEρ, htime, hproducerEnergy⟩ :=
    hproducerGeometry a b hab Ω hΩ x₀ R hR
  obtain ⟨Ce, hCe, hproducerData⟩ :=
    hproducerEnergy lambda Lambda K hK hlambda hLambda tstar xstar
  have hsolution := hproducerData u f hu hzero hTail2 hN
  -- Eliminate each existential into an opaque local variable. In particular,
  -- W is not a reducible nested Classical.choose expression at any consumer.
  obtain ⟨GK, pK⟩ := hsolution
  obtain ⟨G₀, p₀⟩ := pK
  obtain ⟨Gdiff, pd⟩ := p₀
  obtain ⟨W, pW⟩ := pd
  obtain ⟨hw, ph⟩ := pW
  obtain ⟨P, pP⟩ := ph
  obtain ⟨w, pw⟩ := pP
  rcases pw with ⟨hDiff, hraw, hwcont, hwcompat, hwinit, hWbound, hwbound,
    hPbound, hP, htensor, hwm, hw0, hwsec, hwrep, hwHs, hwEnergy,
    hwinf, hwtwo, hwtailBound, hwtail, hwInitial⟩
  have hvLiteral : IsWeakSolution s K₀ I E (fun z => u z - w z) 0 :=
    frozenReplacement_physical_sub hd hs0 hs1 hab hE hbE hED K K₀ hK hK₀
      hlambda hLambda u f w hu T hT A hA GK G₀ Gdiff W P hDiff hraw hP
      htensor hwm hwrep hwEnergy hwinf hwtwo hwtail
  -- Localize the canonical trace of original u; no all-time assertion about
  -- its original sections is used or inferred.
  obtain ⟨hbig, hsmall, _, _, hsmallCont, hsmallRep, _⟩ :=
    localizedWeak_timeTrace_exactRadius hd hs0 hs1 hds hq hr hgap hab
      Ω hΩ x₀ hR hK hlambda hLambda hu hN hzero
  have hEhalf : E ⊆ Ω ∩ Metric.ball x₀ (R / 2) :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  let hU : ℝ → Lp ℝ 2 (volume.restrict E) :=
    fun t => domainL2RestrictCLM hEhalf (hsmall t)
  have hUcont : ContinuousOn hU (Icc a b) :=
    (domainL2RestrictCLM hEhalf).continuous.comp_continuousOn hsmallCont
  have hUrep : ∀ᵐ t ∂volume.restrict I,
      (hU t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x)) := by
    filter_upwards [hsmallRep] with t ht
    exact (domainL2RestrictCLM_ae hEhalf (hsmall t)).trans
      (ht.filter_mono (ae_mono (Measure.restrict_mono hEhalf le_rfl)))
  let hV : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => hU t - hw t
  have hVcont : ContinuousOn hV (Icc a b) := hUcont.sub hwcont
  have hwDomain : ∀ᵐ t ∂volume.restrict I,
      (hw t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hm, he⟩ := hwsec t (Ioo_subset_Icc_self ht)
    simpa only [he] using hm.coeFn_toLp
  have hVrep : ∀ᵐ t ∂volume.restrict I,
      (hV t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => u (t, x) - w (t, x)) := by
    filter_upwards [hUrep, hwDomain] with t ht hwt
    exact (Lp.coeFn_sub (hU t) (hw t)).trans (ht.sub hwt)
  have hvMeas : AEStronglyMeasurable (fun z => u z - w z)
      (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1.sub hwm
  obtain ⟨vGood, hvgMeas, hvgAE, hvgExterior, hvgSections⟩ :=
    continuousL2_exterior_spacetime_representative E hE.measurableSet
      (fun z => u z - w z) hvMeas hV hVcont hVrep
  have hvGood : IsWeakSolution s K₀ I E vGood 0 :=
    IsWeakSolution.congr_ae s K₀ I E (fun z => u z - w z) vGood 0 0
      hvLiteral hvgAE.symm EventuallyEq.rfl
  have hvExterior : ∀ t x, x ∉ E → vGood (t, x) = u (t, x) := by
    intro t x hx
    exact (hvgExterior t x hx).trans (by rw [hw0 t x hx, sub_zero])
  let uGood : SpaceTime d → ℝ := fun z => vGood z + w z
  have hugAE : uGood =ᵐ[volume.restrict (I ×ˢ univ)] u := by
    filter_upwards [hvgAE] with z hz
    change vGood z + w z = u z
    rw [hz]
    ring
  have huGood : IsWeakSolution s K I (Ω ∩ Metric.ball x₀ R) uGood f :=
    IsWeakSolution.congr_ae s K I (Ω ∩ Metric.ball x₀ R) u uGood f f
      hu hugAE.symm EventuallyEq.rfl
  have huGoodSections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => uGood (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => uGood (t, x)) = hU t := by
    intro t ht
    obtain ⟨hmv, hev⟩ := hvgSections t
    obtain ⟨hmw, hew⟩ := hwsec t ht
    have hm : MemLp (fun x => uGood (t, x)) 2 (volume.restrict E) := hmv.add hmw
    refine ⟨hm, ?_⟩
    apply Lp.ext
    have hv := hmv.coeFn_toLp
    have hw' := hmw.coeFn_toLp
    rw [hev] at hv
    rw [hew] at hw'
    filter_upwards [hm.coeFn_toLp, hv, hw', Lp.coeFn_sub (hU t) (hw t)]
      with x hx hvx hwx hsub
    change (hV t : Space d → ℝ) x = (hU t : Space d → ℝ) x - (hw t : Space d → ℝ) x at hsub
    rw [hx]
    change vGood (t, x) + w (t, x) = (hU t : Space d → ℝ) x
    rw [← hvx, ← hwx, hsub]
    ring
  let g : Space d → ℝ := (hU a : Space d → ℝ)
  have hg : MemLp g 2 (volume.restrict E) := Lp.memLp (hU a)
  have hga : hg.toLp g = hU a := Lp.ext hg.coeFn_toLp
  have hVa : hV a = hU a := by simp only [hV, hwinit, sub_zero]
  refine ⟨w, vGood, uGood, hU, hw, hV, g,
    hvLiteral, hvGood, huGood, hvgAE, hugAE, hw0, hvExterior, ?_,
    (fun _ => rfl), ?_, hUcont, hwcont, hVcont, (fun _ => rfl), hwinit,
    hUrep, hVrep, hwsec, (fun t _ => hvgSections t), huGoodSections,
    hg, ⟨hg, hga⟩, hVa, hwEnergy, ?_, ?_, hwInitial, ?_⟩
  · intro t x hx
    change vGood (t, x) + w (t, x) = u (t, x)
    rw [hvExterior t x hx, hw0 t x hx, add_zero]
  · intro z
    change w z = (vGood z + w z) - vGood z
    ring
  · intro A hAE
    exact energyRepresentative_shiftedInitialTrace E hab vGood hV hVcont
      (fun t _ => hvgSections t) g hg (hga.trans hVa.symm) A hAE
  · intro A hAE
    exact energyRepresentative_shiftedInitialTrace E hab uGood hU hUcont
      huGoodSections g hg hga A hAE
  · intro v' hv' hv'Exterior hv'Initial
    have hvExteriorAE : vGood =ᵐ[volume.restrict (I ×ˢ Eᶜ)] u := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hE.measurableSet.compl)]
        with z hz
      exact hvExterior z.1 z.2 hz.2
    apply frozenReplacement_unique hd hs0 hs1 hab K hK hlambda hLambda
      tstar xstar E u vGood v' g hvGood hv' hvExteriorAE hv'Exterior
    · intro A _ hAE
      exact energyRepresentative_shiftedInitialTrace E hab vGood hV hVcont
        (fun t _ => hvgSections t) g hg (hga.trans hVa.symm) A hAE
    · exact hv'Initial


end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
