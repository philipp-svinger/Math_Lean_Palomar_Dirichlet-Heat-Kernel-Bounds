/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitParentTailLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical transport of the improved parent-radius time-L¹-tail local bound.
Kassmann2024-v2-main.tex:477--486 and 736--794; the tail split is at 605--658. All integrals are
  raw.
The original weak equation and finite extended tail supply all transported data.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval

/-- The physical quarter-cylinder bound with the annular norm cleared.
The constant precedes all geometry, kernels, solutions, and extended exponents.
Only the original open past interval carries the weak and nonnegativity data. -/
theorem publicWeak_physical_parent_tail_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∀ (lambda Lambda : ℝ), 0 < lambda → lambda ≤ Lambda →
      ∃ Cdata : ℝ, 0 < Cdata ∧
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K
              (Ioo (t₀ - R ^ (2 * s)) t₀)
              (Metric.ball x₀ (16 * R / 7)) u (fun _ => 0) →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                (Set.univ : Set (Space d))), 0 ≤ u z) →
            ∀ (pTail : ℝ≥0∞), 2 ≤ pTail →
              tailTimeNorm pTail
                (Ioo (t₀ - R ^ (2 * s)) t₀) s (8 * R / 7) x₀ u < ⊤ →
              let Iouter : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
              let Bouter : Set (Space d) := Metric.ball x₀ R
              let Qouter : Set (SpaceTime d) := Iouter ×ˢ Bouter
              let A : ℝ := ∫ z in Qouter, u z ^ 2
              let tailParent : ℝ → ℝ := fun t =>
                (tail s R x₀ u t).toReal
              let T : ℝ := ∫ t in Iouter, tailParent t
              let Qinner : Set (SpaceTime d) :=
                Ioo (t₀ - (R / 4) ^ (2 * s)) t₀ ×ˢ Metric.ball x₀ (R / 4)
              Integrable (fun z : SpaceTime d => u z ^ 2)
                (volume.restrict Qouter) ∧
              (∀ᵐ t ∂(volume : Measure ℝ).restrict Iouter,
                tail s R x₀ u t < ⊤) ∧
              MemLp tailParent 2 (volume.restrict Iouter) ∧
              Integrable tailParent (volume.restrict Iouter) ∧
              0 ≤ A ∧ 0 ≤ T ∧
              eLpNorm u ∞ (volume.restrict Qinner) ≤ ENNReal.ofReal
                (Cdata * (R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt A +
                  R ^ (-2 * s) * T)) ∧
              eLpNorm u ∞ (volume.restrict Qinner) < ⊤ := by
  intro lambda Lambda hlambda hLambda
  obtain ⟨Cdata, hCdata, hunit⟩ :=
    publicWeak_unit_parent_tail_local_bound_exists
      hd hs0 hs1 hds hlambda hLambda
  refine ⟨Cdata, hCdata, ?_⟩
  intro t₀ x₀ R hR K hK u hweak hnonneg pTail hpTail htail
  dsimp only
  let Iouter : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let Bparent : Set (Space d) := Metric.ball x₀ (16 * R / 7)
  let Bouter : Set (Space d) := Metric.ball x₀ R
  let Qouter : Set (SpaceTime d) := Iouter ×ˢ Bouter
  let Iinner : Set ℝ := Ioo (t₀ - (R / 4) ^ (2 * s)) t₀
  let Binner : Set (Space d) := Metric.ball x₀ (R / 4)
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) (16 / 7)
  let Qunit : Set (SpaceTime d) := Iunit ×ˢ Metric.ball (0 : Space d) 1
  let IinnerUnit : Set ℝ := Ioo (-(1 / 4 : ℝ) ^ (2 * s)) 0
  let BinnerUnit : Set (Space d) := Metric.ball (0 : Space d) (1 / 4)
  let QinnerUnit : Set (SpaceTime d) := IinnerUnit ×ˢ BinnerUnit
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let fZero : SpaceTime d → ℝ := fun _ => 0
  let A : ℝ := ∫ z in Qouter, u z ^ 2
  let tailParent : ℝ → ℝ := fun t => (tail s R x₀ u t).toReal
  let T : ℝ := ∫ t in Iouter, tailParent t
  have hParentRadius : 0 < 16 * R / 7 := by positivity
  have hIpre : Tmap ⁻¹' Iouter = Iunit := timeAffine_preimage_backwardInterval t₀ R s hR
  have hBparentPre : Smap ⁻¹' Bparent = Bunit := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (16 / 7)
    simpa only [Smap, Bparent, Bunit, spatialAffine_apply, map_zero, smul_zero, add_zero,
      show R * (16 / 7 : ℝ) = 16 * R / 7 by ring] using h
  have hpreParent : P ⁻¹' (Iouter ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := by
    change (Tmap ⁻¹' Iouter) ×ˢ (Smap ⁻¹' (univ : Set (Space d))) = _
    rw [hIpre, preimage_univ]
  have hpreQouter : P ⁻¹' Qouter = Qunit := by
    simpa only [P, Qouter, Qunit, Iouter, Iunit, Bouter, centeredCylinder, backwardInterval,
      univ_inter] using
      spacetimeAffine_preimage_cylinder t₀ x₀ R s hR O
  have hpreQinner : P ⁻¹' (Iinner ×ˢ Binner) = QinnerUnit := by
    simpa only [P, Iinner, Binner, QinnerUnit, IinnerUnit, BinnerUnit, centeredCylinder,
      backwardInterval, univ_inter, zero_sub,
      show R * (1 / 4 : ℝ) = R / 4 by ring] using
      spacetimeAffine_preimage_centeredCylinder_mul_radius t₀ x₀ R s hR O
        (ρ := 1 / 4) (by norm_num)
  have hrescaled := IsWeakSolution.rescale hd s hs0 K Iouter Bparent u fZero
    hweak t₀ x₀ R 1 hR (by norm_num) O
  have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (Tmap ⁻¹' Iouter) (Smap ⁻¹' Bparent)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * fZero (P z)) at hrescaled
    rw [hIpre, hBparentPre] at hrescaled
    simpa only [uUnit, fZero, inv_one, one_mul, div_one, Pi.zero_apply,
      mul_zero] using hrescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hum : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ (Set.univ : Set (Space d)))) :=
    hweak.2.2.2.1
  have hnonnegPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
    (Iouter ×ˢ (Set.univ : Set (Space d))) hnonneg
  rw [hpreParent] at hnonnegPull
  have hnonnegUnit : ∀ᵐ z ∂volume.restrict
      (Iunit ×ˢ (Set.univ : Set (Space d))), 0 ≤ uUnit z := by
    simpa only [uUnit] using hnonnegPull
  have htailUnit : tailTimeNorm pTail Iunit s (8 / 7) (0 : Space d) uUnit < ∞ := by
    have h := ordinary_tail_time_norm_affine hd hs0 pTail t₀ x₀ hR O
      (show 0 < (8 / 7 : ℝ) by norm_num) u hum
    change tailTimeNorm pTail Iunit s (8 / 7) (0 : Space d) uUnit =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent pTail)) *
        tailTimeNorm pTail Iouter s (R * (8 / 7)) x₀ u at h
    rw [h, show R * (8 / 7 : ℝ) = 8 * R / 7 by ring]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  obtain ⟨_hAunitInt, hTailUnitAE, _hTailUnitMem, hTunitInt,
      _hAunitNonneg, _hTunitNonneg, _hBudgetUnitNonneg,
      hNormUnitBound, _hNormUnitFinite⟩ :=
    hunit (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
      hnonnegUnit pTail hpTail htailUnit
  obtain ⟨hTailAE, hTailRealMem⟩ := publicWeak_physical_ordinaryTail_memLp_two
    hd hs0 (t₀ - R ^ (2 * s)) t₀ x₀ (16 * R / 7) hParentRadius K u (fun _ => 0) hweak
    pTail hpTail (by simpa only [show (16 * R / 7) / 2 = 8 * R / 7 by ring] using htail)
    x₀ R (by positivity)
  have hTailRealInt : Integrable tailParent (volume.restrict Iouter) :=
    hTailRealMem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hTnonneg : 0 ≤ T := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  have hmixTwo : mixedLpNorm 2 2 Iouter Bparent u < ⊤ :=
    hweak.2.2.2.2.2.2.1
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ Bparent)) :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) (Set.subset_univ Bparent)) le_rfl)
  have huL2Parent : MemLp u 2 (volume.restrict (Iouter ×ˢ Bparent)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl Iouter
      measure_Ioo_lt_top Bparent measure_ball_lt_top u humParent hmixTwo
  have hBouterParent : Bouter ⊆ Bparent :=
    Metric.ball_subset_ball (by nlinarith [hR])
  have huL2Outer : MemLp u 2 (volume.restrict Qouter) :=
    huL2Parent.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) hBouterParent) le_rfl)
  have hAint : Integrable (fun z : SpaceTime d => u z ^ 2)
      (volume.restrict Qouter) := huL2Outer.integrable_sq
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg (u z))
  let Aunit : ℝ := ∫ z in Qunit, uUnit z ^ 2
  let Tunit : ℝ := ∫ t in Iunit, (tail s 1 (0 : Space d) uUnit t).toReal
  have hAunitScale : Aunit = (R ^ ((d : ℝ) + 2 * s))⁻¹ * A := by
    have h := spacetimeAffine_integral_restrict_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet) hAint.aestronglyMeasurable
    change (∫ z in P ⁻¹' Qouter, uUnit z ^ 2) = _ at h
    rwa [hpreQouter] at h
  have hrootUnitScale : Real.sqrt Aunit =
      R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt A := by
    rw [hAunitScale, ← Real.rpow_neg hR.le,
      Real.sqrt_mul (Real.rpow_pos_of_pos hR _).le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le]
    congr 2; ring
  have hTunitScale : Tunit = R ^ (-2 * s) * T := by
    have hr : R * 1 = R := by ring
    have h := ordinary_tail_time_integral_affine hd hs0 t₀ x₀ hR O
      (ρ := 1) (by norm_num) u hum
    simpa only [hr, T, tailParent, Tunit, Iouter, Iunit, uUnit, P, backwardInterval] using
      h (by simpa only [hr, backwardInterval, Iouter] using hTailAE) hTailUnitAE
        (by simpa only [hr, backwardInterval, Iouter, tailParent] using hTailRealInt) hTunitInt
  have hQinnerSub : Iinner ×ˢ Binner ⊆ Iouter ×ˢ (univ : Set (Space d)) := by
    have h := centeredCylinder_mono (D := (univ : Set (Space d))) (x₀ := x₀) (t₀ := t₀)
      (r := R / 4) (R := R) hs0 (by positivity) (by linarith only [hR])
    have h' : Iinner ×ˢ Binner ⊆ Qouter := by
      simpa only [centeredCylinder, backwardInterval, univ_inter, Iinner, Binner,
        Qouter, Iouter, Bouter] using h
    exact h'.trans (prod_mono_right (subset_univ Bouter))
  have hNormScale : eLpNorm uUnit ∞ (volume.restrict QinnerUnit) =
      eLpNorm u ∞ (volume.restrict (Iinner ×ˢ Binner)) := by
    have h := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
      (hum.mono_measure (Measure.restrict_mono hQinnerSub le_rfl)) ∞
    change eLpNorm uUnit ∞ (volume.restrict (P ⁻¹' (Iinner ×ˢ Binner))) = _ at h
    rw [hpreQinner] at h
    simpa only [invExponent_top, ENNReal.rpow_zero, one_mul] using h
  have hNormBound : eLpNorm u ∞ (volume.restrict (Iinner ×ˢ Binner)) ≤
      ENNReal.ofReal (Cdata *
        (R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt A + R ^ (-2 * s) * T)) := by
    rw [← hNormScale]
    change eLpNorm uUnit ∞ (volume.restrict QinnerUnit) ≤
      ENNReal.ofReal (Cdata * (Real.sqrt Aunit + Tunit)) at hNormUnitBound
    rw [hrootUnitScale, hTunitScale] at hNormUnitBound
    exact hNormUnitBound
  exact ⟨hAint, hTailAE, hTailRealMem, hTailRealInt, hAnonneg, hTnonneg,
    hNormBound, hNormBound.trans_lt ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
