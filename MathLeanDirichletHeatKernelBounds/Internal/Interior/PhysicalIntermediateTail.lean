/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntermediateTailL2Closure
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.MixedNormAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedTailMassCauchy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius transport of the actual intermediate-tail time-L²
closure. Every displayed cylinder integral is raw, without volume averages.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval

private theorem real_rpow_nat_sq (R a : ℝ) (hR : 0 ≤ R) :
    (R ^ a) ^ (2 : ℕ) = R ^ (a * 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
  norm_num

private theorem physical_sqrt_transport
    (R d s A Aunit : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (hAunit : Aunit = (R ^ (d + 2 * s))⁻¹ * A) :
    R ^ (d / 2) * Real.sqrt Aunit = R ^ (-s) * Real.sqrt A := by
  have hAunitNonneg : 0 ≤ Aunit := by
    rw [hAunit]
    positivity
  have hpowUnitA : R ^ d * (R ^ (d + 2 * s))⁻¹ = R ^ (-2 * s) := by
    calc
      _ = R ^ d * R ^ (-(d + 2 * s)) := by
        rw [← Real.rpow_neg hR.le]
      _ = R ^ (d + (-(d + 2 * s))) := by
        rw [← Real.rpow_add hR]
      _ = R ^ (-2 * s) := by congr 1; ring
  have hleftSq :
      (R ^ (d / 2) * Real.sqrt Aunit) ^ 2 = R ^ (-2 * s) * A := by
    calc
      _ = (R ^ (d / 2)) ^ 2 * Aunit := by
        rw [mul_pow, Real.sq_sqrt hAunitNonneg]
      _ = R ^ d * Aunit := by
        rw [real_rpow_nat_sq R (d / 2) hR.le]
        congr 1; ring_nf
      _ = R ^ d * ((R ^ (d + 2 * s))⁻¹ * A) := by
        rw [hAunit]
      _ = (R ^ d * (R ^ (d + 2 * s))⁻¹) * A := by ring
      _ = R ^ (-2 * s) * A := by rw [hpowUnitA]
  have hrightSq :
      (R ^ (-s) * Real.sqrt A) ^ 2 = R ^ (-2 * s) * A := by
    rw [mul_pow, real_rpow_nat_sq R (-s) hR.le, Real.sq_sqrt hA]
    congr 1; ring_nf
  have hleftNonneg : 0 ≤ R ^ (d / 2) * Real.sqrt Aunit := by positivity
  have hrightNonneg : 0 ≤ R ^ (-s) * Real.sqrt A := by positivity
  have hproduct :
      (R ^ (d / 2) * Real.sqrt Aunit - R ^ (-s) * Real.sqrt A) *
        (R ^ (d / 2) * Real.sqrt Aunit + R ^ (-s) * Real.sqrt A) = 0 := by
    nlinarith [hleftSq, hrightSq]
  rcases mul_eq_zero.mp hproduct with h | h <;> linarith

private theorem intermediateTail_affine_norm_bound {R d s C A Aunit T Tunit : ℝ}
    (hR : 0 < R) {N Nunit : ℝ≥0∞}
    (hScale : Nunit = ENNReal.ofReal (R ^ (-d / 2)) * N)
    (hBound : Nunit ≤ ENNReal.ofReal (C * (Real.sqrt Aunit + Tunit)))
    (hRoot : R ^ (d / 2) * Real.sqrt Aunit = R ^ (-s) * Real.sqrt A)
    (hTail : Tunit = R ^ (-2 * s) * T) :
    N ≤ ENNReal.ofReal (C * (R ^ (-s) * Real.sqrt A + R ^ (d / 2 - 2 * s) * T)) := by
  have hCancel : ENNReal.ofReal (R ^ (d / 2)) * Nunit = N := by
    rw [hScale, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
      show d / 2 + -d / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hTailCoeff : R ^ (d / 2) * Tunit = R ^ (d / 2 - 2 * s) * T := by
    rw [hTail, ← mul_assoc, ← Real.rpow_add hR,
      show d / 2 + -2 * s = d / 2 - 2 * s by ring]
  rw [← hCancel]
  calc
    _ ≤ ENNReal.ofReal (R ^ (d / 2)) * ENNReal.ofReal (C * (Real.sqrt Aunit + Tunit)) :=
      mul_le_mul_of_nonneg_left hBound bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      congr 1
      rw [show R ^ (d / 2) * (C * (Real.sqrt Aunit + Tunit)) =
        C * (R ^ (d / 2) * Real.sqrt Aunit + R ^ (d / 2) * Tunit) by ring, hRoot, hTailCoeff]

/-- The intermediate-tail L² closure on a physical backward cylinder. Its
constant is selected before the center, radius, kernel, solution, and original
extended-tail exponent. The intermediate tail is the actual ordinary tail of
the solution on the given past interval. -/
theorem publicWeak_physical_intermediateTail_l2_closure_exists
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
              let tailHalf : ℝ → ℝ := fun t =>
                (tail s (R / 2) x₀ u t).toReal
              let T : ℝ := ∫ t in Iouter, tailHalf t
              let Iinner : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
              let Binner : Set (Space d) := Metric.ball x₀ (R / 2)
              let N : ℝ≥0∞ := mixedLpNorm ∞ 2 Iinner Binner u
              Integrable (fun z : SpaceTime d => u z ^ 2)
                (volume.restrict Qouter) ∧
              (∀ᵐ t ∂(volume : Measure ℝ).restrict Iouter,
                tail s (R / 2) x₀ u t < ⊤) ∧
              MemLp tailHalf 2 (volume.restrict Iouter) ∧
              Integrable tailHalf (volume.restrict Iouter) ∧
              0 ≤ A ∧ 0 ≤ T ∧
              N < ⊤ ∧
              N ≤ ENNReal.ofReal
                (Cdata * (R ^ (-s) * Real.sqrt A +
                  R ^ ((d : ℝ) / 2 - 2 * s) * T)) ∧
              ∀ᵐ t ∂(volume : Measure ℝ).restrict Iinner,
                MemLp (fun x : Space d => u (t, x)) 2
                    (volume.restrict Binner) ∧
                  (∫ x in Binner, |u (t, x)|) ≤
                    Real.sqrt ((volume : Measure (Space d)) Binner).toReal *
                      (Cdata * (R ^ (-s) * Real.sqrt A +
                        R ^ ((d : ℝ) / 2 - 2 * s) * T)) := by
  intro lambda Lambda hlambda hLambda
  obtain ⟨Cdata, hCdata, hunit⟩ :=
    publicWeak_intermediateTail_l2_closure_exists
      hd hs0 hs1 hds lambda Lambda hlambda hLambda
  refine ⟨Cdata, hCdata, ?_⟩
  intro t₀ x₀ R hR K hK u hweak hnonneg pTail hpTail htail
  dsimp only
  let Iouter : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let Bparent : Set (Space d) := Metric.ball x₀ (16 * R / 7)
  let Bouter : Set (Space d) := Metric.ball x₀ R
  let Qouter : Set (SpaceTime d) := Iouter ×ˢ Bouter
  let Iinner : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
  let Binner : Set (Space d) := Metric.ball x₀ (R / 2)
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) (16 / 7)
  let Qunit : Set (SpaceTime d) := Iunit ×ˢ Metric.ball (0 : Space d) 1
  let IinnerUnit : Set ℝ := Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0
  let BinnerUnit : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let fZero : SpaceTime d → ℝ := fun _ => 0
  let A : ℝ := ∫ z in Qouter, u z ^ 2
  let tailHalf : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let T : ℝ := ∫ t in Iouter, tailHalf t
  let N : ℝ≥0∞ := mixedLpNorm ∞ 2 Iinner Binner u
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
  have hIinnerPre : Tmap ⁻¹' Iinner = IinnerUnit := by
    simpa only [Tmap, Iinner, IinnerUnit, backwardInterval, zero_sub,
      show R * (1 / 2 : ℝ) = R / 2 by ring] using
      timeAffine_preimage_backwardInterval_scaled s t₀ R (1 / 2) hR (by norm_num)
  have hBinnerPre : Smap ⁻¹' Binner = BinnerUnit := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 2)
    simpa only [Smap, Binner, BinnerUnit, spatialAffine_apply, map_zero, smul_zero, add_zero,
      show R * (1 / 2 : ℝ) = R / 2 by ring] using h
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
      hAunitNonneg, _hTunitNonneg, _hNunitFinite, _hNunitSquared,
      hNunitBound⟩ :=
    hunit (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
      hnonnegUnit pTail hpTail htailUnit
  obtain ⟨hTailAE, hTailRealMem⟩ := publicWeak_physical_ordinaryTail_memLp_two
    hd hs0 (t₀ - R ^ (2 * s)) t₀ x₀ (16 * R / 7) hParentRadius K u (fun _ => 0) hweak
    pTail hpTail (by simpa only [show (16 * R / 7) / 2 = 8 * R / 7 by ring] using htail)
    x₀ (R / 2) (by positivity)
  have hTailRealInt : Integrable tailHalf (volume.restrict Iouter) :=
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
  let Tunit : ℝ := ∫ t in Iunit, (tail s (1 / 2) (0 : Space d) uUnit t).toReal
  have hAunitScale : Aunit = (R ^ ((d : ℝ) + 2 * s))⁻¹ * A := by
    have h := spacetimeAffine_integral_restrict_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet) hAint.aestronglyMeasurable
    change (∫ z in P ⁻¹' Qouter, uUnit z ^ 2) = _ at h
    rwa [hpreQouter] at h
  have hrootUnitScale : R ^ ((d : ℝ) / 2) * Real.sqrt Aunit = R ^ (-s) * Real.sqrt A :=
    physical_sqrt_transport R (d : ℝ) s A Aunit hR hAnonneg hAunitScale
  have hTunitScale : Tunit = R ^ (-2 * s) * T := by
    have hr : R * (1 / 2) = (R / 2) := by ring
    have h := ordinary_tail_time_integral_affine hd hs0 t₀ x₀ hR O
      (ρ := (1 / 2)) (by norm_num) u hum
    simpa only [hr, T, tailHalf, Tunit, Iouter, Iunit, uUnit, P, backwardInterval] using
      h (by simpa only [hr, backwardInterval, Iouter] using hTailAE) hTailUnitAE
        (by simpa only [hr, backwardInterval, Iouter, tailHalf] using hTailRealInt) hTunitInt
  have hIinnerSub : Iinner ⊆ Iouter := by
    refine backwardInterval_subset ?_ le_rfl
    exact sub_le_sub_left (radius_two_mul_s_mono hs0 (half_pos hR) (by linarith only [hR])) t₀
  have hmassMeas := hum.mono_measure (Measure.restrict_mono
    (prod_mono hIinnerSub (subset_univ Binner)) le_rfl)
  have hScale := mixedLpNorm_top_two_affine t₀ x₀ (s := s) hR O
    (measurableSet_Ioo : MeasurableSet Iinner) Metric.isOpen_ball.measurableSet hmassMeas
  change mixedLpNorm ∞ 2 (Tmap ⁻¹' Iinner) (Smap ⁻¹' Binner) uUnit =
    ENNReal.ofReal (R ^ (-(d : ℝ) / 2)) * N at hScale
  rw [hIinnerPre, hBinnerPre] at hScale
  change mixedLpNorm ∞ 2 IinnerUnit BinnerUnit uUnit ≤
    ENNReal.ofReal (Cdata * (Real.sqrt Aunit + Tunit)) at hNunitBound
  have hNbound := intermediateTail_affine_norm_bound hR hScale hNunitBound
    hrootUnitScale hTunitScale
  have hNfinite := hNbound.trans_lt ENNReal.ofReal_lt_top
  have hNreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hNreal
  have hMass := mixedTailMass_spatialL1_bound measurableSet_Ioo
    Metric.isOpen_ball.measurableSet measure_ball_lt_top u hmassMeas hNfinite
  refine ⟨hAint, hTailAE, hTailRealMem, hTailRealInt, hAnonneg, hTnonneg,
    hNfinite, hNbound, ?_⟩
  filter_upwards [hMass] with t ht
  exact ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hNreal (Real.sqrt_nonneg _))⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
