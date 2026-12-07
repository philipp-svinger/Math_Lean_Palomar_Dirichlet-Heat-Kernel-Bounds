/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalEnergyInequality
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicLocalEnergyFatou

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! The squared finite-tail Caccioppoli estimate on the exact outer cylinder.
The only equation, exterior, forcing-norm, and ordinary-tail data are the
original public data on that cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem signed_caccioppoli_split {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    {u up un : SpaceTime d → ℝ} (hu : u = fun z => up z - un z)
    (hp : AEStronglyMeasurable up (volume.restrict (I ×ˢ univ)))
    (hn : AEStronglyMeasurable un (volume.restrict (I ×ˢ univ))) :
    mixedLpNorm ∞ 2 I D u ^ 2 + (∫⁻ t in I, fractionalEnergy s D D (fun x => u (t, x))) ≤
      4 * (mixedLpNorm ∞ 2 I D up ^ 2 + (∫⁻ t in I, fractionalEnergy s D D (fun x => up (t, x)))) +
      4 * (mixedLpNorm ∞ 2 I D un ^ 2 +
        (∫⁻ t in I, fractionalEnergy s D D (fun x => un (t, x)))) := by
  have hsub : I ×ˢ D ⊆ I ×ˢ (univ : Set (Space d)) :=
    prod_mono Subset.rfl (subset_univ D)
  have hN := mixedLpNorm_sub_le ∞ 2 (by norm_num) (by norm_num) I D
    (hp.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hn.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hN2 : mixedLpNorm ∞ 2 I D u ^ 2 ≤
      4 * (mixedLpNorm ∞ 2 I D up ^ 2 + mixedLpNorm ∞ 2 I D un ^ 2) := by
    rw [hu]
    apply (pow_le_pow_left' hN 2).trans
    simpa [ENNReal.rpow_natCast, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using
      ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
      (p := 2) (mixedLpNorm ∞ 2 I D up) (mixedLpNorm ∞ 2 I D un) (by norm_num)
  have hpProd := hp
  have hnProd := hn
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hpProd hnProd
  let Ep : ℝ → ℝ≥0∞ := fun t => fractionalEnergy s D D (fun x => up (t, x))
  let En : ℝ → ℝ≥0∞ := fun t => fractionalEnergy s D D (fun x => un (t, x))
  have hEnergy : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s D D (fun x => u (t, x)) ≤ 2 * Ep t + 2 * En t := by
    filter_upwards [hpProd.prodMk_left, hnProd.prodMk_left] with t hp' hn'
    rw [hu]
    have hneg : fractionalEnergy s D D (fun x => -un (t, x)) = En t := by
      unfold En fractionalEnergy
      apply lintegral_congr
      intro z
      congr 1
      ring
    have h := fractionalEnergy_add_le_ae s D D hp'.aemeasurable hn'.neg.aemeasurable
    change fractionalEnergy s D D (fun x => up (t, x) + -un (t, x)) ≤
      2 * Ep t + 2 * fractionalEnergy s D D (fun x => -un (t, x)) at h
    simpa only [← sub_eq_add_neg, hneg] using h
  have hpMeas : AEMeasurable Ep (volume.restrict I) :=
    aemeasurable_fractionalEnergy_time_restrict s I D D hp
  have hnMeas : AEMeasurable En (volume.restrict I) :=
    aemeasurable_fractionalEnergy_time_restrict s I D D hn
  have hE2 : (∫⁻ t in I, fractionalEnergy s D D (fun x => u (t, x))) ≤
      2 * (∫⁻ t in I, Ep t) + 2 * (∫⁻ t in I, En t) := by
    refine (lintegral_mono_ae hEnergy).trans_eq ?_
    have h2 : AEMeasurable (fun t => 2 * Ep t) (volume.restrict I) := aemeasurable_const.mul hpMeas
    rw [lintegral_add_left' h2 (fun t => 2 * En t),
      lintegral_const_mul'' _ hpMeas, lintegral_const_mul'' _ hnMeas]
  have hE4 : (∫⁻ t in I, fractionalEnergy s D D (fun x => u (t, x))) ≤
      4 * (∫⁻ t in I, Ep t) + 4 * (∫⁻ t in I, En t) :=
    hE2.trans (add_le_add (mul_le_mul_left (by norm_num) _) (mul_le_mul_left (by norm_num) _))
  exact (add_le_add hN2 hE4).trans_eq (by dsimp [Ep, En]; ring)

/-- Squared Caccioppoli estimate with an ordinary finite-time L² tail and a constant uniform over
cylinders and solution data. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_sq_finiteTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm q r I D f < ∞ →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) →
          (mixedLpNorm ∞ 2 Ih Bh u) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  obtain ⟨Cp, hCp, hPositive⟩ :=
    publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq hd hs0 hs1
      hds lambda Lambda hlambda hLambda hq hr hgap
  obtain ⟨Cn, hCn, hNegative⟩ :=
    publicWeak_mixed_ballCutoff_negativeLevel_caccioppoli_sq hd hs0 hs1
      hds lambda Lambda hlambda hLambda hq hr hgap
  refine ⟨4 * (Cp + Cn), by positivity, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero _hSource _hTail
  let up : SpaceTime d → ℝ := fun z => levelPositivePart 0 (u z)
  let un : SpaceTime d → ℝ := fun z => levelPositivePart 0 (-u z)
  have huParts : u = fun z => up z - un z := by
    funext z
    by_cases hz : 0 ≤ u z
    · simp [up, un, levelPositivePart, max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
    · have hz' := (lt_of_not_ge hz).le
      simp [up, un, levelPositivePart, max_eq_right hz', max_eq_left (neg_nonneg.mpr hz')]
  have huFull := hu.2.2.2.1
  have hp : AEStronglyMeasurable up (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz 0).continuous.comp_aestronglyMeasurable huFull
  have hn : AEStronglyMeasurable un (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz 0).continuous.comp_aestronglyMeasurable huFull.neg
  have hI : Ih ⊆ I := by
    apply Ioo_subset_Ioo _ le_rfl
    have hp := Real.rpow_le_rpow (half_pos hR).le (half_le_self hR.le) (by positivity : 0 ≤ 2 * s)
    exact sub_le_sub_left hp t₀
  have hMeas {v : SpaceTime d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ))) :
      AEStronglyMeasurable v (volume.restrict (Ih ×ˢ univ)) :=
    hv.mono_measure (Measure.restrict_mono (prod_mono hI Subset.rfl) le_rfl)
  have hSplit := signed_caccioppoli_split (s := s) (D := Bh) huParts (hMeas hp) (hMeas hn)
  have hOuter {v : SpaceTime d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
      (h : ∀ z, |v z| ≤ |u z|) : eLpNorm v 2 (volume.restrict (I ×ˢ B)) ≤
        eLpNorm u 2 (volume.restrict (I ×ˢ B)) :=
    eLpNorm_mono_ae (hv.mono_measure (Measure.restrict_mono
      (prod_mono Subset.rfl (subset_univ B)) le_rfl))
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using h z)
  have hpL2 := hOuter hp (fun z => Interior.levelPositivePart_abs_le_abs 0 (u z) (by norm_num))
  have hnL2 := hOuter hn (fun z => by
    simpa only [abs_neg] using Interior.levelPositivePart_abs_le_abs 0 (-u z) (by norm_num))
  let cost (v : SpaceTime d → ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal (R ^ (-2 * s)) * (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
      ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
        (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2 (volume.restrict I)) ^ 2) +
      ENNReal.ofReal (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
        4 * s * invExponent q)) * (mixedLpNorm q r I D f) ^ 2
  have hCost {v : SpaceTime d → ℝ} (hv : eLpNorm v 2 (volume.restrict (I ×ˢ B)) ≤
      eLpNorm u 2 (volume.restrict (I ×ˢ B))) : cost v ≤ cost u := by
    dsimp only [cost]
    gcongr
  have hP := (hPositive t₀ x₀ R hR Ω hΩ K hK u f hu hzero 0 le_rfl).trans
    (mul_le_mul_right (hCost hpL2) (ENNReal.ofReal Cp))
  have hN := (hNegative t₀ x₀ R hR Ω hΩ K hK u f hu hzero 0 le_rfl).trans
    (mul_le_mul_right (hCost hnL2) (ENNReal.ofReal Cn))
  refine hSplit.trans ((add_le_add (mul_le_mul_right hP 4) (mul_le_mul_right hN 4)).trans_eq ?_)
  change 4 * (ENNReal.ofReal Cp * cost u) + 4 * (ENNReal.ofReal Cn * cost u) =
    ENNReal.ofReal (4 * (Cp + Cn)) * cost u
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_add hCp.le hCn.le]
  simp only [ENNReal.ofReal_ofNat]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
