/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized forced Caccioppoli budget from actual globally bounded
original data. Tail heights, finite real tails, and square integrals are derived
inside the proof, as required in the comparison approximation argument. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal

private theorem bounded_forced_norm_sq_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ)
    (hg : MemLp g 2 μ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ M) :
    (eLpNorm g 2 μ) ^ 2 ≤ ENNReal.ofReal (μ.real univ * M ^ 2) := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    simpa [Real.sqrt_eq_rpow] using
      hg.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hi : Integrable (fun x => g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hb' : (∫ x, g x ^ 2 ∂μ) ≤ μ.real univ * M ^ 2 := by
    have hh := integral_mono_ae hi (integrable_const (M ^ 2))
      (hb.mono fun x hx => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (g x)) hM).2 hx)
    simpa only [sq_abs, integral_const, smul_eq_mul] using hh
  rw [hnorm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simpa only [Real.norm_eq_abs, sq_abs] using ENNReal.ofReal_le_ofReal hb'
  · exact integral_nonneg fun x => sq_nonneg ‖g x‖

/-- Actual normalized original forced PDE data give a uniform spatial-L²
and regional-energy budget on the half cylinder. The constant precedes the
kernel, solution, source and amplitude. The explicit subcritical dimension
restriction is inherited from the genuine mixed-source Caccioppoli theorem. -/
theorem publicWeak_bounded_forced_half_energy_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball 0 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))), |u z| ≤ M) →
        (mixedLpNorm ∞ 2 (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0)
          (ball (0 : Space d) (1 / 2)) u) ^ 2 +
          (∫⁻ t in Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0,
            fractionalEnergy s (ball (0 : Space d) (1 / 2))
              (ball 0 (1 / 2)) (fun x => u (t, x))) ≤
          ENNReal.ofReal (C * (M ^ 2 +
            (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball 0 1) f).toReal ^ 2)) := by
  obtain ⟨Cc, hCc, hcacc⟩ :=
    publicWeak_mixed_ballCutoff_caccioppoli_sq_finiteTail hd hs0 hs1
      hds lambda Lambda hlambda hLambda hq hr hgap
  obtain ⟨Ct, hCt, htail⟩ := bounded_ordinary_tail_time_memLp_all hd hs0
  let I : Set ℝ := Ioo (-1) 0
  let B : Set (Space d) := ball 0 1
  let Q : Set (SpaceTime d) := I ×ˢ B
  let V : ℝ := (volume : Measure (SpaceTime d)).real Q
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C : ℝ := Cc * (V + Ct ^ 2 + 1)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCc (by linarith only [hV, sq_nonneg Ct])
  refine ⟨C, hC, ?_⟩
  intro K hK u f hu hf M hM hbound
  have huMeas := hu.2.2.2.1
  have hlocalMeas : AEStronglyMeasurable u (volume.restrict Q) :=
    huMeas.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono Subset.rfl (subset_univ B)))
  have hlocalBound : ∀ᵐ z ∂volume.restrict Q, |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Subset.rfl (subset_univ B)) hbound
  have hQfinite : (volume : Measure (SpaceTime d)) Q < ∞ := by
    rw [show Q = Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 from rfl,
      spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQfinite.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have huLp : MemLp u 2 (volume.restrict Q) :=
    MemLp.of_bound hlocalMeas M
      (by simpa only [Real.norm_eq_abs] using hlocalBound)
  have huNorm : (eLpNorm u 2 (volume.restrict Q)) ^ 2 ≤
      ENNReal.ofReal (V * M ^ 2) := by
    simpa only [measureReal_restrict_apply_univ, V] using
      bounded_forced_norm_sq_bound (volume.restrict Q) u huLp M hM hlocalBound
  obtain ⟨hTailBound, _hTailFinite, hTailLp⟩ :=
    htail (-1) 0 (by norm_num) (0 : Space d) (1 / 2) M
      (by norm_num) hM 2 u huMeas hbound
  have hTailReal : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      |(tail s (1 / 2) 0 u t).toReal| ≤ Ct * M := by
    filter_upwards [hTailBound] with t ht
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hCt.le hM)] using hh
  have hTailNorm : (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
      (volume.restrict I)) ^ 2 ≤ ENNReal.ofReal (Ct ^ 2 * M ^ 2) := by
    have hh := bounded_forced_norm_sq_bound (volume.restrict I) _ hTailLp
      (Ct * M) (mul_nonneg hCt.le hM) hTailReal
    have hMass : ((volume : Measure ℝ).restrict I).real univ = 1 := by
      norm_num [I, measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioo]
    simpa only [hMass, one_mul, mul_pow] using hh
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (B \ univ))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty,
      Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  have he := hcacc 0 (0 : Space d) 1 (by norm_num) univ isOpen_univ
    K hK u f
    (by simpa only [Real.one_rpow, zero_sub, univ_inter, I, B] using hu)
    (by simpa only [Real.one_rpow, zero_sub, I, B] using hzero)
    (by simpa only [Real.one_rpow, zero_sub, univ_inter] using hf)
    (by simpa only [Real.one_rpow, zero_sub, I] using hTailLp)
  have he' : (mixedLpNorm ∞ 2 (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0)
      (ball (0 : Space d) (1 / 2)) u) ^ 2 +
      (∫⁻ t in Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0,
        fractionalEnergy s (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2))
          (fun x => u (t, x))) ≤ ENNReal.ofReal Cc *
        ((eLpNorm u 2 (volume.restrict Q)) ^ 2 +
          (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
            (volume.restrict I)) ^ 2 + (mixedLpNorm q r I B f) ^ 2) := by
    simpa only [Real.one_rpow, zero_sub, univ_inter, one_div,
      ENNReal.ofReal_one, one_mul, I, B, Q] using he
  let N : ℝ≥0∞ := mixedLpNorm q r I B f
  have hN : N < ∞ := hf
  have hNsquare : N ^ 2 = ENNReal.ofReal (N.toReal ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hN.ne]
  calc
    _ ≤ ENNReal.ofReal Cc *
        ((eLpNorm u 2 (volume.restrict Q)) ^ 2 +
          (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
            (volume.restrict I)) ^ 2 + N ^ 2) := he'
    _ ≤ ENNReal.ofReal Cc *
        (ENNReal.ofReal (V * M ^ 2) + ENNReal.ofReal (Ct ^ 2 * M ^ 2) +
          ENNReal.ofReal (N.toReal ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add huNorm hTailNorm)
        (le_of_eq hNsquare)) bot_le
    _ = ENNReal.ofReal (Cc * ((V + Ct ^ 2) * M ^ 2 + N.toReal ^ 2)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hV (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hV (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _),
        ← ENNReal.ofReal_mul hCc.le]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change Cc * ((V + Ct ^ 2) * M ^ 2 + N.toReal ^ 2) ≤
        Cc * (V + Ct ^ 2 + 1) * (M ^ 2 + N.toReal ^ 2)
      have hcoeff : 0 ≤ V + Ct ^ 2 := add_nonneg hV (sq_nonneg _)
      nlinarith only [hCc.le, hcoeff, sq_nonneg M, sq_nonneg N.toReal,
        mul_nonneg hcoeff (sq_nonneg N.toReal)]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
