/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CompactTestKernelFarDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.KernelAwayFromOrigin
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability away from the origin

The truncated kernel slice is restricted to the complement of a positive-radius ball. The estimate
needs neither translation invariance nor global square integrability of the first input.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A compact continuous test has uniformly weighted first-difference decay
after a positive origin cutoff. The constant is independent of the lower
ellipticity constant, kernel, and evaluation point. -/
theorem compactTest_truncated_firstDifference_decay
    {d : ℕ} (hd : 0 < d) {s upper ε : ℝ} (hs : 0 < s)
    (hupper : 0 < upper) (hε : 0 < ε)
    (φ : Space d → ℝ) (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lower : ℝ) (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ x : Space d,
          let j := (ball (0 : Space d) ε)ᶜ.indicator
            (fun h => (K0 0 h).toReal)
          Integrable (fun h => (φ x - φ (x + h)) * j h) volume ∧
          (∫ h, |(φ x - φ (x + h)) * j h|) ≤
            C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨R₀, hR₀, hsupp⟩ :=
    hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  obtain ⟨R₁, _, F, hF, hfar⟩ :=
    compactTest_kernel_far_decay hd hs hupper (fun y => |φ y|)
      hφ.abs hcompact.abs
  obtain ⟨A, hA_bound⟩ := hcompact.exists_bound_of_continuous hφ
  have hA : 0 ≤ A := (norm_nonneg (φ 0)).trans (hA_bound 0)
  have hφbound (y : Space d) : |φ y| ≤ A := by
    simpa only [Real.norm_eq_abs] using hA_bound y
  let R : ℝ := max R₀ R₁
  let D : ℝ := (d : ℝ) + 2 * s
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD : 0 ≤ D := by dsimp [D]; linarith only [hdreal, hs]
  have hR : 1 ≤ R := hR₀.le.trans (le_max_left _ _)
  let b : Space d → ℝ :=
    (ball (0 : Space d) ε)ᶜ.indicator (fun h => ‖h‖ ^ (-D))
  have hbint : Integrable b volume := by
    have hi := integrableOn_norm_rpow_compl_ball hd
      (a := -D) (by dsimp [D]; linarith only [hs]) (0 : Space d) hε
    simpa only [sub_zero] using
      hi.integrable_indicator measurableSet_ball.compl
  have hb (h : Space d) : 0 ≤ b h := by
    dsimp [b]
    exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _)
      h
  let M : ℝ := ∫ h, b h
  have hM : 0 ≤ M := integral_nonneg hb
  let B : ℝ := (2 * A) * (upper * M)
  let Q : ℝ := (1 + 2 * R) ^ D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := Real.rpow_nonneg (by linarith only [hR]) _
  refine ⟨B * Q + F, add_nonneg (mul_nonneg hB hQ) hF, ?_⟩
  intro lower K0 hK x
  let j : Space d → ℝ :=
    (ball (0 : Space d) ε)ᶜ.indicator (fun h => (K0 0 h).toReal)
  let f : Space d → ℝ := fun h => (φ x - φ (x + h)) * j h
  change Integrable f volume ∧
    (∫ h, |f h|) ≤ (B * Q + F) / (1 + ‖x‖) ^ D
  have hjint : Integrable j volume :=
    integrable_kernel_slice_away_zero hd hs hupper.le hε K0 hK
  have hj (h : Space d) : 0 ≤ j h := by
    exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) h
  have hj_le (h : Space d) : j h ≤ (K0 0 h).toReal := by
    by_cases hh : h ∈ (ball (0 : Space d) ε)ᶜ
    · simp only [j, Set.indicator_of_mem hh, le_refl]
    · simp only [j, Set.indicator_of_notMem hh]
      exact ENNReal.toReal_nonneg
  have hjrad (h : Space d) : j h ≤ upper * b h := by
    by_cases hh : h ∈ (ball (0 : Space d) ε)ᶜ
    · have hnorm : 0 < ‖h‖ := by
        have he : ε ≤ ‖h‖ := by
          simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hh
        exact hε.trans_le he
      have hk : K0 0 h ≤ ENNReal.ofReal (upper / ‖h‖ ^ D) := by
        simpa only [D, zero_sub, norm_neg] using
          (hK.2.2 0 0 h (Ne.symm (norm_pos_iff.mp hnorm))).2
      have ht := ENNReal.toReal_le_of_le_ofReal
        (div_nonneg hupper.le (Real.rpow_nonneg hnorm.le _)) hk
      simpa only [j, b, Set.indicator_of_mem hh, Real.rpow_neg hnorm.le,
        div_eq_mul_inv] using ht
    · simp only [j, b, Set.indicator_of_notMem hh, mul_zero, le_refl]
  have hmass : (∫ h, j h) ≤ upper * M := by
    calc
      (∫ h, j h) ≤ ∫ h, upper * b h :=
        integral_mono hjint (hbint.const_mul upper) hjrad
      _ = upper * M := integral_const_mul upper b
  have hfmeas : AEStronglyMeasurable f volume := by
    have hc : Continuous (fun h : Space d => φ x - φ (x + h)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hjint.aestronglyMeasurable
  have hfbound (h : Space d) : |f h| ≤ (2 * A) * j h := by
    have ht : |φ x - φ (x + h)| ≤ 2 * A :=
      (abs_sub _ _).trans (by linarith only [hφbound x, hφbound (x + h)])
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (hj h)]
    exact mul_le_mul_of_nonneg_right ht (hj h)
  have hfint : Integrable f volume :=
    (hjint.const_mul (2 * A)).mono' hfmeas
      (Filter.Eventually.of_forall fun h => by
        simpa only [Real.norm_eq_abs] using hfbound h)
  have hnear : (∫ h, |f h|) ≤ B := by
    calc
      (∫ h, |f h|) ≤ ∫ h, (2 * A) * j h :=
        integral_mono hfint.abs (hjint.const_mul (2 * A)) hfbound
      _ = (2 * A) * (∫ h, j h) := integral_const_mul _ _
      _ ≤ B := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hden : 0 < (1 + ‖x‖) ^ D := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hfint, ?_⟩
  by_cases hx : 2 * R ≤ ‖x‖
  · have hzero : φ x = 0 := by
      by_contra hn
      have hxb := hsupp (subset_tsupport φ hn)
      have hsmall : ‖x‖ < R₀ := by
        simpa only [mem_ball, dist_zero_right] using hxb
      have hR₀R : R₀ ≤ R := le_max_left _ _
      linarith only [hsmall, hR₀R, hx, hR]
    obtain ⟨hδint, hδbound⟩ := hfar lower K0 hK x
      (by have hh : R₁ ≤ R := le_max_right _ _; linarith only [hh, hx])
    let δ : Space d → ℝ := fun h =>
      (2 * |φ x| - |φ (x + h)| - |φ (x - h)|) * (K0 0 h).toReal
    have hδnonpos (h : Space d) : δ h ≤ 0 := by
      dsimp [δ]
      rw [hzero, abs_zero, mul_zero, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [abs_nonneg (φ (x + h)), abs_nonneg (φ (x - h))])
        ENNReal.toReal_nonneg
    have hdom (h : Space d) : |f h| ≤ |δ h| := by
      have hnonneg : 0 ≤ |φ (x + h)| := abs_nonneg _
      calc
        |f h| = |φ (x + h)| * j h := by
          simp only [f, hzero, zero_sub, abs_mul, abs_neg,
            abs_of_nonneg (hj h)]
        _ ≤ |φ (x + h)| * (K0 0 h).toReal :=
          mul_le_mul_of_nonneg_left (hj_le h) hnonneg
        _ ≤ (|φ (x + h)| + |φ (x - h)|) * (K0 0 h).toReal :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (abs_nonneg _)) ENNReal.toReal_nonneg
        _ = |δ h| := by
          rw [abs_of_nonpos (hδnonpos h)]
          dsimp [δ]
          rw [hzero, abs_zero]
          ring
    have hδabs : (∫ h, |δ h|) = |∫ h, δ h| := by
      rw [abs_of_nonpos (integral_nonpos hδnonpos), ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun h =>
        abs_of_nonpos (hδnonpos h))
    calc
      (∫ h, |f h|) ≤ ∫ h, |δ h| := integral_mono hfint.abs hδint.abs hdom
      _ = |∫ h, δ h| := hδabs
      _ ≤ F / (1 + ‖x‖) ^ D := hδbound
      _ ≤ (B * Q + F) / (1 + ‖x‖) ^ D :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg hB hQ)) hden.le
  · have hxsmall : ‖x‖ ≤ 2 * R := le_of_lt (lt_of_not_ge hx)
    have hweight : (1 + ‖x‖) ^ D ≤ Q :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hxsmall]) hD
    calc
      (∫ h, |f h|) ≤ B := hnear
      _ ≤ (B * Q) / (1 + ‖x‖) ^ D :=
        (le_div_iff₀ hden).2 (mul_le_mul_of_nonneg_left hweight hB)
      _ ≤ (B * Q + F) / (1 + ‖x‖) ^ D :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right hF) hden.le

/-- Genuine joint absolute integrability of the actual positively
origin-truncated first-difference pairing, from the existing weighted tail
norm and a compact continuous test. This is a Fubini input, before any
cutoff-removal or energy identity. -/
theorem integrable_truncated_firstDifference_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper) (hε : 0 < ε)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (φ : Space d → ℝ) (hφ : Continuous φ) (hcompact : HasCompactSupport φ)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hfinite : weightedTailNorm s u < ⊤) :
    let j := (ball (0 : Space d) ε)ᶜ.indicator (fun h => (K0 0 h).toReal)
    Integrable (fun z : Space d × Space d =>
      u z.1 * (φ z.1 - φ (z.1 + z.2)) * j z.2) (volume.prod volume) := by
  let j : Space d → ℝ :=
    (ball (0 : Space d) ε)ᶜ.indicator (fun h => (K0 0 h).toReal)
  let P : Space d × Space d → ℝ := fun z =>
    u z.1 * (φ z.1 - φ (z.1 + z.2)) * j z.2
  change Integrable P (volume.prod volume)
  obtain ⟨C, _, hsections⟩ := compactTest_truncated_firstDifference_decay
    hd hs (hlower.trans_le hlowerupper) hε φ hφ hcompact
  have hsection (x : Space d) := hsections lower K0 hK x
  have hjmeas : Measurable j := by
    have hm : Measurable (fun h : Space d => (K0 0 h).toReal) := by
      have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
        fun_prop
      exact (hK.1.comp hmap).ennreal_toReal
    exact hm.indicator measurableSet_ball.compl
  have htest : Continuous (fun z : Space d × Space d =>
      φ z.1 - φ (z.1 + z.2)) := by fun_prop
  have hPmeas : AEStronglyMeasurable P (volume.prod volume) :=
    (hu.aestronglyMeasurable.comp_fst.mul htest.aestronglyMeasurable).mul
      (hjmeas.comp measurable_snd).aestronglyMeasurable
  have hPsection (x : Space d) : Integrable (fun h => P (x, h)) volume := by
    simpa only [P, mul_assoc] using (hsection x).1.const_mul (u x)
  have hnorm_bound (x : Space d) :
      (∫ h, ‖P (x, h)‖) ≤
        C * (|u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
    calc
      (∫ h, ‖P (x, h)‖) =
          |u x| * (∫ h, |(φ x - φ (x + h)) * j h|) := by
        simp only [P, Real.norm_eq_abs, mul_assoc, abs_mul, integral_const_mul]
      _ ≤ |u x| * (C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left (hsection x).2 (abs_nonneg _)
      _ = C * (|u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by ring
  apply (integrable_prod_iff hPmeas).2
  refine ⟨Filter.Eventually.of_forall hPsection, ?_⟩
  exact ((integrable_weightedTailIntegrand s u hu hfinite).const_mul C).mono'
    hPmeas.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun x => by
      have hn : 0 ≤ ∫ h : Space d, ‖P (x, h)‖ :=
        integral_nonneg (fun h => norm_nonneg (P (x, h)))
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact hnorm_bound x)

end MathLeanDirichletHeatKernelBounds.Internal
