/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative local-mass and ordinary-tail consequences of the actual
weighted tail norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

/-- A single dimensional constant controls the unit-ball mass, recentered
ordinary tails, and the weighted-tail decomposition at every center in the
unit ball. -/
theorem weighted_tail_local_mass_and_tail_comparisons_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Space d → ℝ, AEMeasurable u volume → weightedTailNorm s u < ⊤ →
        IntegrableOn u (ball (0 : Space d) 1) volume ∧
        (∫ y in ball (0 : Space d) 1, |u y|) ≤ C * (weightedTailNorm s u).toReal ∧
        ∀ x : Space d, ‖x‖ ≤ 1 →
          ∀ r : ℝ, 0 < r → r ≤ 1 →
            tail s r x (fun z : SpaceTime d => u z.2) 0 < ⊤ ∧
            (tail s r x (fun z => u z.2) 0).toReal ≤
              C * r ^ (-(d : ℝ)) * (weightedTailNorm s u).toReal ∧
            (weightedTailNorm s u).toReal ≤
              (∫ y in ball x r, |u y|) +
                C * r ^ (-(2 * s)) * (tail s r x (fun z => u z.2) 0).toReal := by
  let N : ℝ := (d : ℝ) + 2 * s
  let C : ℝ := (3 : ℝ) ^ N
  have hN : 0 < N := by
    dsimp [N]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hC : 0 < C := by
    dsimp [C]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hNnonneg : 0 ≤ N := hN.le
  have hTwoLe : (2 : ℝ) ^ N ≤ C := by
    dsimp [C]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) hNnonneg
  have hOneLe : 1 ≤ C := by
    dsimp [C]
    exact Real.one_le_rpow (by norm_num) hNnonneg
  refine ⟨C, hC, ?_⟩
  intro u hu hfinite
  let f : Space d → ℝ := fun y => |u y| / (1 + ‖y‖) ^ N
  have hf : Integrable f volume := by
    exact integrable_weightedTailIntegrand s u hu hfinite
  have hfNonneg (y : Space d) : 0 ≤ f y := by
    dsimp [f]
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hweightedReal : (weightedTailNorm s u).toReal = ∫ y, f y := by
    exact weightedTailNorm_toReal_eq_integral s u hu hfinite
  have hunit : IntegrableOn u (ball (0 : Space d) 1) volume :=
    weightedTailNorm_integrableOn_ball hd s hs0 hu hfinite 0 1 (by norm_num)
  have hunitAbs : IntegrableOn (fun y : Space d => |u y|)
      (ball (0 : Space d) 1) volume := by
    exact hunit.abs
  have hpointUnit (y : Space d) (hy : y ∈ ball (0 : Space d) 1) :
      |u y| ≤ C * f y := by
    have hyNorm : ‖y‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    have hbase : 1 + ‖y‖ ≤ 2 := by linarith
    have hden : 0 < (1 + ‖y‖) ^ N :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow : (1 + ‖y‖) ^ N ≤ (2 : ℝ) ^ N :=
      Real.rpow_le_rpow (by positivity) hbase hNnonneg
    calc
      |u y| = (1 + ‖y‖) ^ N * f y := by
        dsimp [f]
        field_simp [ne_of_gt hden]
      _ ≤ C * f y :=
        mul_le_mul_of_nonneg_right (hpow.trans hTwoLe) (hfNonneg y)
  have hunitMassIntermediate :
      (∫ y in ball (0 : Space d) 1, |u y|) ≤
        C * (∫ y in ball (0 : Space d) 1, f y) := by
    calc
      _ ≤ ∫ y in ball (0 : Space d) 1, C * f y :=
        setIntegral_mono_on hunitAbs
          ((hf.const_mul C).integrableOn (s := ball (0 : Space d) 1))
          measurableSet_ball (fun y hy => hpointUnit y hy)
      _ = C * (∫ y in ball (0 : Space d) 1, f y) := by
        rw [integral_const_mul]
  have hunitWeightedLe :
      (∫ y in ball (0 : Space d) 1, f y) ≤ ∫ y, f y := by
    have hsplit := integral_add_compl (s := ball (0 : Space d) 1) measurableSet_ball hf
    have houtNonneg : 0 ≤ ∫ y in (ball (0 : Space d) 1)ᶜ, f y :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall hfNonneg)
    linarith
  have hunitMass :
      (∫ y in ball (0 : Space d) 1, |u y|) ≤ C * (weightedTailNorm s u).toReal := by
    calc
      _ ≤ C * (∫ y in ball (0 : Space d) 1, f y) := hunitMassIntermediate
      _ ≤ C * (∫ y, f y) := mul_le_mul_of_nonneg_left hunitWeightedLe hC.le
      _ = C * (weightedTailNorm s u).toReal := by rw [← hweightedReal]
  refine ⟨hunit, hunitMass, ?_⟩
  intro x hx r hr hr1
  have htailFinite : tail s r x (fun z : SpaceTime d => u z.2) 0 < ⊤ := by
    exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hfinite x r hr
  have htailENN :
      tail s r x (fun z : SpaceTime d => u z.2) 0 ≤
        ENNReal.ofReal (C * r ^ (-(d : ℝ))) * weightedTailNorm s u := by
    simpa only [C, N] using
      MathLeanDirichletHeatKernelBounds.Internal.Interior.tail_le_uniform_weightedTailNorm
        hd hs0 u x hx r hr hr1
  have htailCoeff : 0 ≤ C * r ^ (-(d : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg hr.le _)
  have hscaledNe : ENNReal.ofReal (C * r ^ (-(d : ℝ))) * weightedTailNorm s u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  have htailReal := ENNReal.toReal_mono hscaledNe htailENN
  have htailUpper :
      (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal ≤
        C * r ^ (-(d : ℝ)) * (weightedTailNorm s u).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal htailCoeff] using htailReal
  let q : Space d → ℝ := fun y => |u y| / ‖y - x‖ ^ N
  let L : ℝ≥0∞ := ∫⁻ y in (ball x r)ᶜ, ENNReal.ofReal (q y)
  have htailProduct :
      tail s r x (fun z : SpaceTime d => u z.2) 0 =
        ENNReal.ofReal (r ^ (2 * s)) * L := by
    simp [tail, L, q, N]
  have htailProductFinite : ENNReal.ofReal (r ^ (2 * s)) * L < ⊤ := by
    rw [← htailProduct]
    exact htailFinite
  have htailCoeffPos : 0 < ENNReal.ofReal (r ^ (2 * s)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  have hLneTop : L ≠ ⊤ := by
    intro hL
    rw [hL] at htailProductFinite
    simp [ne_of_gt htailCoeffPos] at htailProductFinite
  have hLfinite : L < ⊤ := lt_top_iff_ne_top.mpr hLneTop
  have hqAEM : AEMeasurable q volume := by
    dsimp [q]
    exact (continuous_abs.measurable.comp_aemeasurable hu).div
      (by fun_prop : Measurable (fun y : Space d => ‖y - x‖ ^ N)).aemeasurable
  have hqNonneg : 0 ≤ᵐ[volume.restrict (ball x r)ᶜ] q := by
    filter_upwards [] with y
    dsimp [q]
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hqIntegrable : IntegrableOn q (ball x r)ᶜ volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      hqAEM.restrict.aestronglyMeasurable hqNonneg).mp hLneTop
  have hqIntegral : (∫ y in (ball x r)ᶜ, q y) = L.toReal := by
    have hlin := ofReal_integral_eq_lintegral_ofReal hqIntegrable hqNonneg
    have hreal := congrArg ENNReal.toReal hlin
    simpa only [L, ENNReal.toReal_ofReal (integral_nonneg_of_ae hqNonneg)] using hreal
  have htailRealEq :
      (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal =
        r ^ (2 * s) * (∫ y in (ball x r)ᶜ, q y) := by
    rw [htailProduct, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← hqIntegral]
  have hlocalX : IntegrableOn u (ball x r) volume :=
    weightedTailNorm_integrableOn_ball hd s hs0 hu hfinite x r hr
  have hlocalXAbs : IntegrableOn (fun y : Space d => |u y|)
      (ball x r) volume := by
    exact hlocalX.abs
  have hpointInside (y : Space d) (hy : y ∈ ball x r) : f y ≤ |u y| := by
    have hden : 0 < (1 + ‖y‖) ^ N :=
      Real.rpow_pos_of_pos (by positivity) _
    have hdenOne : 1 ≤ (1 + ‖y‖) ^ N :=
      Real.one_le_rpow (by linarith [norm_nonneg y]) hNnonneg
    apply (div_le_iff₀ hden).2
    exact le_mul_of_one_le_right (abs_nonneg _) hdenOne
  have hinside :
      (∫ y in ball x r, f y) ≤ (∫ y in ball x r, |u y|) :=
    setIntegral_mono_on (hf.integrableOn (s := ball x r)) hlocalXAbs
      measurableSet_ball (fun y hy => hpointInside y hy)
  have hpointOutside (y : Space d) (hy : y ∈ (ball x r)ᶜ) : f y ≤ q y := by
    have hdist : r ≤ ‖y - x‖ := by
      apply le_of_not_gt
      intro hlt
      have hyBall : y ∈ ball x r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hlt
      exact hy hyBall
    have hdistPos : 0 < ‖y - x‖ := hr.trans_le hdist
    have htriangle : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := by
      exact norm_sub_le y x
    have hbase : ‖y - x‖ ≤ 1 + ‖y‖ := by linarith
    have hpow : ‖y - x‖ ^ N ≤ (1 + ‖y‖) ^ N :=
      Real.rpow_le_rpow (norm_nonneg _) hbase hNnonneg
    have hdenQ : 0 < ‖y - x‖ ^ N := Real.rpow_pos_of_pos hdistPos _
    have hdenF : 0 < (1 + ‖y‖) ^ N := Real.rpow_pos_of_pos (by positivity) _
    dsimp [f, q]
    apply (div_le_div_iff₀ hdenF hdenQ).2
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg (u y))
  have houtside :
      (∫ y in (ball x r)ᶜ, f y) ≤ (∫ y in (ball x r)ᶜ, q y) :=
    setIntegral_mono_on (hf.integrableOn (s := (ball x r)ᶜ)) hqIntegrable
      measurableSet_ball.compl (fun y hy => hpointOutside y hy)
  have hscale :
      C * r ^ (-(2 * s)) *
          (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal =
        C * (∫ y in (ball x r)ᶜ, q y) := by
    rw [htailRealEq, Real.rpow_neg hr.le]
    have hrpow : r ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hrpow]
  have houtsideUpper :
      (∫ y in (ball x r)ᶜ, q y) ≤
        C * r ^ (-(2 * s)) *
          (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal := by
    calc
      _ = 1 * (∫ y in (ball x r)ᶜ, q y) := by ring
      _ ≤ C * (∫ y in (ball x r)ᶜ, q y) :=
        mul_le_mul_of_nonneg_right hOneLe (integral_nonneg_of_ae hqNonneg)
      _ = _ := hscale.symm
  have hsplit := integral_add_compl (s := ball x r) measurableSet_ball hf
  have hreverse :
      (weightedTailNorm s u).toReal ≤
        (∫ y in ball x r, |u y|) +
          C * r ^ (-(2 * s)) *
            (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal := by
    rw [hweightedReal, ← hsplit]
    exact add_le_add hinside (houtside.trans houtsideUpper)
  exact ⟨htailFinite, htailUpper, hreverse⟩

end MathLeanDirichletHeatKernelBounds.Internal
