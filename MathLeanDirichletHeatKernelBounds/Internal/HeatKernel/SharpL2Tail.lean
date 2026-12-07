/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordinary tail of an arbitrary global L² datum has its sharp
`r ^ (-d/2)` scale. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A single dimensional constant controls the ordinary tail of every global
L² function, uniformly in its radius and center. The exponent `-d/2` is the
scale-sharp one obtained from Cauchy--Schwarz and the exact radial integral. -/
theorem ordinary_tail_global_l2_bound_exists (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ (x₀ : Space d) (f : Space d → ℝ),
      MemLp f 2 volume →
        tail s r x₀ (fun z => f z.2) 0 ≤
          ENNReal.ofReal (C * r ^ (-(d : ℝ) / 2)) * eLpNorm f 2 volume := by
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let K : ℝ := (d : ℝ) * V / ((d : ℝ) + 4 * s)
  let C : ℝ := Real.sqrt K
  have hV : 0 < V := by
    dsimp [V]
    exact unit_ball_volume_real_pos hd
  have hden : 0 < (d : ℝ) + 4 * s := by positivity
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hd) hV) hden
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr x₀ f hf
  let q : ℝ := (d : ℝ) + 2 * s
  let S : Set (Space d) := (ball x₀ r)ᶜ
  let w : Space d → ℝ := fun y => ‖y - x₀‖ ^ (-q)
  let W : Space d → ℝ := S.indicator w
  have hS : MeasurableSet S := measurableSet_ball.compl
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : -(2 * q) < -(d : ℝ) := by dsimp [q]; linarith
  have hradial :
      (∫ y : Space d in S, ‖y - x₀‖ ^ (-(2 * q))) =
        K * r ^ (-(d : ℝ) - 4 * s) := by
    have hformula := integral_norm_rpow_compl_ball
      (d := d) (a := -(2 * q)) hd hA x₀ hr
    have hnum : (d : ℝ) + -(2 * q) = -(d : ℝ) - 4 * s := by
      dsimp [q]
      ring
    have hden' : -(d : ℝ) - -(2 * q) = (d : ℝ) + 4 * s := by
      dsimp [q]
      ring
    calc
      _ = (d : ℝ) * V *
          (r ^ ((d : ℝ) + -(2 * q)) / (-(d : ℝ) - -(2 * q))) := hformula
      _ = K * r ^ (-(d : ℝ) - 4 * s) := by
        rw [hnum, hden']
        dsimp [K, V]
        ring
  have hdist_pos : ∀ y ∈ S, 0 < ‖y - x₀‖ := by
    intro y hy
    have hnot : ¬ ‖y - x₀‖ < r := by
      simpa only [S, Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy
    exact hr.trans_le (le_of_not_gt hnot)
  have hWnonneg : ∀ y, 0 ≤ W y := by
    intro y
    by_cases hy : y ∈ S
    · rw [show W y = w y from Set.indicator_of_mem hy w]
      dsimp [w]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · simp [W, hy]
  have hWmeas : Measurable W := by
    have hwmeas : Measurable w := by
      dsimp [w]
      fun_prop
    simpa only [W] using hwmeas.indicator hS
  have hWsm : AEStronglyMeasurable W volume := hWmeas.aestronglyMeasurable
  have hWsq : (fun y : Space d => W y ^ 2) =
      S.indicator (fun y => ‖y - x₀‖ ^ (-(2 * q))) := by
    funext y
    by_cases hy : y ∈ S
    · have hdist := hdist_pos y hy
      change (S.indicator w y) ^ 2 =
        S.indicator (fun z => ‖z - x₀‖ ^ (-(2 * q))) y
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdist.le]
      congr 1
      dsimp [q]
      ring
    · simp [W, hy]
  have hbaseSqInt : IntegrableOn
      (fun y : Space d => ‖y - x₀‖ ^ (-(2 * q))) S volume := by
    dsimp [S]
    exact integrableOn_norm_rpow_compl_ball hd hA x₀ hr
  have hWsqInt : Integrable (fun y : Space d => W y ^ 2) volume := by
    rw [hWsq, integrable_indicator_iff hS]
    exact hbaseSqInt
  have hWmem : MemLp W 2 volume :=
    (memLp_two_iff_integrable_sq hWsm).2 hWsqInt
  have hWsqIntegral : (∫ y : Space d, W y ^ 2) =
      K * r ^ (-(d : ℝ) - 4 * s) := by
    calc
      _ = ∫ y : Space d, S.indicator
          (fun z => ‖z - x₀‖ ^ (-(2 * q))) y := by rw [hWsq]
      _ = ∫ y : Space d in S, ‖y - x₀‖ ^ (-(2 * q)) := integral_indicator hS
      _ = _ := hradial
  have hWnorm : eLpNorm W 2 volume =
      ENNReal.ofReal (C * r ^ (-(d : ℝ) / 2 - 2 * s)) := by
    have hformula := lpNorm_nnreal_eq_integral_norm_rpow
      (f := W) (μ := volume) (p := (2 : NNReal)) (by norm_num) hWsm
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hformula
    have hnormSq : (fun y : Space d => ‖W y‖ ^ (2 : ℝ)) =
        fun y => W y ^ 2 := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (hWnonneg y)]
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [← ofReal_lpNorm hWmem, hformula, hnormSq, hWsqIntegral]
    apply congrArg ENNReal.ofReal
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    calc
      (K * r ^ (-(d : ℝ) - 4 * s)) ^ (1 / 2 : ℝ) =
          K ^ (1 / 2 : ℝ) * (r ^ (-(d : ℝ) - 4 * s)) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow hK.le (Real.rpow_nonneg hr.le _)
      _ = Real.sqrt K * r ^ (-(d : ℝ) / 2 - 2 * s) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
        congr 1
        ring_nf
      _ = C * r ^ (-(d : ℝ) / 2 - 2 * s) := rfl
  have hprodSM : AEStronglyMeasurable (fun y : Space d => f y * W y) volume :=
    hf.aestronglyMeasurable.mul hWsm
  have hprodNorm : eLpNorm (fun y : Space d => f y * W y) 1 volume =
      ∫⁻ y : Space d, ENNReal.ofReal |f y * W y| := by
    rw [eLpNorm_one_eq_lintegral_eNorm hprodSM]
    apply lintegral_congr
    intro y
    simp only [Real.eNorm_eq_ofReal_abs]
  have hprodIntegral :
      (∫⁻ y : Space d, ENNReal.ofReal |f y * W y|) =
        (∫⁻ y in S, ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q)) := by
    calc
      _ = ∫⁻ y : Space d, S.indicator
          (fun z => ENNReal.ofReal (|f z| / ‖z - x₀‖ ^ q)) y := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ S
        · have hdist := hdist_pos y hy
          simp only [W, Set.indicator_of_mem hy, w]
          congr 1
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          rw [Real.rpow_neg hdist.le]
          ring
        · simp [W, hy]
      _ = _ := lintegral_indicator hS _
  have htailEq : tail s r x₀ (fun z => f z.2) 0 =
      ENNReal.ofReal (r ^ (2 * s)) * eLpNorm (fun y : Space d => f y * W y) 1 volume := by
    unfold tail
    change ENNReal.ofReal (r ^ (2 * s)) *
      (∫⁻ y in S, ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q)) = _
    rw [← hprodIntegral, hprodNorm]
  have hholder : eLpNorm (fun y : Space d => f y * W y) 1 volume ≤
      eLpNorm f 2 volume * eLpNorm W 2 volume := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1
        continuous_mul hf.aestronglyMeasurable hWsm
        (Filter.Eventually.of_forall fun y => by simp [norm_mul])
        (p := 2) (q := 2) (r := 1))
  have hcoef : r ^ (2 * s) * (C * r ^ (-(d : ℝ) / 2 - 2 * s)) =
      C * r ^ (-(d : ℝ) / 2) := by
    calc
      _ = C * (r ^ (2 * s) * r ^ (-(d : ℝ) / 2 - 2 * s)) := by ring
      _ = C * r ^ (2 * s + (-(d : ℝ) / 2 - 2 * s)) := by
        rw [← Real.rpow_add hr]
      _ = _ := by congr 1; ring_nf
  calc
    tail s r x₀ (fun z => f z.2) 0 =
        ENNReal.ofReal (r ^ (2 * s)) *
          eLpNorm (fun y : Space d => f y * W y) 1 volume := htailEq
    _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
        (eLpNorm f 2 volume * eLpNorm W 2 volume) :=
      mul_le_mul_of_nonneg_left hholder (by simp)
    _ = ENNReal.ofReal (r ^ (2 * s)) *
        (eLpNorm f 2 volume *
          ENNReal.ofReal (C * r ^ (-(d : ℝ) / 2 - 2 * s))) := by rw [hWnorm]
    _ = ENNReal.ofReal (C * r ^ (-(d : ℝ) / 2)) * eLpNorm f 2 volume := by
      calc
        _ = (ENNReal.ofReal (r ^ (2 * s)) *
              ENNReal.ofReal (C * r ^ (-(d : ℝ) / 2 - 2 * s))) *
              eLpNorm f 2 volume := by ac_rfl
        _ = ENNReal.ofReal
              (r ^ (2 * s) * (C * r ^ (-(d : ℝ) / 2 - 2 * s))) *
              eLpNorm f 2 volume := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        _ = _ := by rw [hcoef]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
