/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLevelForm
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLocalTail

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The far regional term in the positive-level test for the literal
finite-range jump kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- The far part of the short-jump positive-level test is controlled by the
finite-range tail, with its exact local `L²(B_(2ρ))` mass. The energy
integrand is assumed integrable here; an actual `Hs` input supplies that
integrability through `ShortJumpLevelForm`. -/
theorem shortJump_positiveLevel_far_cutoff_integral_bound
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (x₀ : Space d) {R g ρ : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hRg : 0 < R - g)
    (hRρ : R ≤ ρ / 2)
    (u : Space d → ℝ)
    (hu : MemLp u 2 (volume : Measure (Space d)))
    (k : ℝ) (hk : 0 ≤ k)
    (ξ : Space d → ℝ)
    (hξrange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hξsupport : Function.support ξ ⊆ Metric.ball x₀ (R - g))
    (t : ℝ)
    (hA : Integrable
      (energyIntegrand (jumpTruncatedKernel K ρ) t u
        (fun x => ξ x ^ 2 * levelPositivePart k (u x)))
      (volume : Measure (Space d × Space d))) :
    - (shortJumpLocalTailConstant d * Lambda *
        g ^ (-((d : ℝ) + 2 * s)) *
        ρ ^ ((d : ℝ) / 2) *
        Real.sqrt (∫ y in Metric.ball x₀ (2 * ρ), u y ^ 2)) *
        (∫ x in Metric.ball x₀ R, levelPositivePart k (u x)) ≤
      ∫ z in
        (Metric.ball x₀ R ×ˢ (Metric.ball x₀ R)ᶜ),
          energyIntegrand (jumpTruncatedKernel K ρ) t u
            (fun x => ξ x ^ 2 * levelPositivePart k (u x)) z := by
  let N : Set (Space d) := Metric.ball x₀ R
  let F : Set (Space d) := Nᶜ
  let E : Set (Space d) := Metric.ball x₀ (R - g)
  let w : Space d → ℝ := fun x => levelPositivePart k (u x)
  let J : Kernel d := jumpTruncatedKernel K ρ
  let A : Space d × Space d → ℝ :=
    energyIntegrand J t u (fun x => ξ x ^ 2 * w x)
  let M : ℝ := shortJumpLocalTailConstant d * Lambda *
    g ^ (-((d : ℝ) + 2 * s)) *
      ρ ^ ((d : ℝ) / 2) *
      Real.sqrt (∫ y in Metric.ball x₀ (2 * ρ), u y ^ 2)
  let I : Space d → ℝ := fun x => ∫ y in F, A (x, y)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hF : MeasurableSet F := Metric.isOpen_ball.measurableSet.compl
  have hEsubN : E ⊆ N :=
    Metric.ball_subset_ball (by linarith)
  have hM : 0 ≤ M := by
    dsimp [M]
    have hC : 0 ≤ shortJumpLocalTailConstant d := by
      unfold shortJumpLocalTailConstant
      exact Real.sqrt_nonneg _
    have hΛ : 0 ≤ Lambda := le_trans hlambda.le hLambda
    have hgpow : 0 ≤ g ^ (-((d : ℝ) + 2 * s)) :=
      Real.rpow_nonneg hg.le _
    have hρpow : 0 ≤ ρ ^ ((d : ℝ) / 2) := Real.rpow_nonneg hρ.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hΛ) hgpow)
      hρpow) (Real.sqrt_nonneg _)
  have hAprod : Integrable A
      (((volume : Measure (Space d)).restrict N).prod
        ((volume : Measure (Space d)).restrict F)) := by
    have hAon : IntegrableOn A (N ×ˢ F) volume := by
      simpa only [A, J, w] using hA.integrableOn
    rw [← space_pair_restrict_eq_prod]
    exact hAon
  have hFubini : (∫ z in N ×ˢ F, A z) = ∫ x in N, I x := by
    rw [space_pair_restrict_eq_prod]
    exact integral_prod A hAprod
  have hIint : Integrable I (volume.restrict N) := by
    dsimp [I]
    exact hAprod.integral_prod_left
  have hAsections : ∀ᵐ x ∂(volume.restrict N),
      Integrable (fun y => A (x, y)) (volume.restrict F) :=
    hAprod.prod_right_ae
  let μN : Measure (Space d) := (volume : Measure (Space d)).restrict N
  have : IsFiniteMeasure μN := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huN : MemLp u 2 μN := by
    exact hu.mono_measure Measure.restrict_le_self
  have huN1 : MemLp u 1 μN :=
    huN.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have huNint : Integrable u μN := memLp_one_iff_integrable.mp huN1
  have huNabs : Integrable (fun x : Space d => |u x|) μN := by
    simpa only [Real.norm_eq_abs] using huNint.norm
  have hwmeas : AEStronglyMeasurable w μN := by
    exact ((levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable
      huN.aemeasurable).aestronglyMeasurable
  have hwabs (x : Space d) : w x ≤ |u x| :=
    max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)
  have hwint : Integrable w μN :=
    huNabs.mono' hwmeas (ae_of_all _ (fun x => by
      have hx : 0 ≤ w x := le_max_right _ _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hwabs x))
  have hIbound : ∀ᵐ x ∂(volume.restrict N), -M * w x ≤ I x := by
    filter_upwards [hAsections] with x hAx
    by_cases hxE : x ∈ E
    · let r : ℝ := 2 * g
      let R' : ℝ := R - 2 * g
      have hr : 0 < r := by dsimp [r]; positivity
      have hhalf : r / 2 = g := by dsimp [r]; ring
      have hRin : R' + r / 2 = R - g := by
        dsimp [R', r]
        ring
      have hRout : R' + r = R := by
        dsimp [R', r]
        ring
      have hfit : R' + r / 2 ≤ ρ := by
        rw [hRin]
        linarith
      have hxTail : x ∈ Metric.ball x₀ (R' + r / 2) := by
        simpa only [hRin, E] using hxE
      have hξsupport' : Function.support ξ ⊆ Metric.ball x₀ (R' + r / 2) := by
        simpa only [hRin] using hξsupport
      have hTail := shortJump_far_tail_integrable_and_bound
        hd hs hK hlambda hLambda hρ t x₀ x R' r hr hfit hxTail u hu
      have hTailInt : Integrable
          (fun y : Space d => |u y| * (J t x y).toReal)
          (volume.restrict F) := by
        have hTailOn : IntegrableOn
            (fun y : Space d => |u y| * (J t x y).toReal)
            (Metric.ball x₀ (R' + r))ᶜ volume := by
          simpa only [J] using hTail.1
        simpa only [F, N, hRout, IntegrableOn] using hTailOn
      have hTailLe :
          (∫ y in F, |u y| * (J t x y).toReal) ≤ M := by
        simpa only [J, F, N, hRout, hhalf, M] using hTail.2
      let c : ℝ := ξ x ^ 2 * w x
      have hw : 0 ≤ w x := le_max_right _ _
      have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) hw
      have hc_le : c ≤ w x := by
        dsimp [c]
        have hxξ := hξrange x
        have hξ0 : 0 ≤ ξ x := hxξ.1
        have hξ1 : ξ x ≤ 1 := hxξ.2
        have hξsq : ξ x ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg hξ0 (sub_nonneg.mpr hξ1)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hξsq hw
      have hpoint : ∀ᵐ y ∂(volume.restrict F),
          -c * (|u y| * (J t x y).toReal) ≤ A (x, y) := by
        filter_upwards [ae_restrict_mem hF] with y hyF
        have hyOuter : y ∉ Metric.ball x₀ (R' + r) := by
          rw [hRout]
          exact hyF
        have hfar := shortJump_positiveLevel_far_cutoff_pointwise
          (x₀ := x₀) (R := R') (r := r) hr ξ hξsupport'
          (u := u) k (x := x) (y := y) hyOuter
        have hJ : 0 ≤ (J t x y).toReal := ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_right hfar hJ
        have hreplace := mul_le_mul_of_nonneg_left (hwabs y) hc
        have hreplaceJ := mul_le_mul_of_nonneg_right hreplace hJ
        have hnegative := neg_le_neg hreplaceJ
        calc
          -c * (|u y| * (J t x y).toReal) =
              -(c * |u y| * (J t x y).toReal) := by ring
          _ ≤ -(c * w y * (J t x y).toReal) := by
            simpa only [c, mul_assoc] using hnegative
          _ ≤ A (x, y) := by
            dsimp [A, J, w, c, energyIntegrand]
            convert hmul using 1; ring
      have hscalar :
          -c * (∫ y in F, |u y| * (J t x y).toReal) ≤ I x := by
        have hnegInt : Integrable
            (fun y : Space d => -c * (|u y| * (J t x y).toReal))
            (volume.restrict F) := hTailInt.const_mul (-c)
        rw [← integral_const_mul]
        exact integral_mono_ae hnegInt hAx hpoint
      have hmass : -M * w x ≤ -c * (∫ y in F, |u y| * (J t x y).toReal) := by
        have hcmp := (mul_le_mul_of_nonneg_left hTailLe hc).trans
          (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hc_le hM)
        simpa only [neg_mul, mul_comm M] using neg_le_neg hcmp
      exact hmass.trans hscalar
    · have hξx : ξ x = 0 := by
        by_contra hne
        exact hxE (hξsupport (Function.mem_support.mpr hne))
      have hAzero : ∀ y ∈ F, A (x, y) = 0 := by
        intro y hyF
        have hξy : ξ y = 0 := by
          by_contra hne
          have hyE : y ∈ E := hξsupport (Function.mem_support.mpr hne)
          exact hyF (hEsubN hyE)
        dsimp [A, J, w, energyIntegrand]
        rw [hξx, hξy]
        ring
      have hIzero : I x = 0 := by
        dsimp [I]
        calc
          (∫ y in F, A (x, y)) = ∫ y in F, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hF] with y hyF
            exact hAzero y hyF
          _ = 0 := by simp
      have hw0 : 0 ≤ w x := by
        dsimp [w, levelPositivePart]
        exact le_max_right _ _
      have hnonpos : -M * w x ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) hw0
      simpa [hIzero] using hnonpos
  have houter := integral_mono_ae (hwint.const_mul (-M)) hIint hIbound
  have houter' : -M * (∫ x in N, w x) ≤ ∫ x in N, I x := by
    simpa only [integral_const_mul] using houter
  change -M * (∫ x in N, w x) ≤ ∫ z in N ×ˢ F, A z
  rw [hFubini]
  exact houter'

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
