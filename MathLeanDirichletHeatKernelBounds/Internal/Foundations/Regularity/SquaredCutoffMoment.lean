/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar mass and centered spatial-Hölder estimates for the actual squared
ball cutoff used by the time-gluing moment. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

private theorem ballCutoffSquared_nonneg_le_one (x₀ : Space d) {r : ℝ}
    (hr : 0 < r) (x : Space d) :
    0 ≤ (ballCutoff x₀ r hr x) ^ 2 ∧ (ballCutoff x₀ r hr x) ^ 2 ≤ 1 := by
  have h := ballCutoff_mem_Icc x₀ r hr x
  constructor
  · exact sq_nonneg _
  · nlinarith [h.1, h.2]

private theorem ballCutoffSquared_eq_one_on_half (x₀ : Space d) {r : ℝ}
    (hr : 0 < r) {x : Space d} (hx : x ∈ Metric.ball x₀ (r / 2)) :
    (ballCutoff x₀ r hr x) ^ 2 = 1 := by
  rw [ballCutoff_one x₀ r hr (Metric.ball_subset_closedBall hx), one_pow]

private theorem ballCutoffSquared_zero_outside (x₀ : Space d) {r : ℝ}
    (hr : 0 < r) {x : Space d} (hx : x ∉ Metric.ball x₀ r) :
    (ballCutoff x₀ r hr x) ^ 2 = 0 := by
  have hcut : ballCutoff x₀ r hr x = 0 := by
    by_contra hne
    have hsupp : x ∈ Function.support (ballCutoff x₀ r hr) := by
      change ballCutoff x₀ r hr x ≠ 0
      exact hne
    rw [ballCutoff_support] at hsupp
    apply hx
    exact Metric.ball_subset_ball (by linarith) hsupp
  simp [hcut]

private theorem ballCutoffSquared_integrableOn_two (x₀ : Space d) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun x : Space d => (ballCutoff x₀ r hr x) ^ 2)
      (Metric.ball x₀ (2 * r)) volume := by
  have hfin := (ball_volume_pos_finite x₀ (by positivity : 0 < 2 * r)).2
  have hmeas : AEStronglyMeasurable
      (fun x : Space d => (ballCutoff x₀ r hr x) ^ 2) volume :=
    ((ballCutoff_contDiff x₀ r hr).continuous.pow 2).measurable.aestronglyMeasurable
  apply Measure.integrableOn_of_bounded (M := 1) hfin.ne hmeas
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (ballCutoffSquared_nonneg_le_one x₀ hr x).2

/-- The explicit coefficient in the cutoff-mass lower bound is positive before
choosing either a center or a radius. -/
theorem ballCutoffSquared_mass_constant_pos (hd : 0 < d) :
    0 < (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
      (1 / 2 : ℝ) ^ d := by
  exact mul_pos (unit_ball_volume_real_pos hd) (pow_pos (by norm_num) _)

/-- Actual integrability and two-sided quantitative mass bounds for the fixed
squared cutoff on the literal larger carrier `B(x₀, 2r)`. -/
theorem ballCutoffSquared_mass_bounds (_hd : 0 < d) (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) :
    0 < ∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume ∧
    (volume : Measure (Space d)).real (Metric.ball x₀ (r / 2)) ≤
      ∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume ∧
    ∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume ≤
      (volume : Measure (Space d)).real (Metric.ball x₀ r) := by
  let ψ : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let B₂ : Set (Space d) := Metric.ball x₀ (2 * r)
  let B₁ : Set (Space d) := Metric.ball x₀ r
  let Bhalf : Set (Space d) := Metric.ball x₀ (r / 2)
  have hψI : IntegrableOn ψ B₂ volume := by
    simpa only [ψ, B₂] using ballCutoffSquared_integrableOn_two x₀ hr
  have hB₂fin : volume B₂ < ∞ := by
    simpa only [B₂] using
      (ball_volume_pos_finite x₀ (by positivity : 0 < 2 * r)).2
  have hBhalf : Bhalf ⊆ B₂ := by
    exact Metric.ball_subset_ball (by linarith) 
  have hB₁ : B₁ ⊆ B₂ := by
    exact Metric.ball_subset_ball (by linarith)
  have hhalfI : IntegrableOn (Bhalf.indicator (fun _ : Space d => (1 : ℝ))) B₂ volume := by
    apply Measure.integrableOn_of_bounded (M := 1) hB₂fin.ne
    · exact (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    · filter_upwards [] with x
      by_cases hx : x ∈ Bhalf <;> simp [hx]
  have honeI : IntegrableOn (B₁.indicator (fun _ : Space d => (1 : ℝ))) B₂ volume := by
    apply Measure.integrableOn_of_bounded (M := 1) hB₂fin.ne
    · exact (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    · filter_upwards [] with x
      by_cases hx : x ∈ B₁ <;> simp [hx]
  have hlow : (volume : Measure (Space d)).real Bhalf ≤ ∫ x in B₂, ψ x ∂volume := by
    have hcmp := setIntegral_mono_on hhalfI hψI measurableSet_ball (by
      intro x hx
      by_cases hx' : x ∈ Bhalf
      · rw [Set.indicator_of_mem hx']
        have hone : ψ x = 1 := by
          simpa only [ψ, Bhalf] using ballCutoffSquared_eq_one_on_half x₀ hr hx'
        exact le_of_eq hone.symm
      · rw [Set.indicator_of_notMem hx']
        exact sq_nonneg _)
    have hind : ∫ x in B₂, Bhalf.indicator (fun _ : Space d => (1 : ℝ)) x ∂volume =
        (volume : Measure (Space d)).real Bhalf := by
      rw [setIntegral_indicator measurableSet_ball]
      have hinter : B₂ ∩ Bhalf = Bhalf := Set.inter_eq_right.mpr hBhalf
      rw [hinter, setIntegral_const]
      simp [smul_eq_mul]
    rw [← hind]
    exact hcmp
  have hupp : ∫ x in B₂, ψ x ∂volume ≤
      (volume : Measure (Space d)).real B₁ := by
    have hcmp := setIntegral_mono_on hψI honeI measurableSet_ball (by
      intro x hx
      by_cases hx' : x ∈ B₁
      · have hval := (ballCutoffSquared_nonneg_le_one x₀ hr x).2
        simpa only [Set.indicator_of_mem hx', ψ] using hval
      · have hzero : ψ x = 0 := by
          simpa only [ψ] using ballCutoffSquared_zero_outside x₀ hr hx'
        simp only [hzero, Set.indicator_of_notMem hx', le_refl])
    have hind : ∫ x in B₂, B₁.indicator (fun _ : Space d => (1 : ℝ)) x ∂volume =
        (volume : Measure (Space d)).real B₁ := by
      rw [setIntegral_indicator measurableSet_ball]
      have hinter : B₂ ∩ B₁ = B₁ := Set.inter_eq_right.mpr hB₁
      rw [hinter, setIntegral_const]
      simp [smul_eq_mul]
    rw [← hind]
    exact hcmp
  have hmasspos : 0 < ∫ x in B₂, ψ x ∂volume := by
    have hball := ball_volume_pos_finite x₀ (show 0 < r / 2 by positivity)
    have hreal : 0 < (volume : Measure (Space d)).real Bhalf := by
      exact ENNReal.toReal_pos hball.1.ne' hball.2.ne
    exact lt_of_lt_of_le hreal hlow
  exact ⟨hmasspos, hlow, hupp⟩

/-- The positive mass has the data-only scale coefficient
`|B(0,1)| (1/2)^d`, with no dependence on the center or radius. -/
theorem ballCutoffSquared_mass_scale_lower (hd : 0 < d) (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) :
    ((volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
        (1 / 2 : ℝ) ^ d) * r ^ d ≤
      ∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume := by
  have hlow := (ballCutoffSquared_mass_bounds hd x₀ hr).2.1
  have hscale := ball_volume_real_eq_radius_pow hd x₀ (show 0 < r / 2 by positivity)
  rw [hscale] at hlow
  calc
    ((volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
        (1 / 2 : ℝ) ^ d) * r ^ d =
        (r / 2) ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) := by
          simp only [div_eq_mul_inv, mul_pow, one_mul, inv_pow]
          ring
    _ ≤ ∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume := hlow

/-- A genuine weighted point comparison from local almost-everywhere centered
Hölder data. The weighted product is proved integrable on the same larger ball;
the result is only the spatial mean comparison used for the gluing argument. -/
theorem ballCutoffSquared_holder_weighted_mean_bound (_hd : 0 < d)
    (f : Space d → ℝ) (hf : AEStronglyMeasurable f volume)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) (c H α : ℝ)
    (hH : 0 ≤ H) (hα : 0 < α)
    (hHolder : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (Metric.ball x₀ r), |f x - c| ≤ H * ‖x - x₀‖ ^ α) :
    IntegrableOn (fun x => (ballCutoff x₀ r hr x) ^ 2 * f x)
      (Metric.ball x₀ (2 * r)) volume ∧
    |(∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 * f x ∂volume) -
      (∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume) * c| ≤
      H * r ^ α *
        (∫ x in Metric.ball x₀ (2 * r), (ballCutoff x₀ r hr x) ^ 2 ∂volume) := by
  let ψ : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let B₂ : Set (Space d) := Metric.ball x₀ (2 * r)
  let B₁ : Set (Space d) := Metric.ball x₀ r
  let M : ℝ := |c| + H * r ^ α
  let C : ℝ := H * r ^ α
  have hψI : IntegrableOn ψ B₂ volume := by
    simpa only [ψ, B₂] using ballCutoffSquared_integrableOn_two x₀ hr
  have hψMeas : AEStronglyMeasurable ψ volume := by
    exact ((ballCutoff_contDiff x₀ r hr).continuous.pow 2).measurable.aestronglyMeasurable
  have hψnonneg : ∀ x, 0 ≤ ψ x := by
    intro x
    exact (ballCutoffSquared_nonneg_le_one x₀ hr x).1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHolder' : ∀ᵐ x ∂volume, x ∈ B₁ → |f x - c| ≤ H * ‖x - x₀‖ ^ α := by
    simpa only [B₁] using (ae_restrict_iff' measurableSet_ball).mp hHolder
  have hmajor : IntegrableOn (fun x => M * ψ x) B₂ volume := hψI.const_mul M
  have hprodMeas : AEStronglyMeasurable (fun x => ψ x * f x) volume := hψMeas.mul hf
  have hprodBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict B₂,
      ‖ψ x * f x‖ ≤ ‖M * ψ x‖ := by
    filter_upwards [ae_restrict_of_ae hHolder'] with x hx
    by_cases hxin : x ∈ B₁
    · have hdist : ‖x - x₀‖ < r := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hxin
      have hrpow : ‖x - x₀‖ ^ α ≤ r ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hdist.le hα.le
      have hfc : |f x| ≤ M := by
        calc
          |f x| = |(f x - c) + c| := by congr 1; ring
          _ ≤ |f x - c| + |c| := abs_add_le _ _
          _ ≤ H * ‖x - x₀‖ ^ α + |c| := add_le_add (hx hxin) le_rfl
          _ ≤ H * r ^ α + |c| := add_le_add
            (mul_le_mul_of_nonneg_left hrpow hH) le_rfl
          _ = M := by dsimp [M]; ring
      calc
        ‖ψ x * f x‖ = ψ x * |f x| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψnonneg x)]
        _ ≤ ψ x * M := mul_le_mul_of_nonneg_left hfc (hψnonneg x)
        _ = ‖M * ψ x‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM,
            abs_of_nonneg (hψnonneg x)]
          ring
    · have hzero : ψ x = 0 := by
        simpa only [ψ] using ballCutoffSquared_zero_outside x₀ hr hxin
      simp [hzero]
  have hprodI : IntegrableOn (fun x => ψ x * f x) B₂ volume :=
    Integrable.mono hmajor hprodMeas.restrict hprodBound
  have hψcI : IntegrableOn (fun x => ψ x * c) B₂ volume := hψI.mul_const c
  have hdiffI : IntegrableOn (fun x => ψ x * (f x - c)) B₂ volume := by
    have hsub := hprodI.sub hψcI
    have heq : (fun x => ψ x * (f x - c)) =
        ((fun x => ψ x * f x) - (fun x => ψ x * c)) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact hsub
  have hCψI : IntegrableOn (fun x => C * ψ x) B₂ volume := hψI.const_mul C
  have hdiffBound : ∀ᵐ x ∂volume,
      |ψ x * (f x - c)| ≤ C * ψ x := by
    filter_upwards [hHolder'] with x hx
    by_cases hxin : x ∈ B₁
    · have hdist : ‖x - x₀‖ < r := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hxin
      have hrpow : ‖x - x₀‖ ^ α ≤ r ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hdist.le hα.le
      have hlocal : |f x - c| ≤ C := by
        exact (hx hxin).trans (mul_le_mul_of_nonneg_left hrpow hH)
      rw [abs_mul, abs_of_nonneg (hψnonneg x)]
      calc
        ψ x * |f x - c| ≤ ψ x * C :=
          mul_le_mul_of_nonneg_left hlocal (hψnonneg x)
        _ = C * ψ x := by ring
    · have hzero : ψ x = 0 := by
        simpa only [ψ] using ballCutoffSquared_zero_outside x₀ hr hxin
      simp [hzero]
  have habsI : IntegrableOn (fun x => |ψ x * (f x - c)|) B₂ volume := hdiffI.abs
  have hmon := setIntegral_mono_ae habsI hCψI hdiffBound
  have hmajorIntegral :
      ∫ x in B₂, C * ψ x ∂volume = C * (∫ x in B₂, ψ x ∂volume) := by
    rw [integral_const_mul]
  have hlinear :
      (∫ x in B₂, ψ x * f x ∂volume) - (∫ x in B₂, ψ x ∂volume) * c =
        ∫ x in B₂, ψ x * (f x - c) ∂volume := by
    rw [← integral_mul_const c (fun x => ψ x), ← integral_sub hprodI hψcI]
    congr 1
    funext x
    ring
  have habs : |∫ x in B₂, ψ x * (f x - c) ∂volume| ≤
      ∫ x in B₂, |ψ x * (f x - c)| ∂volume := by
    exact abs_integral_le_integral_abs
      (μ := (volume : Measure (Space d)).restrict B₂)
      (f := fun x => ψ x * (f x - c))
  refine ⟨?_, ?_⟩
  · simpa only [ψ, B₂] using hprodI
  · rw [hlinear]
    simpa only [C] using habs.trans (hmon.trans_eq hmajorIntegral)

end MathLeanDirichletHeatKernelBounds.Internal
