/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualMeasureShrinking
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual shrinking estimate in cylinder-fraction form. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- On a cylinder lasting at least delta times the fractional radius scale,
the actual low-set fraction is at most a data constant times sigma/(delta*alpha).
The measurable-representative and PDE work is supplied by the actual shrinking
producer; no set-measurability or mixed-mass response is assumed here. -/
theorem publicWeak_negative_measure_shrinking_cylinder_fraction
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (alpha sigma H : ℝ), 0 < alpha → alpha ≤ 1 →
        0 < sigma → sigma ≤ 1 / 2 → 0 < H →
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
      ∀ (a b : ℝ), a < b → delta * R ^ (2 * s) ≤ b - a →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
        MemLp (fun t => (tail s R x₀ u t).toReal) 2 (volume.restrict (Ioo a b)) →
        (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ (2 * R)), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal (sigma * H)) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          alpha * (volume : Measure (Space d)).real (Metric.ball x₀ R) ≤
            (volume : Measure (Space d)).real
              (Metric.ball x₀ R ∩ {x | H ≤ u (t, x)})) →
        (volume : Measure (SpaceTime d)).real
            ({z | u z ≤ sigma * H / 2} ∩ (Ioo a b ×ˢ Metric.ball x₀ R)) ≤
          (C * sigma / (delta * alpha)) *
            (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) := by
  obtain ⟨C₀, hC₀, hshrink⟩ :=
    publicWeak_negative_measure_shrinking hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨2 * C₀, mul_pos zero_lt_two hC₀, ?_⟩
  intro delta hdelta hdelta1 alpha sigma H halpha halpha1 hsigma hsigma1 hH
    R x₀ hR a b hab htime K hK u hu htail2 hnonneg htail hhigh
  have hold := hshrink alpha sigma H halpha halpha1 hsigma hsigma1 hH
    R x₀ hR a b hab K hK u hu htail2 hnonneg htail hhigh
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hsmall : delta * (b - a) ≤ b - a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdelta1 hT
  have hscale : R ^ (2 * s) + (b - a) ≤ 2 * (b - a) / delta := by
    apply (le_div_iff₀ hdelta).2
    calc
      (R ^ (2 * s) + (b - a)) * delta =
          delta * R ^ (2 * s) + delta * (b - a) := by ring
      _ ≤ (b - a) + (b - a) := add_le_add htime hsmall
      _ = 2 * (b - a) := by ring
  have hvolume :
      (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) =
        (b - a) * (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
    rw [Measure.real_def, spacetime_volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change (volume : Measure ℝ).real (Ioo a b) *
      (volume : Measure (Space d)).real (Metric.ball x₀ R) = _
    rw [Real.volume_real_Ioo_of_le hab.le]
  calc
    _ ≤ C₀ * (sigma / alpha) *
        (volume : Measure (Space d)).real (Metric.ball x₀ R) *
          (R ^ (2 * s) + (b - a)) := hold
    _ ≤ C₀ * (sigma / alpha) *
        (volume : Measure (Space d)).real (Metric.ball x₀ R) *
          (2 * (b - a) / delta) :=
      mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (mul_nonneg hC₀.le (div_nonneg hsigma.le halpha.le))
          ENNReal.toReal_nonneg)
    _ = ((2 * C₀) * sigma / (delta * alpha)) *
        (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) := by
      rw [hvolume]
      field_simp [hdelta.ne', halpha.ne']

/-- The same actual estimate at the full level sigma*H. The half-threshold
proof is rescaled for small sigma; the remaining range follows from set inclusion. -/
theorem publicWeak_negative_measure_shrinking_full_level
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (alpha sigma H : ℝ), 0 < alpha → alpha ≤ 1 →
        0 < sigma → sigma ≤ 1 / 2 → 0 < H →
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
      ∀ (a b : ℝ), a < b → delta * R ^ (2 * s) ≤ b - a →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
        MemLp (fun t => (tail s R x₀ u t).toReal) 2 (volume.restrict (Ioo a b)) →
        (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ (2 * R)), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal (sigma * H)) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          alpha * (volume : Measure (Space d)).real (Metric.ball x₀ R) ≤
            (volume : Measure (Space d)).real
              (Metric.ball x₀ R ∩ {x | H ≤ u (t, x)})) →
        (volume : Measure (SpaceTime d)).real
            ({z | u z ≤ sigma * H} ∩ (Ioo a b ×ˢ Metric.ball x₀ R)) ≤
          (C * sigma / (delta * alpha)) *
            (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) := by
  obtain ⟨C₀, hC₀, hhalf⟩ :=
    publicWeak_negative_measure_shrinking_cylinder_fraction
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let C : ℝ := max (2 * C₀) 4
  have hC : 0 < C := lt_of_lt_of_le (mul_pos zero_lt_two hC₀) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro delta hdelta hdelta1 alpha sigma H halpha halpha1 hsigma hsigma1 hH
    R x₀ hR a b hab htime K hK u hu htail2 hnonneg htail hhigh
  by_cases hsmall : sigma ≤ 1 / 4
  · have htwosigma : 0 < 2 * sigma := mul_pos zero_lt_two hsigma
    have htwosigma1 : 2 * sigma ≤ (1 / 2 : ℝ) := by linarith only [hsmall]
    have htail' : ∀ᵐ t ∂volume.restrict (Ioo a b),
        tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal ((2 * sigma) * H) := by
      filter_upwards [htail] with t ht
      exact ht.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith only [hsigma] : sigma ≤ 2 * sigma) hH.le))
    have hb := hhalf delta hdelta hdelta1 alpha (2 * sigma) H halpha halpha1
      htwosigma htwosigma1 hH R x₀ hR a b hab htime K hK u hu htail2 hnonneg htail' hhigh
    rw [show (2 * sigma) * H / 2 = sigma * H by ring] at hb
    have hnum : C₀ * (2 * sigma) ≤ C * sigma := by
      calc
        C₀ * (2 * sigma) = (2 * C₀) * sigma := by ring
        _ ≤ C * sigma := mul_le_mul_of_nonneg_right (le_max_left _ _) hsigma.le
    exact hb.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum (mul_nonneg hdelta.le halpha.le)) ENNReal.toReal_nonneg)
  · have hQfinite : (volume : Measure (SpaceTime d))
        (Ioo a b ×ˢ Metric.ball x₀ R) < ∞ := by
      rw [spacetime_volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
    have hsubset :
        ({z | u z ≤ sigma * H} ∩ (Ioo a b ×ˢ Metric.ball x₀ R)) ⊆
          (Ioo a b ×ˢ Metric.ball x₀ R) := inter_subset_right
    have hmeasure :
        (volume : Measure (SpaceTime d)).real
            ({z | u z ≤ sigma * H} ∩ (Ioo a b ×ˢ Metric.ball x₀ R)) ≤
          (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) :=
      ENNReal.toReal_mono hQfinite.ne (measure_mono hsubset)
    have hda : delta * alpha ≤ 1 := by
      calc
        delta * alpha ≤ 1 * alpha := mul_le_mul_of_nonneg_right hdelta1 halpha.le
        _ ≤ 1 := by simpa only [one_mul] using halpha1
    have hnum : delta * alpha ≤ C * sigma := by
      calc
        delta * alpha ≤ 1 := hda
        _ ≤ 4 * sigma := by linarith only [lt_of_not_ge hsmall]
        _ ≤ C * sigma := mul_le_mul_of_nonneg_right (le_max_right _ _) hsigma.le
    have hone : 1 ≤ C * sigma / (delta * alpha) :=
      (le_div_iff₀ (mul_pos hdelta halpha)).2 (by simpa only [one_mul] using hnum)
    have hvolumeNonneg :
        0 ≤ (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) :=
      ENNReal.toReal_nonneg
    have hvolumeBound := mul_le_mul_of_nonneg_right hone hvolumeNonneg
    exact hmeasure.trans (by simpa only [one_mul] using hvolumeBound)


end MathLeanDirichletHeatKernelBounds.Internal.Interior
