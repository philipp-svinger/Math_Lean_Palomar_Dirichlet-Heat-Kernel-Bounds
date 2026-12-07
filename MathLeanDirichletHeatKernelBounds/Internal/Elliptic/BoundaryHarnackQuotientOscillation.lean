/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Campanato oscillation of the quotient with one common positive barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set

/-- The quotient oscillation follows from the two oscillations about the
actual averages. The denominator and its average share the same positive
lower bound. -/
theorem integral_abs_div_sub_average_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (u v : X → ℝ) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hHeight : ∀ᵐ x ∂μ, |u x| ≤ A) (hLower : ∀ᵐ x ∂μ, b ≤ v x) :
    let a₁ := ⨍ x, u x ∂μ
    let a₂ := ⨍ x, v x ∂μ
    let q := fun x => u x / v x
    Integrable q μ ∧ (∀ᵐ x ∂μ, |q x| ≤ A / b) ∧
      (∫ x, |q x - (⨍ y, q y ∂μ)| ∂μ) ≤
        2 * (b⁻¹ * (∫ x, |u x - a₁| ∂μ) + (A / (b * b)) * (∫ x, |v x - a₂| ∂μ)) := by
  intro a₁ a₂ q
  have hAverageLower (f : X → ℝ) (hf : Integrable f μ) (c : ℝ)
      (hc : ∀ᵐ x ∂μ, c ≤ f x) : c ≤ ⨍ x, f x ∂μ := by
    have hPos : (0 : ℝ) ≤ ⨍ x, (f - fun _ : X => c) x ∂μ :=
      average_nonneg_of_ae (hc.mono fun x hx => show 0 ≤ f x - c from sub_nonneg.mpr hx)
    rw [average_sub hf (integrable_const c), average_const] at hPos
    exact sub_nonneg.mp hPos
  have ha₂ : b ≤ a₂ := hAverageLower v hv b hLower
  have ha₂pos : 0 < a₂ := hb.trans_le ha₂
  have huLower : -A ≤ a₁ := hAverageLower u hu (-A)
    (hHeight.mono fun _ hx => (abs_le.mp hx).1)
  have huUpper : a₁ ≤ A := by
    have hPos : (0 : ℝ) ≤ ⨍ x, ((fun _ : X => A) - u) x ∂μ :=
      average_nonneg_of_ae (hHeight.mono fun x hx => show 0 ≤ A - u x from
        sub_nonneg.mpr (abs_le.mp hx).2)
    rw [average_sub (integrable_const A) hu, average_const] at hPos
    exact sub_nonneg.mp hPos
  have ha₁ : |a₁| ≤ A := abs_le.mpr ⟨huLower, huUpper⟩
  have hqBound : ∀ᵐ x ∂μ, |q x| ≤ A / b := by
    filter_upwards [hHeight, hLower] with x hx₁ hx₂
    have hxpos := hb.trans_le hx₂
    change |u x / v x| ≤ A / b
    rw [abs_div, abs_of_pos hxpos]
    exact (div_le_div_of_nonneg_right hx₁ hxpos.le).trans
      (div_le_div_of_nonneg_left hA hb hx₂)
  have hq : Integrable q μ := (integrable_const (A / b)).mono'
    (hu.aemeasurable.div hv.aemeasurable).aestronglyMeasurable
    (hqBound.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx)
  have hPoint : ∀ᵐ x ∂μ, |q x - a₁ / a₂| ≤
      b⁻¹ * |u x - a₁| + A / (b * b) * |v x - a₂| := by
    filter_upwards [hLower] with x hx
    have hxpos := hb.trans_le hx
    have hDenom : b * b ≤ a₂ * v x := mul_le_mul ha₂ hx hb.le ha₂pos.le
    have hEq : q x - a₁ / a₂ =
        (u x - a₁) / v x + a₁ * (a₂ - v x) / (a₂ * v x) := by
      dsimp only [q]
      field_simp [ne_of_gt ha₂pos, ne_of_gt hxpos]
      ring
    rw [hEq]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_div, abs_mul, abs_of_pos hxpos,
      abs_of_pos (mul_pos ha₂pos hxpos), abs_sub_comm a₂ (v x)]
    apply add_le_add
    · rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hb hx
    · rw [← div_mul_eq_mul_div₀]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (div_le_div_of_nonneg_right ha₁ (mul_pos ha₂pos hxpos).le).trans
        (div_le_div_of_nonneg_left hA (mul_pos hb hb) hDenom)
  have hA₁ : Integrable (fun x => b⁻¹ * |u x - a₁|) μ :=
    (hu.sub (integrable_const a₁)).abs.const_mul _
  have hA₂ : Integrable (fun x => A / (b * b) * |v x - a₂|) μ :=
    (hv.sub (integrable_const a₂)).abs.const_mul _
  have hqDiff : Integrable (fun x => |q x - a₁ / a₂|) μ :=
    (hq.sub (integrable_const _)).abs
  refine ⟨hq, hqBound,
    (integral_abs_sub_average_le_twice_abs_sub_const μ q hq (a₁ / a₂)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ ∫ x, (b⁻¹ * |u x - a₁| + A / (b * b) * |v x - a₂|) ∂μ :=
      integral_mono_ae hqDiff (hA₁.add hA₂) hPoint
    _ = _ := by rw [integral_add hA₁ hA₂, integral_const_mul, integral_const_mul]

/-- On a parabolic cap, two oscillation estimates with the same stationary
barrier give an oscillation estimate for the genuine solution quotient. -/
theorem boundary_harnack_quotient_oscillation_of_common_barrier
    {d : ℕ} (hd : 0 < d) (s : ℝ) (Ω : Set (Space d))
    (t₀ : ℝ) (x₀ : Space d) {R A b : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hb : 0 < b)
    (u₁ u₂ : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let Q := centeredCylinder s Ω t₀ x₀ R
    let qᵢ := fun (u : SpaceTime d → ℝ) z => u z / ψ z.2
    let q := fun z => u₁ z / u₂ z
    (volume : Measure (SpaceTime d)) Q ≠ 0 →
    IntegrableOn (qᵢ u₁) Q volume → IntegrableOn (qᵢ u₂) Q volume →
    (∀ᵐ z ∂volume.restrict Q, |qᵢ u₁ z| ≤ A) →
    (∀ᵐ z ∂volume.restrict Q, b ≤ qᵢ u₂ z) →
    IntegrableOn q Q volume ∧ (∀ᵐ z ∂volume.restrict Q, |q z| ≤ A / b) ∧
      (∫ z in Q, |q z - cylinderAverage s Ω t₀ x₀ R q|) ≤
        2 * (b⁻¹ * (∫ z in Q, |qᵢ u₁ z - cylinderAverage s Ω t₀ x₀ R (qᵢ u₁)|) +
          (A / (b * b)) * (∫ z in Q, |qᵢ u₂ z - cylinderAverage s Ω t₀ x₀ R (qᵢ u₂)|)) := by
  intro Q qᵢ q hQ hu₁ hu₂ hHeight hLower
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  let : NeZero μ := ⟨fun h => hQ (by
    change volume Q ≠ 0 at hQ
    rw [← Measure.restrict_apply_univ]
    change μ univ = 0
    simp only [h, FunLike.coe_zero, Pi.zero_apply])⟩
  have hEq : (fun z => qᵢ u₁ z / qᵢ u₂ z) =ᵐ[μ] q := by
    filter_upwards [hLower] with z hz
    have hψ : ψ z.2 ≠ 0 := by
      intro h
      change b ≤ u₂ z / ψ z.2 at hz
      rw [h, div_zero] at hz
      exact hb.not_ge hz
    change (u₁ z / ψ z.2) / (u₂ z / ψ z.2) = u₁ z / u₂ z
    rw [div_div_div_cancel_right₀ hψ]
  obtain ⟨hInt, hBound, hOsc⟩ :=
    integral_abs_div_sub_average_le μ (qᵢ u₁) (qᵢ u₂) hA hb hu₁ hu₂ hHeight hLower
  refine ⟨hInt.congr hEq, ?_, ?_⟩
  · filter_upwards [hBound, hEq] with _ hB hE
    rwa [← hE]
  · let w (z : SpaceTime d) := qᵢ u₁ z / qᵢ u₂ z
    have hAvg : (⨍ z, w z ∂μ) = ⨍ z, q z ∂μ := average_congr hEq
    have hIntegral : (∫ z, |w z - (⨍ y, w y ∂μ)| ∂μ) =
        ∫ z, |q z - (⨍ y, q y ∂μ)| ∂μ := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      change w z = q z at hz
      rw [hz, hAvg]
    exact hIntegral.symm.trans_le hOsc

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
