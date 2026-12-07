/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeTailQuantitativeRadius
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.Ring

/-! The one-step level-shift estimate for the negative tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- On a slice where the lower level is an almost-everywhere lower bound, the
negative tail at a higher level is controlled by the lower-level tail and the
exact constant tail. No finiteness assumption is made on either tail. -/
theorem negativePart_tail_level_shift
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t a b : ℝ)
    (hsliceMeas : AEMeasurable (fun y : Space d => u (t, y)) volume)
    (hLower : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R),
      a ≤ u (t, y))
    (hab : a ≤ b) :
    tail s r x₀ (fun z => negativePart (u z - b)) t ≤
      ENNReal.ofReal ((r / R) ^ (2 * s)) *
          tail s R x₀ (fun z => negativePart (u z - a)) t +
        ENNReal.ofReal
          ((b - a) * ((d : ℝ) * (volume : Measure (Space d)).real
            (ball (0 : Space d) 1) / (2 * s))) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hNa : AEMeasurable
      (fun y : Space d => negativePart (u (t, y) - a)) volume :=
    (hsliceMeas.sub aemeasurable_const).neg.max aemeasurable_const
  have hLevel (z : SpaceTime d) :
      negativePart (u z - b) ≤ negativePart (u z - a) + (b - a) := by
    change max (-(u z - b)) 0 ≤ max (-(u z - a)) 0 + (b - a)
    have hshift : -(u z - b) = -(u z - a) + (b - a) := by ring
    rw [hshift]
    apply max_le
    · exact add_le_add (le_max_left (-(u z - a)) 0) le_rfl
    · exact add_nonneg (le_max_right (-(u z - a)) 0) hba
  have hTailMono :
      tail s r x₀ (fun z => negativePart (u z - b)) t ≤
        tail s r x₀ (fun z => negativePart (u z - a) + (b - a)) t := by
    have hpoint (y : Space d) :
        ENNReal.ofReal
            (|negativePart (u (t, y) - b)| /
              ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
          ENNReal.ofReal
            (|negativePart (u (t, y) - a) + (b - a)| /
              ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
      have hnb : 0 ≤ negativePart (u (t, y) - b) := le_max_right _ _
      have hna : 0 ≤ negativePart (u (t, y) - a) := le_max_right _ _
      have hden : 0 ≤ ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_nonneg (norm_nonneg _) _
      rw [abs_of_nonneg hnb,
        abs_of_nonneg (add_nonneg hna hba)]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hLevel (t, y)) hden)
    unfold tail
    exact mul_le_mul_of_nonneg_left (lintegral_mono hpoint) bot_le
  have hRadius :
      tail s r x₀ (fun z => negativePart (u z - a)) t =
        ENNReal.ofReal ((r / R) ^ (2 * s)) *
          tail s R x₀ (fun z => negativePart (u z - a)) t :=
    negativePart_tail_radius_eq_of_ae_nonneg_on_ball
      s r R hr hrR x₀ (fun z => u z - a) t
      (hLower.mono fun y hy => sub_nonneg.mpr hy)
  have hAdd := tail_add_le_ae s r x₀
    (u := fun z => negativePart (u z - a))
    (v := fun _ : SpaceTime d => b - a) t hNa aemeasurable_const
  have hConst := tail_const_eq hd hs r hr x₀ (b - a) t
  calc
    tail s r x₀ (fun z => negativePart (u z - b)) t ≤
        tail s r x₀ (fun z => negativePart (u z - a) + (b - a)) t := hTailMono
    _ ≤ tail s r x₀ (fun z => negativePart (u z - a)) t +
          tail s r x₀ (fun _ : SpaceTime d => b - a) t := hAdd
    _ = ENNReal.ofReal ((r / R) ^ (2 * s)) *
          tail s R x₀ (fun z => negativePart (u z - a)) t +
        ENNReal.ofReal
          ((b - a) * ((d : ℝ) * (volume : Measure (Space d)).real
            (ball (0 : Space d) 1) / (2 * s))) := by
      rw [hRadius, hConst, abs_of_nonneg hba]

/-- The level-shift estimate holds for almost every time in an arbitrary
restricted time set, using only strong measurability on that cylinder and the
stated almost-everywhere lower bound. -/
theorem negativePart_tail_level_shift_ae_time
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (x₀ : Space d) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (a b : ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hLower : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x₀ R), a ≤ u z)
    (hab : a ≤ b) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s r x₀ (fun z => negativePart (u z - b)) t ≤
        ENNReal.ofReal ((r / R) ^ (2 * s)) *
            tail s R x₀ (fun z => negativePart (u z - a)) t +
          ENNReal.ofReal
            ((b - a) * ((d : ℝ) * (volume : Measure (Space d)).real
              (ball (0 : Space d) 1) / (2 * s))) := by
  let huAE : AEMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) := hu.aemeasurable
  let U : SpaceTime d → ℝ := huAE.mk u
  have hU : Measurable U := huAE.measurable_mk
  have hSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun y : Space d => u (t, y)) =ᵐ[volume]
        (fun y : Space d => U (t, y)) := by
    have h := ae_slices_of_ae_spacetime_restrict
      (I := I) (D := Set.univ) huAE.ae_eq_mk
    filter_upwards [h] with t ht
    simpa only [Filter.EventuallyEq, Measure.restrict_univ] using ht
  have hLowerSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := ball x₀ R) hLower
  filter_upwards [hSlices, hLowerSlices] with t hSlice hLowerSlice
  have hsliceMeas : AEMeasurable (fun y : Space d => u (t, y)) volume :=
    ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr
      hSlice.symm
  exact negativePart_tail_level_shift hd hs hr hrR x₀ u t a b
    hsliceMeas hLowerSlice hab

end MathLeanDirichletHeatKernelBounds.Internal.Interior
