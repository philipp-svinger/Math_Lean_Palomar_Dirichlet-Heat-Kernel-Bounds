/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.WeightedTailTimeLp
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Weighted temporal tail integrability supplies ordinary tails at every
positive radius and center. This permits local applications on translated balls. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Finite temporal weighted-tail `Lᵖ` gives finite ordinary-tail `Lᵖ` at any
positive radius and any center, without a finite-measure time-set assumption. -/
theorem tailTimeNorm_lt_top_of_weightedTailTimeLp
    {d : ℕ} (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (x₀ : Space d) (p : ℝ≥0∞) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (hweighted : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      ((volume : Measure ℝ).restrict I) < ∞) :
    tailTimeNorm p I s r x₀ u < ∞ := by
  have hsep : ∀ x ∈ ({x₀} : Set (Space d)),
      ∀ y ∈ (Metric.ball x₀ r)ᶜ, r ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
    subst x
    have hy' : r ≤ dist y x₀ := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using hy'
  obtain ⟨Csep, hCsep, hsepTail⟩ :=
    separated_exterior_tail_le hd s hs {x₀} (Metric.ball x₀ r)
      Bornology.isBounded_singleton Metric.isOpen_ball.measurableSet r hr hsep
  let c : ℝ≥0∞ := ENNReal.ofReal (r ^ (2 * s)) * ENNReal.ofReal Csep
  let μI : Measure ℝ := volume.restrict I
  let μcyl : Measure (SpaceTime d) := volume.restrict (I ×ˢ Set.univ)
  let huAE : AEMeasurable u μcyl := hu.aemeasurable
  let v : SpaceTime d → ℝ := huAE.mk u
  have hv : Measurable v := huAE.measurable_mk
  have hslices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huAE.ae_eq_mk
  have hslice : ∀ᵐ t ∂μI,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    filter_upwards [hslices] with t ht
    change ∀ᵐ x ∂volume, u (t, x) = v (t, x)
    simpa only [Measure.restrict_univ] using ht
  let W : ℝ → ℝ≥0∞ := fun t => weightedTailNorm s (fun x => v (t, x))
  let T : ℝ → ℝ≥0∞ := fun t => tail s r x₀ v t
  have hWeq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[μI] W := by
    filter_upwards [hslice] with t ht
    exact weightedTailNorm_congr_ae s ht
  have hWfinite : eLpNorm W p μI < ∞ := by
    rw [← eLpNorm_congr_ae hWeq]
    exact hweighted
  have hWstrong : AEStronglyMeasurable W μI :=
    ((measurable_weightedTailNorm_time s hv).aestronglyMeasurable).restrict
  have hTstrong : AEStronglyMeasurable T μI :=
    ((measurable_tail_time s r x₀ hv).aestronglyMeasurable).restrict
  have hpoint (t : ℝ) : T t ≤ c * W t := by
    have hbound := hsepTail (fun x => v (t, x)) x₀ (by simp)
    have hrev :
        (fun y => ENNReal.ofReal (|v (t, y)| / ‖x₀ - y‖ ^ ((d : ℝ) + 2 * s))) =
        (fun y => ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      funext y
      rw [norm_sub_rev]
    rw [hrev] at hbound
    calc
      T t ≤ ENNReal.ofReal (r ^ (2 * s)) * (ENNReal.ofReal Csep * W t) :=
        mul_le_mul_of_nonneg_left hbound bot_le
      _ = c * W t := by dsimp [c]; ac_rfl
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hscale : eLpNorm (fun t => c * W t) p μI < ∞ := by
    rw [eLpNorm_ennreal_const_mul μI p c hc W hWstrong]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hWfinite
  have hTfinite : eLpNorm T p μI < ∞ :=
    (eLpNorm_mono_eNorm_ae hTstrong (ae_of_all _ (fun t => by
      simpa only [eNorm_eq_self] using hpoint t))).trans_lt hscale
  have hTeq : (fun t => tail s r x₀ u t) =ᵐ[μI] T := by
    filter_upwards [hslice] with t ht
    exact tail_congr_ae s r x₀ t ht
  exact (eLpNorm_congr_ae hTeq).trans_lt hTfinite

end MathLeanDirichletHeatKernelBounds.Internal.Interior
