/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Merely L² time coefficients preserve separated exterior-lift admissibility.
The interior restriction is zero at every time, regardless of time discontinuities. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

/-- Multiply an actual zero-interior interaction lift by an L² time coefficient.
Only the interior restriction has a continuous trace; the exterior coefficient
may be discontinuous. Integrated interaction energy uses its L² norm, and the
weighted tail uses the L¹ consequence on the finite interval. -/
theorem interactionLift_time_smul_zero_interior {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D)
    (g : InteractionLift d s D) (hgm : Measurable (g : Space d → ℝ))
    (hgzero : ∀ x ∈ D, g x = 0)
    (c : ℝ → ℝ) (hc : MemLp c 2 (volume.restrict (Ioo a b))) :
    let u : SpaceTime d → ℝ := fun z => c z.1 * g z.2
    AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
    MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
    (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ ∧
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ ∧
    (∀ t x, x ∈ D → u (t, x) = 0) ∧
    (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = 0) := by
  let u : SpaceTime d → ℝ := fun z => c z.1 * g z.2
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact hc.aestronglyMeasurable.comp_fst.mul hgm.aestronglyMeasurable.comp_snd
  have hu0 : ∀ t x, x ∈ D → u (t, x) = 0 := by
    intro t x hx
    simp only [u, hgzero x hx, mul_zero]
  have huAE : u =ᵐ[volume.restrict (Ioo a b ×ˢ D)] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD)] with z hz
    exact hu0 z.1 z.2 hz.2
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    (MemLp.zero' : MemLp (fun _ : SpaceTime d => (0 : ℝ)) 2
      (volume.restrict (Ioo a b ×ˢ D))).ae_eq huAE.symm
  have hc2 : (∫⁻ t in Ioo a b, ENNReal.ofReal (c t ^ 2)) < ∞ :=
    lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      hc.integrable_sq.aestronglyMeasurable
      (Eventually.of_forall fun t => sq_nonneg (c t))).2 hc.integrable_sq)
  have hc1 : Integrable (fun t => |c t|) (volume.restrict (Ioo a b)) := by
    simpa only [Real.norm_eq_abs] using (hc.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hc1N : (∫⁻ t in Ioo a b, ENNReal.ofReal |c t|) < ∞ :=
    lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      hc1.aestronglyMeasurable (Eventually.of_forall fun t => abs_nonneg (c t))).2 hc1)
  have huE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
    simp_rw [u, fractionalEnergy_smul]
    rw [lintegral_mul_const' _ _ g.localEnergy.2.2.ne]
    exact ENNReal.mul_lt_top hc2 g.localEnergy.2.2
  have hutail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < ∞ := by
    simp_rw [u, weightedTailNorm_smul]
    rw [lintegral_mul_const' _ _ g.tail.ne]
    exact ENNReal.mul_lt_top hc1N g.tail
  refine ⟨hum, huL2, huE, hutail, hu0, ?_⟩
  intro t
  have hz : (fun x => u (t, x)) =ᵐ[volume.restrict D] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hu0 t x hx
  have hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D) :=
    (MemLp.zero' : MemLp (fun _ : Space d => (0 : ℝ)) 2
      (volume.restrict D)).ae_eq hz.symm
  refine ⟨hm, ?_⟩
  apply Lp.ext
  exact hm.coeFn_toLp.trans (hz.trans (Lp.coeFn_zero _ _ _).symm)

/-- Actual separated indicator data with a merely L² time coefficient satisfy
all integrability assumptions of the exterior evolution construction. -/
theorem exteriorBall_timeLift {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs : 0 < s ∧ s < 1) (D B : Set (Space d))
    (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (c : ℝ → ℝ) (hc : MemLp c 2 (volume.restrict (Ioo a b))) :
    let u : SpaceTime d → ℝ := fun z => c z.1 * B.indicator (fun _ => 1) z.2
    AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
    MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
    (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ ∧
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ ∧
    (∀ t x, x ∈ D → u (t, x) = 0) ∧
    (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = 0) := by
  let g : InteractionLift d s D :=
    separatedIndicator_interactionLift hd hs D B hD hB hbD hbB δ hδ hsep
  have hgm : Measurable (g : Space d → ℝ) := by
    change Measurable (B.indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator hB
  have hgzero : ∀ x ∈ D, g x = 0 :=
    separatedIndicator_interactionLift_zero_on_D hd hs D B hD hB hbD hbB δ hδ hsep
  exact interactionLift_time_smul_zero_interior D hD g hgm hgzero c hc

/-- A coefficient between zero and one gives bounded exterior-barrier data. -/
theorem exteriorBall_timeLift_bounds {d : ℕ} (B : Set (Space d))
    (I : Set ℝ) (c : ℝ → ℝ) (hc : ∀ t ∈ I, 0 ≤ c t ∧ c t ≤ 1) :
    ∀ t ∈ I, ∀ x : Space d,
      0 ≤ c t * B.indicator (fun _ => (1 : ℝ)) x ∧
        c t * B.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  classical
  intro t ht x
  by_cases hx : x ∈ B
  · simpa only [Set.indicator_of_mem hx, mul_one] using hc t ht
  · simp only [Set.indicator_of_notMem hx, mul_zero, le_refl, zero_le_one, and_self]

/-- The interior trace of a time-dependent zero-interior lift is the continuous
zero path, with zero scalar distributional derivative. No time derivative of
the exterior coefficient is involved. -/
theorem zero_interior_trace_distribution {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) :
    ContinuousOn (fun _ : ℝ => (0 : Lp ℝ 2 (volume.restrict D))) (Icc a b) ∧
    ∀ (η : ℝ → ℝ) (v : HsZero d s D),
      -(∫ t in Ioo a b, deriv η t *
        ⟪(0 : Lp ℝ 2 (volume.restrict D)), HsZero.toL2Domain s D v⟫_ℝ) = 0 := by
  refine ⟨continuousOn_const, ?_⟩
  intro η v
  simp

end MathLeanDirichletHeatKernelBounds.Internal.Variational
