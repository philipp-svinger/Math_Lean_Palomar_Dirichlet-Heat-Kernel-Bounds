/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! A finite global mixed `L∞ₜL²ₓ` norm controls the actual ordinary tail
in temporal `L∞`, by the existing weighted-tail and separated-exterior bounds. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The temporal essential supremum of the actual ordinary tail is bounded
by the global mixed `L∞ₜL²ₓ` norm. The positive constant is fixed before the
time set and function; no global measurability or all-time slice assumption
is required. -/
theorem ordinaryTailTimeNorm_top_le_global_mixed_top_two
    {d : ℕ} (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (x₀ : Space d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
        AEStronglyMeasurable u
          (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) →
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u < ∞ →
        tailTimeNorm (⊤ : ℝ≥0∞) I s r x₀ u ≤
          ENNReal.ofReal C *
            mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u := by
  obtain ⟨Cweight, hCweight, hweighted⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Variational.weightedTailNorm_le_of_memLp_two
      hd hs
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
  have hRadial : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  let C : ℝ := r ^ (2 * s) * Csep * Cweight
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro I u hu hnormFinite
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let huAE : AEMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) := hu.aemeasurable
  let uModel : SpaceTime d → ℝ := huAE.mk u
  have huModelMeas : Measurable uModel := huAE.measurable_mk
  have huModelEq : u =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))]
      uModel := huAE.ae_eq_mk
  have hmodelNorm :
      mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) uModel =
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u :=
    (mixedLpNorm_congr_ae ∞ 2 I Set.univ huModelEq).symm
  let g : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => uModel (t, x)) 2 (volume : Measure (Space d))
  have hgMeas : Measurable g := by
    dsimp [g]
    simpa only [Measure.restrict_univ] using
      measurable_spatial_eLpNorm_two Set.univ uModel huModelMeas
  have hgStrong : AEStronglyMeasurable g μI :=
    hgMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hess : eLpNormEssSup g μI =
      mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u := by
    rw [← eLpNorm_exponent_top hgStrong]
    simpa only [g, mixedLpNorm, μI, Measure.restrict_univ] using hmodelNorm
  have hgBound : ∀ᵐ t ∂μI,
      g t ≤ mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μI)] with t ht
    simpa only [eNorm_eq_self, hess] using ht
  have hgMem : ∀ᵐ t ∂μI,
      MemLp (fun x => uModel (t, x)) 2 (volume : Measure (Space d)) := by
    filter_upwards [hgBound] with t ht
    exact (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (lt_of_le_of_lt ht hnormFinite)
  have htailSpatial (v : Space d → ℝ)
      (hv : MemLp v 2 (volume : Measure (Space d))) (t : ℝ) :
      tail s r x₀ (fun z => v z.2) t ≤
        ENNReal.ofReal C * eLpNorm v 2 (volume : Measure (Space d)) := by
    have hrad := hsepTail v x₀ (by simp)
    have hnormRev :
        (fun y => ENNReal.ofReal
          (|v y| / ‖x₀ - y‖ ^ ((d : ℝ) + 2 * s))) =
        (fun y => ENNReal.ofReal
          (|v y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      funext y
      rw [norm_sub_rev]
    rw [hnormRev] at hrad
    rw [tail]
    calc
      _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
          (ENNReal.ofReal Csep * weightedTailNorm s v) :=
        mul_le_mul_of_nonneg_left hrad bot_le
      _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
          (ENNReal.ofReal Csep *
            (ENNReal.ofReal Cweight * eLpNorm v 2 volume)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hweighted v hv) bot_le) bot_le
      _ = ENNReal.ofReal C * eLpNorm v 2 volume := by
        calc
          _ = (ENNReal.ofReal (r ^ (2 * s)) * ENNReal.ofReal Csep *
              ENNReal.ofReal Cweight) * eLpNorm v 2 volume := by ac_rfl
          _ = ENNReal.ofReal C * eLpNorm v 2 volume := by
            dsimp [C]
            rw [← ENNReal.ofReal_mul hRadial.le,
              ← ENNReal.ofReal_mul (mul_nonneg hRadial.le hCsep.le)]
  have huSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huModelEq
  have huSliceEq : ∀ᵐ t ∂μI,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x)) := by
    filter_upwards [huSlices] with t ht
    change ∀ᵐ x ∂volume, u (t, x) = uModel (t, x)
    simpa only [Measure.restrict_univ] using ht
  have htailBound : ∀ᵐ t ∂μI,
      tail s r x₀ u t ≤
        ENNReal.ofReal C * mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u := by
    filter_upwards [huSliceEq, hgMem, hgBound] with t hslice hmem hnorm
    calc
      tail s r x₀ u t = tail s r x₀ uModel t :=
        tail_congr_ae s r x₀ t hslice
      _ ≤ ENNReal.ofReal C *
          eLpNorm (fun x => uModel (t, x)) 2 (volume : Measure (Space d)) :=
        htailSpatial (fun x => uModel (t, x)) hmem t
      _ ≤ ENNReal.ofReal C *
          mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) u :=
        mul_le_mul_of_nonneg_left hnorm bot_le
  have htailModelMeas : AEMeasurable
      (fun t => tail s r x₀ uModel t) (volume : Measure ℝ) :=
    aemeasurable_tail_time s r x₀ huModelMeas.aemeasurable
  have htailEq :
      (fun t => tail s r x₀ u t) =ᵐ[μI]
        (fun t => tail s r x₀ uModel t) := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s r x₀ t ht
  have htailMeas : AEMeasurable
      (fun t => tail s r x₀ u t) μI :=
    (htailModelMeas.mono_measure Measure.restrict_le_self).congr htailEq.symm
  change eLpNorm (fun t => tail s r x₀ u t) ⊤ μI ≤ _
  rw [eLpNorm_exponent_top htailMeas.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [htailBound] with t ht
  simpa only [eNorm_eq_self] using ht

end MathLeanDirichletHeatKernelBounds.Internal.Interior
