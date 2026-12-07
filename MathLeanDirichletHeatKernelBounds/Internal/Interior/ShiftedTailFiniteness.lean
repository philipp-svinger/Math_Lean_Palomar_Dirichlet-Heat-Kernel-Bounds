/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite temporal tail norms are stable under constant shifts. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

/-- Subtracting any real constant preserves finiteness of an extended temporal
tail `Lᵖ` norm for every `1 ≤ p`, including `p = ∞`. The measurable
representative is chosen only for the proof; the conclusion is transferred
back to the supplied representative by almost-everywhere slice equality. -/
theorem tailTimeNorm_sub_const_lt_top {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (_hImeas : MeasurableSet I)
    (hIfinite : (volume : Measure ℝ) I < ∞)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : tailTimeNorm p I s R x₀ u < ∞) (c : ℝ) :
    tailTimeNorm p I s R x₀ (fun z => u z - c) < ∞ := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μCyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))
  let : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr hIfinite.ne
  have hUae : AEMeasurable u μCyl := hu.aemeasurable
  let U : SpaceTime d → ℝ := hUae.mk u
  have hU : Measurable U := hUae.measurable_mk
  have hSlices : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume]
        (fun y : Space d => U (t, y)) := by
    simpa only [μI, Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := Set.univ) hUae.ae_eq_mk)
  let T : ℝ → ℝ≥0∞ := fun t => tail s R x₀ U t
  let S : ℝ → ℝ≥0∞ := fun t => tail s R x₀ (fun z => U z - c) t
  let C : ℝ → ℝ≥0∞ := fun t => tail s R x₀ (fun _ : SpaceTime d => -c) t
  have hOriginalAE :
      (fun t => tail s R x₀ u t) =ᵐ[μI] T := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s R x₀ t ht
  have hShiftAE :
      (fun t => tail s R x₀ (fun z => u z - c) t) =ᵐ[μI] S := by
    filter_upwards [hSlices] with t ht
    have hslice : (fun y : Space d => u (t, y) - c) =ᵐ[volume]
        (fun y : Space d => U (t, y) - c) := by
      filter_upwards [ht] with y hy
      rw [hy]
    exact tail_congr_ae s R x₀ t hslice
  have hOriginalNorm : tailTimeNorm p I s R x₀ u = eLpNorm T p μI := by
    change eLpNorm (fun t => tail s R x₀ u t) p μI = eLpNorm T p μI
    exact eLpNorm_congr_ae hOriginalAE
  have hShiftNorm :
      tailTimeNorm p I s R x₀ (fun z => u z - c) = eLpNorm S p μI := by
    change eLpNorm (fun t => tail s R x₀ (fun z => u z - c) t)
      p μI = eLpNorm S p μI
    exact eLpNorm_congr_ae hShiftAE
  have hTfinite : eLpNorm T p μI < ∞ := by
    rw [← hOriginalNorm]
    exact hTail
  have hC0finite : C 0 < ∞ := by
    change tail s R x₀ (fun _ : SpaceTime d => -c) 0 < ∞
    rw [tail_const_eq hd hs R hR x₀ (-c) 0]
    exact ENNReal.ofReal_lt_top
  have hCeq : ∀ t : ℝ, C t = C 0 := by
    intro t
    rfl
  have hCae : (fun _ : ℝ => C 0) =ᵐ[μI] C := by
    filter_upwards [] with t
    exact (hCeq t).symm
  have hCmem : MemLp C p μI :=
    (memLp_const_eNorm (c := C 0) hC0finite.ne).ae_eq hCae
  have hUsub : Measurable (fun z : SpaceTime d => U z - c) :=
    hU.sub measurable_const
  have hSstrong : AEStronglyMeasurable S μI :=
    ((measurable_tail_time s R x₀ hUsub).aestronglyMeasurable).restrict
  have htriangle (t : ℝ) : S t ≤ T t + C t := by
    change tail s R x₀ (fun z => U z - c) t ≤
      tail s R x₀ U t + tail s R x₀ (fun _ : SpaceTime d => -c) t
    simpa only [sub_eq_add_neg] using
      (tail_add_le_ae s R x₀ (u := U)
        (v := fun _ : SpaceTime d => -c) t
        ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable)
        aemeasurable_const)
  have hmonotone : eLpNorm S p μI ≤ eLpNorm (fun t => T t + C t) p μI := by
    apply eLpNorm_mono_eNorm hSstrong
    intro t
    simpa only [eNorm_eq_self] using htriangle t
  have hsumFinite : eLpNorm (fun t => T t + C t) p μI < ∞ := by
    calc
      _ ≤ eLpNorm T p μI + eLpNorm C p μI := eLpNorm_add_le hp
      _ < ∞ := ENNReal.add_lt_top.mpr
        ⟨hTfinite, hCmem.eLpNorm_lt_top⟩
  rw [hShiftNorm]
  exact lt_of_le_of_lt hmonotone hsumFinite

/-- The opposite constant shift has the same temporal tail norm, by the
absolute-value scaling identity for tails. -/
theorem tailTimeNorm_const_sub_lt_top {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (_hImeas : MeasurableSet I)
    (hIfinite : (volume : Measure ℝ) I < ∞)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : tailTimeNorm p I s R x₀ u < ∞) (c : ℝ) :
    tailTimeNorm p I s R x₀ (fun z => c - u z) < ∞ := by
  have hsub := tailTimeNorm_sub_const_lt_top hd hs p hp I _hImeas hIfinite
    x₀ hR u hu hTail c
  have hneg (t : ℝ) :
      tail s R x₀ (fun z => c - u z) t =
        tail s R x₀ (fun z => u z - c) t := by
    have hfun : (fun z : SpaceTime d => c - u z) =
        (fun z => (-1 : ℝ) * (u z - c)) := by
      funext z
      ring
    rw [hfun, tail_smul]
    norm_num
  have hAE :
      (fun t => tail s R x₀ (fun z => c - u z) t) =ᵐ[volume.restrict I]
        (fun t => tail s R x₀ (fun z => u z - c) t) :=
    Filter.Eventually.of_forall hneg
  have hnorm :
      tailTimeNorm p I s R x₀ (fun z => c - u z) =
        tailTimeNorm p I s R x₀ (fun z => u z - c) := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae hAE
  rw [hnorm]
  exact hsub

end MathLeanDirichletHeatKernelBounds.Internal
