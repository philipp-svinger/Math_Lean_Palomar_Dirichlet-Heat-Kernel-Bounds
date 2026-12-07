/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact continuous spatial sections give the actual continuous L² trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A continuous representative on a compact time-space rectangle gives
a continuous domain-L² path, with the true section at each closed time. -/
theorem compact_spatial_continuous_l2_trace_exists
    {d : ℕ} {a b : ℝ} {D E : Set (Space d)}
    (hD : MeasurableSet D) (hE : IsCompact E) (hDE : D ⊆ E)
    (U : SpaceTime d → ℝ) (hU : ContinuousOn U (Icc a b ×ˢ E)) :
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn H (Icc a b) ∧
      ∀ t ∈ Icc a b, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => U (t, x) := by
  classical
  let μ : Measure (Space d) := volume.restrict D
  let T := Icc a b
  have hfin : μ univ < ∞ := by
    rw [show μ = volume.restrict D from rfl, Measure.restrict_apply_univ]
    exact (hE.isBounded.subset hDE).measure_lt_top
  let : IsFiniteMeasure μ := ⟨hfin⟩
  have hC : IsCompact (T ×ˢ E) := isCompact_Icc.prod hE
  obtain ⟨M, hM⟩ := hC.bddAbove_image hU.norm
  have hMem (t : ℝ) (ht : t ∈ T) : MemLp (fun x => U (t, x)) 2 μ := by
    have hSec : ContinuousOn (fun x => U (t, x)) D :=
      hU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx => ⟨ht, hDE hx⟩
    apply MemLp.of_bound (hSec.aemeasurable hD).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hM ⟨(t, x), ⟨ht, hDE hx⟩, rfl⟩
  let H (t : ℝ) : Lp ℝ 2 μ := if ht : t ∈ T then (hMem t ht).toLp (fun x => U (t, x)) else 0
  have hRep (t : ℝ) (ht : t ∈ T) : (H t : Space d → ℝ) =ᵐ[μ] fun x => U (t, x) := by
    simpa only [H, dite_eq_left ht] using (hMem t ht).coeFn_toLp
  let V : ℝ≥0∞ := μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hV : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne
  have hNorm (t t' : ℝ) (ht : t ∈ T) (ht' : t' ∈ T) {K : ℝ} (hK : 0 ≤ K)
      (hDiff : ∀ x ∈ D, ‖U (t', x) - U (t, x)‖ ≤ K) :
      ‖H t' - H t‖ ≤ V.toReal * K := by
    have hClass : (H t' - H t : Lp ℝ 2 μ) =ᵐ[μ] (fun x => U (t', x) - U (t, x)) := by
      filter_upwards [Lp.coeFn_sub (H t') (H t), hRep t' ht', hRep t ht] with x hx hy hz
      simpa only [Pi.sub_apply, hy, hz] using hx
    have hMemDiff := (hMem t' ht').sub (hMem t ht)
    have hPoint : ∀ᵐ x ∂μ, ‖U (t', x) - U (t, x)‖ ≤ K := by
      filter_upwards [ae_restrict_mem hD] with x hx
      exact hDiff x hx
    have hENN := eLpNorm_le_of_ae_bound (p := 2) hMemDiff.aestronglyMeasurable hPoint
    rw [Lp.norm_def, eLpNorm_congr_ae hClass]
    have hFin : V * ENNReal.ofReal K ≠ ∞ := ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono hFin hENN).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])
  refine ⟨H, ?_, hRep⟩
  apply Metric.continuousOn_iff.mpr
  intro t ht ε hε
  let K := ε / (V.toReal + 1)
  have hDen : 0 < V.toReal + 1 := by positivity
  have hK : 0 < K := div_pos hε hDen
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hU) K hK
  refine ⟨δ, hδ, fun t' ht' hDist => ?_⟩
  have hDiff (x : Space d) (hx : x ∈ D) : ‖U (t', x) - U (t, x)‖ ≤ K := by
    have hd : dist (t', x) (t, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hDist
    have hdu : dist (U (t', x)) (U (t, x)) < K :=
      hδU (t', x) ⟨ht', hDE hx⟩ (t, x) ⟨ht, hDE hx⟩ hd
    simpa only [dist_eq_norm] using hdu.le
  rw [dist_eq_norm]
  refine (hNorm t t' ht ht' hK.le hDiff).trans_lt ?_
  change V.toReal * (ε / (V.toReal + 1)) < ε
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hDen).2 (by linarith only [hε])

end MathLeanDirichletHeatKernelBounds.Internal

end
