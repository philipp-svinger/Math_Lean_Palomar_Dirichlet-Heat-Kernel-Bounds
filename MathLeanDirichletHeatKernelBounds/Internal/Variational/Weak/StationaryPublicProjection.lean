/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarProductRule
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedBoundedAmbientEnergy
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Extracting the stationary spatial data from the public parabolic equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A parabolic weak equation for a time-independent function and kernel
implies the stationary equation on all spatial zero-exterior energy tests.
A compact time bump of positive integral cancels the time derivative. -/
theorem stationary_energyForm_eq_zero_of_isWeakSolution
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hab : a < b)
    (K₀ : Space d → Space d → ℝ≥0∞) (v : Space d → ℝ)
    (hv : IsWeakSolution s (fun _ => K₀) (Ioo a b) D (fun z => v z.2) (fun _ => 0))
    (p : HsZero d s D) :
    energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  let c := (a + b) / 2
  let ψ : ContDiffBump c := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let η : ℝ → ℝ := ψ
  have hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η := ψ.contDiff
  have hcompact : HasCompactSupport η := ψ.hasCompactSupport
  have hSupport : tsupport η ⊆ Ioo a b := by
    change tsupport (ψ : ℝ → ℝ) ⊆ _
    rw [ψ.tsupport_eq]
    intro x hx
    have hDist := mem_closedBall.mp hx
    change dist x c ≤ (b - a) / 4 at hDist
    rw [Real.dist_eq] at hDist
    obtain ⟨hl, hu⟩ := abs_le.mp hDist
    dsimp only [c] at hl hu
    exact ⟨by linarith, by linarith⟩
  have hηPos : 0 < ∫ t in Ioo a b, η t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => image_eq_zero_of_notMem_tsupport (fun ht' => ht (hSupport ht')))]
    apply integral_pos_of_integrable_nonneg_ne_zero hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hcompact)
      (fun _ => ψ.nonneg) (x := c)
    exact ne_of_gt (by rw [show η c = 1 from ψ.one_of_mem_closedBall
      (mem_closedBall_self ψ.rIn_pos.le)]; exact one_pos)
  have he := publicWeak_tensor_identity hv p η hη hcompact hSupport
  let m := ∫ x in D, v x * energyTestRep p x
  have hTime :=
    finite_interval_scalar_product_rule hab (fun _ => m) (fun _ => 0) η
      (fun t _ => hasDerivAt_const t m) continuousOn_const hη hcompact hSupport
  simp only [mul_zero, integral_zero] at hTime
  change -(∫ t in Ioo a b, deriv η t * m) +
    (∫ t in Ioo a b, η t * energyForm (fun _ : ℝ => K₀) 0 v (energyTestRep p)) =
      ∫ t in Ioo a b, η t * ∫ x in D, 0 * energyTestRep p x at he
  rw [hTime, zero_add, integral_mul_const] at he
  simp only [zero_mul, integral_zero, mul_zero] at he
  have hp : energyForm (fun _ : ℝ => K₀) 0 v (energyTestRep p) = 0 :=
    (mul_eq_zero.mp he).resolve_left hηPos.ne'
  have hrep := (energyTestRep_spec hv.2.1.measurableSet p).1
  exact (energyForm_congr_ae (fun _ : ℝ => K₀) 0 EventuallyEq.rfl hrep).symm.trans hp

private theorem stationaryProjection_lt_top_of_const_lintegral
    {a b : ℝ} (hab : a < b) {q : ℝ≥0∞}
    (hq : (∫⁻ _ in Ioo a b, q) < ∞) : q < ∞ := by
  have hμ : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [lintegral_const, Measure.restrict_apply_univ] at hq
  by_contra! hn
  rw [top_unique hn, ENNReal.top_mul hμ] at hq
  exact (lt_irrefl _) hq

/-- The stationary public weak equations on centered caps supply local
energy on every centered ball, a finite weighted tail and the actual weak
equation. The regional energy across the plane follows from the given zero
values on the entire complementary half-space. -/
theorem stationary_halfspace_natural_data_of_isWeakSolution
    {d : ℕ} {s a b : ℝ} (hab : a < b) (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (ν : Space d) (v : Space d → ℝ)
    (hv : Continuous v) (hZero : ∀ x, inner ℝ x ν ≤ 0 → v x = 0)
    (hWeak : ∀ R : ℝ, 0 < R → IsWeakSolution s (fun _ => K₀) (Ioo a b)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) (fun z => v z.2) (fun _ => 0)) :
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      weightedTailNorm s v < ∞ ∧
      ∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  have hTail := stationaryProjection_lt_top_of_const_lintegral hab (q := weightedTailNorm s v)
    (hWeak 1 one_pos).2.2.2.2.2.2.2.2.1
  refine ⟨?_, hTail, fun R hR => stationary_energyForm_eq_zero_of_isWeakSolution
    hab K₀ v (hWeak R hR)⟩
  intro R hR
  let N := ball (0 : Space d) R
  let D := {x : Space d | 0 < inner ℝ x ν} ∩ N
  have hW : IsWeakSolution s (fun _ => K₀) (Ioo a b) D (fun z => v z.2) (fun _ => 0) :=
    hWeak R hR
  obtain ⟨U, hU, hDU, hE⟩ := hW.2.2.2.2.2.2.2.1
  have hFinite :=
    stationaryProjection_lt_top_of_const_lintegral hab (q := fractionalEnergy s D U v) hE
  have hZ : v =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0 := by
    have hN : MeasurableSet N := measurableSet_ball
    filter_upwards [ae_restrict_mem (hN.diff hW.2.1.measurableSet)] with x hx
    exact hZero x (le_of_not_gt fun hp => hx.2 ⟨hp, hx.1⟩)
  obtain ⟨xm, _, hMax⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ (continuous_abs.comp hv).continuousOn
  have hBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict N, |v x| ≤ |v xm| := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet N)] with x hx
    exact hMax (ball_subset_closedBall hx)
  obtain ⟨C, hC, hEnergy⟩ := fractionalEnergy_interaction_ball_le_of_buffered_bounded
    hs D U hW.2.1.measurableSet inter_subset_right hU hDU (|v xm|)
  have hEnergyN := (hEnergy v hBound).trans_lt (ENNReal.add_lt_top.mpr ⟨hFinite, hC⟩)
  have hRegional := fractionalEnergy_localZero_regional_le_interaction s D N N
    hW.2.1.measurableSet measurableSet_ball (Subset.rfl) v hZ
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ⟨hv.measurable.aemeasurable.restrict,
    MemLp.of_bound hv.measurable.aestronglyMeasurable _ hBound, hRegional.trans_lt hEnergyN⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
