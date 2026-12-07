/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalRepresentation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pointwise identification of continuous forward densities on arbitrary
physical intervals, using only compactly supported indicator loads. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped Topology

/-- Two jointly continuous forward densities which represent the unique weak
evolution for every signed L2 load agree pointwise in the interior of every
physical interval. No global L2 assumption is made on either density row:
compact-set indicators are admissible loads, and local continuity identifies
the rows from their integrals over compact sets. -/
theorem dirichlet_all_interval_forward_density_unique
    {d : ℕ} {s : ℝ} {K : Kernel d} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {p q : ℝ → ℝ → Space d → Space d → ℝ}
    (hpCont : ∀ (a b : ℝ), a < b →
      ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
        (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hqCont : ∀ (a b : ℝ), a < b →
      ContinuousOn (fun z : ℝ × Space d × Space d => q a z.1 z.2.1 z.2.2)
        (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hpForward : ∀ (a b : ℝ) (_hab : a < b)
      (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω)),
        dirichlet_evolution_solution s K Ω a b f
          (fun z => ∫ y in Ω, p a z.1 z.2 y * f y))
    (hqForward : ∀ (a b : ℝ) (_hab : a < b)
      (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω)),
        dirichlet_evolution_solution s K Ω a b f
          (fun z => ∫ y in Ω, q a z.1 z.2 y * f y)) :
    ∀ (a b : ℝ), a < b → ∀ (t : ℝ), t ∈ Ioo a b →
      ∀ (x : Space d), x ∈ Ω → ∀ (y : Space d), y ∈ Ω →
        p a t x y = q a t x y := by
  intro a b hab t ht x hx y hy
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  have hLoadValues (f : H) :
      (∫ w in Ω, p a t x w * f w) = ∫ w in Ω, q a t x w * f w := by
    let uP : SpaceTime d → ℝ := fun z => ∫ w in Ω, p a z.1 z.2 w * f w
    let uQ : SpaceTime d → ℝ := fun z => ∫ w in Ω, q a z.1 z.2 w * f w
    obtain ⟨_, _, hPContinuous, _, hPUnique⟩ := hpForward a b hab f
    obtain ⟨hQWeak, hQZero, hQContinuous, hQTrace, _⟩ := hqForward a b hab f
    have hQZeroAE : uQ =ᵐ[volume.restrict (Ioo a b ×ˢ Ωᶜ)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)] with z hz
      exact hQZero z.1 hz.1 z.2 hz.2
    have hQTraceCompact : ∀ D : Set (Space d), IsCompact D → D ⊆ Ω →
        Tendsto (fun t => eLpNorm (fun w => uQ (t, w) - f w) 2 (volume.restrict D))
          (𝓝[>] a) (𝓝 0) :=
      fun D _ hD => hQTrace D hD
    have hSpaceTimeEq : uQ =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] uP :=
      hPUnique uQ hQWeak hQZeroAE hQTraceCompact
    have hSub : Ioo a b ×ˢ Ω ⊆ Ioo a b ×ˢ (univ : Set (Space d)) :=
      fun _ hz => ⟨hz.1, mem_univ _⟩
    have hEqOn : uQ =ᵐ[volume.restrict (Ioo a b ×ˢ Ω)] uP :=
      hSpaceTimeEq.filter_mono (ae_mono (Measure.restrict_mono_set _ hSub))
    have hPoint := Measure.eqOn_open_of_ae_eq hEqOn (isOpen_Ioo.prod hΩ)
      hQContinuous hPContinuous
    simpa only [uP, uQ] using (hPoint (show (t, x) ∈ _ from ⟨ht, hx⟩)).symm
  have hpRowCont : ContinuousOn (fun w : Space d => p a t x w) Ω :=
    (hpCont a b hab).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hw => ⟨ht, hx, hw⟩)
  have hqRowCont : ContinuousOn (fun w : Space d => q a t x w) Ω :=
    (hqCont a b hab).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hw => ⟨ht, hx, hw⟩)
  have hCompactIntegrals :
      ∀ (C : Set (Space d)), IsCompact C → C ⊆ Ω →
        (∫ w in C, p a t x w ∂volume) = ∫ w in C, q a t x w ∂volume := by
    intro C hC hCΩ
    let g : Space d → ℝ := C.indicator (fun _ => 1)
    have hCmeas : MeasurableSet C := hC.measurableSet
    have hμC : μ C = volume C := by
      dsimp [μ]
      rw [Measure.restrict_apply hCmeas, inter_eq_left.mpr hCΩ]
    have hg : MemLp g 2 μ := by
      refine memLp_indicator_const 2 hCmeas.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
      rw [hμC]
      exact hC.measure_ne_top
    let f : H := MemLp.toLp g hg
    have hpTest :
        (∫ w in Ω, p a t x w * f w) = ∫ w in C, p a t x w ∂volume := by
      calc
        (∫ w in Ω, p a t x w * f w) =
            ∫ w, C.indicator (fun w => p a t x w) w ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg.coeFn_toLp] with w hw
          by_cases hwC : w ∈ C
          · simpa [g, hwC] using
              congrArg (fun r : ℝ => p a t x w * r) hw
          · simpa [g, hwC] using
              congrArg (fun r : ℝ => p a t x w * r) hw
        _ = ∫ w in C, p a t x w ∂μ := integral_indicator hCmeas
        _ = ∫ w in C, p a t x w ∂volume := by
          rw [show μ.restrict C = (volume : Measure (Space d)).restrict C by
            dsimp [μ]
            exact Measure.restrict_restrict_of_subset hCΩ]
    have hqTest :
        (∫ w in Ω, q a t x w * f w) = ∫ w in C, q a t x w ∂volume := by
      calc
        (∫ w in Ω, q a t x w * f w) =
            ∫ w, C.indicator (fun w => q a t x w) w ∂μ := by
          apply integral_congr_ae
          filter_upwards [hg.coeFn_toLp] with w hw
          by_cases hwC : w ∈ C
          · simpa [g, hwC] using
              congrArg (fun r : ℝ => q a t x w * r) hw
          · simpa [g, hwC] using
              congrArg (fun r : ℝ => q a t x w * r) hw
        _ = ∫ w in C, q a t x w ∂μ := integral_indicator hCmeas
        _ = ∫ w in C, q a t x w ∂volume := by
          rw [show μ.restrict C = (volume : Measure (Space d)).restrict C by
            dsimp [μ]
            exact Measure.restrict_restrict_of_subset hCΩ]
    calc
      (∫ w in C, p a t x w ∂volume) = ∫ w in Ω, p a t x w * f w := hpTest.symm
      _ = ∫ w in Ω, q a t x w * f w := hLoadValues f
      _ = ∫ w in C, q a t x w ∂volume := hqTest
  have hNoStrict
      (f g : Space d → ℝ)
      (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
      (hInt : ∀ C : Set (Space d), IsCompact C → C ⊆ Ω →
        (∫ w in C, f w ∂volume) = ∫ w in C, g w ∂volume) :
      ∀ z ∈ Ω, ¬ f z < g z := by
    intro z hz hlt
    let δ := (g z - f z) / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hδgap : δ < g z - f z := by
      dsimp [δ]
      linarith
    have hdiffAt : ContinuousAt (fun w : Space d => g w - f w) z :=
      (hg.continuousAt (hΩ.mem_nhds hz)).sub (hf.continuousAt (hΩ.mem_nhds hz))
    have hNear :
        (fun w : Space d => g w - f w) ⁻¹' Ioi δ ∩ Ω ∈ 𝓝 z :=
      inter_mem
        (hdiffAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hδgap))
        (hΩ.mem_nhds hz)
    obtain ⟨R, hRpos, hRball⟩ := Metric.mem_nhds_iff.mp hNear
    let r := R / 2
    let C := Metric.closedBall z r
    have hr : 0 < r := by
      dsimp [r]
      linarith
    have hCball : C ⊆ Metric.ball z R := by
      intro w hw
      change dist w z ≤ r at hw
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt hw (by dsimp [r]; linarith)
    have hCΩ : C ⊆ Ω := by
      intro w hw
      exact (hRball (hCball hw)).2
    have hGapC : ∀ w ∈ C, δ < g w - f w := by
      intro w hw
      exact (hRball (hCball hw)).1
    have hCcompact : IsCompact C := isCompact_closedBall _ _
    have hCmeas : MeasurableSet C := hCcompact.measurableSet
    have hfInt : IntegrableOn f C volume :=
      (hf.mono hCΩ).integrableOn_compact hCcompact
    have hgInt : IntegrableOn g C volume :=
      (hg.mono hCΩ).integrableOn_compact hCcompact
    have hδInt : IntegrableOn (fun _ : Space d => δ) C volume :=
      integrableOn_const hCcompact.measure_ne_top
    have hDiffInt : IntegrableOn (fun w : Space d => g w - f w) C volume :=
      hgInt.sub hfInt
    have hBallSubC : Metric.ball z r ⊆ C := by
      intro w hw
      change dist w z < r at hw
      exact Metric.mem_closedBall.mpr hw.le
    have hBallPos : (volume : Measure (Space d)) (Metric.ball z r) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero volume ⟨z, Metric.mem_ball_self hr⟩
    have hCpos : (volume : Measure (Space d)) C ≠ 0 := by
      intro hzero
      have hle := measure_mono (μ := (volume : Measure (Space d))) hBallSubC
      rw [hzero] at hle
      exact hBallPos (le_antisymm hle bot_le)
    have hVolReal : 0 < ((volume : Measure (Space d)) C).toReal :=
      ENNReal.toReal_pos hCpos hCcompact.measure_ne_top
    have hδIntegralPos : 0 < ∫ w in C, δ ∂volume := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos hVolReal hδ
    have hMono : ∫ w in C, δ ∂volume ≤
        ∫ w in C, (g w - f w) ∂volume :=
      setIntegral_mono_on hδInt hDiffInt hCmeas
        (fun w hw => (hGapC w hw).le)
    have hDiffZero : ∫ w in C, (g w - f w) ∂volume = 0 := by
      rw [integral_sub hgInt hfInt, hInt C hCcompact hCΩ]
      ring
    rw [hDiffZero] at hMono
    linarith
  have hNoPQ := hNoStrict (fun w => p a t x w) (fun w => q a t x w)
    hpRowCont hqRowCont hCompactIntegrals y hy
  have hNoQP := hNoStrict (fun w => q a t x w) (fun w => p a t x w)
    hqRowCont hpRowCont
    (fun C hC hCΩ => (hCompactIntegrals C hC hCΩ).symm) y hy
  exact le_antisymm (le_of_not_gt hNoQP) (le_of_not_gt hNoPQ)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
