/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialRawFreeBoundary
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialPhaseVolume
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialUniformPositiveBall
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialMonotonicity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMonotoneIntervalGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An actual initial-interval minimum has a structural free-boundary buffer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- A sufficiently large phase penalty gives an actual bounded continuous initial
minimum whose free boundary stays uniformly away from both endpoints of the interval. -/
theorem exists_onePhase_initial_interval_uniformly_buffered_freeBoundary
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M r0 : ℝ, 0 < M ∧ 0 < r0 ∧ r0 ≤ 1 ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
        let D : Set (Space 1) :=
          {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
        let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
        ∃ u : InteractionLift 1 s D, ∃ a : Space 1,
          (u : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ] g0 ∧
          (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
          ContinuousOn (u : Space 1 → ℝ) D ∧
          (∀ z : InteractionLift 1 s D,
            (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ]
              (u : Space 1 → ℝ) →
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (u : Space 1 → ℝ) (u : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (z : Space 1 → ℝ) (z : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < z x})).toReal) ∧
          a ∈ D ∧
          (u : Space 1 → ℝ) a = 0 ∧
          a ∈ closure (D ∩ {x | 0 < (u : Space 1 → ℝ) x}) ∧
          closedBall a (4 * r0) ⊆ D ∧
          (∀ x ∈ D, ∀ y ∈ D, x 0 ≤ y 0 → u x ≤ u y) ∧
          (∀ x ∈ D, x 0 ≤ a 0 → u x = 0) ∧
          (∀ x ∈ D, a 0 < x 0 → 0 < u x) := by
  classical
  obtain ⟨M₀, hM₀, hrawFamily⟩ :=
    exists_one_phase_initial_interval_raw_free_boundary hs0 hs1 hlower hupper
  obtain ⟨C, _hC, hphaseBudget⟩ :=
    onePhase_initial_interval_minimum_phase_volume_bound_exists
      hs0 hs1 hlower hupper
  let M : ℝ := max M₀ (4 * C) + 1
  have hM₀M : M₀ < M := by
    dsimp only [M]
    linarith only [le_max_left M₀ (4 * C)]
  have hM4C : 4 * C < M := by
    dsimp only [M]
    linarith only [le_max_right M₀ (4 * C)]
  have hMpos : 0 < M := by
    linarith only [hM₀, hM₀M]
  obtain ⟨δ, hδ, huniform⟩ :=
    onePhase_initial_interval_uniform_positive_ball_exists
      hs0 hs1 hlower hupper M (le_of_lt hMpos)
  let r0 : ℝ := min (1 / 32) (δ / 4)
  have hr0pos : 0 < r0 := by
    dsimp only [r0]
    exact lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hr0left : r0 ≤ (1 / 32 : ℝ) := by
    dsimp only [r0]
    exact min_le_left _ _
  have hr0right : r0 ≤ δ / 4 := by
    dsimp only [r0]
    exact min_le_right _ _
  have hr0le : r0 ≤ 1 := by
    linarith only [hr0left]
  have hfourrSmall : 4 * r0 ≤ (1 / 8 : ℝ) := by
    linarith only [hr0left]
  have hfourrDelta : 4 * r0 ≤ δ := by
    linarith only [hr0right]
  refine ⟨M, r0, hMpos, hr0pos, hr0le, ?_⟩
  intro K0 hK htrans
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
  obtain ⟨u, huStep, huRange, huContinuous, huMinimum,
      a, ha, hau, haFrontier⟩ := hrawFamily K0 hK htrans M hM₀M
  have hDopen : IsOpen D := onePhase_initialInterval_geometry.1
  have huExterior : (u : Space 1 → ℝ) =ᵐ[
      (volume : Measure (Space 1)).restrict Dᶜ] g0 := by
    filter_upwards
      [ae_restrict_mem hDopen.measurableSet.compl, huStep] with x hxD hxStep
    change (u : Space 1 → ℝ) x = clip 0 1 (x 0 + 1)
    have hxnotinD : x ∉ D := by
      simpa only [mem_compl_iff] using hxD
    by_cases hleft : x 0 ≤ -1
    · rw [hxStep]
      have hxnotnonneg : ¬ 0 ≤ x 0 := by linarith only [hleft]
      rw [ite_eq_right hxnotnonneg]
      change (0 : ℝ) = max (min (x 0 + 1) 1) 0
      rw [min_eq_left (by linarith only [hleft]),
        max_eq_right (by linarith only [hleft])]
    · have hxgt : (-1 : ℝ) < x 0 := lt_of_not_ge hleft
      have hxnonneg : 0 ≤ x 0 := by
        exact le_of_not_gt (fun hx0 => hxnotinD ⟨hxgt, hx0⟩)
      rw [hxStep, ite_eq_left hxnonneg]
      change (1 : ℝ) = max (min (x 0 + 1) 1) 0
      rw [min_eq_right (by linarith only [hxnonneg]), max_eq_left zero_le_one]
  have hbudget := hphaseBudget (fun _ : ℝ => K0) hK 0 M
    (le_of_lt hMpos) u huExterior huMinimum
  obtain ⟨xpositive, hballPositive⟩ :=
    huniform K0 hK htrans u huMinimum huRange huContinuous huExterior
  have hmonotone := onePhase_initial_interval_minimizer_monotone
    hs0 hs1 hlower hupper K0 hK htrans M (le_of_lt hMpos)
    u huRange huContinuous huExterior huMinimum
  have haClosure : a ∈ closure (D ∩ {x | 0 < (u : Space 1 → ℝ) x}) :=
    frontier_subset_closure haFrontier
  have hgeometry := onePhase_monotone_interval_freeBoundary_geometry
    (u : Space 1 → ℝ) (fun x hx => (huRange x).1) hmonotone a ha hau haClosure
  rcases hgeometry with
    ⟨hzeroSide, hpositiveSide, _hphaseSet, hphaseVolume, hwidth⟩
  have hdeltaWidth := hwidth δ hδ ⟨xpositive, hballPositive⟩
  rw [hphaseVolume] at hbudget
  have hbudgetMul : (-a 0) * M ≤ C + M / 2 := by
    simpa only [mul_comm] using hbudget
  have hbudgetDiv : -a 0 ≤ (C + M / 2) / M :=
    (le_div_iff₀ hMpos).2 hbudgetMul
  have hCratio : C / M < (1 / 4 : ℝ) := by
    apply (div_lt_iff₀ hMpos).2
    linarith only [hM4C]
  have hphaseWidth : -a 0 < (3 / 4 : ℝ) := by
    calc
      -a 0 ≤ (C + M / 2) / M := hbudgetDiv
      _ = C / M + 1 / 2 := by
        field_simp [ne_of_gt hMpos]
      _ < 1 / 4 + 1 / 2 := by linarith only [hCratio]
      _ = (3 / 4 : ℝ) := by ring
  have hleftBuffer : -1 + (1 / 4 : ℝ) < a 0 := by
    linarith only [hphaseWidth]
  have hclosedBallSubset : closedBall a (4 * r0) ⊆ D := by
    intro x hx
    have hxDist : dist x a ≤ 4 * r0 := by
      exact Metric.mem_closedBall.mp hx
    have hcoordinate : |x 0 - a 0| ≤ dist x a := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - a) (0 : Fin 1))
    have hcoordinateBound : |x 0 - a 0| ≤ 4 * r0 := hcoordinate.trans hxDist
    have hxLower : a 0 - 4 * r0 ≤ x 0 := by
      have h := (abs_le.mp hcoordinateBound).1
      linarith only [h]
    have hxUpper : x 0 ≤ a 0 + 4 * r0 := by
      have h := (abs_le.mp hcoordinateBound).2
      linarith only [h]
    have hxLeft : (-1 : ℝ) < x 0 := by
      linarith only [hleftBuffer, hfourrSmall, hxLower]
    have hcenterRight : a 0 + δ ≤ -δ := by
      linarith only [hdeltaWidth]
    have hxRight : x 0 < 0 := by
      linarith only [hxUpper, hfourrDelta, hcenterRight, hδ]
    exact ⟨hxLeft, hxRight⟩
  exact ⟨u, a, huExterior, huRange, huContinuous, huMinimum, ha, hau,
    haClosure, hclosedBallSubset, hmonotone, hzeroSide, hpositiveSide⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
