/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialCompetitor
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A structural phase-volume budget for the actual initial-interval minimum,
by comparison with the existing fixed clipped ramp. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

private theorem initialPhaseVolume_half_interval :
    (volume : Measure (Space 1))
      {x : Space 1 | (-1 / 2 : ℝ) < x 0 ∧ x 0 < 0} = ENNReal.ofReal (1 / 2 : ℝ) := by
  let P : Set (Fin 1 → ℝ) := pi univ (fun _ => Ioo (-1 / 2 : ℝ) 0)
  have hP : MeasurableSet P := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hpre : {x : Space 1 | (-1 / 2 : ℝ) < x 0 ∧ x 0 < 0} =
      (WithLp.ofLp : Space 1 → Fin 1 → ℝ) ⁻¹' P := by
    ext x
    constructor
    · intro hx
      change ∀ i ∈ (univ : Set (Fin 1)), (-1 / 2 : ℝ) < x i ∧ x i < 0
      intro i _hi
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hx
    · intro hx
      change ∀ i ∈ (univ : Set (Fin 1)), (-1 / 2 : ℝ) < x i ∧ x i < 0 at hx
      exact hx 0 (mem_univ _)
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage hP.nullMeasurableSet]
  change volume (pi univ (fun _ : Fin 1 => Ioo (-1 / 2 : ℝ) 0)) = _
  rw [Real.volume_pi_Ioo, Fin.prod_univ_one]
  norm_num

/-- A constant chosen before the kernel, time, penalty and minimizer bounds
M times the actual positive-phase volume by C + M/2. The comparison is with
the fixed clipped ramp, whose phase has canonical Lebesgue volume exactly 1/2.
No cap, sign or continuity condition on the minimizer is required. -/
theorem onePhase_initial_interval_minimum_phase_volume_bound_exists
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel 1), IsEllipticKernel s lower upper K →
      ∀ (t M : ℝ), 0 ≤ M → ∀ u : InteractionLift 1 s D,
        (u : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
          (fun x => clip 0 1 (x 0 + 1)) →
        (∀ v : InteractionLift 1 s D,
          (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
              M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
              M * (volume (D ∩ {x | 0 < v x})).toReal) →
        M * (volume (D ∩ {x | 0 < u x})).toReal ≤ C + M / 2 := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  obtain ⟨w, Cw, _hwFormula, _hwRange, hwLeft, hwRight, _hwPos, hwPhase,
    hCw, hwEnergy⟩ := exists_one_phase_initial_competitor hs0 hs1 hlower hupper
  have hwExterior : (w : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
      (fun x => clip 0 1 (x 0 + 1)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hx
    have hx' : ¬ ((-1 : ℝ) < x 0 ∧ x 0 < 0) := hx
    by_cases hleft : x 0 ≤ -1
    · rw [hwLeft x hleft]
      change 0 = max (min (x 0 + 1) 1) 0
      rw [min_eq_left (by linarith only [hleft]), max_eq_right (by linarith only [hleft])]
    · have hright : 0 ≤ x 0 := by
        have hlt : (-1 : ℝ) < x 0 := lt_of_not_ge hleft
        exact le_of_not_gt (fun h => hx' ⟨hlt, h⟩)
      rw [hwRight x hright]
      change 1 = max (min (x 0 + 1) 1) 0
      rw [min_eq_right (by linarith only [hright]), max_eq_left (by norm_num)]
  have hwPhaseSet : D ∩ {x | 0 < w x} =
      {x : Space 1 | (-1 / 2 : ℝ) < x 0 ∧ x 0 < 0} := by
    ext x
    exact (hwPhase x).symm
  have hwPhaseMeasure : volume (D ∩ {x | 0 < w x}) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hwPhaseSet]
    exact initialPhaseVolume_half_interval
  have hwPhaseReal : (volume (D ∩ {x | 0 < w x})).toReal = (1 / 2 : ℝ) := by
    rw [hwPhaseMeasure]
    norm_num
  refine ⟨Cw, hCw, ?_⟩
  intro K hK t M _hM u huExterior hminimum
  have hcompare := hminimum w (hwExterior.trans huExterior.symm)
  rw [hwPhaseReal] at hcompare
  have huEnergyNonneg : 0 ≤
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z := by
    apply integral_nonneg
    intro z
    change 0 ≤ (u z.1 - u z.2) * (u z.1 - u z.2) * (K t z.1 z.2).toReal
    rw [show (u z.1 - u z.2) * (u z.1 - u z.2) = (u z.1 - u z.2) ^ 2 by ring]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hwBudget := hwEnergy K hK t
  linarith only [hcompare, huEnergyNonneg, hwBudget]

end MathLeanDirichletHeatKernelBounds.Internal
