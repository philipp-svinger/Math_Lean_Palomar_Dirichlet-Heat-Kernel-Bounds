/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialCompetitor
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform energy bounds for actual initial-interval minima, using the fixed
clipped-ramp competitor. No bounds on the range of the minimizer are needed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem initialMinimum_reference_energy_le
    {s lower upper : ℝ} {K : Kernel 1}
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D : Set (Space 1)) (hD : MeasurableSet D)
    (u : InteractionLift 1 s D) {C : ℝ}
    (hC : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤ C) :
    fractionalEnergy s D D (u : Space 1 → ℝ) ≤ ENNReal.ofReal (C / lower) := by
  let E : ℝ≥0∞ := fractionalEnergy s D Set.univ (u : Space 1 → ℝ)
  let J : ℝ≥0∞ := ∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
    ENNReal.ofReal ((u z.1 - u z.2) ^ 2) * K t z.1 z.2
  have hEfinite : E < ⊤ := u.localEnergy.2.2
  have hA : (Dᶜ ×ˢ Dᶜ)ᶜ =
      ((Set.univ : Set (Space 1)) ×ˢ Set.univ) \ (Dᶜ ×ˢ Dᶜ) := by
    ext z
    simp
  have hpoint (z : Space 1 × Space 1) :
      ENNReal.ofReal lower * fractionalEnergyIntegrand s (u : Space 1 → ℝ) z ≤
        ENNReal.ofReal ((u z.1 - u z.2) ^ 2) * K t z.1 z.2 := by
    by_cases hxy : z.1 = z.2
    · simp [fractionalEnergyIntegrand, hxy]
    · have hk : ENNReal.ofReal
          (lower / ‖z.1 - z.2‖ ^ ((1 : ℝ) + 2 * s)) ≤ K t z.1 z.2 := by
        simpa only [Nat.cast_one] using (hK.2.2 t z.1 z.2 hxy).1
      have hsq : 0 ≤ (u z.1 - u z.2) ^ 2 := sq_nonneg _
      calc
        _ = ENNReal.ofReal ((u z.1 - u z.2) ^ 2) *
            ENNReal.ofReal (lower / ‖z.1 - z.2‖ ^ ((1 : ℝ) + 2 * s)) := by
          rw [fractionalEnergyIntegrand]
          rw [← ENNReal.ofReal_mul hlower.le, ← ENNReal.ofReal_mul hsq]
          congr 1
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hcoercive : ENNReal.ofReal lower * E ≤ J := by
    calc
      _ = ∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
          ENNReal.ofReal lower * fractionalEnergyIntegrand s (u : Space 1 → ℝ) z := by
        dsimp [E]
        rw [fractionalEnergy, ← hA,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
      _ ≤ J := lintegral_mono hpoint
  have hActive := interactionLift_activeKernelEnergy_eq_integral
    (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
    (by norm_num) hK hlower hupper t D hD u
  have hreal : lower * E.toReal ≤ C := by
    have hle := ENNReal.toReal_mono hActive.1.ne hcoercive
    have heq : J.toReal =
        ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z := hActive.2
    have hle' : lower * E.toReal ≤ J.toReal := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlower.le] using hle
    calc
      lower * E.toReal ≤ J.toReal := hle'
      _ = ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z := heq
      _ ≤ C := hC
  have hquot : E.toReal ≤ C / lower := (le_div_iff₀ hlower).2 (by
    simpa only [mul_comm] using hreal)
  calc
    fractionalEnergy s D D (u : Space 1 → ℝ) ≤ E :=
      fractionalEnergy_regional_le_interaction s (u : Space 1 → ℝ) (subset_univ D)
    _ = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hEfinite.ne).symm
    _ ≤ ENNReal.ofReal (C / lower) := ENNReal.ofReal_le_ofReal hquot

/-- Every actual initial-interval minimum has a common active-energy budget
and the corresponding finite regional reference-energy budget. The constant
is selected before the kernel, time, and minimizer. -/
theorem onePhase_initial_interval_minimum_energy_bound_exists
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel 1), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (u : InteractionLift 1 s D),
        (u : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
          (fun x => clip 0 1 (x 0 + 1)) →
        (∀ v : InteractionLift 1 s D,
          (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
              M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
              M * (volume (D ∩ {x | 0 < v x})).toReal) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤ C ∧
          fractionalEnergy s D D (u : Space 1 → ℝ) ≤ ENNReal.ofReal (C / lower) := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hDbounded : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have hDfinite : volume D < ⊤ := hDbounded.measure_lt_top
  obtain ⟨w, Cw, _hwFormula, _hwRange, hwLeft, hwRight, _hwPos, _hwPhase,
    hCw, hwEnergy⟩ := exists_one_phase_initial_competitor hs0 hs1 hlower hupper
  have hwExterior : (w : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
      (fun x => clip 0 1 (x 0 + 1)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hx
    have hx' : ¬ ((-1 : ℝ) < x 0 ∧ x 0 < 0) := hx
    by_cases hleft : x 0 ≤ -1
    · rw [hwLeft x hleft]
      change 0 = max (min (x 0 + 1) 1) 0
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · have hright : 0 ≤ x 0 := by
        have hlt : (-1 : ℝ) < x 0 := lt_of_not_ge hleft
        exact le_of_not_gt (fun h => hx' ⟨hlt, h⟩)
      rw [hwRight x hright]
      change 1 = max (min (x 0 + 1) 1) 0
      rw [min_eq_right (by linarith), max_eq_left (by norm_num)]
  let C : ℝ := Cw + M * (volume D).toReal
  have hC : 0 < C := add_pos_of_pos_of_nonneg hCw
    (mul_nonneg hM ENNReal.toReal_nonneg)
  refine ⟨C, hC, ?_⟩
  intro K hK t u huExterior hminimum
  have hcomp := hminimum w (hwExterior.trans huExterior.symm)
  have hphase : (volume (D ∩ {x | 0 < w x})).toReal ≤ (volume D).toReal :=
    ENNReal.toReal_mono hDfinite.ne (measure_mono inter_subset_left)
  have henergy : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤ C := by
    have hpenalty : 0 ≤ M * (volume (D ∩ {x | 0 < u x})).toReal :=
      mul_nonneg hM ENNReal.toReal_nonneg
    have hphaseM := mul_le_mul_of_nonneg_left hphase hM
    have hwE := hwEnergy K hK t
    dsimp only [C]
    linarith only [hcomp, hpenalty, hphaseM, hwE]
  exact ⟨henergy, initialMinimum_reference_energy_le hK hlower hupper t D
    hD.measurableSet u henergy⟩

end MathLeanDirichletHeatKernelBounds.Internal
