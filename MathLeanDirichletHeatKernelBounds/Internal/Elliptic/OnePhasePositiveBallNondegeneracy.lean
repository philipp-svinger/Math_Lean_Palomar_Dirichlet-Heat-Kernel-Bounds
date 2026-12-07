/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square-form nondegeneracy estimate on an actual positive ball. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The phase coefficient is bounded by the square of the central value.
The structural constant is chosen before the coefficient, kernel, domain and
minimum. The cutoff comparison removes the ball of radius1/64. -/
theorem onePhase_positive_ball_nondegeneracy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ball (0 : Space d) 4 ⊆ D → ∀ M : ℝ, 0 ≤ M →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u z) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v z) +
                M * (volume (D ∩ {x | 0 < v x})).toReal) →
            (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
            (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 4), 0 < u x) →
            ContinuousOn (u : Space d → ℝ) (ball 0 1) → M ≤ C * (u 0) ^ 2 := by
  obtain ⟨A, hA, henergy⟩ := onePhase_positive_ball_cutoff_energy_exists
    hd hs hs1 hlower hupper
  let V : ℝ := (volume (ball (0 : Space d) (1 / 64 : ℝ))).toReal
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_ne_top
  have hupperpos : 0 < upper := hlower.trans_le hupper
  refine ⟨upper * A / V, div_pos (mul_pos hupperpos hA) hV, ?_⟩
  intro K0 hK D hD hb hball M hM u hminimum hnonneg hpositive hcontinuous
  obtain ⟨hmem, hfinite, hbound⟩ :=
    henergy K0 hK D hD hb hball M hM u hminimum hnonneg hpositive hcontinuous
  let eta : Space d → ℝ := ballCutoff 0 (1 / 32) (by norm_num)
  have heta : ∀ x, eta x ∈ Icc (0 : ℝ) 1 := ballCutoff_mem_Icc _ _ _
  have hsupport : Function.support (fun x => eta x * u x) ⊆ D := by
    apply (ballCutoff_mul_support (0 : Space d) (1 / 32) (by norm_num)
      (u : Space d → ℝ)).trans
    exact (ball_subset_ball (by norm_num : 3 * (1 / 32 : ℝ) / 4 ≤ 4)).trans hball
  have hS4 : ball (0 : Space d) (1 / 64 : ℝ) ⊆ ball 0 4 :=
    ball_subset_ball (by norm_num)
  have hone : ∀ x ∈ ball (0 : Space d) (1 / 64 : ℝ), eta x = 1 := by
    intro x hx
    apply ballCutoff_one
    have hxc := ball_subset_closedBall hx
    convert hxc using 1; norm_num
  have hposS : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (ball 0 (1 / 64 : ℝ)), 0 < u x := ae_restrict_of_ae_restrict_of_subset hS4 hpositive
  have hpaid := onePhase_cutoff_phase_energy_comparison hd hs hs1 hK hlower hupper
    0 D hD hb M hM u hminimum hnonneg eta heta hmem hsupport
    (ball 0 (1 / 64 : ℝ)) isOpen_ball.measurableSet (hS4.trans hball) hone hposS
  have htotal : M * V ≤ upper * (A * (u 0) ^ 2) :=
    hpaid.trans (mul_le_mul_of_nonneg_left hbound hupperpos.le)
  calc
    M ≤ upper * (A * (u 0) ^ 2) / V := (le_div_iff₀ hV).mpr htotal
    _ = (upper * A / V) * (u 0) ^ 2 := by ring

end MathLeanDirichletHeatKernelBounds.Internal
