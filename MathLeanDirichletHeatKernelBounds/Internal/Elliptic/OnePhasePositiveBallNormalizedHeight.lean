/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallPhysicalNondegeneracy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical positive-ball estimate gives a fixed normalized height. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A fixed positive phase coefficient gives a uniform normalized height on every
positive ball of an actual same-exterior active-energy minimum. -/
theorem onePhase_positive_ball_normalized_height_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u z) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v z) +
                M * (volume (D ∩ {x | 0 < v x})).toReal) →
            (∀ y, 0 ≤ u y) →
            ContinuousOn (u : Space d → ℝ) D →
            ∀ (x : Space d) (r : ℝ), 0 < r → ball x r ⊆ D →
              (∀ y ∈ ball x r, 0 < u y) →
              c ≤ ((2 * r) ^ s)⁻¹ * u x := by
  obtain ⟨C, hC, hunit⟩ :=
    onePhase_positive_ball_physical_nondegeneracy_exists
      hd hs hs1 hlower hupper
  let c : ℝ := Real.sqrt (M / C) * (1 / 8 : ℝ) ^ s
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro K0 hK D hD hDb u hminimum hnonneg hcontinuous x r hr hball hpoint
  have hR : 0 < r / 4 := by positivity
  have hfour : 4 * (r / 4) = r := by ring
  have hball4 : ball x (4 * (r / 4)) ⊆ D := by
    rw [hfour]
    exact hball
  have hballR : ball x (r / 4) ⊆ D := by
    apply (ball_subset_ball ?_).trans hball
    calc
      r / 4 = r * (1 / 4 : ℝ) := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by norm_num) hr.le
      _ = r := by ring
  have hnonnegAE : ∀ᵐ y ∂(volume : Measure (Space d)), 0 ≤ u y :=
    Filter.Eventually.of_forall hnonneg
  have hpositiveAE :
      ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x (4 * (r / 4))), 0 < u y := by
    rw [hfour]
    apply (ae_restrict_iff' isOpen_ball.measurableSet).2
    exact Filter.Eventually.of_forall (fun y hy => hpoint y hy)
  have hcontinuousR : ContinuousOn (u : Space d → ℝ) (ball x (r / 4)) :=
    hcontinuous.mono hballR
  have hphysical := hunit K0 hK D hD hDb M hM.le u hminimum hnonnegAE
    x (r / 4) hR hball4 hpositiveAE hcontinuousR
  have hestimateDiv : M * (r / 4) ^ (2 * s) / C ≤ (u x) ^ 2 :=
    (div_le_iff₀ hC).2 (hphysical.trans_eq (by ring))
  have hestimate : (M / C) * (r / 4) ^ (2 * s) ≤ (u x) ^ 2 := by
    calc
      (M / C) * (r / 4) ^ (2 * s) = M * (r / 4) ^ (2 * s) / C := by ring
      _ ≤ (u x) ^ 2 := hestimateDiv
  have hscale : c * (2 * r) ^ s = Real.sqrt (M / C) * (r / 4) ^ s := by
    dsimp [c]
    calc
      _ = Real.sqrt (M / C) * ((1 / 8 : ℝ) ^ s * (2 * r) ^ s) := by ring
      _ = Real.sqrt (M / C) * ((1 / 8 : ℝ) * (2 * r)) ^ s := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) (by positivity)]
      _ = Real.sqrt (M / C) * (r / 4) ^ s := by
        rw [show (1 / 8 : ℝ) * (2 * r) = r / 4 by ring]
  have hpow : ((r / 4) ^ s) ^ 2 = (r / 4) ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ r / 4)]
    congr 1
    ring
  have hleftsq : (c * (2 * r) ^ s) ^ 2 = (M / C) * (r / 4) ^ (2 * s) := by
    rw [hscale, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hM hC)), hpow]
  have hheightSq : (c * (2 * r) ^ s) ^ 2 ≤ (u x) ^ 2 := by
    rw [hleftsq]
    exact hestimate
  have hscalePos : 0 < c * (2 * r) ^ s :=
    mul_pos hc (Real.rpow_pos_of_pos (by positivity) s)
  have hheight : c * (2 * r) ^ s ≤ u x :=
    (sq_le_sq₀ hscalePos.le (hnonneg x)).mp hheightSq
  calc
    c ≤ u x / ((2 * r) ^ s) := (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) s)).2 hheight
    _ = ((2 * r) ^ s)⁻¹ * u x := by rw [div_eq_mul_inv, mul_comm]

end MathLeanDirichletHeatKernelBounds.Internal
