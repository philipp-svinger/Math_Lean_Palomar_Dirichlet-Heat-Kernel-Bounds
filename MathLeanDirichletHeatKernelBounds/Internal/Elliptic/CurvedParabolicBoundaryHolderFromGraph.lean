/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicBoundaryPowerFromObstacle
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicBoundaryHolder
import Mathlib.Tactic.Linarith

/-! Joint boundary regularity for the original weak equation in a normalized cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- The crude barrier power supplies a common boundary exponent and an
actual joint Hölder representative through the terminal time of the
normalized small-slope cap. -/
theorem parabolic_boundary_holder_from_normalized_graph_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ s ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
        (∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x ν) →
      let I := Ioo (-1 : ℝ) 0
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
          |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        let S := Ioc (-1 / 4 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, z.2 ∉ H → v z = 0) ∧
          (∀ z ∈ S, |v z| ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ C * (M + T + L) *
              (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨κ, P, hκ, hκs, hP, hPower⟩ :=
    parabolic_boundary_power_from_normalized_graph_exists (d := d) hs hs₁ hds hlower hupper
  obtain ⟨B, hB, hHolder⟩ := parabolic_boundary_holder_of_boundary_power_exists_oneSixteenth
    (d := d) hs hs₁ hds hlower hupper hκ hκs
  let C := max P (B * (P + 1))
  refine ⟨κ, C, hκ, hκs, hP.trans_le (le_max_left _ _), ?_⟩
  intro K₀ hK hTrans H hH hOrigin ν hν g hZero hLip hGraph I u f hu hExterior
    M T L hM hT hL hBound hTail hf S
  let A := P * (M + T + L)
  have hA : 0 ≤ A := mul_nonneg hP.le (by positivity)
  have hHeight := hPower K₀ hK hTrans H hH hOrigin ν hν g hZero hLip hGraph
    u f hu hExterior M T L hM hT hL hBound hTail hf
  obtain ⟨v, hv, hRep, hZeroV, hHeightV, hMod⟩ :=
    hHolder K₀ hK hTrans H hH hOrigin u f hu hExterior A T L hA hT hL hHeight hTail hf
  have hAB : A + T + L ≤ (P + 1) * (M + T + L) := by
    dsimp only [A]
    linarith only [hM]
  refine ⟨v, hv, hRep, hZeroV, ?_, ?_⟩
  · intro z hz
    refine (hHeightV z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (Real.rpow_nonneg (boundaryDistance_nonneg H _) _)
  · intro z hz w hw
    refine (hMod z hz w hw).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      B * (A + T + L) ≤ B * ((P + 1) * (M + T + L)) :=
        mul_le_mul_of_nonneg_left hAB hB.le
      _ = (B * (P + 1)) * (M + T + L) := (mul_assoc _ _ _).symm
      _ ≤ C * (M + T + L) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
