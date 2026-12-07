/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceParabolicDepthData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import Mathlib.Tactic.Ring

/-! The unnormalized parabolic s-Hölder bound on the interior cylinders
whose size is set by the flat boundary depth. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- The checked interior estimate at order s consumes the depth-scaled
weak equation and budgets. The factor R to the power s then cancels both
normalized gaps, giving the spatial s and temporal one-half powers. -/
theorem parabolic_flat_halfspace_depth_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ θ τ ρ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioo (-1 / 4 : ℝ) 0,
      let R := θ * inner ℝ x ν
      let Q := Ioc (t₀ - τ * R ^ (2 * s)) t₀ ×ˢ ball x (ρ * R)
      ∃ v : Q → ℝ, Continuous v ∧
        (∀ᵐ z : Q ∂(volume : Measure (SpaceTime d)).comap
          (Subtype.val : Q → SpaceTime d), u z.val = v z) ∧
        ∀ z w : Q, |v z - v w| ≤ C * (M + T) *
          (‖z.val.2 - w.val.2‖ ^ s + |z.val.1 - w.val.1| ^ (1 / 2 : ℝ)) := by
  obtain ⟨θ, A, hθ, hθ₈, hA, hData⟩ := parabolic_flat_halfspace_depth_data_exists
    hd hs hs₁ hlower hupper
  have hs₂ : s < 2 * s := by linarith only [hs]
  obtain ⟨τ, ρ, B, hτ, hτ₄, hρ, hρ₄, hB, hInterior⟩ :=
    Interior.publicWeak_physical_higher_parabolic_holder_closedTop_exists
      hd hs hs₁ hlower hupper s hs (lt_min hs₂ hs₁)
  refine ⟨θ, τ, ρ, 2 * B * A, hθ, hθ₈, hτ, hτ₄, hρ, hρ₄, by positivity, ?_⟩
  intro K₀ hK htrans ν hν H I u hu huZero M T hM hT hAmp hTail x hx t₀ ht₀ R Q
  obtain ⟨hR, hWeak, hMass, hRTail⟩ := hData K₀ hK htrans ν hν u hu huZero M T hM hT hAmp hTail
    x hx t₀ ht₀
  let Ms := A * (M + T) * R ^ s
  have hMs : 0 ≤ Ms := by
    dsimp only [Ms]
    positivity
  let J := Ioo (t₀ - R ^ (2 * s)) t₀
  have hRTail' : tailTimeNorm ∞ J s R x u ≤ ENNReal.ofReal Ms := hRTail
  have hTailFin := hRTail'.trans_lt ENNReal.ofReal_lt_top
  have hTailReal : (tailTimeNorm ∞ J s R x u).toReal ≤ Ms := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRTail'
    rwa [ENNReal.toReal_ofReal hMs] at he
  obtain ⟨v, hv, hRep, hPair⟩ := hInterior t₀ x R hR (fun _ : ℝ => K₀) hK u hWeak
    (fun _ => htrans) Ms hMs hMass hTailFin
  refine ⟨v, hv, hRep, ?_⟩
  intro z w
  let p := ‖z.val.2 - w.val.2‖
  let q := |z.val.1 - w.val.1|
  have hRatio : s / (2 * s) = (1 / 2 : ℝ) := by
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hs))).mpr
    ring
  have hRS : R ^ s ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hSpatial : R ^ s * (p / R) ^ s = p ^ s := by
    rw [Real.div_rpow (norm_nonneg _) hR.le, mul_comm (R ^ s), div_mul_cancel₀ _ hRS]
  have hTemporal : R ^ s * (q / R ^ (2 * s)) ^ (1 / 2 : ℝ) = q ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le, show 2 * s * (1 / 2 : ℝ) = s by ring,
      mul_comm (R ^ s), div_mul_cancel₀ _ hRS]
  have hPair' : |v z - v w| ≤ B * (Ms + (tailTimeNorm ∞ J s R x u).toReal) *
      ((p / R) ^ s + (q / R ^ (2 * s)) ^ (1 / 2 : ℝ)) := by
    simpa only [hRatio] using hPair z w
  have hFactor : 0 ≤ (p / R) ^ s + (q / R ^ (2 * s)) ^ (1 / 2 : ℝ) := by positivity
  have hSum : Ms + (tailTimeNorm ∞ J s R x u).toReal ≤ 2 * Ms := by linarith only [hTailReal]
  calc
    _ ≤ B * (Ms + (tailTimeNorm ∞ J s R x u).toReal) *
        ((p / R) ^ s + (q / R ^ (2 * s)) ^ (1 / 2 : ℝ)) := hPair'
    _ ≤ B * (2 * Ms) * ((p / R) ^ s + (q / R ^ (2 * s)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hB.le) hFactor
    _ = 2 * B * A * (M + T) * (R ^ s *
        ((p / R) ^ s + (q / R ^ (2 * s)) ^ (1 / 2 : ℝ))) := by dsimp only [Ms]; ring
    _ = _ := by rw [mul_add (R ^ s), hSpatial, hTemporal]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
