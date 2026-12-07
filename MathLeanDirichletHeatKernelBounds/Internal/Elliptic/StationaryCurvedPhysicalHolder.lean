/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicPhysicalHolder

/-! The physical small-slope estimate applied to the stationary equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A stationary solution on a physical small-slope cap has an actual
continuous spatial representative, selected on a good time section of
the parabolic representative. The depth and exterior bounds hold there. -/
theorem stationary_boundary_holder_on_physical_graph_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ s ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (x₀ : Space d), x₀ ∈ frontier Ω →
      ∀ (R : ℝ), 0 < R →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
        (∀ x ∈ ball (0 : Space d) 1, x₀ + R • x ∈ Ω ↔ g x < inner ℝ x ν) →
      ∀ (u f : Space d → ℝ),
        let D := Ω ∩ ball x₀ R
        IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0) D
          (fun z => u z.2) (fun z => f z.2) →
        u =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R \ Ω)] 0 →
        ∀ (M T F : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ F →
        (∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ (R * (3 / 4))), |u y| ≤ M) →
        weightedTailNorm s u ≤ ENNReal.ofReal T →
        (∀ᵐ y ∂(volume : Measure (Space d)).restrict D, |f y| ≤ F) →
        let S := ball x₀ (R / 32)
        let B := C * (M + (R ^ d)⁻¹ * (1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s) * T
          + R ^ (2 * s) * F)
        ∃ v : Space d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ x ∈ S, x ∉ Ω → v x = 0) ∧
          (∀ x ∈ S, |v x| ≤ B * (boundaryDistance Ω x / R) ^ κ) ∧
          ∀ x ∈ S, ∀ y ∈ S, |v x - v y| ≤ B * (‖x - y‖ / R) ^ κ := by
  obtain ⟨κ, C, hκ, hκs, hC, hHolder⟩ :=
    parabolic_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  refine ⟨κ, C, hκ, hκs, hC, ?_⟩
  intro K₀ hK hTrans Ω hΩ x₀ hx₀ R hR ν hν g hg₀ hgLip hGraph u f D hu hZero
    M T F hM hT hF hLocal hTail hSource S B
  let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  let J := Ioc (-(1 / 4 : ℝ) * R ^ (2 * s)) (0 : ℝ)
  have hLift (E : Set (Space d)) {p : Space d → Prop}
      (hp : ∀ᵐ y ∂(volume : Measure (Space d)).restrict E, p y) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ E), p z.2 := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hp
  have hu' : IsWeakSolution s (fun _ => K₀) (Ioo (0 - R ^ (2 * s)) 0) D
      (fun z => u z.2) (fun z => f z.2) := by simpa only [zero_sub] using hu
  have hZ : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 := by
    exact hLift (ball x₀ R \ Ω) (p := fun y => u y = 0) hZero
  have hL := hLift (ball x₀ (R * (3 / 4))) hLocal
  have hF' := hLift D hSource
  obtain ⟨w, hw, hRep, hZeroW, hHeight, hMod⟩ := hHolder K₀ hK hTrans Ω hΩ x₀ hx₀
    0 R hR ν hν g hg₀ hgLip hGraph (fun z => u z.2) (fun z => f z.2) hu'
    (by simpa only [zero_sub] using hZ) M T F hM hT hF
    (by simpa only [zero_sub] using hL) (Eventually.of_forall fun _ => hTail)
    (by simpa only [zero_sub] using hF')
  have hRepJ : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (J ×ˢ S)] w := by
    simpa only [J, zero_sub, neg_mul] using hRep
  have hGood : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      t ∈ J ∧ u =ᵐ[(volume : Measure (Space d)).restrict S] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc),
      ae_slices_of_ae_spacetime_restrict hRepJ] with t ht he
    exact ⟨ht, he⟩
  have hJNonzero : volume.restrict J ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    dsimp only [J]
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero]
    rw [zero_sub, neg_mul, neg_neg]
    exact not_le.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _))
  let : NeZero ((volume : Measure ℝ).restrict J) := ⟨hJNonzero⟩
  obtain ⟨t, ht, huW⟩ := hGood.exists
  have hMem {x : Space d} (hx : x ∈ S) :
      (t, x) ∈ Ioc (0 - (1 / 4 : ℝ) * R ^ (2 * s)) 0 ×ˢ ball x₀ (R / 32) :=
    ⟨by simpa only [J, zero_sub, neg_mul] using ht, hx⟩
  refine ⟨fun x => w (t, x), hw.comp
    ((continuous_const.prodMk continuous_id).continuousOn) (fun x hx => hMem hx),
    huW, fun x hx => hZeroW (t, x) (hMem hx), fun x hx => hHeight (t, x) (hMem hx), ?_⟩
  intro x hx y hy
  have h := hMod (t, x) (hMem hx) (t, y) (hMem hy)
  have hTimeExponent : 0 < κ / (2 * s) := div_pos hκ (by positivity)
  simpa only [sub_self, abs_zero, zero_div, Real.zero_rpow hTimeExponent.ne', add_zero] using h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
