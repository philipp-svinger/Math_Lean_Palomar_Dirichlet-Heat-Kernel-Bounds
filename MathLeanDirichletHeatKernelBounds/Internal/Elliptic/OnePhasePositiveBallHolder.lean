/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryLocalL2Holder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Raw C^s control on a positive ball of an actual one-phase minimum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational Elliptic
open scoped ENNReal

/-- The actual positive-phase Euler equation and local L² Hölder estimate
control the continuous raw minimum on a fixed inner fraction of any positive
ball. The constants precede the kernel, domain, minimum and local mass. -/
theorem onePhase_positive_ball_raw_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1 / 16 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s D),
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal) →
      (∀ᵐ x ∂volume, 0 ≤ u x) → ContinuousOn (u : Space d → ℝ) D →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < u x) →
      ∀ A : ℝ, 0 ≤ A → (∫ x in ball x₀ R, (u x)^2) ≤ A^2 * R^d →
      ∀ x ∈ ball x₀ (rho*R), ∀ y ∈ ball x₀ (rho*R),
        |u x-u y| ≤ C*A*(‖x-y‖/R)^s := by
  obtain ⟨rho, C, hrho, hrhoSmall, hC, hholder⟩ :=
    elliptic_stationary_local_l2_holder_exists hd hs hs1 hlower hupper
  refine ⟨rho, C, hrho, hrhoSmall, hC, ?_⟩
  intro K0 hK htrans D hD hbD M hM u hminimum hnonneg hcont
    x₀ R hR hball hpositive A hA hmass
  let v : InteractionLift d s (ball x₀ R) :=
    ⟨(u : Space d → ℝ), u.localEnergy.mono hball (Subset.refl _), u.tail⟩
  have hvraw : (v : Space d → ℝ) = (u : Space d → ℝ) := rfl
  have hform : ∀ p : HsZero d s (ball x₀ R),
      energyForm (fun _ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    rw [hvraw]
    exact onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
      hd hs hs1 hK hlower hupper 0 D hD hbD M hM u hminimum
      (ball x₀ R) isOpen_ball hball hpositive
  obtain ⟨w, hwcont, hwrep, hwbound⟩ :=
    hholder K0 hK htrans x₀ R hR v hform hnonneg A hA hmass
  let V : Set (Space d) := ball x₀ (rho*R)
  have hVopen : IsOpen V := isOpen_ball
  have hVball : V ⊆ ball x₀ R := ball_subset_ball (by
    calc rho*R ≤ (1/16:ℝ)*R := mul_le_mul_of_nonneg_right hrhoSmall hR.le
         _ ≤ R := by linarith)
  let μ : Measure V := (volume : Measure (Space d)).comap Subtype.val
  let : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure (Space d))
      hVopen.isOpenEmbedding_subtypeVal
  have hucont : Continuous (fun x : V => (u : Space d → ℝ) x) :=
    continuousOn_iff_continuous_domRestrict.mp (hcont.mono (hVball.trans hball))
  have hueq : (fun x : V => (u : Space d → ℝ) x) = w :=
    Measure.eq_of_ae_eq (μ := μ) hwrep hucont hwcont
  intro x hx y hy
  have hb := hwbound ⟨x,hx⟩ ⟨y,hy⟩
  rw [← hueq] at hb
  exact hb

end MathLeanDirichletHeatKernelBounds.Internal
