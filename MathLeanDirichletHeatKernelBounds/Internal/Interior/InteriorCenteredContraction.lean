/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorHomogeneousComparisonDecay
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorContractionScales
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorCenteredFrozenCorrection
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel

/-! The strict centered contraction for the actual variable-kernel solution. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- At a structural child ratio the normalized centered excess strictly
contracts at order `γ`, up to the physical forcing scale. The original
weak solution and source remain fixed. -/
theorem publicWeak_interior_centered_contraction_exists
    {d : ℕ} {s σ lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ κ R₀ C : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧
      R₀ ^ (2 * s) ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (a M T E : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ E →
        let p := (d : ℝ) + 2 * s
        let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
        let U (z : SpaceTime d) := u z - a
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let F := mixedLpNorm q r I B f
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        (∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal T) →
        eLpNorm U 1 (volume.restrict (I ×ˢ B)) ≤ ENNReal.ofReal (R ^ p * E) →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 128) x₀ U t ≤ ENNReal.ofReal E) →
        ∃ a' : ℝ,
          let U' (z : SpaceTime d) := u z - a'
          let ρ := κ * R
          let Iρ := backwardInterval s t₀ ρ
          let E' := κ ^ γ / 2 * E + C * R ^ β * (M + T + F.toReal)
          eLpNorm U' 1 (volume.restrict (Iρ ×ˢ ball x₀ ρ)) ≤ ENNReal.ofReal (ρ ^ p * E') ∧
          ∀ᵐ t ∂volume.restrict Iρ, tail s (ρ / 128) x₀ U' t ≤ ENNReal.ofReal E' := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let α := (γ + min (2 * s) 1) / 2
  have hγα : γ < α := by dsimp only [α]; linarith only [hγmax]
  have hα : 0 < α := hγ.trans hγα
  have hαmax : α < min (2 * s) 1 := by dsimp only [α]; linarith only [hγmax]
  obtain ⟨C₀, θ, hC₀, hθ, _, hComparison⟩ :=
    publicWeak_homogeneous_comparison_centered_decay_exists
      (d := d) hs hs₁ hds hlower hupper hα hαmax
  obtain ⟨C₁, hC₁, hFreeze⟩ :=
    interior_centered_frozen_correction_exists hd hs hs₁ hds hσ.le hσs
      hlower hupper hq hr hgap
  let e := -((d : ℝ) + 2 * s) + σ
  obtain ⟨κ, δ, R₀, hκ, hκ₁, hκθ, hδ, hR₀, hR₀₁, hR₀s, hContraction⟩ :=
    interior_centered_contraction_scales_exist (d := d) (e := e) hs hσ hγα hC₀ hC₁ hθ
  let D := 1 + δ ^ e
  let C := C₀ * κ ^ (-(d : ℝ)) * C₁ * D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨κ, R₀, C, hκ, hκ₁, hR₀, hR₀₁, hR₀s, hC, ?_⟩
  intro K hK hKH t₀ x₀ ht₀ hx₀ R hR hRR u f a M T E hM hT hE p β U I B F
    hu hf hHeight hFar hMass hTail
  let A := C₁ * (δ ^ σ * E + D * R ^ σ * E + D * R ^ β * (M + T + F.toReal))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hUM : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1.sub aestronglyMeasurable_const
  obtain ⟨w, hWeak, hw, hSupport, hSections⟩ :=
    hFreeze K hK hKH t₀ x₀ ht₀ hx₀ R δ hR (hRR.trans hR₀₁) hδ u f a M T E hM hT hE
      hu hf hHeight hFar hMass hTail
  let K₀ := frozenKernel K t₀ x₀ t₀
  have hK₀ : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) :=
    frozenKernel_isElliptic hK t₀ x₀
  have hTrans (x y b : Space d) : K₀ (x + b) (y + b) = K₀ x y :=
    frozenKernel_translation_invariant K t₀ x₀ t₀ b x y
  obtain ⟨c, hMnew, hTnew⟩ := hComparison K₀ hK₀ hTrans t₀ x₀ hR hκ hκθ
    U w E A hE hA hWeak hUM hw hSupport hSections hMass hTail
  let E' := κ ^ γ / 2 * E + C * R ^ β * (M + T + F.toReal)
  have hIncrease : C₀ * (κ ^ α * E + κ ^ (-(d : ℝ)) * A) ≤ E' := by
    have hAbsorb := mul_le_mul_of_nonneg_right (hContraction R hR hRR) hE
    change C₀ * (κ ^ α + κ ^ (-(d : ℝ)) * C₁ * (δ ^ σ + D * R ^ σ)) * E ≤ _ at hAbsorb
    dsimp only [A, E', C]
    linarith only [hAbsorb]
  have hU' : (fun z => U z - c) = (fun z => u z - (a + c)) := by
    ext z
    dsimp only [U]
    ring
  rw [hU'] at hMnew hTnew
  refine ⟨a + c, hMnew.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hIncrease (by positivity))), ?_⟩
  exact hTnew.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hIncrease)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
