/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientStationaryLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceStationarity

/-! The ancient parabolic half-space Liouville theorem in the public weak
solution class. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- For the original time-independent translation-invariant kernel, every
ancient homogeneous weak half-space solution with sub-`2s` growth is a
multiple of the fixed same-kernel normalized elliptic barrier. The
equality on the ancient region is in the weak solution's almost-everywhere
class. -/
theorem ancient_weak_halfspace_liouville
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) :
    ∃ b : Space 1 → ℝ,
      let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B ν = 1 ∧ (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
      weightedTailNorm s B < ∞ ∧
      (∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ∀ (u : SpaceTime d → ℝ),
      (∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
        ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u 0) →
      (u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0) →
      ∀ γ : ℝ, 0 < γ → γ < 2 * s → ∀ M : ℝ, 0 < M →
      (∀ R : ℝ, 1 ≤ R → eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (M * R ^ γ)) →
      ∃ κ : ℝ,
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => κ * B z.2) := by
  obtain ⟨b, hB, hB₀, hBν, hBZero, hBLocal, hBTail, hBForm, hStat⟩ :=
    flat_halfspace_liouville_of_stationary_ancient_weak hd hs hs₁ hlower hupper
      K₀ hK htrans ν hν
  refine ⟨b, hB, hB₀, hBν, hBZero, hBLocal, hBTail, hBForm, ?_⟩
  intro u hu hZero γ hγ hγ₂ M hM hGrowth
  obtain ⟨v, hv, hRep⟩ := ancient_flat_halfspace_stationary_representative_exists
    hd hs hs₁ hlower hupper hγ.le hγ₂ K₀ hK htrans ν hν u hu hZero M hM.le hGrowth
  exact hStat u v hv hRep hu hZero γ hγ hγ₂ M hM hGrowth

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
