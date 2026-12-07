/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierDifferenceUniformOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.GlobalSpatialCampanatoFromL1

/-! Linear Hölder closeness for the exact stationary exterior profiles. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Kim's linear boundary and interior estimates, followed by the
Campanato argument for the original continuous difference. -/
theorem barrier_difference_global_holder_bound_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : MemHs s g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a : Space d, K₁ (x + a) (y + a) = K₁ x y) →
        (∀ x y a : Space d, K₂ (x + a) (y + a) = K₂ x y) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ → Continuous u₁ → Continuous u₂ →
        (∀ z ∈ frontier D, u₁ z = 0) →
        u₁ =ᵐ[volume.restrict Dᶜ] g → u₂ =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u₁ x| ≤ M) → (∀ x y, |u₁ x - u₁ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x y : Space d,
        |(u₁ x - u₂ x) - (u₁ y - u₂ y)| ≤ C * γ * (1 + H + M) * ‖x - y‖ ^ (s - ε) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨r₀, A, hr₀, _, hA, hOsc⟩ :=
    barrier_difference_global_l1_oscillation_bound_exists hs hs₁ hds hlower hupper
      hα hε hεs D hD hSmall g hg
  obtain ⟨P, hP, hHolder⟩ := global_spatial_holder_of_l1_oscillation_exists
    hd (sub_pos.mpr hεs) hr₀
  refine ⟨2 * P * A, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC₁ huC₂ huZero
    hg₁ hg₂ hEq₁ hEq₂ H M hH hM hBound hCs x y
  obtain ⟨hInt, hL1, hOsc⟩ := hOsc K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose
    u₁ u₂ hu₁ hu₂ huC₁ huZero hg₁ hg₂ hEq₁ hEq₂ H M hH hM hBound hCs
  let L := A * γ * (1 + H + M)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have h := hHolder (u₁ - u₂) (huC₁.sub huC₂) hInt L L hL hL hL1 hOsc x y
  refine h.trans_eq ?_
  dsimp only [L]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
