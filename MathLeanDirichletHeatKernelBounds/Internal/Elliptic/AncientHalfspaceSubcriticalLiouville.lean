/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceStationarity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceSubcriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AncientStationaryProfile

/-! Below order (s), the limiting ancient parabolic boundary profile
vanishes. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- Subcritical growth on the actual ancient cylinders forces a signed
homogeneous half-space solution to vanish. -/
theorem ancient_weak_halfspace_subcritical_liouville
    {d : ℕ} (hd : 0 < d) {s lower upper β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ : β < s)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (htrans : ∀ x y a : Space d, K (x + a) (y + a) = K x y)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ)
    (hWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u 0)
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hGrowth : ∀ R : ℝ, 1 ≤ R →
      eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (M * R ^ β)) :
    u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] 0 := by
  have hβ₂ : β < 2 * s := by linarith only [hβ, hs]
  obtain ⟨v, hv, hRep⟩ := ancient_flat_halfspace_stationary_representative_exists
    hd hs hs₁ hlower hupper hβ₀ hβ₂ K hK htrans ν hν u hWeak hZero M hM hGrowth
  obtain ⟨hvZero, hvLocal, _, hvForm⟩ := stationary_halfspace_natural_data_of_ancient_weak
    hs K ν hν u v hv hRep hWeak hZero
  have hvGrowth := stationary_spatial_growth_of_ancient_cylinders hs hβ₀ hM u v hv hRep hGrowth
  have hvEq := flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper hβ₀ hβ
    K hK htrans ν hν v hv hvLocal hvZero hvForm (M * 2 ^ β) (by positivity) hvGrowth
  filter_upwards [hRep] with z hz
  simp only [hz, hvEq, Pi.zero_apply]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
