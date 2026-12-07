/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineNonnegativeTests
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSobolevLiouville

/-! The scalar weak half-line classification on the global energy carrier. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set
open scoped ENNReal

/-- A global scalar Sobolev solution, zero on the negative half-line and weakly
harmonic on bounded positive intervals for an even elliptic displacement kernel,
vanishes almost everywhere. The equation uses nonnegative scalar Sobolev tests
and the support-restricted full pairing of the cited weak formulation. -/
theorem scalar_halfline_weak_sobolev_vanishes {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k)
    (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (u : ℝ → ℝ) (huL2 : MemLp u 2 volume)
    (huEnergy : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
      ((u z.1 - u z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hz : u =ᵐ[volume.restrict (Iic 0)] 0)
    (hweak : ∀ (R : ℝ), 0 < R → ∀ (φ : ℝ → ℝ),
      MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo 0 R, φ x = 0) →
      (∫ z : ℝ × ℝ in ((Ioo 0 R)ᶜ ×ˢ (Ioo 0 R)ᶜ)ᶜ,
        (u z.1 - u z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0) : u =ᵐ[volume] 0 := by
  let K : Kernel 1 := fun _ x y => k (x 0 - y 0)
  have hK : IsEllipticKernel s lower upper K :=
    (one_dimensional_displacement_kernel k hk heven hkBounds).1
  exact halfline_global_sobolev_harmonic_vanishes hs hs₁ hlower hupper K hK 0 u
    huL2 huEnergy hz (halfline_nonnegative_scalar_tests_to_signed_energyForm
      hlower hupper k hk heven hkBounds u huL2 huEnergy hweak)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
