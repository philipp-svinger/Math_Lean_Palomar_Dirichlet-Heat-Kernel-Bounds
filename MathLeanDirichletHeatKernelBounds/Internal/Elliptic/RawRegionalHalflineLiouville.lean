/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalSubcriticalRigidity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalHalflineNonnegativeTests
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughPhysicalHalflineHolder

/-! Scalar homogeneous equations with regional Sobolev energy on every centered interval. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- The original nonnegative scalar tests and regional energy give continuous
representatives on every centered interval, including the interface at zero. -/
theorem raw_homogeneous_halfline_local_representatives
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hlocal : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hTail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hweak : ∀ R : ℝ, 0 < R →
      let J := Ioo (0 : ℝ) R
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ J, φ x = 0) →
        (∫ z : ℝ × ℝ in (Jᶜ ×ˢ Jᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0) :
    ∀ R : ℝ, 0 < R → ∃ w : ℝ → ℝ,
      ContinuousOn w (Ioo (-R) R) ∧ v =ᵐ[volume.restrict (Ioo (-R) R)] w := by
  obtain ⟨_, _, hHolder⟩ := rough_forced_halfline_interval_holder_exists hs hs₁ hlower hupper
  intro R hR
  obtain ⟨hL2, henergy⟩ := hlocal (2 * R) (by positivity)
  obtain ⟨w, hw, hvw, _, _⟩ := hHolder k hk heven hkBounds R hR v 0 hv hL2 henergy
    hTail hz MemLp.zero (by
      intro I φ hφ hE hnonneg hsupp
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using
        hweak (2 * R) (by positivity) φ hφ hE hnonneg hsupp)
  exact ⟨w, hw, hvw⟩

/-- Every regional scalar weak solution vanishes almost everywhere when its
growth at infinity is bounded by a power strictly below the order s. -/
theorem raw_halfline_regional_subcritical_liouville
    {s β lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hβ : β < s)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hlocal : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hTail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hweak : ∀ R : ℝ, 0 < R →
      let J := Ioo (0 : ℝ) R
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ J, φ x = 0) →
        (∫ z : ℝ × ℝ in (Jᶜ ×ˢ Jᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|}, |v x| ≤ M * (1 + |x| ^ β)) :
    v =ᵐ[volume] 0 := by
  obtain ⟨hK, ht⟩ := one_dimensional_displacement_kernel k hk heven hkBounds
  exact raw_halfline_subcritical_liouville_of_local_representatives hs hs₁ hlower hupper
    hβ _ hK ht v hlocal hz (fun R hR p =>
      (raw_halfline_nonnegative_tests_to_signed_energyForm hs hlower hupper k hk heven
        hkBounds v hv hlocal hTail hweak R hR p).2)
    (raw_homogeneous_halfline_local_representatives hs hs₁ hlower hupper k hk heven
      hkBounds v hv hlocal hTail hz hweak) M hM hgrowth

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
