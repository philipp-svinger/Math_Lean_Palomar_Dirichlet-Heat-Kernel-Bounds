/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RawForcedHalflineTests
import Mathlib.Tactic.Linarith

/-! Original nonnegative scalar tests for the homogeneous regional half-line equation. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- The original nonnegative scalar Sobolev tests at every positive radius give
the signed homogeneous graph equation. For a test on `(0,R)` the regional energy
on `(-2R,2R)` gives the buffer for absolute integrability. -/
theorem raw_halfline_nonnegative_tests_to_signed_energyForm
    {s lower upper : ℝ} (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hlocal : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hTail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hweak : ∀ R : ℝ, 0 < R →
      let J := Ioo (0 : ℝ) R
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ J, φ x = 0) →
        (∫ z : ℝ × ℝ in (Jᶜ ×ˢ Jᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0) :
    let K : Kernel 1 := fun _ x y => k (x 0 - y 0)
    let u : Space 1 → ℝ := fun x => v (x 0)
    ∀ R : ℝ, 0 < R → ∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
      let q : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
      Integrable (energyIntegrand K 0 u q) (volume : Measure (Space 1 × Space 1)) ∧
        energyForm K 0 u q = 0 := by
  intro K u R hR p q
  have hlarge : R < 2 * R := by linarith only [hR]
  obtain ⟨hvL2, hvEnergy⟩ := hlocal (2 * R) (hR.trans hlarge)
  have hzero : MemLp (0 : ℝ → ℝ) ⊤ (volume.restrict (Ioo 0 (2 * R))) := MemLp.zero
  have htest := raw_forced_halfline_nonnegative_tests_to_signed_energyForm
    hs hlower hupper hR hlarge k hk heven hkBounds v 0 hv hvL2 hvEnergy hTail hzero (by
      intro I φ hφ hφEnergy hφNonneg hφSupport _ _
      let J := Ioo (0 : ℝ) R
      let A : Set (ℝ × ℝ) := (Iᶜ ×ˢ Iᶜ)ᶜ
      let B : Set (ℝ × ℝ) := (Jᶜ ×ˢ Jᶜ)ᶜ
      let pair (z : ℝ × ℝ) :=
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal
      have hJI : J ⊆ I := Ioo_subset_Ioo le_rfl hlarge.le
      have hBA : B ⊆ A := by
        intro z hz hout
        have hI : z ∈ Iᶜ ×ˢ Iᶜ := hout
        exact hz ⟨fun hx => hI.1 (hJI hx), fun hy => hI.2 (hJI hy)⟩
      have hA : MeasurableSet A := (measurableSet_Ioo.compl.prod measurableSet_Ioo.compl).compl
      have hcut : (∫ z in A, pair z) = ∫ z in B, pair z := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hBA ?_
        intro z hz
        have hout : z ∈ Jᶜ ×ˢ Jᶜ := by
          simpa only [B, mem_compl_iff, not_not] using hz.2
        simp only [pair, hφSupport z.1 hout.1, hφSupport z.2 hout.2, sub_self, mul_zero, zero_mul]
      have hpair : (∫ z in B, pair z) = 0 := hweak R hR φ hφ hφEnergy hφNonneg hφSupport
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hcut.trans hpair) p
  exact ⟨htest.1, by
    simpa only [Pi.zero_apply, mul_zero, zero_mul, integral_zero] using htest.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
