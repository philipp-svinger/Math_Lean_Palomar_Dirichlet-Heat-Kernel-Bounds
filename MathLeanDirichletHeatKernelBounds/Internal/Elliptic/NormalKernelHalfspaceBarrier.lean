/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalKernelHalflineBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentProjectedKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.NormalProfileGrowthTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NormalProfileLocalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSmoothLocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NormalProfilePairingReduction
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NormalMarginalHsZeroTest

/-! Ordinary existence of a normal-profile half-space barrier with an actual
smooth-test weak equation. All pair integrability used in dimension reduction
is derived from the chosen profile's local energy and weighted tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal NNReal InnerProductSpace

/-- Structural constants, chosen before the kernel and unit normal, control
one literal normal-profile barrier. It has finite ambient weighted tail,
actual regional energy and a zero pairing against every signed smooth compact
test in the positive half-space. This is an existence statement for the weak
equation; it makes no uniqueness or pointwise-operator assertion. -/
theorem exists_elliptic_kernel_normal_profile_smooth_weak_barrier
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
        ∃ b : Space 1 → ℝ,
          let B : Space d → ℝ := fun x =>
            b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
          Continuous B ∧
            (∀ x, 0 ≤ B x) ∧
            (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
            (∀ x y, inner ℝ x ν ≤ inner ℝ y ν → B x ≤ B y) ∧
            (∀ x, 0 < inner ℝ x ν →
              c * (inner ℝ x ν) ^ s ≤ B x ∧ B x ≤ C * (inner ℝ x ν) ^ s) ∧
            (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
            weightedTailNorm s B < ⊤ ∧
            (∀ R : ℝ, 0 < R →
              MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) B) ∧
            ∀ (φ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
              HasCompactSupport φ → tsupport φ ⊆ {x : Space d | 0 < inner ℝ x ν} →
              energyForm (fun _ : ℝ => K0) 0 B φ = 0 := by
  classical
  obtain ⟨c₀, hc₀, _hc₀formula, hprojectFactory⟩ :=
    exists_tangent_projected_elliptic_kernel_constant hd hs0
  have hlower1 : 0 < c₀ * lower := mul_pos hc₀ hlower
  have hupper1 : c₀ * lower ≤ c₀ * upper := mul_le_mul_of_nonneg_left hupper hc₀.le
  obtain ⟨c, C, hc, hC, hbarrierFactory⟩ :=
    exists_one_dimensional_kernel_halfline_barrier hs0 hs1 hlower1 hupper1
  refine ⟨c, C, hc, hC, ?_⟩
  intro K0 hK htrans ν hν
  let k1 : Space 1 → Space 1 → ℝ≥0∞ := fun x y =>
    ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + (y 0 - x 0) • ν)
  have hproject := hprojectFactory lower upper hlower hupper K0 hK htrans ν hν
  have hK1 : IsEllipticKernel s (c₀ * lower) (c₀ * upper) (fun _ : ℝ => k1) := hproject.1
  have htrans1 : ∀ x y a : Space 1, k1 (x + a) (y + a) = k1 x y :=
    fun x y a => hproject.2.1 0 x y a
  obtain ⟨b, hbcont, hbnonneg, hbzero, hbmono, hbholder, hbpowers,
    _hbtail, hblocal, hbharmonic⟩ := hbarrierFactory k1 hK1 htrans1
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  obtain ⟨hBcont, hBnonneg, hBzero, hBmono, hBpowers, hBholder, hBtail⟩ :=
    normal_profile_lift_growth_tail hd hs0 hs1 ν hν b c C hc hC
      hbcont hbnonneg hbzero hbmono hbholder hbpowers
  have hBlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) B :=
    normal_profile_lift_memLocalEnergy hd hs0 hs1 ν hν b hbcont hblocal
  refine ⟨b, hBcont, hBnonneg, hBzero, hBmono, hBpowers, hBholder, hBtail, hBlocal, ?_⟩
  intro φ hφ hφcompact hφsupport
  have hAmbientL1 : Integrable (energyIntegrand (fun _ : ℝ => K0) 0 B φ)
      (volume : Measure (Space d × Space d)) :=
    compact_smooth_local_energy_pairing_integrable hd hs0 hs1 hK hlower hupper
      0 B φ hBcont hBlocal hBtail hφ hφcompact
  let Phi : Space 1 → ℝ := fun x =>
    ∫ z : TangentPlane ν, φ ((z : Space d) + (x 0) • ν)
  have hreduce := normal_profile_energy_pairing_reduction_of_integrable
    hd hs0 hlower hupper ν hν K0 hK htrans b φ hφ.continuous hφcompact hAmbientL1
  obtain ⟨_hsections, _L, _hLip, _hPhiCompact, _hPhiHs, a, r, hr, hball, p, hp⟩ :=
    exists_normal_marginal_hsZero_test hd hs0 hs1 ν hν φ hφ hφcompact hφsupport
  have hlineZero : energyForm (fun _ : ℝ => k1) 0 b (Hs.toL2 s (p : Hs 1 s)) = 0 :=
    hbharmonic a r hr (fun x hx => hball hx) p
  have hPhiRep : (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] Phi := hp
  have hrepresentatives : energyForm (fun _ : ℝ => k1) 0 b (Hs.toL2 s (p : Hs 1 s)) =
      energyForm (fun _ : ℝ => k1) 0 b Phi :=
    energyForm_congr_ae (fun _ : ℝ => k1) 0
      (Filter.Eventually.of_forall (fun _ : Space 1 => rfl)) hPhiRep
  have hPhiZero : energyForm (fun _ : ℝ => k1) 0 b Phi = 0 :=
    hrepresentatives.symm.trans hlineZero
  exact hreduce.2.trans hPhiZero

end MathLeanDirichletHeatKernelBounds.Internal
