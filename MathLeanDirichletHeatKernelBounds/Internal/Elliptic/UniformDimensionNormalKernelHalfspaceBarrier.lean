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
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Ring

/-! Dimension-uniform structural power and Hölder constants for ordinary
normal-profile smooth weak barrier existence. The actual projected kernel
is normalized before applying the one-dimensional existence theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal NNReal InnerProductSpace

private theorem uniformNormal_normalized_elliptic
    {m : ℕ} {s lower upper c₀ : ℝ} (hc₀ : 0 < c₀)
    (k : Space m → Space m → ℝ≥0∞)
    (hk : IsEllipticKernel s (c₀ * lower) (c₀ * upper) (fun _ : ℝ => k)) :
    IsEllipticKernel s lower upper
      (fun (_ : ℝ) x y => ENNReal.ofReal (1 / c₀) * k x y) := by
  have hi : 0 ≤ 1 / c₀ := div_nonneg zero_le_one hc₀.le
  have hnormalize (a den : ℝ) :
      ENNReal.ofReal (1 / c₀) * ENNReal.ofReal (c₀ * a / den) = ENNReal.ofReal (a / den) := by
    rw [← ENNReal.ofReal_mul hi]
    congr 1
    calc
      (1 / c₀) * (c₀ * a / den) = ((1 / c₀) * c₀) * (a / den) := by ring
      _ = a / den := by rw [one_div, inv_mul_cancel₀ hc₀.ne', one_mul]
  refine ⟨measurable_const.mul hk.1, ?_, ?_⟩
  · intro t x y
    change ENNReal.ofReal (1 / c₀) * k x y = ENNReal.ofReal (1 / c₀) * k y x
    exact congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (1 / c₀) * z) (hk.2.1 t x y)
  · intro t x y hxy
    obtain ⟨hl, hu⟩ := hk.2.2 t x y hxy
    constructor
    · simpa only [hnormalize] using mul_le_mul_right hl (ENNReal.ofReal (1 / c₀))
    · simpa only [hnormalize] using mul_le_mul_right hu (ENNReal.ofReal (1 / c₀))

private theorem uniformNormal_energyForm_kernel_mul
    {m : ℕ} (c : ℝ) (hc : 0 ≤ c) (K : Kernel m) (t : ℝ)
    (u v : Space m → ℝ) :
    energyForm (fun τ x y => ENNReal.ofReal c * K τ x y) t u v = c * energyForm K t u v := by
  unfold energyForm
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  have hpoint (x y : Space m) :
      (u x - u y) * (v x - v y) * (c * (K t x y).toReal) =
        c * ((u x - u y) * (v x - v y) * (K t x y).toReal) := by ring
  simp_rw [hpoint, integral_const_mul]
  ring

/-- The structural power and global Hölder constants are chosen before the
ambient dimension itself. The actual desired kernel and normal then admit
one normal profile with local energy, finite tail and the smooth weak equation.
This is ordinary weak existence, without uniqueness or a pointwise operator. -/
theorem exists_elliptic_kernel_normal_profile_smooth_weak_barrier_uniform_dimension
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d →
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
  obtain ⟨c, C, hc, hC, hbarrierFactory⟩ :=
    exists_one_dimensional_kernel_halfline_barrier hs0 hs1 hlower hupper
  refine ⟨c, C, hc, hC, ?_⟩
  intro d hd K0 hK htrans ν hν
  obtain ⟨c₀, hc₀, _hc₀formula, hprojectFactory⟩ :=
    exists_tangent_projected_elliptic_kernel_constant hd hs0
  let k1 : Space 1 → Space 1 → ℝ≥0∞ := fun x y =>
    ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + (y 0 - x 0) • ν)
  let kn : Space 1 → Space 1 → ℝ≥0∞ := fun x y => ENNReal.ofReal (1 / c₀) * k1 x y
  have hproject := hprojectFactory lower upper hlower hupper K0 hK htrans ν hν
  have hK1 : IsEllipticKernel s (c₀ * lower) (c₀ * upper) (fun _ : ℝ => k1) := hproject.1
  have htrans1 : ∀ x y a : Space 1, k1 (x + a) (y + a) = k1 x y :=
    fun x y a => hproject.2.1 0 x y a
  have hKn : IsEllipticKernel s lower upper (fun _ : ℝ => kn) :=
    uniformNormal_normalized_elliptic hc₀ k1 hK1
  have htransn : ∀ x y a : Space 1, kn (x + a) (y + a) = kn x y := by
    intro x y a
    dsimp only [kn]
    rw [htrans1 x y a]
  have hcancel : ENNReal.ofReal c₀ * ENNReal.ofReal (1 / c₀) = 1 := by
    rw [← ENNReal.ofReal_mul hc₀.le]
    have hreal : c₀ * (1 / c₀) = 1 := by rw [one_div, mul_inv_cancel₀ hc₀.ne']
    rw [hreal, ENNReal.ofReal_one]
  have hreconstruct (x y : Space 1) : k1 x y = ENNReal.ofReal c₀ * kn x y := by
    dsimp only [kn]
    rw [← mul_assoc, hcancel, one_mul]
  have hkernel : (fun _ : ℝ => k1) =
      (fun (_ : ℝ) (x y : Space 1) => ENNReal.ofReal c₀ * kn x y) := by
    funext t x y
    exact hreconstruct x y
  obtain ⟨b, hbcont, hbnonneg, hbzero, hbmono, hbholder, hbpowers,
    _hbtail, hblocal, hbharmonic⟩ := hbarrierFactory kn hKn htransn
  have hprojectedHarmonic (a : Space 1) (r : ℝ) (hr : 0 < r)
      (hpositive : ∀ x ∈ ball a r, 0 < x 0) (p : HsZero 1 s (ball a r)) :
      energyForm (fun _ : ℝ => k1) 0 b (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    rw [hkernel, uniformNormal_energyForm_kernel_mul c₀ hc₀.le (fun _ : ℝ => kn)]
    rw [hbharmonic a r hr hpositive p, mul_zero]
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
    hprojectedHarmonic a r hr (fun x hx => hball hx) p
  have hPhiRep : (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] Phi := hp
  have hrepresentatives : energyForm (fun _ : ℝ => k1) 0 b (Hs.toL2 s (p : Hs 1 s)) =
      energyForm (fun _ : ℝ => k1) 0 b Phi :=
    energyForm_congr_ae (fun _ : ℝ => k1) 0
      (Filter.Eventually.of_forall (fun _ : Space 1 => rfl)) hPhiRep
  have hPhiZero : energyForm (fun _ : ℝ => k1) 0 b Phi = 0 :=
    hrepresentatives.symm.trans hlineZero
  exact hreduce.2.trans hPhiZero

end MathLeanDirichletHeatKernelBounds.Internal
