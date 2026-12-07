/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.LocalEnergyAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity

/-! Positive origin dilation of the stationary natural regional-energy carrier
and its actual bounded-domain HsZero equation. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- Origin dilation preserves the actual natural carrier, ellipticity and
every bounded measurable-domain homogeneous HsZero equation. Only the test
has global Hs membership; the original profile has regional energy and a
finite linear weighted tail. -/
theorem natural_stationary_dilation_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (R : ℝ) (hR : 0 < R) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let KR0 : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
    let uR : Space d → ℝ := fun x => u (S x)
    IsEllipticKernel s lower upper (fun _ : ℝ => KR0) ∧
      Continuous uR ∧
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) uR) ∧
      weightedTailNorm s uR < ⊤ ∧
      ∀ D : Set (Space d), Bornology.IsBounded D → MeasurableSet D →
        (∀ p : HsZero d s D,
          energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ q : HsZero d s (S ⁻¹' D),
          energyForm (fun _ : ℝ => KR0) 0 uR (Hs.toL2 s (q : Hs d s)) = 0 := by
  dsimp only
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  let KR0 : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
  let uR : Space d → ℝ := fun x => u (S x)
  have hkernel : IsEllipticKernel s lower upper (fun _ : ℝ => KR0) := by
    change IsEllipticKernel s lower upper
      (rescaleKernel (fun _ : ℝ => K0) s 0 (0 : Space d) R hR O)
    exact IsEllipticKernel.rescale hK 0 (0 : Space d) R hR O
  have hSzero : S (0 : Space d) = 0 := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hpre (L : ℝ) : S ⁻¹' ball (0 : Space d) (R * L) = ball (0 : Space d) L := by
    have h := spatialAffine_preimage_ball (0 : Space d) R hR O (0 : Space d) L
    change S ⁻¹' ball (S (0 : Space d)) (R * L) = ball (0 : Space d) L at h
    rw [hSzero] at h
    exact h
  have hlocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) uR := by
    intro L hL
    have h := MemLocalEnergy.comp_spatialAffine s 1
      (ball (0 : Space d) (R * L)) (ball (0 : Space d) (R * L))
      measurableSet_ball measurableSet_ball u (huLocal (R * L) (mul_pos hR hL))
      (0 : Space d) R hR O
    change MemLocalEnergy s (S ⁻¹' ball (0 : Space d) (R * L))
      (S ⁻¹' ball (0 : Space d) (R * L)) (fun x => 1 * u (S x)) at h
    rw [hpre L] at h
    simpa only [one_mul] using h
  have htail : weightedTailNorm s uR < ⊤ :=
    weightedTailNorm_spatialAffine_lt_top hd s hs0 u hucont.measurable hutail
      (0 : Space d) R hR O
  refine ⟨hkernel, hucont.comp S.continuous, hlocal, htail, ?_⟩
  intro D hDb hDm heq q
  obtain ⟨p, hp⟩ := exists_hsZero_of_spatialAffine s 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    D (0 : Space d) R hR O q
  have hpAE : (fun x => Hs.toL2 s (p : Hs d s) (S x)) =ᵐ[volume]
      (Hs.toL2 s (q : Hs d s) : Space d → ℝ) := by
    simpa only [one_mul] using hp
  have htime : timeAffine 0 R s hR 0 = 0 := by
    simp only [timeAffine_apply, mul_zero, add_zero]
  have hFi : Integrable
      (energyIntegrand (fun _ : ℝ => K0) (timeAffine 0 R s hR 0)
        u (Hs.toL2 s (p : Hs d s))) (volume : Measure (Space d × Space d)) := by
    rw [htime]
    exact natural_local_energy_hsZero_pair_integrable hd hs0 hK hlower hupper
      0 u hucont huLocal hutail D hDb hDm p
  have hscaled := energyForm_rescale_of_integrable (fun _ : ℝ => K0) s 1 1
    u (Hs.toL2 s (p : Hs d s)) 0 (0 : Space d) R hR O 0 hFi
  have hscaledKernel : energyFormScaledKernel (fun _ : ℝ => K0) s 0 (0 : Space d)
      R hR O = (fun _ : ℝ => KR0) := rfl
  rw [hscaledKernel, htime, heq p, mul_zero] at hscaled
  have hzeroPull : energyForm (fun _ : ℝ => KR0) 0 uR
      (fun x => Hs.toL2 s (p : Hs d s) (S x)) = 0 := by
    simpa only [one_mul] using hscaled
  have hcongr := energyForm_congr_ae (fun _ : ℝ => KR0) 0
    (EventuallyEq.rfl : uR =ᵐ[volume] uR) hpAE
  exact hcongr.symm.trans hzeroPull

/-- Simultaneous translation invariance of the actual kernel is preserved by
the literal positive origin dilation kernel, including its diagonal values. -/
theorem natural_stationary_dilation_kernel_translation_invariant
    {d : ℕ} (s : ℝ) (K0 : Space d → Space d → ℝ≥0∞)
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (R : ℝ) (hR : 0 < R) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let KR0 : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
    ∀ x y a : Space d, KR0 (x + a) (y + a) = KR0 x y := by
  dsimp only
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  have hadd (x a : Space d) : S (x + a) = S x + S a := by
    simp only [S, spatialAffine_apply, map_add, smul_add, zero_add]
  intro x y a
  change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S (x + a)) (S (y + a)) =
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
  rw [hadd, hadd, htrans]

end MathLeanDirichletHeatKernelBounds.Internal
