/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorBoundedCampanatoClosedTop
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! The original buffered equation, bounded data, and ordinary tail in unit coordinates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Change variables in the original bounded interior equation. The ordinary
tail is invariant and the original mixed source has its exact scaling. -/
theorem publicWeak_interior_campanato_unit_data
    {d : ℕ} (hd : 0 < d) {s σ lower upper : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (hKH : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K)
    (q r : ℝ≥0∞) (u f : SpaceTime d → ℝ) (M T : ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let J := Ioo (-1 : ℝ) 0
    let E := ball (0 : Space d) 1
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine t₀ x₀ R s hR O
    let K₁ := rescaleKernel K s t₀ x₀ R hR O
    let U (z : SpaceTime d) := u (P z)
    let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
    let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
    IsWeakSolution s K I B u f →
    (∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z| ≤ M) →
    (∀ᵐ t ∂volume.restrict I, tail s R x₀ u t ≤ ENNReal.ofReal T) →
    IsWeakSolution s K₁ J E U F ∧ IsEllipticKernel s lower upper K₁ ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ ∧
      (∀ᵐ z ∂volume.restrict (J ×ˢ E), |U z| ≤ M) ∧
      (∀ᵐ t ∂volume.restrict J, tail s 1 (0 : Space d) U t ≤ ENNReal.ofReal T) ∧
      mixedLpNorm q r J E F = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I B f := by
  intro I B J E O P K₁ U F β hu hM hT
  let A := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  have hI : A ⁻¹' I = J := timeAffine_preimage_backwardInterval t₀ R s hR
  have hB : S ⁻¹' B = E := by
    simpa only [S, B, E, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hPB : P ⁻¹' (I ×ˢ B) = J ×ˢ E := by
    change (A ⁻¹' I) ×ˢ (S ⁻¹' B) = _
    rw [hI, hB]
  have hPU : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (A ⁻¹' I) ×ˢ (S ⁻¹' (univ : Set (Space d))) = _
    rw [hI, preimage_univ]
  have hWeak : IsWeakSolution s K₁ J E U F := by
    have hw := IsWeakSolution.rescale hd s hs K I B u f hu t₀ x₀ R 1 hR one_pos O
    change IsWeakSolution s K₁ (A ⁻¹' I) (S ⁻¹' B)
      (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun z => (R ^ (2 * s) / 1) * f (P z)) at hw
    simpa only [hI, hB, inv_one, one_mul, div_one, U, F] using hw
  have hKH₁ : IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ := by
    have hh := IsHolderKernelOn.rescale hKH hs hσ hupper t₀ x₀ R hR hR₁ O
    rw [spacetimeAffine_preimage_cylinder t₀ x₀ R s hR O] at hh
    simpa only [cylinder, Real.one_rpow, univ_inter] using hh
  have hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ E), |U z| ≤ M := by
    rw [← hPB]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ B) hM
  have hTail : ∀ᵐ t ∂volume.restrict J, tail s 1 (0 : Space d) U t ≤ ENNReal.ofReal T := by
    have hUm := hu.2.2.2.1
    let v := hUm.mk u
    have hv : Measurable v := hUm.measurable_mk
    have hEq : ∀ᵐ t ∂volume.restrict I, tail s R x₀ u t = tail s R x₀ v t := by
      filter_upwards [ae_slices_of_ae_spacetime_restrict hUm.ae_eq_mk] with t ht
      apply tail_congr_ae s R x₀ t
      change ∀ᵐ x : Space d ∂volume, u (t, x) = v (t, x)
      simpa only [Measure.restrict_univ] using ht
    have hVT := hT.mp (hEq.mono fun _ he hb => he ▸ hb)
    have hPull : ∀ᵐ t ∂volume.restrict J, tail s R x₀ v (A t) ≤ ENNReal.ofReal T := by
      rw [← hI]
      exact timeAffine_ae_pull t₀ R s hR I hVT
    have hUEq : U =ᵐ[volume.restrict (J ×ˢ (univ : Set (Space d)))] fun z => v (P z) := by
      rw [← hPU]
      exact spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ univ) hUm.ae_eq_mk
    filter_upwards [hPull, ae_slices_of_ae_spacetime_restrict hUEq] with t ht he
    have hSame : tail s 1 (0 : Space d) U t =
        tail s 1 (0 : Space d) (fun z => v (P z)) t := by
      apply tail_congr_ae s 1 0 t
      change ∀ᵐ x : Space d ∂volume, U (t, x) = v (P (t, x))
      simpa only [Measure.restrict_univ] using he
    have hScale := tail_spatialAffine hd s hs v hv t₀ x₀ R hR O t (0 : Space d) 1 one_pos
    change tail s 1 (0 : Space d) (fun z => v (P z)) t = tail s (R * 1) (S 0) v (A t) at hScale
    have hCenter : S 0 = x₀ := by
      simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
    rw [hSame, hScale, mul_one, hCenter]
    exact ht
  refine ⟨hWeak, IsEllipticKernel.rescale hK t₀ x₀ R hR O, hKH₁, hHeight, hTail, ?_⟩
  have hfM := hu.2.2.2.2.1
  let g := hfM.mk f
  have hg : Measurable g := hfM.measurable_mk
  have he : f =ᵐ[volume.restrict (I ×ˢ B)] g := hfM.ae_eq_mk
  have hfP : F =ᵐ[volume.restrict (J ×ˢ E)] fun z => R ^ (2 * s) * g (P z) := by
    rw [← hPB]
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ B) he
    filter_upwards [h] with z hz
    change f (P z) = g (P z) at hz
    simp only [F, hz]
  have hFormula := mixedLpNorm_rescaled_forcing_rpow q r I B measurableSet_Ioo measurableSet_ball
    g hg t₀ x₀ R s 1 hR one_pos O
  change mixedLpNorm q r (A ⁻¹' I) (S ⁻¹' B) (fun z => (R ^ (2 * s) / 1) * g (P z)) = _ at hFormula
  rw [hI, hB, div_one] at hFormula
  rw [mixedLpNorm_congr_ae q r J E hfP, hFormula, ← mixedLpNorm_congr_ae q r I B he]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  dsimp only [β]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
