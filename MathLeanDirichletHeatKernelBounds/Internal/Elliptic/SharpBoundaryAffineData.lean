/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Normalized boundary data for the actual mixed source and global kernel condition. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Normalize the original weak equation, zero exterior and actual mixed
source on a physical cylinder. No boundedness of the input solution is
required for these change-of-variable identities. -/
theorem sharp_boundary_equation_affine_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K : Kernel d)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (q r : ℝ≥0∞) (u f : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let E := Ω ∩ B
    IsWeakSolution s K I E u f →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    let J₁ := Ioo (-1 : ℝ) 0
    let X := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    let Ω₁ := X ⁻¹' Ω
    let B₁ := ball (0 : Space d) 1
    let K₁ := rescaleKernel K s t₀ x₀ R hR O
    let U (z : SpaceTime d) := u (P z)
    let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
    let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
    IsWeakSolution s K₁ J₁ (Ω₁ ∩ B₁) U F ∧
      U =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
      mixedLpNorm q r J₁ (Ω₁ ∩ B₁) F = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ B) f := by
  intro I B E hu hZero J₁ X P Ω₁ B₁ K₁ U F β
  let A := timeAffine t₀ R s hR
  let E₁ := Ω₁ ∩ B₁
  have hI : A ⁻¹' I = J₁ := timeAffine_preimage_backwardInterval t₀ R s hR
  have hB : X ⁻¹' B = B₁ := by
    simpa only [X, B, B₁, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hE : X ⁻¹' E = E₁ := by
    rw [show E = Ω ∩ B from rfl, preimage_inter, hB]
  have hLocal : P ⁻¹' (I ×ˢ E) = J₁ ×ˢ E₁ := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' E) = _
    rw [hI, hE]
  have hExt : P ⁻¹' (I ×ˢ (B \ Ω)) = J₁ ×ˢ (B₁ \ Ω₁) := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' (B \ Ω)) = _
    rw [hI, preimage_sdiff, hB]
  have hEopen : IsOpen E := hΩ.inter isOpen_ball
  have hWeak : IsWeakSolution s K₁ J₁ E₁ U F := by
    have h := IsWeakSolution.rescale hd s hs K I E u f hu t₀ x₀ R 1 hR one_pos O
    change IsWeakSolution s K₁ (A ⁻¹' I) (X ⁻¹' E)
      (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun z => (R ^ (2 * s) / 1) * f (P z)) at h
    simpa only [hI, hE, inv_one, one_mul, div_one, U, F] using h
  have hZero₁ : U =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (B \ Ω)) hZero
    change U =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ (B \ Ω)))] 0 at h
    rwa [hExt] at h
  refine ⟨hWeak, hZero₁, ?_⟩
  have hfM := hu.2.2.2.2.1
  let g := hfM.mk f
  have hg : Measurable g := hfM.measurable_mk
  have he : f =ᵐ[volume.restrict (I ×ˢ E)] g := hfM.ae_eq_mk
  have hfP : F =ᵐ[volume.restrict (J₁ ×ˢ E₁)] fun z => R ^ (2 * s) * g (P z) := by
    rw [← hLocal]
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ E) he
    filter_upwards [h] with z hz
    change f (P z) = g (P z) at hz
    simp only [F, hz]
  have hFormula := mixedLpNorm_rescaled_forcing_rpow q r I E measurableSet_Ioo hEopen.measurableSet
    g hg t₀ x₀ R s 1 hR one_pos O
  change mixedLpNorm q r (A ⁻¹' I) (X ⁻¹' E) (fun z => (R ^ (2 * s) / 1) * g (P z)) = _ at hFormula
  rw [hI, hE, div_one] at hFormula
  change mixedLpNorm q r J₁ E₁ F = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I E f
  rw [mixedLpNorm_congr_ae q r J₁ E₁ hfP, hFormula, ← mixedLpNorm_congr_ae q r I E he]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  dsimp only [β]
  ring

/-- Restrict and normalize a physical boundary cylinder. The actual forcing
has its exact mixed-norm scale on the physical subpatch, and the normalized
whole-space height is bounded by the original height. -/
theorem sharp_boundary_affine_data_on_region
    {d : ℕ} (hd : 0 < d) {s σ lower upper : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (J : Set ℝ) (V : Set (Space d))
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (q r : ℝ≥0∞) (u f : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let D := Ω ∩ V
    let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
    I ⊆ J → B ⊆ V →
    IsHolderKernelOn s σ upper (J ×ˢ univ) K →
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (V \ Ω))] 0 →
    M < ∞ →
    let J₁ := Ioo (-1 : ℝ) 0
    let X := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    let Ω₁ := X ⁻¹' Ω
    let B₁ := ball (0 : Space d) 1
    let K₁ := rescaleKernel K s t₀ x₀ R hR O
    let U (z : SpaceTime d) := u (P z)
    let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
    let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
    IsWeakSolution s K₁ J₁ (Ω₁ ∩ B₁) U F ∧
      IsEllipticKernel s lower upper K₁ ∧
      IsHolderKernelOn s σ upper (J₁ ×ˢ univ) K₁ ∧
      U =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
      eLpNorm U ∞ (volume.restrict (J₁ ×ˢ univ)) ≤ M ∧
      mixedLpNorm q r J₁ (Ω₁ ∩ B₁) F = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ B) f := by
  intro I B D M hIJ hB₀ hKH hu hZero hM J₁ X P Ω₁ B₁ K₁ U F β
  let A := timeAffine t₀ R s hR
  let E := Ω ∩ B
  have hI : A ⁻¹' I = J₁ := timeAffine_preimage_backwardInterval t₀ R s hR
  have hFull : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J₁ ×ˢ univ := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' (univ : Set (Space d))) = _
    rw [hI, preimage_univ]
  have hEopen : IsOpen E := hΩ.inter isOpen_ball
  have hED : E ⊆ D := inter_subset_inter_right _ hB₀
  have hu₀ := IsWeakSolution.restrict s K J I D E u f hu isOpen_Ioo hIJ hEopen hED
  have hZero₀ : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ (sdiff_subset_sdiff_left hB₀)) hZero
  obtain ⟨hWeak, hZero₁, hSource⟩ := sharp_boundary_equation_affine_data
    hd hs Ω hΩ K t₀ x₀ R hR O q r u f hu₀ hZero₀
  have hFullSub : J₁ ×ˢ (univ : Set (Space d)) ⊆ P ⁻¹' (J ×ˢ univ) := by
    calc
      J₁ ×ˢ (univ : Set (Space d)) = P ⁻¹' (I ×ˢ univ) := hFull.symm
      _ ⊆ P ⁻¹' (J ×ˢ univ) := preimage_mono (Set.prod_mono hIJ le_rfl)
  have hKH₁ : IsHolderKernelOn s σ upper (J₁ ×ˢ univ) K₁ := by
    have h := IsHolderKernelOn.rescale hKH hs hσ hupper t₀ x₀ R hR hR₁ O
    intro t x y hx hy
    exact h t x y (hFullSub hx) (hFullSub hy)
  have huBound := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM
  have hHeight : ∀ᵐ z ∂volume.restrict (J₁ ×ˢ (univ : Set (Space d))), |U z| ≤ M.toReal := by
    rw [← hFull]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ univ)
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ le_rfl) huBound)
  have hNorm : eLpNorm U ∞ (volume.restrict (J₁ ×ˢ univ)) ≤ M := by
    rw [eLpNorm_exponent_top hWeak.2.2.2.1, ← ENNReal.ofReal_toReal hM.ne]
    exact eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hHeight)
  refine ⟨hWeak, IsEllipticKernel.rescale hK t₀ x₀ R hR O, hKH₁, hZero₁, hNorm, hSource⟩

/-- Normalize a subcylinder of the unit boundary patch by a parabolic scaling and spatial
isometry. -/
theorem sharp_boundary_affine_data
    {d : ℕ} (hd : 0 < d) {s σ lower upper : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (q r : ℝ≥0∞) (u f : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let D := Ω ∩ ball (0 : Space d) 1
    let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
    I ⊆ J → B ⊆ ball 0 1 →
    IsHolderKernelOn s σ upper (J ×ˢ univ) K →
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
    M < ∞ →
    let X := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    let Ω₁ := X ⁻¹' Ω
    let B₁ := ball (0 : Space d) 1
    let K₁ := rescaleKernel K s t₀ x₀ R hR O
    let U (z : SpaceTime d) := u (P z)
    let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
    let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
    IsWeakSolution s K₁ J (Ω₁ ∩ B₁) U F ∧
      IsEllipticKernel s lower upper K₁ ∧
      IsHolderKernelOn s σ upper (J ×ˢ univ) K₁ ∧
      U =ᵐ[volume.restrict (J ×ˢ (B₁ \ Ω₁))] 0 ∧
      eLpNorm U ∞ (volume.restrict (J ×ˢ univ)) ≤ M ∧
      mixedLpNorm q r J (Ω₁ ∩ B₁) F = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ B) f :=
  sharp_boundary_affine_data_on_region hd hs hσ hupper Ω hΩ (Ioo (-1) 0) (ball 0 1)
    K hK t₀ x₀ R hR hR₁ O q r u f

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
