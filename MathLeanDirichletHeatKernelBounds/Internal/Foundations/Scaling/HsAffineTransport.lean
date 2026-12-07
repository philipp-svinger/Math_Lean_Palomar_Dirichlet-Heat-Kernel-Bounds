/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Affine transport of the actual Sobolev correction class.

These are internal steps for the rescaled competitors in Ros-Oton--Weidner,
main.tex 1140--1185. No global Sobolev hypothesis is placed on the exterior
datum: only the correction belongs to this space.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Positive-radius affine pullback preserves actual Sobolev membership for
every real amplitude, including zero. -/
theorem MemHs.comp_spatialAffine (s a : ℝ) {v : Space d → ℝ}
    (hv : MemHs s v) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MemHs s (fun x => a * v (spatialAffine x₀ R hR O x)) := by
  let S := spatialAffine x₀ R hR O
  have hm : MemLp v 2 (Measure.map S (volume : Measure (Space d))) := by
    rw [spatialAffine_map_volume]
    exact hv.1.smul_measure ENNReal.ofReal_ne_top
  have hL : MemLp (fun x => v (S x)) 2 (volume : Measure (Space d)) :=
    hm.comp_of_map S.continuous.measurable.aemeasurable
  have hE : fractionalEnergy s univ univ (fun x => v (S x)) < ∞ := by
    rw [fractionalEnergy_full_spatialAffine_aemeasurable s v
      hv.1.aestronglyMeasurable.aemeasurable x₀ R hR O]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2
  exact (show MemHs s (fun x => v (S x)) from ⟨hL, hE⟩).smul s a

/-- The affine pullback of a zero-exterior correction has an actual element
of the corresponding rescaled zero-exterior space. -/
theorem exists_hsZero_spatialAffine (s a : ℝ) (D : Set (Space d))
    (w : HsZero d s D) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ v : HsZero d s (spatialAffine x₀ R hR O ⁻¹' D),
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => a * Hs.toL2 s (w : Hs d s) (spatialAffine x₀ R hR O x)) := by
  let S := spatialAffine x₀ R hR O
  let f : Space d → ℝ := fun x => a * Hs.toL2 s (w : Hs d s) (S x)
  have hf : MemHs s f := (Hs.memHs_rep s (w : Hs d s)).comp_spatialAffine s a x₀ R hR O
  have hz : f =ᵐ[(volume : Measure (Space d)).restrict (S ⁻¹' D)ᶜ] 0 := by
    have h := spatialAffine_ae_pull x₀ R hR O Dᶜ (HsZero.exterior_ae_zero s D w)
    rw [Set.preimage_compl] at h
    filter_upwards [h] with x hx
    change a * Hs.toL2 s (w : Hs d s) (S x) = 0
    rw [hx]
    simp only [Pi.zero_apply, mul_zero]
  exact ⟨HsZero.ofMemHs s (S ⁻¹' D) f hf hz, Hs.ofMemHs_ae s f hf⟩

/-- Every rescaled zero-exterior test comes from a physical test when the
amplitude is nonzero. The represented equality is almost everywhere. -/
theorem exists_hsZero_of_spatialAffine (s a : ℝ) (ha : a ≠ 0)
    (D : Set (Space d)) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (v : HsZero d s (spatialAffine x₀ R hR O ⁻¹' D)) :
    ∃ w : HsZero d s D,
      (fun x => a * Hs.toL2 s (w : Hs d s) (spatialAffine x₀ R hR O x))
        =ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ) := by
  let S := spatialAffine x₀ R hR O
  let f : Space d → ℝ := fun y => a⁻¹ * Hs.toL2 s (v : Hs d s) (S.symm y)
  have hf : MemHs s f := by
    have h := (Hs.memHs_rep s (v : Hs d s)).comp_spatialAffine s a⁻¹
      (O.symm (-(R⁻¹ • x₀))) R⁻¹ (inv_pos.mpr hR) O.symm
    rw [spatialAffine_symm_as_affine] at h
    exact h
  have hz : f =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    have h0 : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (S ⁻¹' Dᶜ),
        Hs.toL2 s (v : Hs d s) x = 0 := by
      rw [Set.preimage_compl]
      filter_upwards [HsZero.exterior_ae_zero s (S ⁻¹' D) v] with x hx
      exact hx
    have h := spatialAffine_ae_push x₀ R hR O Dᶜ h0
    filter_upwards [h] with y hy
    change a⁻¹ * Hs.toL2 s (v : Hs d s) (S.symm y) = 0
    rw [hy, mul_zero]
  let w : HsZero d s D := HsZero.ofMemHs s D f hf hz
  have hrep : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] f :=
    Hs.ofMemHs_ae s f hf
  have h0 : (Hs.toL2 s (w : Hs d s) : Space d → ℝ)
      =ᵐ[(volume : Measure (Space d)).restrict univ] f := by
    simpa only [Measure.restrict_univ] using hrep
  have h := spatialAffine_ae_pull x₀ R hR O univ h0
  simp only [Set.preimage_univ, Measure.restrict_univ] at h
  refine ⟨w, ?_⟩
  filter_upwards [h] with x hx
  rw [hx]
  change a * (a⁻¹ * Hs.toL2 s (v : Hs d s) (S.symm (S x))) = _
  rw [S.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

end MathLeanDirichletHeatKernelBounds.Internal
