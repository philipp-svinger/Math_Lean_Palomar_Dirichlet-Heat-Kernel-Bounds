/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallNondegeneracy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import Mathlib.Tactic.NormNum

/-! The positive-ball square-form estimate under physical spatial scaling. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Amplitude one transports the phase coefficient to M*R^(2s). No translation
invariance, homogeneous kernel, or global Sobolev membership of u is imposed. -/
theorem onePhase_positive_ball_physical_nondegeneracy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ∀ M : ℝ, 0 ≤ M → ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u z) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v z) +
                M * (volume (D ∩ {x | 0 < v x})).toReal) →
            (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
            ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ (4 * R) ⊆ D →
              (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (4 * R)), 0 < u x) →
              ContinuousOn (u : Space d → ℝ) (ball x₀ R) →
              M * R ^ (2 * s) ≤ C * (u x₀) ^ 2 := by
  obtain ⟨C, hC, hunit⟩ := onePhase_positive_ball_nondegeneracy_exists
    hd hs hs1 hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K0 hK D hD hb M hM u hminimum hnonneg x₀ R hR hball hpositive hcontinuous
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let D' : Set (Space d) := S ⁻¹' D
  have hDopen : IsOpen D' := hD.preimage S.continuous
  have hDbounded : Bornology.IsBounded D' := by
    have hc : IsCompact (S.symm '' closure D) :=
      hb.isCompact_closure.image S.symm.continuous
    apply hc.isBounded.subset
    intro x hx
    exact ⟨S x, subset_closure hx, by simp⟩
  have hSzero : S 0 = x₀ := by simp [S, O]
  have hSball (r : ℝ) : S ⁻¹' ball x₀ (R * r) = ball 0 r := by
    simpa only [S, hSzero] using spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
  have hunitball : ball (0 : Space d) 4 ⊆ D' := by
    intro x hx
    apply hball
    have hxpre : x ∈ S ⁻¹' ball x₀ (R * 4) := by rw [hSball]; exact hx
    simpa only [mem_preimage, mul_comm R 4] using hxpre
  obtain ⟨v, hvraw, hvminimum⟩ := exists_interactionLift_minimum_spatialAffine_on_subset
    hd hs (fun _ : ℝ => K0) hK hlower hupper D D hD hb hD.measurableSet Subset.rfl
    M u 0 x₀ R hR O 0 hminimum 1 zero_lt_one
  have hraw : ∀ x, v x = u (S x) := by
    intro x
    simpa only [one_mul] using hvraw x
  let K1 : Space d → Space d → ℝ≥0∞ := fun x y =>
    rescaleKernel (fun _ : ℝ => K0) s 0 x₀ R hR O 0 x y
  have hK1eq : (fun _ : ℝ => K1) = rescaleKernel (fun _ : ℝ => K0) s 0 x₀ R hR O := by
    funext t x y
    rfl
  have hK1 : IsEllipticKernel s lower upper (fun _ : ℝ => K1) := by
    rw [hK1eq]
    exact IsEllipticKernel.rescale hK 0 x₀ R hR O
  have hvmin : ∀ z : InteractionLift d s D',
      (z : Space d → ℝ) =ᵐ[volume.restrict D'ᶜ] (v : Space d → ℝ) →
      (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K1) 0 v v q) +
        (M * R ^ (2 * s)) * (volume (D' ∩ {x | 0 < v x})).toReal ≤
      (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K1) 0 z z q) +
        (M * R ^ (2 * s)) * (volume (D' ∩ {x | 0 < z x})).toReal := by
    intro z hz
    have h := hvminimum z hz
    rw [← hK1eq] at h
    simpa only [one_pow, mul_one] using h
  have hvnonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x := by
    have hn : ∀ᵐ x ∂(volume : Measure (Space d)).restrict univ, 0 ≤ u x := by
      simpa only [Measure.restrict_univ] using hnonneg
    have h := spatialAffine_ae_pull x₀ R hR O univ hn
    simp only [preimage_univ, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    rw [hraw]
    exact hx
  have hvpositive : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 4), 0 < v x := by
    have hp : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (R * 4)), 0 < u x := by
      simpa only [mul_comm R 4] using hpositive
    have h := spatialAffine_ae_pull x₀ R hR O (ball x₀ (R * 4)) hp
    change ∀ᵐ x ∂(volume : Measure (Space d)).restrict (S ⁻¹' ball x₀ (R * 4)), 0 < u (S x) at h
    rw [hSball] at h
    filter_upwards [h] with x hx
    rw [hraw]
    exact hx
  have hvcontinuous : ContinuousOn (v : Space d → ℝ) (ball 0 1) := by
    have hmap : MapsTo S (ball (0 : Space d) 1) (ball x₀ R) := by
      intro x hx
      have hp : x ∈ S ⁻¹' ball x₀ (R * 1) := by rw [hSball]; exact hx
      simpa only [mem_preimage, mul_one] using hp
    exact (hcontinuous.comp S.continuous.continuousOn hmap).congr (fun x _ => hraw x)
  have hMR : 0 ≤ M * R ^ (2 * s) := mul_nonneg hM (Real.rpow_nonneg hR.le _)
  have hresult := hunit K1 hK1 D' hDopen hDbounded hunitball (M * R ^ (2 * s)) hMR
    v hvmin hvnonneg hvpositive hvcontinuous
  simpa only [hraw, hSzero] using hresult

end MathLeanDirichletHeatKernelBounds.Internal
