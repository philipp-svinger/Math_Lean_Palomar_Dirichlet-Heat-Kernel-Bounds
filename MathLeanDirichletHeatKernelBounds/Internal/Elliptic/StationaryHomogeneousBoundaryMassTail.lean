/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryMassTailDecay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHomogeneousBoundaryMorreyHeight
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHarmonicAffineEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Physical boundary decay of the ordinary mass-tail excess for the actual
homogeneous replacement. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The mass and ordinary tail of the actual stationary function have
homogeneous boundary decay at every sufficiently small physical scale.
The same structural constant works over the given boundary patch. -/
theorem stationary_homogeneous_boundary_mass_tail_decay_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ : 0 < β) (hβs : β < s)
    (Ω E : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEFront : E ⊆ frontier Ω) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ 0 < C ∧
      ∀ z ∈ E, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ v : Space d → ℝ, MemHs s v →
        v =ᵐ[volume.restrict (ball z R \ Ω)] 0 →
        (∀ p : HsZero d s (Ω ∩ ball z R),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ r : ℝ, 0 < r → r ≤ R / 256 →
          (∫ x in ball z r, |v x|) + r ^ d * (tail s r z (fun p : SpaceTime d => v p.2) 0).toReal ≤
            C * (r / R) ^ ((d : ℝ) + β) *
              ((∫ x in ball z R, |v x|) +
                R ^ d * (tail s R z (fun p : SpaceTime d => v p.2) 0).toReal) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hβ₂ : β < 2 * s := hβs.trans (by linarith only [hs])
  let δ : ℝ := 1 / 256
  have hδ : 0 < δ := by norm_num [δ]
  have hδ₁ : δ ≤ 1 := by norm_num [δ]
  obtain ⟨R₀, H, hR₀, hR₀₁, hH, hHeight⟩ :=
    stationary_homogeneous_normalized_boundary_height_exists hs hs₁ hds hlower hupper hα
      hβ hβs Ω E hΩ hE hEFront
  obtain ⟨L, hL, hDecay⟩ := stationary_unit_mass_tail_decay_of_local_power_exists hd hs hβ.le hβ₂
    hδ hδ₁
  obtain ⟨Q, hQ, hTail⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  obtain ⟨N, hN, hBudget⟩ := stationary_normalized_weightedTail_le_physical_mass_tail_exists hd hs
  let C₀ := H + Q * δ ^ (-(d : ℝ))
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨R₀, L * C₀ * N, hR₀, hR₀₁, by positivity, ?_⟩
  intro z hz R hR hRsmall K hK hTrans v hv hvZero hvForm r hr hrSmall
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine z R hR O
  let D := {x : Space d | z + R • x ∈ Ω}
  let v₀ (x : Space d) := v (A x)
  let K₀ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
  let B := ball (0 : Space d) 1
  have hA (x : Space d) : A x = z + R • x := by simp [A, O, spatialAffine_apply]
  have hBall : A ⁻¹' ball z R = B := by
    have h := spatialAffine_preimage_ball z R hR O (0 : Space d) 1
    change A ⁻¹' ball (A 0) (R * 1) = B at h
    simpa only [hA, smul_zero, add_zero, mul_one] using h
  have hD : A ⁻¹' Ω = D := by
    ext x
    simp only [mem_preimage, hA, D, mem_ofPred_eq]
  obtain ⟨hK₀, hTrans₀⟩ := stationary_affine_kernel_data K hK hTrans z R hR O
  obtain ⟨hv₀, hForm₀⟩ := stationary_harmonic_memHs_comp_spatialAffine
    hd hlower hupper K hK (Ω ∩ ball z R) v hv hvForm z R hR O
  have hPreD : A ⁻¹' (Ω ∩ ball z R) = D ∩ B := by rw [preimage_inter, hD, hBall]
  have hForm' (p : HsZero d s (D ∩ B)) :
      energyForm (fun _ : ℝ => K₀) 0 v₀ (Hs.toL2 s (p : Hs d s)) = 0 := by
    change ∀ q : HsZero d s (A ⁻¹' (Ω ∩ ball z R)),
      energyForm (fun _ : ℝ => K₀) 0 v₀ (Hs.toL2 s (q : Hs d s)) = 0 at hForm₀
    rw [hPreD] at hForm₀
    exact hForm₀ p
  have hZ₀ : v₀ =ᵐ[volume.restrict (B \ D)] 0 := by
    have h := spatialAffine_ae_pull z R hR O (ball z R \ Ω) hvZero
    change (∀ᵐ x ∂volume.restrict (A ⁻¹' (ball z R \ Ω)), v₀ x = 0) at h
    rwa [preimage_sdiff, hBall, hD] at h
  let W := (weightedTailNorm s v₀).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hPoint := hHeight z hz R hR hRsmall K₀ hK₀ hTrans₀ v₀ hv₀ hZ₀ hForm'
  obtain ⟨P, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hWFin := (hWeight v₀ hv₀.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv₀.1.eLpNorm_lt_top)
  have hTailδ := ((hTail v₀ hv₀.1.aemeasurable hWFin).2.2 (0 : Space d) (by simp) δ hδ hδ₁).2.1
  let τ := r / R
  have hτ : 0 < τ := div_pos hr hR
  have hτδ : τ ≤ δ := (div_le_iff₀ hR).2 (by
    dsimp only [δ]
    linarith only [hrSmall])
  have hrτ : R * τ = r := by dsimp only [τ]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  have hDecayτ := hDecay v₀ hv₀.1.aemeasurable hWFin (H * W) (mul_nonneg hH.le hW) hPoint τ hτ hτδ
  have hCay : (∫ y in ball (0 : Space d) τ, |v₀ y|) +
        τ ^ d * (tail s τ 0 (fun p : SpaceTime d => v₀ p.2) 0).toReal ≤
      L * C₀ * W * τ ^ ((d : ℝ) + β) := by
    refine hDecayτ.trans ?_
    have hsum : H * W + (tail s δ 0 (fun p : SpaceTime d => v₀ p.2) 0).toReal ≤ C₀ * W := by
      rw [show C₀ * W = H * W + (Q * δ ^ (-(d : ℝ))) * W by dsimp only [C₀]; ring]
      exact add_le_add le_rfl hTailδ
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hL.le)
      (Real.rpow_nonneg hτ.le _)).trans_eq (by ring)
  obtain ⟨hMScale, hTScale⟩ :=
    stationary_mass_tail_comp_spatialAffine hd hs v hv.1.aemeasurable z R hR O τ hτ
  rw [hrτ] at hMScale hTScale
  let M := (∫ x in ball z R, |v x|) + R ^ d * (tail s R z (fun p : SpaceTime d => v p.2) 0).toReal
  have hRd : 0 < R ^ d := pow_pos hR _
  have hWB : W ≤ N * ((R ^ d)⁻¹ * M) := by
    have h := hBudget v hv z R hR O
    refine h.trans_eq ?_
    dsimp only [M]
    congr 1
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRd.ne', one_mul]
  have hPhysical := mul_le_mul_of_nonneg_left hCay hRd.le
  change (∫ y in ball (0 : Space d) τ, |v₀ y|) = (R ^ d)⁻¹ * (∫ y in ball z r, |v y|) at hMScale
  change tail s τ 0 (fun p : SpaceTime d => v₀ p.2) 0 =
      tail s r z (fun p : SpaceTime d => v p.2) 0 at hTScale
  rw [hMScale, hTScale, mul_add, ← mul_assoc, mul_inv_cancel₀ hRd.ne', one_mul,
    ← mul_assoc, ← mul_pow, hrτ] at hPhysical
  refine hPhysical.trans ?_
  calc
    _ ≤ R ^ d * (L * C₀ * (N * ((R ^ d)⁻¹ * M)) * τ ^ ((d : ℝ) + β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWB (mul_nonneg hL.le hC₀.le))
        (Real.rpow_nonneg hτ.le _)) hRd.le
    _ = L * C₀ * N * τ ^ ((d : ℝ) + β) * M := by
      calc
        _ = (R ^ d * (R ^ d)⁻¹) * (L * C₀ * N * τ ^ ((d : ℝ) + β) * M) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hRd.ne', one_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
