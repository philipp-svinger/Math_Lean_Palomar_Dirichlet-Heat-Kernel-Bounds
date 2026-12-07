/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMeanTailExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryInteriorPointCenteredDecay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailAffine
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHarmonicAffineEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicConstant
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The homogeneous interior excess decay for the original stationary
replacement and its actual physical ball averages. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The original homogeneous stationary profile has the interior
mean-centered mass and tail decay. The normalization uses the actual
physical mean at the larger radius. -/
theorem stationary_homogeneous_interior_mean_tail_decay_exists
    {d : ℕ} (hd : 0 < d) {s lower upper β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : 0 < β) (hβmax : β < min (2 * s) 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ v : Space d → ℝ, MemHs s v →
        (∀ p : HsZero d s (ball x₀ R),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ r : ℝ, 0 < r → r ≤ ρ * R →
          stationaryMeanTail s v x₀ r ≤
            C * (r / R) ^ ((d : ℝ) + β) * stationaryMeanTail s v x₀ R := by
  obtain ⟨ρ, L, hρ, hρ₁, hL, hDecay⟩ :=
    stationary_homogeneous_unit_point_centered_decay_exists hd hs hs₁ hds hlower hupper hβ hβmax
  obtain ⟨P, hP, hMean⟩ := stationary_mean_tail_le_shift_exists hd hs
  obtain ⟨Q, _, hWeighted⟩ := weightedTailNorm_le_of_memLp_two hd hs
  refine ⟨ρ, P * L, hρ, hρ₁, mul_pos hP hL, ?_⟩
  intro K hK hTrans x₀ R hR v hv hvForm r hr hrR
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine x₀ R hR O
  let v₀ (x : Space d) := v (A x)
  let K₀ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
  let B := ball (0 : Space d) 1
  have hB : A ⁻¹' ball x₀ R = B := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
    change A ⁻¹' ball (A 0) (R * 1) = B at h
    have hA₀ : A 0 = x₀ := by simp [A, spatialAffine_apply]
    rwa [hA₀, mul_one] at h
  obtain ⟨hK₀, hTrans₀⟩ := stationary_affine_kernel_data K hK hTrans x₀ R hR O
  obtain ⟨hv₀, hvEq⟩ := stationary_harmonic_memHs_comp_spatialAffine hd hlower hupper
    K hK (ball x₀ R) v hv hvForm x₀ R hR O
  have hForm₀ (p : HsZero d s B) :
      energyForm (fun _ : ℝ => K₀) 0 v₀ (Hs.toL2 s (p : Hs d s)) = 0 := by
    change ∀ q : HsZero d s (A ⁻¹' ball x₀ R),
      energyForm (fun _ : ℝ => K₀) 0 v₀ (Hs.toL2 s (q : Hs d s)) = 0 at hvEq
    rw [hB] at hvEq
    exact hvEq p
  let c := ⨍ x in ball x₀ R, v x
  let u₀ (x : Space d) := v₀ x - c
  have hW (f : Space d → ℝ) (hf : MemHs s f) : weightedTailNorm s f < ∞ :=
    (hWeighted f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)
  have hu₀ : AEMeasurable u₀ volume := hv₀.1.aemeasurable.sub aemeasurable_const
  have huW := stationary_weightedTail_sub_const_lt_top hd hs v₀ hv₀.1.aemeasurable (hW v₀ hv₀) c
  have hWeak (a b : ℝ) (hab : a < b) : IsWeakSolution s (fun _ => K₀) (Ioo a b) B
      (fun z => u₀ z.2) (0 : SpaceTime d → ℝ) := by
    have hV := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
      K₀ hK₀ B isOpen_ball isBounded_ball v₀ hv₀ hForm₀ a b hab
    have hC := boundedConstant_isWeakSolution hd hs hs₁ hab B isOpen_ball isBounded_ball c
      (fun _ : ℝ => K₀)
    change IsWeakSolution s (fun _ => K₀) (Ioo a b) B (fun z => u₀ z.2) (fun _ => 0)
    simpa only [u₀, Pi.zero_apply, sub_zero] using publicWeakSolution_sub_sources hV hC
  obtain ⟨a, ha⟩ := hDecay K₀ hK₀ hTrans₀ u₀ hu₀ huW hWeak
  let τ := r / R
  have hτ : 0 < τ := div_pos hr hR
  have hτρ : τ ≤ ρ := (div_le_iff₀ hR).2 hrR
  have hRτ : R * τ = r := by dsimp only [τ]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  have hRpow := pow_pos hR d
  let W := stationaryMeanTail s v x₀ R
  have hParent : stationaryMassTail s u₀ 0 1 = (R ^ d)⁻¹ * W := by
    have h := stationaryMassTail_comp_spatialAffine hd hs (fun x => v x - c)
      (hv.1.aemeasurable.sub aemeasurable_const) x₀ R hR O 1 one_pos
    rw [mul_one] at h
    exact h
  let c' := c + a
  let w (x : Space d) := u₀ x - a
  let W' := stationaryMassTail s (fun x => v x - c') x₀ r
  have hsEq (x : Space d) : v (A x) - c' = w x := by
    dsimp only [c', w, u₀, v₀]
    ring
  have hScale : stationaryMassTail s w 0 τ = (R ^ d)⁻¹ * W' := by
    have h := stationaryMassTail_comp_spatialAffine hd hs (fun x => v x - c')
      (hv.1.aemeasurable.sub aemeasurable_const) x₀ R hR O τ hτ
    change stationaryMassTail s (fun x => v (A x) - c') 0 τ =
      (R ^ d)⁻¹ * stationaryMassTail s (fun x => v x - c') x₀ (R * τ) at h
    simpa only [hsEq, hRτ] using h
  have hPhysical : W' = R ^ d * stationaryMassTail s w 0 τ := by
    rw [hScale, ← mul_assoc, mul_inv_cancel₀ hRpow.ne', one_mul]
  have hDecayτ := ha τ hτ hτρ
  rw [hParent] at hDecayτ
  calc
    _ ≤ P * W' := hMean v hv.1.aemeasurable (hW v hv) c' x₀ r hr
    _ ≤ P * (R ^ d * (L * ((R ^ d)⁻¹ * W) * τ ^ ((d : ℝ) + β))) := by
      rw [hPhysical]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDecayτ hRpow.le) hP.le
    _ = P * L * τ ^ ((d : ℝ) + β) * W := by
      calc
        _ = (R ^ d * (R ^ d)⁻¹) * (P * L * τ ^ ((d : ℝ) + β) * W) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hRpow.ne', one_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
