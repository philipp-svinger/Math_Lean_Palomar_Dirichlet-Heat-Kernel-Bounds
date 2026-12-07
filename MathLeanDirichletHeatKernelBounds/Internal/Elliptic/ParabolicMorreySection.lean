/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrate the homogeneous height bound with the boundary-distance weight. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set

/-- The boundary and interior cases of the homogeneous Morrey proof use
the same moment of order minus epsilon. The center depth remains in
the normalization, even for a ball far from the boundary. -/
theorem parabolic_morrey_weighted_section
    {d : ℕ} {s ε R ρ H A : ℝ} (hs : 0 < s) (hε : 0 < ε) (hεs : ε < s)
    (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ R / 16) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (x₀ : Space d)
    (v : Space d → ℝ) :
    let B := Ω ∩ ball x₀ ρ
    let L := max R (boundaryDistance Ω x₀)
    let D := max ρ (boundaryDistance Ω x₀)
    ContinuousOn v B →
    (∀ x ∈ B, |v x| ≤ H) →
    (∀ x ∈ B, |v x| ≤ H * (boundaryDistance Ω x / R) ^ (s - ε)) →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-ε)) B volume →
    (∫ x in B, boundaryDistance Ω x ^ (-ε)) ≤ A * ρ ^ d * D ^ (-ε) →
    IntegrableOn (fun x => |v x| / boundaryDistance Ω x ^ s) B volume ∧
      (∫ x in B, |v x| / boundaryDistance Ω x ^ s) ≤
        ((16 : ℝ) ^ (s - ε) * A) * H * L ^ (-s) *
          (R / ρ) ^ ε * ρ ^ d := by
  intro B L D hCont hHeight hDepth hWeight hMoment
  let β := s - ε
  have hβ : 0 < β := sub_pos.mpr hεs
  have hL : 0 < L := hR.trans_le (le_max_left _ _)
  have hD : 0 < D := hρ.trans_le (le_max_left _ _)
  let C := (16 : ℝ) ^ β * H * L ^ (-β)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hPoint (x : Space d) (hx : x ∈ B) :
      |v x| / boundaryDistance Ω x ^ s ≤ C * boundaryDistance Ω x ^ (-ε) := by
    let δ := boundaryDistance Ω x
    have hδ : 0 < δ := boundaryDistance_pos hΩ hΩc hx.1
    have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ _
    have hOne : (1 : ℝ) ≤ (16 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
    have hNorm : δ ^ β / δ ^ s = δ ^ (-ε) := by
      rw [← Real.rpow_sub hδ, show β - s = -ε by dsimp only [β]; ring]
    by_cases hNear : boundaryDistance Ω x₀ ≤ R / 8
    · have hL' : L = R := by
        apply max_eq_left
        linarith only [hNear, hR]
      have he := div_le_div_of_nonneg_right (hDepth x hx) hδs.le
      change |v x| / δ ^ s ≤ (H * (δ / R) ^ β) / δ ^ s at he
      refine he.trans ?_
      rw [Real.div_rpow hδ.le hR.le, div_eq_mul_inv (δ ^ β), ← Real.rpow_neg hR.le]
      rw [show (H * (δ ^ β * R ^ (-β))) / δ ^ s =
          (H * R ^ (-β)) * (δ ^ β / δ ^ s) by ring, hNorm]
      change H * R ^ (-β) * δ ^ (-ε) ≤ C * δ ^ (-ε)
      rw [show C = (16 : ℝ) ^ β * (H * R ^ (-β)) by dsimp only [C]; rw [hL']; ring]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hOne) (Real.rpow_nonneg hδ.le _)
    · have hCenter : R / 8 < boundaryDistance Ω x₀ := lt_of_not_ge hNear
      have hdist : dist x₀ x < ρ := by rw [dist_comm]; exact hx.2
      have hlip := boundaryDistance_le_add_dist Ω x₀ x
      have hL₁ : L ≤ 8 * boundaryDistance Ω x₀ := by
        apply max_le
        · linarith only [hCenter]
        · linarith only [boundaryDistance_nonneg Ω x₀]
      have hFit : L / 16 ≤ δ := by
        change boundaryDistance Ω x₀ ≤ δ + dist x₀ x at hlip
        linarith only [hL₁, hlip, hdist, hρR, hCenter]
      have hInv : δ ^ (-β) ≤ (16 : ℝ) ^ β * L ^ (-β) := by
        have he := Real.rpow_le_rpow_of_nonpos
          (div_pos hL (by norm_num)) hFit (neg_nonpos.mpr hβ.le)
        refine he.trans_eq ?_
        rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
          div_inv_eq_mul, mul_comm]
      have hSplit : (δ ^ s)⁻¹ = δ ^ (-β) * δ ^ (-ε) := by
        rw [← Real.rpow_add hδ, show -β + -ε = -s by dsimp only [β]; ring, Real.rpow_neg hδ.le]
      have he := div_le_div_of_nonneg_right (hHeight x hx) hδs.le
      change |v x| / δ ^ s ≤ H / δ ^ s at he
      refine he.trans ?_
      rw [div_eq_mul_inv, hSplit]
      change H * (δ ^ (-β) * δ ^ (-ε)) ≤ C * δ ^ (-ε)
      calc
        H * (δ ^ (-β) * δ ^ (-ε)) ≤ H * ((16 : ℝ) ^ β * L ^ (-β) * δ ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv (by positivity)) hH
        _ = _ := by dsimp only [C]; ring
  let F (x : Space d) := |v x| / boundaryDistance Ω x ^ s
  have hDcont : Continuous (boundaryDistance Ω) := continuous_infDist_pt _
  have hFcont : ContinuousOn F B := hCont.abs.div
    (hDcont.continuousOn.rpow_const (fun x _ => Or.inr hs.le))
    (fun x hx => (Real.rpow_pos_of_pos (boundaryDistance_pos hΩ hΩc hx.1) _).ne')
  have hFmeas : AEStronglyMeasurable F (volume.restrict B) :=
    hFcont.aestronglyMeasurable (hΩ.measurableSet.inter measurableSet_ball)
  have hDom : ∀ᵐ x ∂volume.restrict B, ‖F x‖ ≤ C * boundaryDistance Ω x ^ (-ε) := by
    filter_upwards [ae_restrict_mem (hΩ.measurableSet.inter measurableSet_ball :
      MeasurableSet B)] with x hx
    change |F x| ≤ _
    rw [abs_of_nonneg
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))]
    exact hPoint x hx
  have hInt : IntegrableOn F B volume := (hWeight.const_mul C).mono' hFmeas hDom
  refine ⟨hInt, ?_⟩
  have hIntegrated : (∫ x in B, F x) ≤ C * (A * ρ ^ d * D ^ (-ε)) := by
    calc
      (∫ x in B, F x) ≤ ∫ x in B, C * boundaryDistance Ω x ^ (-ε) :=
        integral_mono_ae hInt (hWeight.const_mul C)
          ((ae_restrict_mem (hΩ.measurableSet.inter measurableSet_ball :
            MeasurableSet B)).mono fun x hx => hPoint x hx)
      _ = C * ∫ x in B, boundaryDistance Ω x ^ (-ε) :=
        integral_const_mul C (fun x : Space d => boundaryDistance Ω x ^ (-ε))
      _ ≤ _ := mul_le_mul_of_nonneg_left hMoment hC
  have hρR' : ρ ≤ R := by linarith only [hρR, hR]
  have hRatio : L / D ≤ R / ρ := by
    rw [div_le_div_iff₀ hD hρ]
    have hR' : R * ρ ≤ R * D := mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le
    have hD' : boundaryDistance Ω x₀ * ρ ≤ R * D :=
      (mul_le_mul_of_nonneg_left hρR' (boundaryDistance_nonneg _ _)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le)
    change max R (boundaryDistance Ω x₀) * ρ ≤ _
    rw [max_mul_of_nonneg _ _ hρ.le]
    exact max_le hR' hD'
  have hPow : (L / D) ^ ε ≤ (R / ρ) ^ ε :=
    Real.rpow_le_rpow (div_nonneg hL.le hD.le) hRatio hε.le
  have hFactor : L ^ (-β) * D ^ (-ε) = L ^ (-s) * (L / D) ^ ε := by
    rw [Real.div_rpow hL.le hD.le, div_eq_mul_inv, ← Real.rpow_neg hD.le, ← mul_assoc,
      ← Real.rpow_add hL, show -s + ε = -β by dsimp only [β]; ring]
  refine hIntegrated.trans ?_
  calc
    C * (A * ρ ^ d * D ^ (-ε)) =
        ((16 : ℝ) ^ β * A) * H * ρ ^ d * (L ^ (-β) * D ^ (-ε)) := by dsimp only [C]; ring
    _ = ((16 : ℝ) ^ β * A) * H * L ^ (-s) * ρ ^ d * (L / D) ^ ε := by rw [hFactor]; ring
    _ ≤ ((16 : ℝ) ^ β * A) * H * L ^ (-s) * ρ ^ d * (R / ρ) ^ ε :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
