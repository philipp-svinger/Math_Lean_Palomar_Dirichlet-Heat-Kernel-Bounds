/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceParabolicBoundaryPower
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundaryDistanceTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FlatHalfspaceDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith

/-! Physical weak data at the depth scale near the flat parabolic boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem flat_boundary_distance_power_slices
    {d : ℕ} {s : ℝ} (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ {x | 0 < inner ℝ x ν}))] 0)
    (hPower : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 / 2 : ℝ) 0 ×ˢ ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) (1 / 8))),
      |u z| ≤ F * (inner ℝ z.2 ν) ^ s) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 / 2 : ℝ) 0),
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball (0 : Space d) (1 / 8)),
        |u (t, x)| ≤ F * boundaryDistance {y | 0 < inner ℝ y ν} x ^ s := by
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  let S := ball (0 : Space d) (1 / 8)
  let J := Ioo (-1 / 2 : ℝ) 0
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hSub : J ×ˢ (S \ H) ⊆ Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ H) :=
    prod_mono (Ioo_subset_Ioo_left (by norm_num))
      (sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))
  have hZ := ae_slices_of_ae_spacetime_restrict (ae_restrict_of_ae_restrict_of_subset hSub hZero)
  have hPS := ae_slices_of_ae_spacetime_restrict hPower
  filter_upwards [hPS, hZ] with t htP htZ
  apply ae_of_ae_restrict_of_ae_restrict_compl H
  · rw [Measure.restrict_restrict hH.measurableSet]
    filter_upwards [htP, ae_restrict_mem (hH.measurableSet.inter measurableSet_ball)] with x hx hxH
    have hX : 0 < inner ℝ x ν := hxH.1
    rw [boundaryDistance_open_halfspace ν hν x, max_eq_left hX.le]
    exact hx
  · rw [Measure.restrict_restrict hH.measurableSet.compl, inter_comm, ← sdiff_eq]
    filter_upwards [htZ] with x hx
    rw [show u (t, x) = 0 from hx, abs_zero]
    exact mul_nonneg hF (Real.rpow_nonneg (boundaryDistance_nonneg H _) _)

/-- On balls at a structural fraction of the boundary depth, the actual
homogeneous weak equation is available with a local supremum and a time
infinity tail both of order radius to the power s. -/
theorem parabolic_flat_halfspace_depth_data_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioo (-1 / 4 : ℝ) 0,
      let R := θ * inner ℝ x ν
      let J := Ioo (t₀ - R ^ (2 * s)) t₀
      0 < R ∧ IsWeakSolution s (fun _ => K₀) J (ball x (2 * R)) u 0 ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
          |u z| ≤ C * (M + T) * R ^ s) ∧
        tailTimeNorm ∞ J s R x u ≤ ENNReal.ofReal (C * (M + T) * R ^ s) := by
  let θ : ℝ := min (1 / 8) ((1 / 4 : ℝ) ^ (2 * s)⁻¹)
  have hθ : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hθ₈ : θ ≤ 1 / 8 := min_le_left _ _
  have hθTime : θ ^ (2 * s) ≤ 1 / 4 := by
    have he := Real.rpow_le_rpow hθ.le (min_le_right (1 / 8 : ℝ) ((1 / 4 : ℝ) ^ (2 * s)⁻¹))
      (by positivity : 0 ≤ 2 * s)
    rw [Real.rpow_inv_rpow (by norm_num) (mul_pos (by norm_num) hs).ne'] at he
    exact he
  obtain ⟨B, hB, hPower⟩ := parabolic_homogeneous_flat_halfspace_boundary_power_exists
    hd hs hs₁ hlower hupper
  obtain ⟨E, hE, hTailPower⟩ := tail_le_of_ae_boundaryDistance_power_exists hd hs hs₁ hs
    (by linarith only [hs]) θ⁻¹ (inv_nonneg.mpr hθ.le) (1 / 16) (by norm_num) (by norm_num)
  let C := max (B * (θ⁻¹ + 2) ^ s) (E * (B + 1))
  have hC : 0 < C := (mul_pos hE (by linarith only [hB])).trans_le (le_max_right _ _)
  refine ⟨θ, C, hθ, hθ₈, hC, ?_⟩
  intro K₀ hK htrans ν hν H I u hu hZero M T hM hT hAmp hTail x hx t₀ ht₀
  let δ := inner ℝ x ν
  let R := θ * δ
  let J := Ioo (t₀ - R ^ (2 * s)) t₀
  let J₀ := Ioo (-1 / 2 : ℝ) 0
  let S := ball (0 : Space d) (1 / 8)
  have hxPos : 0 < δ := hx.1
  have hxNorm : ‖x‖ < 1 / 32 := by simpa only [mem_ball, dist_zero_right] using hx.2
  have hδNorm : δ ≤ ‖x‖ := by
    have h := abs_real_inner_le_norm x ν
    rwa [abs_of_pos hxPos, hν, mul_one] at h
  have hR : 0 < R := mul_pos hθ hxPos
  have hRδ : 2 * R ≤ δ / 4 := by
    have h := mul_le_mul_of_nonneg_right hθ₈ hxPos.le
    change θ * δ ≤ (1 / 8 : ℝ) * δ at h
    linarith only [h]
  have hRsmall : R ≤ 1 / 16 := by linarith only [hRδ, hδNorm, hxNorm]
  have hRθ : R ≤ θ := mul_le_of_le_one_right hθ.le (by linarith only [hδNorm, hxNorm])
  have hRT : R ^ (2 * s) ≤ 1 / 4 :=
    (Real.rpow_le_rpow hR.le hRθ (by positivity)).trans hθTime
  have hRDepth : δ = θ⁻¹ * R := by
    dsimp only [R]
    rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  have hJ : J ⊆ J₀ := by
    intro t ht
    exact ⟨by linarith only [ht.1, ht₀.1, hRT], ht.2.trans ht₀.2⟩
  have hJI : J ⊆ I := hJ.trans (Ioo_subset_Ioo_left (by norm_num))
  have hS : ball x (1 / 16) ⊆ S := by
    intro y hy
    have h := dist_triangle y x (0 : Space d)
    rw [dist_zero_right, dist_zero_right] at h
    exact mem_ball.mpr (by
      rw [dist_zero_right]
      linarith only [h, hxNorm, mem_ball.mp hy])
  have hParent : ball x (2 * R) ⊆ H ∩ S := by
    intro y hy
    have hNorm : ‖y - x‖ < 2 * R := by simpa only [mem_ball, dist_eq_norm] using hy
    have hip := abs_real_inner_le_norm (y - x) ν
    rw [hν, mul_one, inner_sub_left] at hip
    refine ⟨?_, hS (ball_subset_ball (by linarith only [hRδ, hδNorm, hxNorm]) hy)⟩
    change 0 < inner ℝ y ν
    have hL := neg_le_of_abs_le hip
    change -‖y - x‖ ≤ inner ℝ y ν - δ at hL
    linarith only [hL, hNorm, hRδ, hxPos]
  have hWeak := IsWeakSolution.restrict s (fun _ : ℝ => K₀) I J (H ∩ ball 0 1)
    (ball x (2 * R)) u 0 hu isOpen_Ioo hJI isOpen_ball
    (hParent.trans (inter_subset_inter_right H (ball_subset_ball (by norm_num))))
  have hPow := hPower K₀ hK htrans ν hν u hu hZero M T hM hT hAmp hTail
  have hMass : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
      |u z| ≤ C * (M + T) * R ^ s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono hJ hParent) hPow,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hMem
    have hNorm : ‖z.2 - x‖ < 2 * R := by
      simpa only [mem_ball, dist_eq_norm] using hMem.2
    have hip := abs_real_inner_le_norm (z.2 - x) ν
    rw [hν, mul_one, inner_sub_left] at hip
    have hBnd : inner ℝ z.2 ν ≤ (θ⁻¹ + 2) * R := by
      have he := le_of_abs_le hip
      change inner ℝ z.2 ν - δ ≤ ‖z.2 - x‖ at he
      rw [hRDepth] at he
      linarith only [he, hNorm]
    have hzNN : 0 ≤ inner ℝ z.2 ν := (show 0 < inner ℝ z.2 ν from (hParent hMem.2).1).le
    calc
      _ ≤ B * (M + T) * (inner ℝ z.2 ν) ^ s := hz
      _ ≤ B * (M + T) * (((θ⁻¹ + 2) * R) ^ s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hzNN hBnd hs.le) (by positivity)
      _ = (B * (θ⁻¹ + 2) ^ s) * (M + T) * R ^ s := by
        rw [Real.mul_rpow (by positivity) hR.le]
        ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  refine ⟨hR, hWeak, hMass, ?_⟩
  have hPowerSlices := flat_boundary_distance_power_slices (s := s) ν hν u (B * (M + T))
    (by positivity) hZero hPow
  have hU := hu.2.2.2.1.aemeasurable
  let v := hU.mk u
  have hSec := ae_slices_of_ae_spacetime_restrict hU.ae_eq_mk
  have hActualAE : (fun t => tail s R x u t) =ᵐ[volume.restrict J] (fun t => tail s R x v t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI hSec] with t ht
    have hEq : (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => hU.mk u (t, y)) := by
      change ∀ᵐ y : Space d ∂volume, u (t, y) = hU.mk u (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact tail_congr_ae s R x t hEq
  have hTMeas : AEStronglyMeasurable (fun t => tail s R x u t) (volume.restrict J) :=
    (measurable_tail_time s R x hU.measurable_mk).aestronglyMeasurable.congr hActualAE.symm
  have hDexact : boundaryDistance H x = δ := by
    rw [boundaryDistance_open_halfspace ν hν x, max_eq_left hxPos.le]
  have hTBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      tail s R x u t ≤ ENNReal.ofReal (C * (M + T) * R ^ s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ hPowerSlices,
      ae_restrict_of_ae_restrict_of_subset hJI hTail,
      ae_restrict_of_ae_restrict_of_subset hJI hSec] with t hp hb hsec
    have hvM : AEMeasurable (fun y : Space d => v (t, y)) volume :=
      (hU.measurable_mk.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hEq : (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => hU.mk u (t, y)) := by
      change ∀ᵐ y : Space d ∂volume, u (t, y) = hU.mk u (t, y)
      simpa only [Measure.restrict_univ] using hsec
    have huM : AEMeasurable (fun y : Space d => u (t, y)) volume := hvM.congr hEq.symm
    have hFin := hb.trans_lt ENNReal.ofReal_lt_top
    have hBudge : (weightedTailNorm s (fun y => u (t, y))).toReal ≤ T := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rwa [ENNReal.toReal_ofReal hT] at he
    obtain ⟨haFin, haBound⟩ := hTailPower H S (fun y => u (t, y)) huM hFin
      (B * (M + T)) (by positivity) hp x (by linarith only [hxNorm]) hS R hR hRsmall
      (by rw [hDexact, hRDepth])
    apply (ENNReal.toReal_le_toReal haFin.ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc
      (tail s R x u t).toReal ≤
          E * (B * (M + T) + (weightedTailNorm s (fun y => u (t, y))).toReal) * R ^ s := haBound
      _ ≤ E * (B * (M + T) + T) * R ^ s := by gcongr
      _ ≤ E * (B * (M + T) + (M + T)) * R ^ s := by gcongr; linarith only [hM]
      _ = (E * (B + 1)) * (M + T) * R ^ s := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  rw [tailTimeNorm, eLpNorm_exponent_top hTMeas]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using hTBound)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
