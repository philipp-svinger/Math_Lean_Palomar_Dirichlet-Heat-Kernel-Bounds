/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundaryDistanceTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith

/-! Physical weak data at the depth scale near an open-domain parabolic boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A structural fraction of the boundary depth gives a physical interior
cylinder with the original bounded source, the local height budget, and
the actual tail bound. -/
theorem parabolic_curved_depth_closedTop_data_exists_oneSixteenth
    {d : ℕ} (hd : 0 < d) {s κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
      let I := Ioo (-1 : ℝ) 0
      let J₀ := Ioo (-1 / 2 : ℝ) 0
      let S := ball (0 : Space d) (1 / 16)
      IsWeakSolution s K I (H ∩ ball 0 1) u f →
      ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ S),
        |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioc (-1 / 4 : ℝ) 0,
      let R := θ * boundaryDistance H x
      let J := Ioo (t₀ - R ^ (2 * s)) t₀
      0 < R ∧ IsWeakSolution s K J (ball x (2 * R)) u f ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
          |u z| ≤ C * (A + T) * R ^ κ) ∧
        ((∀ᵐ t ∂(volume : Measure ℝ).restrict J,
          tail s R x u t ≤ ENNReal.ofReal (C * (A + T) * R ^ κ)) ∧
          tailTimeNorm ∞ J s R x u ≤ ENNReal.ofReal (C * (A + T) * R ^ κ)) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)), |f z| ≤ L) ∧
        R ^ (2 * s) * L ≤ L * R ^ κ := by
  let θ : ℝ := min (1 / 8) ((1 / 4 : ℝ) ^ (2 * s)⁻¹)
  have hθ : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hθ₈ : θ ≤ 1 / 8 := min_le_left _ _
  have hθTime : θ ^ (2 * s) ≤ 1 / 4 := by
    have he := Real.rpow_le_rpow hθ.le (min_le_right (1 / 8 : ℝ) ((1 / 4 : ℝ) ^ (2 * s)⁻¹))
      (by positivity : 0 ≤ 2 * s)
    rw [Real.rpow_inv_rpow (by norm_num) (mul_pos (by norm_num) hs).ne'] at he
    exact he
  have hκ₂ : κ < 2 * s := hκs.trans_lt (by linarith only [hs])
  obtain ⟨E, hE, hTailPower⟩ := tail_le_of_ae_boundaryDistance_power_exists
    hd hs hs₁ hκ hκ₂ θ⁻¹ (inv_nonneg.mpr hθ.le) (1 / 32) (by norm_num) (by norm_num)
  let C := max ((θ⁻¹ + 2) ^ κ) E
  have hC : 0 < C := hE.trans_le (le_max_right _ _)
  refine ⟨θ, C, hθ, hθ₈, hC, ?_⟩
  intro H hH h₀ K u f I J₀ S hu A T L hA hT hL hPow hTail hForce x hx t₀ ht₀
  let δ := boundaryDistance H x
  let R := θ * δ
  let J := Ioo (t₀ - R ^ (2 * s)) t₀
  have hOutside : (0 : Space d) ∈ Hᶜ := by
    rw [hH.frontier_eq] at h₀
    exact h₀.2
  have hComplement : Hᶜ.Nonempty := ⟨0, hOutside⟩
  have hxPos : 0 < δ := boundaryDistance_pos hH hComplement hx.1
  have hxNorm : ‖x‖ < 1 / 32 := by simpa only [mem_ball, dist_zero_right] using hx.2
  have hδNorm : δ ≤ ‖x‖ := by
    have h := boundaryDistance_le_add_dist H x 0
    simpa only [boundaryDistance_zero_of_compl hOutside, zero_add, dist_zero_right] using h
  have hR : 0 < R := mul_pos hθ hxPos
  have hRδ : 2 * R ≤ δ / 4 := by
    have h := mul_le_mul_of_nonneg_right hθ₈ hxPos.le
    change θ * δ ≤ (1 / 8 : ℝ) * δ at h
    linarith only [h]
  have hRsmall : R ≤ 1 / 32 := by linarith only [hRδ, hδNorm, hxNorm]
  have hRθ : R ≤ θ := mul_le_of_le_one_right hθ.le (by linarith only [hδNorm, hxNorm])
  have hRT : R ^ (2 * s) ≤ 1 / 4 :=
    (Real.rpow_le_rpow hR.le hRθ (by positivity)).trans hθTime
  have hRDepth : δ = θ⁻¹ * R := by
    dsimp only [R]
    rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  have hJ : J ⊆ J₀ := by
    intro t ht
    exact ⟨by linarith only [ht.1, ht₀.1, hRT], ht.2.trans_le ht₀.2⟩
  have hJI : J ⊆ I := hJ.trans (Ioo_subset_Ioo_left (by norm_num))
  have hS : ball x (1 / 32) ⊆ S := by
    intro y hy
    have h := dist_triangle y x (0 : Space d)
    rw [dist_zero_right, dist_zero_right] at h
    exact mem_ball.mpr (by
      rw [dist_zero_right]
      linarith only [h, hxNorm, mem_ball.mp hy])
  have hParent : ball x (2 * R) ⊆ H ∩ S := by
    have hRsmall' : 2 * R ≤ 1 / 32 := by linarith only [hRδ, hδNorm, hxNorm]
    have hRδ' : 2 * R ≤ boundaryDistance H x := by
      change 2 * R ≤ δ
      linarith only [hRδ, hxPos]
    exact subset_inter
      ((ball_subset_ball hRδ').trans (ball_boundaryDistance_subset hx.1 hH hComplement))
      ((ball_subset_ball hRsmall').trans hS)
  have hSpace : ball x (2 * R) ⊆ H ∩ ball (0 : Space d) 1 :=
    hParent.trans (inter_subset_inter_right H (ball_subset_ball (by norm_num)))
  have hWeak := IsWeakSolution.restrict s K I J (H ∩ ball 0 1)
    (ball x (2 * R)) u f hu isOpen_Ioo hJI isOpen_ball hSpace
  have hMass : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
      |u z| ≤ C * (A + T) * R ^ κ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono hJ (hParent.trans inter_subset_right)) hPow,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hMem
    have hZDist := mem_ball.mp hMem.2
    have hBnd : boundaryDistance H z.2 ≤ (θ⁻¹ + 2) * R := by
      have h := boundaryDistance_le_add_dist H z.2 x
      change boundaryDistance H z.2 ≤ δ + dist z.2 x at h
      rw [hRDepth] at h
      linarith only [h, hZDist]
    calc
      _ ≤ A * boundaryDistance H z.2 ^ κ := hz
      _ ≤ A * (((θ⁻¹ + 2) * R) ^ κ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDistance_nonneg H _) hBnd hκ.le) hA
      _ = (θ⁻¹ + 2) ^ κ * A * R ^ κ := by
        rw [Real.mul_rpow (by positivity) hR.le]
        ring
      _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact le_add_of_nonneg_right hT
  have hForceR := ae_restrict_of_ae_restrict_of_subset (prod_mono hJI hSpace) hForce
  have hForcePow : R ^ (2 * s) * L ≤ L * R ^ κ := by
    rw [mul_comm L]
    apply mul_le_mul_of_nonneg_right _ hL
    exact Real.rpow_le_rpow_of_exponent_ge hR (hRsmall.trans (by norm_num)) hκ₂.le
  refine ⟨hR, hWeak, hMass, ?_, hForceR, hForcePow⟩
  have hPowerSlices := ae_slices_of_ae_spacetime_restrict hPow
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
  have hTBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      tail s R x u t ≤ ENNReal.ofReal (C * (A + T) * R ^ κ) := by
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
      A hA hp x (by linarith only [hxNorm]) hS R hR hRsmall
      (by exact hRDepth.le)
    apply (ENNReal.toReal_le_toReal haFin.ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    calc
      (tail s R x u t).toReal ≤
          E * (A + (weightedTailNorm s (fun y => u (t, y))).toReal) * R ^ κ := haBound
      _ ≤ E * (A + T) * R ^ κ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine ⟨hTBound, ?_⟩
  rw [tailTimeNorm, eLpNorm_exponent_top hTMeas]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using hTBound)

/-- The same depth estimate when the boundary height is available on the larger ball. -/
theorem parabolic_curved_depth_closedTop_data_exists
    {d : ℕ} (hd : 0 < d) {s κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
      let I := Ioo (-1 : ℝ) 0
      let J₀ := Ioo (-1 / 2 : ℝ) 0
      let S := ball (0 : Space d) (1 / 8)
      IsWeakSolution s K I (H ∩ ball 0 1) u f →
      ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ S),
        |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioc (-1 / 4 : ℝ) 0,
      let R := θ * boundaryDistance H x
      let J := Ioo (t₀ - R ^ (2 * s)) t₀
      0 < R ∧ IsWeakSolution s K J (ball x (2 * R)) u f ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
          |u z| ≤ C * (A + T) * R ^ κ) ∧
        ((∀ᵐ t ∂(volume : Measure ℝ).restrict J,
          tail s R x u t ≤ ENNReal.ofReal (C * (A + T) * R ^ κ)) ∧
          tailTimeNorm ∞ J s R x u ≤ ENNReal.ofReal (C * (A + T) * R ^ κ)) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)), |f z| ≤ L) ∧
        R ^ (2 * s) * L ≤ L * R ^ κ := by
  obtain ⟨θ, C, hθ, hθ₈, hC, hSmall⟩ := parabolic_curved_depth_closedTop_data_exists_oneSixteenth
    hd hs hs₁ hκ hκs
  refine ⟨θ, C, hθ, hθ₈, hC, ?_⟩
  intro H hH h₀ K u f I J₀ S hu A T L hA hT hL hPow hTail hForce
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
    (J₀ ×ˢ ball (0 : Space d) (1 / 8)), |u z| ≤ A * boundaryDistance H z.2 ^ κ at hPow
  have hPowSmall := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (ball_subset_ball (by norm_num :
      (1 / 16 : ℝ) ≤ 1 / 8))) hPow
  exact hSmall H hH h₀ K u f hu A T L hA hT hL hPowSmall hTail hForce

/-- A structural fraction of the boundary depth gives a physical interior
cylinder with the original bounded source, the local height budget, and
the actual tail bound. -/
theorem parabolic_curved_depth_data_exists
    {d : ℕ} (hd : 0 < d) {s κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
      let I := Ioo (-1 : ℝ) 0
      let J₀ := Ioo (-1 / 2 : ℝ) 0
      let S := ball (0 : Space d) (1 / 8)
      IsWeakSolution s K I (H ∩ ball 0 1) u f →
      ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ S),
        |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioo (-1 / 4 : ℝ) 0,
      let R := θ * boundaryDistance H x
      let J := Ioo (t₀ - R ^ (2 * s)) t₀
      0 < R ∧ IsWeakSolution s K J (ball x (2 * R)) u f ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)),
          |u z| ≤ C * (A + T) * R ^ κ) ∧
        tailTimeNorm ∞ J s R x u ≤ ENNReal.ofReal (C * (A + T) * R ^ κ) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball x (2 * R)), |f z| ≤ L) ∧
        R ^ (2 * s) * L ≤ L * R ^ κ := by
  obtain ⟨θ, C, hθ, hθ₈, hC, hClosed⟩ :=
    parabolic_curved_depth_closedTop_data_exists hd hs hs₁ hκ hκs
  refine ⟨θ, C, hθ, hθ₈, hC, ?_⟩
  intro H hH h₀ K u f I J₀ S hu A T L hA hT hL hPow hTail hForce x hx t₀ ht₀ R J
  obtain ⟨hR, hWeak, hMass, hOrdinary, hSource, hScale⟩ :=
    hClosed H hH h₀ K u f hu A T L hA hT hL hPow hTail hForce x hx t₀ (Ioo_subset_Ioc_self ht₀)
  exact ⟨hR, hWeak, hMass, hOrdinary.2, hSource, hScale⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
