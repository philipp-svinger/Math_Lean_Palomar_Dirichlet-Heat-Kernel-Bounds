/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Uniform almost-order-(s) distance height for the stationary auxiliary profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Recenter the stationary physical weak equation on a spatial unit cap,
with the same translation-invariant kernel and unchanged stationary source. -/
theorem stationary_weak_translate_boundary_cap
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (Ω : Set (Space d)) (z : Space d) (I : Set ℝ)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (u f : Space d → ℝ)
    (hWeak : IsWeakSolution s (fun _ : ℝ => K₀) I (Ω ∩ ball z 1)
      (fun p => u p.2) (fun p => f p.2)) :
    IsWeakSolution s (fun _ : ℝ => K₀) I ({x | z + x ∈ Ω} ∩ ball 0 1)
      (fun p => u (z + p.2)) (fun p => f (z + p.2)) := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := timeAffine 0 1 s one_pos
  let X := spatialAffine z 1 one_pos O
  let P := spacetimeAffine 0 z 1 s one_pos O
  have hA (t : ℝ) : A t = t := by simp [A, timeAffine_apply, Real.one_rpow]
  have hX (x : Space d) : X x = z + x := by simp [X, O, spatialAffine_apply]
  have hP (p : SpaceTime d) : P p = (p.1, z + p.2) := congrArg₂ Prod.mk (hA p.1) (hX p.2)
  have hTime : A ⁻¹' I = I := by ext t; simp only [mem_preimage, hA]
  have hX₀ : X 0 = z := by simp [hX]
  have hSpace : X ⁻¹' ball z 1 = ball 0 1 := by
    have h := spatialAffine_preimage_ball z 1 one_pos O (0 : Space d) 1
    change X ⁻¹' ball (X 0) (1 * 1) = _ at h
    rwa [hX₀, one_mul] at h
  have hDomain : X ⁻¹' (Ω ∩ ball z 1) = {x | z + x ∈ Ω} ∩ ball 0 1 := by
    rw [preimage_inter, hSpace]
    congr 1
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hX]
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K₀) s 0 z 1 one_pos O =
      (fun _ : ℝ => K₀) := by
    funext t x y
    change ENNReal.ofReal ((1 : ℝ) ^ ((d : ℝ) + 2 * s)) * K₀ (X x) (X y) = K₀ x y
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, hX, hX, add_comm z x, add_comm z y]
    exact hTrans x y z
  have h := IsWeakSolution.rescale hd s hs (fun _ : ℝ => K₀) I (Ω ∩ ball z 1) _ _ hWeak
    0 z 1 1 one_pos one_pos O
  change IsWeakSolution s (energyFormScaledKernel (fun _ : ℝ => K₀) s 0 z 1 one_pos O)
    (A ⁻¹' I) (X ⁻¹' (Ω ∩ ball z 1)) (fun p => (1 : ℝ)⁻¹ * u (P p).2)
    (fun p => ((1 : ℝ) ^ (2 * s) / 1) * f (P p).2) at h
  simpa only [hKernel, hTime, hDomain, hP, inv_one, one_mul, Real.one_rpow, div_one] using h

/-- Every stationary auxiliary profile on the fixed bounded curved cap
has a uniform distance-height estimate of any order strictly below (s).
The estimate uses the actual closest frontier point and is uniform over
the same class of kernels and normalized energy profiles. -/
theorem bounded_stationary_harmonic_distance_height_almost_s_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y z, K₀ (x + z) (y + z) = K₀ x y) →
      ∀ u : Space d → ℝ, MemHs s u → Continuous u →
        (∀ x, |u x| ≤ 1) →
        (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) →
        (∀ p : HsZero d s D,
          energyForm (fun _ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ x ∈ ball (0 : Space d) 3, |u x| ≤ C * boundaryDistance D x ^ β := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hCompl : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd hDb
  have hFrontSub : frontier D ⊆ closedBall (0 : Space d) 2 :=
    frontier_subset_closure.trans ((closure_mono hSmall).trans closure_ball_subset_closedBall)
  have hCompact : IsCompact (frontier D) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_frontier hFrontSub
  obtain ⟨C, hC, hCenter⟩ := stationary_compact_patch_boundary_height_almost_s_exists
    hs hs₁ hds hlower hupper hα hβ₀ hβ D hD (frontier D) hCompact Subset.rfl
  let B := max C 1
  refine ⟨B, hC.trans_le (le_max_left _ _), ?_⟩
  intro K₀ hK hTrans u hu huC hBound hZero hForm x hx
  by_cases hxD : x ∈ D
  · by_cases hDepth : boundaryDistance D x < 1
    · obtain ⟨z, hz, hDist⟩ := exists_nearest_frontier hxD hCompl
      let v (y : Space d) := u (z + y)
      let Ω : Set (Space d) := {y | z + y ∈ D}
      let I := Ioo (-1 : ℝ) 0
      have hWeak := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
        K₀ hK D hD.1 hDb u hu hForm (-1) 0 (by norm_num)
      have hCap := IsWeakSolution.restrict_space s (fun _ => K₀) I D (D ∩ ball z 1)
        (fun p => u p.2) 0 hWeak (hD.1.inter isOpen_ball) inter_subset_left
      have hCentered := stationary_weak_translate_boundary_cap hd hs D z I K₀ hTrans u 0 hCap
      have hDistNorm : ‖x - z‖ = boundaryDistance D x := by rw [hDist, dist_eq_norm]
      have hLocalZero : (fun p : SpaceTime d => v p.2) =ᵐ[
          volume.restrict (I ×ˢ (ball 0 1 \ Ω))] 0 := by
        have hzNorm := mem_closedBall_zero_iff.mp (hFrontSub hz)
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
          (measurableSet_ball.diff (hD.1.preimage (continuous_const.add
            continuous_id)).measurableSet))]
          with p hp
        have hNear : z + p.2 ∈ ball (0 : Space d) 3 := by
          apply mem_ball_zero_iff.mpr
          have hpNorm : ‖p.2‖ < 1 := mem_ball_zero_iff.mp hp.2.1
          exact (norm_add_le _ _).trans_lt (by linarith only [hzNorm, hpNorm])
        exact hZero _ ⟨hNear, hp.2.2⟩
      have hHeight := hCenter z hz K₀ hK hTrans v 0
        (huC.comp (continuous_const.add continuous_id)).continuousOn
        (fun y => hBound _) hCentered hLocalZero
        (Eventually.of_forall fun _ => abs_zero.trans_le zero_le_one)
        (x - z) (mem_ball_zero_iff.mpr (hDistNorm.trans_lt hDepth))
      change |u (z + (x - z))| ≤ C * ‖x - z‖ ^ β at hHeight
      rw [add_sub_cancel, hDistNorm] at hHeight
      exact hHeight.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (boundaryDistance_nonneg D x) _))
    · calc
        |u x| ≤ 1 := hBound x
        _ ≤ boundaryDistance D x ^ β := Real.one_le_rpow (le_of_not_gt hDepth) hβ₀.le
        _ ≤ B * boundaryDistance D x ^ β := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_right C 1)
              (Real.rpow_nonneg (boundaryDistance_nonneg D x) β)
  · rw [hZero x ⟨hx, hxD⟩, abs_zero]
    exact mul_nonneg (hC.le.trans (le_max_left _ _))
      (Real.rpow_nonneg (boundaryDistance_nonneg D x) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
