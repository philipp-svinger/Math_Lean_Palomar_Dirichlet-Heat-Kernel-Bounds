/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! Comparison radii and donor bounds at a fixed positive elapsed time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

theorem boundary_donor_duration_le_half
    {s η ℓ : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hηtime : η ^ (2 * s) ≤ 1 / 2) (hℓ : 0 < ℓ) :
    (η * ℓ ^ (1 / (2 * s))) ^ (2 * s) ≤ ℓ / 2 := by
  rw [Real.mul_rpow hη.le (Real.rpow_nonneg hℓ.le _),
    one_div, Real.rpow_inv_rpow hℓ.le (by positivity : 0 < 2 * s).ne']
  calc
    η ^ (2 * s) * ℓ ≤ (1 / 2) * ℓ := mul_le_mul_of_nonneg_right hηtime hℓ.le
    _ = ℓ / 2 := by ring

/-- With the donor radius fixed as a fraction of the diffusion scale, its
past lies at elapsed times comparable to the final elapsed time. -/
theorem boundary_donor_elapsed_mem_Icc
    {s η ℓ t : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hηtime : η ^ (2 * s) ≤ 1 / 2) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (ℓ - (η * ℓ ^ (1 / (2 * s))) ^ (2 * s)) ℓ) :
    t ∈ Icc (ℓ / 2) ℓ := by
  have hSize := boundary_donor_duration_le_half hs hη hηtime hℓ
  exact ⟨by linarith only [ht.1, hSize], ht.2.le⟩

theorem boundary_donor_depth_ge_at_elapsed
    {s η ℓ t depth : ℝ} (hs : 0 < s) (hη : 0 < η)
    (ht : 0 < t) (htℓ : t ≤ ℓ)
    (hDepth : 3 * (η * ℓ ^ (1 / (2 * s))) / 2 ≤ depth) :
    (η / 4) * t ^ (1 / (2 * s)) ≤ depth := by
  have hL := Real.rpow_pos_of_pos (ht.trans_le htℓ) (1 / (2 * s))
  have hηL := mul_pos hη hL
  calc
    (η / 4) * t ^ (1 / (2 * s)) ≤ (η / 4) * ℓ ^ (1 / (2 * s)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htℓ (by positivity)) (by positivity)
    _ ≤ 3 * (η * ℓ ^ (1 / (2 * s))) / 2 := by linarith only [hηL]
    _ ≤ depth := hDepth

/-- The kernel profile is positive at every pair of points and every positive time. -/
theorem wholeSpaceHeatKernelProfile_pos
    {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space d) :
    0 < wholeSpaceHeatKernelProfile s t x y := by
  rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht]
  exact div_pos ht (Real.rpow_pos_of_pos
    ((Real.rpow_pos_of_pos ht _).trans_le (le_max_left _ _)) _)

/-- Interior estimates at donor points give a uniform amplitude on the
whole past donor cylinder, including when the target is far from the other endpoint. -/
theorem interior_kernel_lower_gives_boundary_donor
    {d : ℕ} {s η ℓ t c : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hℓ : 0 < ℓ) (hc : 0 < c)
    {Ω : Set (Space d)} {x y w : Space d}
    (ht : t ∈ Icc (ℓ / 2) ℓ)
    (hy : (η / 4) * ℓ ^ (1 / (2 * s)) ≤ boundaryDistance Ω y)
    (hw : 3 * (η * ℓ ^ (1 / (2 * s))) / 2 ≤ boundaryDistance Ω w)
    (hMove : dist w x ≤ 6 * (η * ℓ ^ (1 / (2 * s))))
    {value : ℝ}
    (hInterior : (η / 4) * t ^ (1 / (2 * s)) ≤
      min (boundaryDistance Ω w) (boundaryDistance Ω y) →
      c * wholeSpaceHeatKernelProfile s t w y ≤ value) :
    (c * (1 / (2 * (7 : ℝ) ^ ((d : ℝ) + 2 * s)))) *
      wholeSpaceHeatKernelProfile s ℓ x y ≤ value := by
  let L := ℓ ^ (1 / (2 * s))
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have htpos : 0 < t := (half_pos hℓ).trans_le ht.1
  have hTimeScale : t ^ (1 / (2 * s)) ≤ L :=
    Real.rpow_le_rpow htpos.le ht.2 (by positivity)
  have hDepth : (η / 4) * t ^ (1 / (2 * s)) ≤
      min (boundaryDistance Ω w) (boundaryDistance Ω y) :=
    le_min (boundary_donor_depth_ge_at_elapsed hs hη htpos ht.2 hw)
      ((mul_le_mul_of_nonneg_left hTimeScale (by positivity)).trans hy)
  have hDist : dist x w ≤ 6 * L := by
    rw [dist_comm]
    exact hMove.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hL.le hη₁) (by norm_num))
  have hProfile := wholeSpace_heat_kernel_profile_boundary_donor_lower hs
    (show (0 : ℝ) ≤ 6 by norm_num) hℓ ht.1 ht.2 (y := y) hDist
  have hProfile' :
      (1 / (2 * (7 : ℝ) ^ ((d : ℝ) + 2 * s))) * wholeSpaceHeatKernelProfile s ℓ x y ≤
        wholeSpaceHeatKernelProfile s t w y := by
    convert hProfile using 2; norm_num
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hProfile' hc.le).trans (hInterior hDepth)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
