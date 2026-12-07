/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryPowerSubsolution
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BufferedStationarySubsolutionComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDepthCorkscrewShells

/-! The quantitative intermediate power lower bound used in the Hopf
argument for the separated exterior problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- On the actual auxiliary cap, a uniformly positive interior lower
bound on depth balls supplies the near-order-`2s` lower barrier. -/
theorem stationary_harmonic_near_order_distance_lower_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α c : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hc : 0 < c)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hBound : Bornology.IsBounded D) :
    ∃ γ₀ b : ℝ, 0 < γ₀ ∧ γ₀ < s ∧ 0 < b ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ u : Space d → ℝ, MemHs s u → Continuous u → (∀ y, 0 ≤ u y) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ x ∈ D, ∀ R : ℝ, 0 < R → R ≤ 1 → ball x (16 * R / 7) ⊆ D →
          c * R ^ (2 * s) ≤ u x) →
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ x ∈ D, b * boundaryDistance D x ^ (2 * s - γ) ≤ u x := by
  have hExt : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd hBound
  obtain ⟨κ, ρ, hκ, hκ₁, hρ, hCork⟩ := bounded_c1Alpha_uniform_interior_corkscrew hD hα hBound
  obtain ⟨γ₀, η, hγ₀, hγ₀s, hη, hη₁, hSub⟩ :=
    exists_near_order_regularized_boundaryDistance_power_subsolution hd hs hs₁ hlower hupper
      hκ hκ₁ hρ
  obtain ⟨δ, hLip, hSmooth, hCompare, hOperator⟩ := hSub D hD.1 hBound hExt hCork
  obtain ⟨z, hz⟩ := hExt
  obtain ⟨R, hR, hBall⟩ := hBound.subset_ball_lt 0 z
  have hExt : Dᶜ.Nonempty := ⟨z, hz⟩
  let M := max 1 (2 * R)
  let r := η / 4
  let m := c * r ^ (2 * s) / M ^ 2
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hr : 0 < r := div_pos hη (by norm_num)
  have hr₁ : r ≤ 1 := by dsimp only [r]; linarith only [hη₁]
  have hm : 0 < m := div_pos (mul_pos hc (Real.rpow_pos_of_pos hr _)) (by positivity)
  refine ⟨γ₀, m * (2 / 3 : ℝ) ^ (2 : ℕ), hγ₀, hγ₀s, by positivity, ?_⟩
  intro K₀ hK hTrans u hu huC huN huForm huInside γ hγ hγlim x hx
  let p := 2 * s - γ
  let U := D ∩ {y | boundaryDistance D y < η}
  let W₀ (y : Space d) := δ y ^ p
  let W (y : Space d) := m * W₀ y
  have hU : IsOpen U := hD.1.inter (isOpen_lt
    (show Continuous (boundaryDistance D) from continuous_infDist_pt Dᶜ) continuous_const)
  have hp : 0 < p := by dsimp only [p]; linarith only [hs, hγlim.trans_lt hγ₀s]
  have hp₂ : p ≤ 2 := by dsimp only [p]; linarith only [hs₁, hγ]
  have hδ (y : Space d) : 0 ≤ δ y := (mul_nonneg (by norm_num)
    (boundaryDistance_nonneg D y)).trans (hCompare y).1
  have hPos (y : Space d) (hy : y ∈ D) : 0 < δ y :=
    (mul_pos (by norm_num) (boundaryDistance_pos hD.1 hExt hy)).trans_le (hCompare y).1
  have hδZero (y : Space d) (hy : y ∉ D) : δ y = 0 :=
    le_antisymm (by simpa only [boundaryDistance_zero_of_compl hy, mul_zero] using (hCompare y).2)
      (hδ y)
  have hMax (y : Space d) : δ y ≤ M := by
    by_cases hy : y ∈ D
    · have h := boundaryDistance_le_add_dist D y z
      rw [boundaryDistance_zero_of_compl hz, zero_add] at h
      exact ((hCompare y).2.trans
        (mul_le_mul_of_nonneg_left (h.trans (mem_ball.mp (hBall hy)).le) (by norm_num))).trans
        (le_max_right _ _)
    · rw [hδZero y hy]
      exact hM.le
  have hW0 (y : Space d) : W₀ y ≤ M ^ 2 := by
    exact (Real.rpow_le_rpow (hδ y) (hMax y) hp.le).trans
      (by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hM₁ hp₂)
  have hWCont : Continuous W :=
    continuous_const.mul ((Real.continuous_rpow_const hp.le).comp hLip.continuous)
  have hWSmooth₀ : ContDiffOn ℝ ∞ W₀ D :=
    hSmooth.rpow_const_of_ne (fun y hy => (hPos y hy).ne')
  have hWSmooth : ContDiffOn ℝ ∞ W U :=
    (contDiffOn_const.mul hWSmooth₀).mono inter_subset_left
  have hWBound (y : Space d) : 0 ≤ W y ∧ W y ≤ c * r ^ (2 * s) := by
    refine ⟨mul_nonneg hm.le (Real.rpow_nonneg (hδ y) _), ?_⟩
    calc
      _ ≤ m * M ^ 2 := mul_le_mul_of_nonneg_left (hW0 y) hm.le
      _ = _ := by dsimp only [m]; field_simp
  have hOutside (y : Space d) (hy : y ∉ U) : W y ≤ u y := by
    by_cases hyD : y ∈ D
    · have hDepth : η ≤ boundaryDistance D y := le_of_not_gt (fun h => hy ⟨hyD, h⟩)
      have hB := ball_boundaryDistance_subset hyD hD.1 hExt
      have hSub' : ball y (16 * r / 7) ⊆ D := (ball_subset_ball
        (by dsimp only [r]; linarith only [hη, hDepth])).trans hB
      exact (hWBound y).2.trans (huInside y hyD r hr hr₁ hSub')
    · change m * δ y ^ p ≤ _
      rw [hδZero y hyD, Real.zero_rpow hp.ne', mul_zero]
      exact huN y
  have hPoint (y : Space d) (hy : y ∈ U) :
      symmetricKernelOperator (fun _ => K₀) 0 W y ≤ 0 := by
    have h := (hOperator (fun _ => K₀) hK 0 γ hγ hγlim y hy.1 hy.2).2
    have e (v : Space d) : symmetricKernelIncrement W y v * (K₀ y v).toReal =
        m * (symmetricKernelIncrement W₀ y v * (K₀ y v).toReal) := by
      dsimp only [W, symmetricKernelIncrement]
      ring
    unfold symmetricKernelOperator
    simp_rw [e, integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hm.le
      (h.trans (neg_nonpos.mpr (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)))
  have hOrder := stationary_subsolution_le_of_buffered_level_tests hd hs hs₁ hlower hupper
    K₀ hK hTrans D U hD.1 hBound hU inter_subset_left u W hu huC hWCont hWSmooth _
    (by positivity) hWBound huForm hPoint hOutside
  have hLower : (2 / 3 : ℝ) ^ (2 : ℕ) * boundaryDistance D x ^ p ≤ W₀ x := calc
    _ = (2 / 3 : ℝ) ^ (2 : ℝ) * boundaryDistance D x ^ p := by rw [Real.rpow_two]
    _ ≤ (2 / 3 : ℝ) ^ p * boundaryDistance D x ^ p := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp₂)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)
    _ = ((2 / 3 : ℝ) * boundaryDistance D x) ^ p :=
      (Real.mul_rpow (by norm_num) (boundaryDistance_nonneg _ _)).symm
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (by norm_num) (boundaryDistance_nonneg D x))
      (hCompare x).1 hp.le
  exact (show (m * (2 / 3 : ℝ) ^ (2 : ℕ)) * boundaryDistance D x ^ p ≤ W x from
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLower hm.le)).trans (hOrder x)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
