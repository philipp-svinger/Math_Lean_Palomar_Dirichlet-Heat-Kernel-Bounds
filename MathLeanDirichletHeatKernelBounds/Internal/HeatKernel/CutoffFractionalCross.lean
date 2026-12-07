/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.SymmetricRegionalForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! The full fractional energy of a supported cutoff from its regional energy. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A cutoff separated by a positive gap from the exterior of a ball has
a full fractional energy bounded by its regional energy and the local
quadratic mass scaled by the negative fractional power of the gap. -/
theorem cutoff_fractional_energy_from_regional_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R g : ℝ), 0 < g →
      ∀ (q w : Space d → ℝ), MemHs s q →
        MemLp w 2 (volume.restrict (ball x₀ R)) →
        (∀ x ∉ ball x₀ (R - g), q x = 0) → (∀ x, q x ^ 2 ≤ w x ^ 2) →
        (fractionalEnergy s univ univ q).toReal ≤
          (∫ z in ball x₀ R ×ˢ ball x₀ R, (gagliardoDifference s q z) ^ 2) +
            2 * (C * g ^ (-2 * s) * ∫ x in ball x₀ R, w x ^ 2) := by
  let p := (d : ℝ) + 2 * s
  have hp : -p < -(d : ℝ) := by dsimp only [p]; linarith
  obtain ⟨C, hC, hRadial⟩ := integral_norm_rpow_compl_ball_bound hd hp
  refine ⟨C, hC, ?_⟩
  intro x₀ R g hg q w hq hw hSupp hqw
  let N := ball x₀ R
  let B := ball x₀ (R - g)
  let μ := (volume : Measure (Space d)).restrict N
  let ν := (volume : Measure (Space d)).restrict Nᶜ
  let G (z : Space d × Space d) := (gagliardoDifference s q z) ^ 2
  let A := C * g ^ (-2 * s)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_pos_of_pos hg _).le
  have hBN : B ⊆ N := ball_subset_ball (by linarith only [hg])
  have hqN (x : Space d) (hx : x ∉ N) : q x = 0 :=
    hSupp x (fun hxB => hx (hBN hxB))
  have hG : Integrable G volume := by
    simpa only [G, Real.norm_eq_abs, sq_abs] using
      ((memHs_iff_memLp_gagliardo s q).1 hq).2.integrable_sq
  have hW : Integrable (fun x => w x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.integrable_sq
  have hSwap (z : Space d × Space d) : G z.swap = G z := by
    obtain ⟨x, y⟩ := z
    change (gagliardoDifference s q (y, x)) ^ 2 = _
    rw [gagliardoDifference_sq, show G (x, y) = _ from gagliardoDifference_sq s q (x, y)]
    rw [norm_sub_rev y x]
    congr 1
    ring
  have hZero (z : Space d × Space d) (hz : z ∈ Nᶜ ×ˢ Nᶜ) : G z = 0 := by
    simp only [G, gagliardoDifference_sq, hqN _ hz.1, hqN _ hz.2, sub_self, zero_pow
      (by norm_num : (2 : ℕ) ≠ 0), zero_div]
  have hSplit := integral_pair_regional_add_cross_of_symmetric N measurableSet_ball G hG hSwap hZero
  have hCrossInt : Integrable G (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [← space_pair_restrict_eq_prod]
    exact hG.integrableOn
  have hKernelBound (x : Space d) (hx : x ∈ B) :
      (∫ y, ‖y - x‖ ^ (-p) ∂ν) ≤ A := by
    have hSub : Nᶜ ⊆ (ball x g)ᶜ := by
      intro y hy hy'
      have hx' : dist x x₀ < R - g := hx
      have hy'' : R ≤ dist y x₀ := le_of_not_gt hy
      have hxy : dist y x < g := hy'
      linarith only [dist_triangle y x x₀, hx', hy'', hxy]
    have hMono := setIntegral_mono_set (hRadial x g hg).1
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg (y - x)) _)
      hSub.eventuallySubset
    have hExp : (d : ℝ) + -p = -2 * s := by dsimp only [p]; ring
    exact hMono.trans (by simpa only [A, hExp] using (hRadial x g hg).2)
  have hPoint (x : Space d) : (∫ y, G (x, y) ∂ν) ≤ A * w x ^ 2 := by
    have hEq : (∫ y, G (x, y) ∂ν) = q x ^ 2 * ∫ y, ‖y - x‖ ^ (-p) ∂ν := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := x₀) (ε := R)).compl]
        with y hy
      rw [show G (x, y) = _ from gagliardoDifference_sq s q (x, y)]
      rw [hqN y hy, sub_zero, Real.rpow_neg (norm_nonneg (y - x)), norm_sub_rev y x]
      rfl
    rw [hEq]
    by_cases hx : x ∈ B
    · calc
        q x ^ 2 * _ ≤ q x ^ 2 * A :=
          mul_le_mul_of_nonneg_left (hKernelBound x hx) (sq_nonneg _)
        _ ≤ w x ^ 2 * A := mul_le_mul_of_nonneg_right (hqw x) hA
        _ = _ := mul_comm _ _
    · rw [hSupp x hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
      exact mul_nonneg hA (sq_nonneg _)
  have hCross : (∫ z in N ×ˢ Nᶜ, G z) ≤ A * ∫ x in N, w x ^ 2 := by
    calc
      _ = ∫ x, (∫ y, G (x, y) ∂ν) ∂μ := by
        rw [← integral_prod G hCrossInt]
        dsimp only [μ, ν]
        rw [space_pair_restrict_eq_prod]
      _ ≤ ∫ x, A * w x ^ 2 ∂μ :=
        integral_mono_ae hCrossInt.integral_prod_left (hW.const_mul A) (ae_of_all _ hPoint)
      _ = _ := integral_const_mul _ _
  rw [← integral_gagliardoDifference_sq s q hq]
  change (∫ z, G z) ≤ (∫ z in N ×ˢ N, G z) + 2 * (A * ∫ x in N, w x ^ 2)
  linarith only [hSplit, hCross]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
