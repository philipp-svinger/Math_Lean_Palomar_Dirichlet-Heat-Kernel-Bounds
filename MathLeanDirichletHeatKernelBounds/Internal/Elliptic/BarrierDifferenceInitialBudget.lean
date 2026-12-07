/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicExteriorEnergyStability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity

/-! The global initial L¹ and tail budget for the difference of two exact
stationary exterior solutions. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The actual kernel difference bounds the global mass and the initial
ordinary mass-tail excess of two solutions with the same exterior datum. -/
theorem barrier_difference_initial_mass_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hSmall : D ⊆ ball 0 2) (g : Space d → ℝ) (hg : MemHs s g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ →
        u₁ =ᵐ[volume.restrict Dᶜ] g → u₂ =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
        Integrable (u₁ - u₂) volume ∧
        (∫ x : Space d, |(u₁ - u₂) x|) ≤ C * γ ∧
        ∀ (x : Space d) (r : ℝ), 0 < r → stationaryMassTail s (u₁ - u₂) x r ≤ C * γ := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let P := (((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * V)) * V) ^ (1 / 2 : ℝ) *
          (2 : ℝ) ^ ((d : ℝ) / 2 + s)
  let A := P * (upper / lower ^ 2) * Real.sqrt (fractionalEnergy s univ univ g).toReal
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hGap : 0 < (3 : ℝ) ^ d - (2 : ℝ) ^ d :=
    sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')
  have hUpper : 0 ≤ upper := hlower.le.trans hupper
  have hA : 0 ≤ A := by dsimp only [A, P]; positivity
  refine ⟨1 + 2 * A, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ γ hγ hclose u₁ u₂ hu₁ hu₂ hEg₁ hEg₂ hF₁ hF₂
  let v : Space d → ℝ := u₁ - u₂
  have hv : MemHs s v := hu₁.sub s hu₂
  have hvExt : v =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [hEg₁.trans hEg₂.symm] with x hx
    change u₁ x - u₂ x = 0
    rw [hx, sub_self]
  have hv₂ : v =ᵐ[volume.restrict (ball (0 : Space d) 2)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hSmall) hvExt
  obtain ⟨hInt, hMass⟩ := poincare_zeroExterior_ball_global_l1 hd hs (0 : Space d)
    (R := 2) (by norm_num) v hv hv₂
  have hS := harmonic_exterior_kernel_difference_fractionalEnergy_sqrt_le_of_data hd
    (K₁ := fun _ => K₁) (K₂ := fun _ => K₂) hK₁ hK₂ hlower hupper hγ 0 hclose D g u₁ u₂ hg
    hu₁ hu₂ hEg₁ hEg₂ hF₁ hF₂
  have hGlobal : (∫ x : Space d, |v x|) ≤ A * γ := by
    calc
      _ ≤ P * Real.sqrt (fractionalEnergy s univ univ v).toReal := by
        simpa only [P, Real.sqrt_eq_rpow] using hMass
      _ ≤ P * (((upper / lower ^ 2) * Real.sqrt (fractionalEnergy s univ univ g).toReal) * γ) :=
        mul_le_mul_of_nonneg_left hS (by dsimp only [P]; positivity)
      _ = A * γ := by dsimp only [A]; ring
  refine ⟨hInt, hGlobal.trans (mul_le_mul_of_nonneg_right (by linarith only [hA]) hγ), ?_⟩
  intro x r hr
  let R := max r (‖x‖ + 3)
  have hrR : r ≤ R := le_max_left _ _
  have hR : 0 < R := hr.trans_le hrR
  have hD : D ⊆ ball x R := by
    intro y hy
    have hy₂ := mem_ball_zero_iff.mp (hSmall hy)
    have hDist := dist_triangle y 0 x
    rw [dist_zero_right, dist_zero_left] at hDist
    have hxR : ‖x‖ + 3 ≤ R := le_max_right _ _
    exact mem_ball.mpr (by linarith only [hDist, hy₂, hxR])
  have hvR : v =ᵐ[volume.restrict (ball x R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hD) hvExt
  obtain ⟨P₀, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hFin := (hWeight v hv.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.1.eLpNorm_lt_top)
  have hScale := stationaryMassTail_le_twice_of_le hd hs v hv.1.aemeasurable hFin x hr hrR
  rw [stationaryMassTail_of_zero_exterior v x R hvR] at hScale
  have hLocal : (∫ y in ball x R, |v y|) ≤ ∫ y, |v y| :=
    setIntegral_le_integral hInt.abs (Eventually.of_forall fun _ => abs_nonneg _)
  exact hScale.trans ((mul_le_mul_of_nonneg_left (hLocal.trans hGlobal) (by norm_num)).trans
    (by nlinarith only [hγ]))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
