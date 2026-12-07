/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryDirichletL1Bound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Localizing the homogeneous replacement preserves a linear size
budget for both the whole-space profile and its actual cutoff forcing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The homogeneous replacement on a unit Dirichlet cap agrees near the
center with a bounded profile solving the original kernel equation with
the explicit cutoff source. All bounds are linear in the weighted datum. -/
theorem stationary_harmonic_morrey_cutoff_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ v : Space d → ℝ, MemHs s v →
        v =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 →
        (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        let η := ballCutoff (0 : Space d) (1 / 2) (by norm_num)
        let w := fun x => η x * v x
        let f := fun x => exteriorCutoffSource (fun _ : ℝ => K) (ball (0 : Space d) (1 / 4))
          η (fun z : SpaceTime d => v z.2) 0 x
        let J := Ioo (-1 : ℝ) 0
        let D := Ω ∩ ball (0 : Space d) (1 / 8)
        w =ᵐ[volume.restrict (ball (0 : Space d) (1 / 4))] v ∧
        (∀ᵐ x ∂volume, |w x| ≤ C * (weightedTailNorm s v).toReal) ∧
        IsWeakSolution s (fun _ => K) J D (fun z => w z.2) (fun z => f z.2) ∧
        w =ᵐ[volume.restrict (ball (0 : Space d) (1 / 8) \ Ω)] 0 ∧
        (∀ᵐ x ∂(volume.restrict D), |f x| ≤ C * (weightedTailNorm s v).toReal) := by
  obtain ⟨C₀, hC₀, hLocal⟩ := stationary_harmonic_dirichlet_unit_weighted_bound_exists
    hd hs hs₁ hds hlower hupper
  obtain ⟨A, hA, hCompare⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  let C₁ := upper * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * ((1 / 4 : ℝ) ^ (2 * s))⁻¹
  let C₂ := A * (1 / 4 : ℝ) ^ (-(d : ℝ))
  have hUpper : 0 < upper := hlower.trans_le hupper
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₀ + C₁ * C₂, add_pos_of_pos_of_nonneg hC₀ (mul_nonneg hC₁ hC₂), ?_⟩
  intro Ω hΩ K hK v hv hvZero hForm η w f J D
  let B := ball (0 : Space d) 1
  let U := fun z : SpaceTime d => v z.2
  let W := (weightedTailNorm s v).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hvWeak : IsWeakSolution s (fun _ => K) J (Ω ∩ B) U 0 :=
    stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
      K hK (Ω ∩ B) (hΩ.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
      v hv hForm (-1) 0 (by norm_num)
  obtain ⟨P, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hFin := (hWeight v hv.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.1.eLpNorm_lt_top)
  obtain ⟨hTailFin, hTailB, _⟩ := (hCompare v hv.1.aemeasurable hFin).2.2
    (0 : Space d) (by simp) (1 / 4) (by norm_num) (by norm_num)
  have hF : (volume : Measure ℝ) J = 1 := by norm_num [J, Real.volume_Ioo]
  have hI : (volume : Measure ℝ) J < ∞ := hF.trans_lt ENNReal.one_lt_top
  have hJ : (volume : Measure ℝ).restrict J ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, hF]
    exact one_ne_zero
  have hTailLp : eLpNorm (tail s ((1 / 2 : ℝ) / 2) 0 U) ∞ (volume.restrict J) < ∞ := by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    change eLpNorm (fun _ : ℝ => tail s (1 / 4) 0 U 0) ∞ (volume.restrict J) < ∞
    simpa [eLpNorm_const _ ENNReal.top_ne_zero hJ, U] using hTailFin
  have hFit : D ⊆ Ω ∩ B :=
    inter_subset_inter_right Ω (ball_subset_ball (by norm_num))
  have hCut : IsWeakSolution s (fun _ => K) J D (fun z => w z.2) (fun z => f z.2) := by
    have h := IsWeakSolution.exteriorCutoff_subdomain hd hs hK hlower hupper ∞
      le_top J hI (Ω ∩ B) U 0 hvWeak 0 (1 / 2) (by norm_num)
      D (hΩ.inter isOpen_ball) hFit (by
        rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num]
        exact inter_subset_right) hTailLp
    simpa only [w, f, η, U, exteriorCutoffSource, Pi.zero_apply, zero_add,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using h
  have hEq : w =ᵐ[volume.restrict (ball (0 : Space d) (1 / 4))] v := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d)
      (1 / 4)))]
      with x hx
    change η x * v x = v x
    have hx' : x ∈ closedBall (0 : Space d) ((1 / 2 : ℝ) / 2) := by
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
      exact ball_subset_closedBall hx
    have hη : η x = 1 := ballCutoff_one _ _ _ hx'
    rw [hη, one_mul]
  have hLocal' := (ae_restrict_iff' (measurableSet_ball : MeasurableSet
    (ball (0 : Space d) (1 / 2)))).mp (hLocal Ω hΩ K hK v hv hvZero hForm)
  have hGlobal : ∀ᵐ x ∂volume, |w x| ≤ (C₀ + C₁ * C₂) * W := by
    filter_upwards [hLocal'] with x hx
    change |η x * v x| ≤ _
    by_cases hxB : x ∈ ball (0 : Space d) (1 / 2)
    · have hη : η x ∈ Icc (0 : ℝ) 1 := ballCutoff_mem_Icc (0 : Space d) (1 / 2) (by norm_num) x
      rw [abs_mul, abs_of_nonneg hη.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) hη.2).trans (hx hxB)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC₁ hC₂)) hW)
    · have hη : η x = 0 := Function.notMem_support.mp fun h => hxB
        (ball_subset_ball (by norm_num : (3 : ℝ) * (1 / 2) / 4 ≤ 1 / 2)
          (by rwa [ballCutoff_support] at h))
      rw [hη, zero_mul, abs_zero]
      exact mul_nonneg (add_nonneg hC₀.le (mul_nonneg hC₁ hC₂)) hW
  have hzSmall : v =ᵐ[volume.restrict (ball (0 : Space d) (1 / 8) \ Ω)] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (show ball (0 : Space d) (1 / 8) \ Ω ⊆ ball 0 1 \ Ω from
        fun _ hx => ⟨ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) hx.1, hx.2⟩) hvZero
  have hzW : w =ᵐ[volume.restrict (ball (0 : Space d) (1 / 8) \ Ω)] 0 := by
    filter_upwards [hzSmall] with x hx
    change η x * v x = 0
    rw [show v x = 0 from hx, mul_zero]
  have hSourceAE := IsWeakSolution.exteriorCutoffSource_abs_le_tail_ae hd hs hK hlower hupper
    J (Ω ∩ B) U 0 hvWeak 0 (1 / 2) (by norm_num)
  let : NeZero ((volume : Measure ℝ).restrict J) := ⟨hJ⟩
  obtain ⟨t, ht⟩ := hSourceAE.exists
  refine ⟨hEq, hGlobal, hCut, hzW, ?_⟩
  filter_upwards [ae_restrict_mem (hΩ.measurableSet.inter measurableSet_ball :
    MeasurableSet D)] with x hx
  have hx' : x ∈ ball (0 : Space d) ((1 / 2 : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num]
    exact hx.2
  have hSrc : |f x| ≤ C₁ * (tail s (1 / 4) 0 U 0).toReal := by
    simpa only [f, η, U, C₁, exteriorCutoffSource, tail,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using ht x hx'
  exact (hSrc.trans (mul_le_mul_of_nonneg_left hTailB hC₁)).trans (by
    change C₁ * (C₂ * W) ≤ (C₀ + C₁ * C₂) * W
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hW)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
