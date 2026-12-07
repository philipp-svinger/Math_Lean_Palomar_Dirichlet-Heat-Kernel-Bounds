/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Algebra.Order.Floor.Semiring

/-! Uniform weighted-tail control of dilated ancient solutions from cylinder
essential suprema. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Ancient cylinder growth yields a simultaneous almost-everywhere
polynomial bound on the full spatial slices of every normalized time
interval after parabolic dilation. -/
theorem ancient_cylinder_growth_dilated_ae_bound
    {d : ℕ} {s γ A : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (u : SpaceTime d → ℝ)
    (hGrowth : ∀ R : ℝ, 1 ≤ R →
      eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (A * R ^ γ))
    (R : ℝ) (hR : 1 ≤ R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      ∀ᵐ x : Space d ∂volume,
        |u (R ^ (2 * s) * t, R • x)| ≤ (A * R ^ γ) * (1 + ‖x‖) ^ γ := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let I := Ioo (-1 : ℝ) 0
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine 0 (0 : Space d) R s hR₀ O
  have hP (z : SpaceTime d) : P z = (R ^ (2 * s) * z.1, R • z.2) := by
    change (timeAffine 0 R s hR₀ z.1, spatialAffine 0 R hR₀ O z.2) = _
    simp only [timeAffine_apply, zero_add, spatialAffine_apply,
      O, LinearIsometryEquiv.coe_refl, id_eq]
  have hOn (n : ℕ) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ ball (0 : Space d) ((n : ℝ) + 1)),
      |u (P z)| ≤ A * (R * ((n : ℝ) + 1)) ^ γ := by
    let L := R * ((n : ℝ) + 1)
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hRL : R ≤ L := le_mul_of_one_le_right hR₀.le hn
    have hL : 1 ≤ L := hR.trans hRL
    let Q := cylinder s (univ : Set (Space d)) L
    have hSub : I ×ˢ ball (0 : Space d) ((n : ℝ) + 1) ⊆ P ⁻¹' Q := by
      intro z hz
      change P z ∈ Q
      rw [hP]
      change (R ^ (2 * s) * z.1, R • z.2) ∈
        Ioo (-(L ^ (2 * s))) 0 ×ˢ (univ ∩ ball (0 : Space d) L)
      have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR₀ _
      have hzOpen : -1 < z.1 := hz.1.1
      have hzNeg : z.1 < 0 := hz.1.2
      have hLow := mul_lt_mul_of_pos_left hzOpen hp
      rw [mul_neg_one] at hLow
      have hPow := Real.rpow_le_rpow hR₀.le hRL (by positivity : 0 ≤ 2 * s)
      refine ⟨⟨(neg_le_neg hPow).trans_lt hLow, mul_neg_of_pos_of_neg hp hzNeg⟩,
        mem_univ _, mem_ball.mpr ?_⟩
      have hzNorm := mem_ball.mp hz.2
      rw [dist_zero_right] at hzNorm ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR₀]
      exact mul_lt_mul_of_pos_left hzNorm hR₀
    have hQBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
        |u z| ≤ A * L ^ γ := by
      have hM : 0 ≤ A * L ^ γ := mul_nonneg hA (Real.rpow_nonneg (zero_le_one.trans hL) _)
      have hAe : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
          ‖u z‖ₑ ≤ eLpNormEssSup u (volume.restrict Q) := ae_le_eLpNormEssSup
      filter_upwards [hAe] with z hz
      rw [← ofReal_norm, Real.norm_eq_abs] at hz
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp
        (hz.trans (eLpNormEssSup_le_eLpNorm_top.trans (hGrowth L hL)))
    exact ae_restrict_of_ae_restrict_of_subset hSub
      (spacetimeAffine_ae_pull 0 0 R s hR₀ O Q hQBound)
  have hAll : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      ∀ n : ℕ, z.2 ∈ ball (0 : Space d) ((n : ℝ) + 1) →
        |u (P z)| ≤ A * (R * ((n : ℝ) + 1)) ^ γ := by
    apply ae_all_iff.mpr
    intro n
    let B := ball (0 : Space d) ((n : ℝ) + 1)
    let E := (univ : Set ℝ) ×ˢ B
    have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_ball
    have hBoundE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
        z ∈ E → |u (P z)| ≤ A * (R * ((n : ℝ) + 1)) ^ γ := by
      apply (ae_restrict_iff' hE).mp
      rw [Measure.restrict_restrict hE]
      have he : E ∩ (I ×ˢ (univ : Set (Space d))) = I ×ˢ B := by
        rw [prod_inter_prod, univ_inter, inter_univ]
      rw [he]
      exact hOn n
    filter_upwards [hBoundE] with z hz hx
    exact hz ⟨mem_univ _, hx⟩
  have hJoint : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      |u (R ^ (2 * s) * z.1, R • z.2)| ≤ (A * R ^ γ) * (1 + ‖z.2‖) ^ γ := by
    filter_upwards [hAll] with z hz
    let n := ⌊‖z.2‖⌋₊
    have hn₁ : ‖z.2‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn₂ : (n : ℝ) + 1 ≤ 1 + ‖z.2‖ := by
      linarith only [Nat.floor_le (norm_nonneg z.2)]
    rw [← hP]
    have hPz := hz n (mem_ball.mpr (by rwa [dist_zero_right]))
    rw [Real.mul_rpow hR₀.le (by positivity)] at hPz
    calc
      _ ≤ A * (R ^ γ * ((n : ℝ) + 1) ^ γ) := hPz
      _ = (A * R ^ γ) * ((n : ℝ) + 1) ^ γ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn₂ hγ)
        (mul_nonneg hA (Real.rpow_nonneg hR₀.le _))
  simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hJoint

/-- The literal weighted tail of the dilated profile is uniformly bounded
in time at the same growth rate as the original cylinder essential suprema. -/
theorem ancient_cylinder_growth_dilated_weighted_tail_exists
    {d : ℕ} (hd : 0 < d) {s γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ R : ℝ, 1 ≤ R →
        eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
          ENNReal.ofReal (A * R ^ γ)) →
      ∀ R : ℝ, 1 ≤ R →
        ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
          weightedTailNorm s (fun x => u (R ^ (2 * s) * t, R • x)) ≤
            ENNReal.ofReal (C * A * R ^ γ) := by
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ γ
  have hφ : Continuous φ := by
    refine (continuous_const.add continuous_norm).rpow_const ?_
    intro x
    exact Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖x‖))
  have hφ₀ (x : Space d) : 0 ≤ φ x := Real.rpow_nonneg (by positivity) _
  have hφTail : weightedTailNorm s φ < ∞ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s γ 1 hs hγ hγ₂
      zero_le_one hφ.measurable.aemeasurable
    exact Eventually.of_forall fun x => by rw [abs_of_nonneg (hφ₀ x), one_mul]
  let C := 1 + (weightedTailNorm s φ).toReal
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg
  have hTailC : weightedTailNorm s φ ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hφTail.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro u A hA hGrowth R hR
  filter_upwards [ancient_cylinder_growth_dilated_ae_bound hs hγ hA u hGrowth R hR] with t ht
  let M := A * R ^ γ
  have hM : 0 ≤ M := mul_nonneg hA (Real.rpow_nonneg (zero_le_one.trans hR) _)
  have hLe : weightedTailNorm s (fun x => u (R ^ (2 * s) * t, R • x)) ≤
      weightedTailNorm s (fun x => M * φ x) := by
    unfold weightedTailNorm
    apply lintegral_mono_ae
    filter_upwards [ht] with x hx
    rw [abs_of_nonneg (mul_nonneg hM (hφ₀ x))]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hx (Real.rpow_nonneg (by positivity) _))
  rw [weightedTailNorm_smul, abs_of_nonneg hM] at hLe
  calc
    _ ≤ ENNReal.ofReal M * weightedTailNorm s φ := hLe
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (C * A * R ^ γ) := by
      rw [← ENNReal.ofReal_mul hM]
      congr 1
      dsimp only [M]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
