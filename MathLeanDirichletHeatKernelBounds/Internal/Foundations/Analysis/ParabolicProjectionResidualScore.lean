/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionEnvelope
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionScaleBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicScalarProjection
import Mathlib.Tactic.Ring

/-! The literal projection residual and its real normalized essential supremum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The least-squares coefficient on the original backward cylinder. -/
def parabolicProjectionCoefficient {d : ℕ} (s r : ℝ)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) : ℝ :=
  (∫ t in Ioo (-(r ^ (2 * s))) 0, ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
    (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)

/-- The residual uses the same coefficient at every point of the cylinder. -/
def parabolicProjectionResidual {d : ℕ} (s r : ℝ)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (z : SpaceTime d) : ℝ :=
  u z - parabolicProjectionCoefficient s r u ψ * ψ z.2

/-- The normalized cylinder norm used in the strict-radius supremum. -/
def parabolicProjectionResidualScore {d : ℕ} (s γ r : ℝ)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) : ℝ :=
  (eLpNorm (parabolicProjectionResidual s r u ψ) ∞
    (volume.restrict (cylinder s univ r))).toReal / r ^ γ

/-- The true projected residual is uniformly bounded in the original
cylinders once the amplitude and the sharp barrier budgets are fixed. -/
theorem parabolic_projection_uniform_residual_bound_exists
    {d : ℕ} (hd : 0 < d) {s P m a : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ N : ℝ, 0 < N ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 (volume.restrict (cylinder s univ 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (cylinder s univ 1)), |u z| ≤ 1) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 (volume.restrict (ball (0 : Space d) 1)) →
      ∀ r : ℝ, 0 < r → r < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
          |ψ x| ≤ P * r ^ s) →
        (∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
          a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x) →
        eLpNorm (parabolicProjectionResidual s r u ψ) ∞
          (volume.restrict (cylinder s univ r)) ≤ ENNReal.ofReal N := by
  obtain ⟨C, hC, hRatio⟩ := parabolic_projection_profile_ratio_bound_exists hd (s := s) hP hm ha
  refine ⟨1 + C * P, add_pos one_pos (mul_pos hC hP), ?_⟩
  intro u hu hHeight ψ hψ r hr hr₁ hΨ hMass
  obtain ⟨A, hA, hAB, hAVol, hALow⟩ := hMass
  let B := ball (0 : Space d) r
  let I := Ioo (-(r ^ (2 * s))) (0 : ℝ)
  have hB : B ⊆ ball (0 : Space d) 1 := ball_subset_ball hr₁.le
  have hRpow : r ^ (2 * s) ≤ (1 : ℝ) ^ (2 * s) :=
    Real.rpow_le_rpow hr.le hr₁.le (by positivity)
  have hSub : I ×ˢ B ⊆ cylinder s (univ : Set (Space d)) 1 := by
    simpa only [cylinder, univ_inter] using prod_mono (Ioo_subset_Ioo_left (neg_le_neg hRpow)) hB
  have hULp : MemLp u 2 (volume.restrict (I ×ˢ B)) :=
    hu.mono_measure (Measure.restrict_mono_set _ hSub)
  have hHeightR : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)), |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hSub hHeight
  have hψLp : MemLp ψ 2 (volume.restrict B) :=
    hψ.mono_measure (Measure.restrict_mono_set _ hB)
  obtain ⟨hAPos, hRatioR⟩ := hRatio hr ψ hψLp A hA hAB hAVol hALow hΨ
  let q := parabolicProjectionCoefficient s r u ψ
  have hψMin : 0 < m * r ^ s := mul_pos hm (Real.rpow_pos_of_pos hr _)
  have hProj := parabolic_scalar_projection_properties hs hr u hULp ψ hψLp A hA hAB hAPos
    (m * r ^ s) hψMin hALow
  have hQuot := hProj.2.2.2.2.2 0 1 zero_le_one (by
    simpa only [zero_mul, sub_zero] using hHeightR)
  have hQ : |q| ≤ C * r ^ (-s) :=
    (show |q| ≤ (∫ x in B, |ψ x|) / (∫ x in B, ψ x ^ 2) by
      simpa only [q, parabolicProjectionCoefficient, sub_zero, one_mul] using hQuot).trans hRatioR
  have hProd : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)),
      |ψ z.2| ≤ P * r ^ s := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hΨ
  have hMeasψ : AEStronglyMeasurable (fun z : SpaceTime d => ψ z.2) (volume.restrict (I ×ˢ B)) := by
    rw [spacetime_restrict_eq_prod]
    exact hψLp.aestronglyMeasurable.comp_snd
  have hMeas : AEStronglyMeasurable (parabolicProjectionResidual s r u ψ)
      (volume.restrict (I ×ˢ B)) := hULp.aestronglyMeasurable.sub (hMeasψ.const_mul q)
  simp only [cylinder, univ_inter]
  change eLpNorm (parabolicProjectionResidual s r u ψ) ∞ (volume.restrict (I ×ˢ B)) ≤ _
  rw [eLpNorm_exponent_top hMeas]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hHeightR, hProd] with z hz hΨz
  rw [Real.norm_eq_abs]
  change |u z - q * ψ z.2| ≤ _
  have hFactor : (C * r ^ (-s)) * (P * r ^ s) = C * P := by
    rw [Real.rpow_neg hr.le]
    have hPow := (Real.rpow_pos_of_pos hr s).ne'
    calc
      _ = C * P * ((r ^ s)⁻¹ * r ^ s) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hPow, mul_one]
  calc
    _ ≤ |u z| + |q * ψ z.2| := abs_sub _ _
    _ ≤ 1 + (C * r ^ (-s)) * (P * r ^ s) := by
      rw [abs_mul]
      exact add_le_add hz (mul_le_mul hQ hΨz (abs_nonneg _) (by positivity))
    _ = _ := by rw [hFactor]

/-- A finite residual norm gives the almost-everywhere upper bound from
the real projection score. -/
theorem ae_parabolic_projection_residual_le_of_score_le
    {d : ℕ} {s γ r T : ℝ} (hr : 0 < r)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let μ := (volume : Measure (SpaceTime d)).restrict (cylinder s univ r)
    let w := parabolicProjectionResidual s r u ψ
    AEStronglyMeasurable w μ → eLpNorm w ∞ μ < ⊤ →
    parabolicProjectionResidualScore s γ r u ψ ≤ T →
    ∀ᵐ z ∂μ, |w z| ≤ T * r ^ γ := by
  intro μ w hMeas hFinite hScore
  have hPow := Real.rpow_pos_of_pos hr γ
  have hNorm : (eLpNorm w ∞ μ).toReal ≤ T * r ^ γ := (div_le_iff₀ hPow).mp hScore
  have hAE : ∀ᵐ z ∂μ, ‖w z‖ₑ ≤ eLpNorm w ∞ μ := by
    rw [eLpNorm_exponent_top hMeas]
    exact ae_le_eLpNormEssSup
  filter_upwards [hAE] with z hz
  rw [Real.eNorm_eq_ofReal_abs] at hz
  have hReal := ENNReal.toReal_mono hFinite.ne hz
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hReal
  exact hReal.trans hNorm

/-- The lower bound from the score is the original essential supremum
bound in the measure used for the dilation. -/
theorem parabolic_projection_residual_norm_ge_of_score_ge
    {d : ℕ} {s γ r T : ℝ} (hr : 0 < r)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let μ := (volume : Measure (SpaceTime d)).restrict (cylinder s univ r)
    let w := parabolicProjectionResidual s r u ψ
    eLpNorm w ∞ μ < ⊤ → T ≤ parabolicProjectionResidualScore s γ r u ψ →
    ENNReal.ofReal (T * r ^ γ) ≤ eLpNorm w ∞ μ := by
  intro μ w hFinite hScore
  have hReal : T * r ^ γ ≤ (eLpNorm w ∞ μ).toReal := (le_div_iff₀
    (Real.rpow_pos_of_pos hr γ)).mp hScore
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_toReal hFinite.ne)

/-- At a positive radius cutoff the strict envelope of the scores is
finite, using the corresponding proved uniform residual bound. -/
theorem bddAbove_parabolic_projection_scores_of_uniform_bound
    {d : ℕ} {ι : Type*} {s γ N : ℝ} (hγ : 0 ≤ γ) (hN : 0 ≤ N)
    (u : ι → SpaceTime d → ℝ) (ψ : ι → Space d → ℝ)
    (hBound : ∀ i r, 0 < r → r < 1 →
      eLpNorm (parabolicProjectionResidual s r (u i) (ψ i)) ∞
        (volume.restrict (cylinder s univ r)) ≤ ENNReal.ofReal N)
    (δ : ℝ) (hδ : 0 < δ) :
    BddAbove (parabolicProjectionScoresAbove (fun i r =>
      parabolicProjectionResidualScore s γ r (u i) (ψ i)) δ) := by
  refine ⟨N / δ ^ γ, ?_⟩
  rintro _ ⟨i, r, hδr, hr₁, rfl⟩
  have hr := hδ.trans hδr
  have hUpper := hBound i r hr hr₁
  have hNorm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper).trans_eq
    (ENNReal.toReal_ofReal hN)
  exact (div_le_div_of_nonneg_right hNorm (Real.rpow_nonneg hr.le _)).trans
    (div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos hδ _)
      (Real.rpow_le_rpow hδ.le hδr.le hγ))

end MathLeanDirichletHeatKernelBounds.Internal
