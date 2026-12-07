/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionEnvelope
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionGlobalGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Selection of an actual normalized parabolic height blow-up, with
the original finite time strip. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The exact essential height on a backward cylinder centered at the
origin. -/
def parabolicCylinderHeight {d : ℕ} (s : ℝ) (u : SpaceTime d → ℝ) (r : ℝ) : ℝ :=
  (eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) r))).toReal

private theorem parabolicCylinderHeight_norm_le_one
    {d : ℕ} {s : ℝ} (hs : 0 < s)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)))
    (hB : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |u z| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) r)) ≤ 1 := by
  have hSub : cylinder s (univ : Set (Space d)) r ⊆ Ioo (-1 : ℝ) 0 ×ˢ univ := by
    change Ioo (-(r ^ (2 * s))) 0 ×ˢ (univ ∩ ball (0 : Space d) r) ⊆ _
    refine prod_mono (Ioo_subset_Ioo_left ?_) (subset_univ _)
    exact neg_le_neg (Real.rpow_le_one hr.le hr₁ (by positivity))
  have hU := hu.mono_measure (Measure.restrict_mono_set _ hSub)
  rw [eLpNorm_exponent_top hU, ← ENNReal.ofReal_one]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs] using ae_restrict_of_ae_restrict_of_subset hSub hB

/-- If the normalized height is unbounded, the actual unit cylinder of
the selected dilates has height at least one. Every larger cylinder and
every spatial tail strip are bounded within the old time horizon. -/
theorem exists_parabolic_subcritical_height_blowup
    {ι : Type*} {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s)
    (u : ι → SpaceTime d → ℝ)
    (hu : ∀ i, AEStronglyMeasurable (u i) (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)))
    (hBound : ∀ i, ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |u i z| ≤ 1)
    (hUnbounded : ∀ L : ℝ, ∃ i r, 0 < r ∧ r < 1 ∧
      L < parabolicCylinderHeight s (u i) r / r ^ β) :
    ∃ (k : ℕ → ι) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1 / 8) ∧ Tendsto r atTop (𝓝 0) ∧
      let a (n : ℕ) := parabolicCylinderHeight s (u (k n)) (r n)
      let v (n : ℕ) (z : SpaceTime d) := u (k n) (r n ^ (2 * s) * z.1, r n • z.2) / a n
      let J (n : ℕ) := Ioo (-((r n ^ (2 * s))⁻¹)) 0
      let C := 2 * (2 : ℝ) ^ β
      (∀ n, 0 < a n) ∧
      (∀ n, 1 ≤ eLpNorm (v n) ∞ (volume.restrict (cylinder s (univ : Set (Space d)) 1))) ∧
      (∀ n R, 1 ≤ R →
        ∀ᵐ z ∂volume.restrict ((Ioo (-(R ^ (2 * s))) 0 ∩ J n) ×ˢ ball (0 : Space d) R),
          |v n z| ≤ C * R ^ β) ∧
      (∀ n R, 1 ≤ R →
        ∀ᵐ z ∂volume.restrict ((Ioo (-(R ^ (2 * s))) 0 ∩ J n) ×ˢ univ),
          |v n z| ≤ C * (2 * R) ^ β * (1 + ‖z.2‖ ^ β)) ∧
      Tendsto (fun n => r n ^ (2 * s) / a n) atTop (𝓝 0) := by
  let score (i : ι) (r : ℝ) := parabolicCylinderHeight s (u i) r / r ^ β
  have hNorm (i : ι) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
      eLpNorm (u i) ∞ (volume.restrict (cylinder s (univ : Set (Space d)) r)) ≤ 1 :=
    parabolicCylinderHeight_norm_le_one hs (u i) (hu i) (hBound i) hr hr₁
  have hHeight (i : ι) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
      parabolicCylinderHeight s (u i) r ≤ 1 := by
    simpa only [parabolicCylinderHeight, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hNorm i r hr hr₁)
  have hScoreBound (r : ℝ) (hr : 0 < r) : BddAbove (parabolicProjectionScoresAbove score r) := by
    refine ⟨(r ^ β)⁻¹, ?_⟩
    rintro _ ⟨i, ρ, hrρ, hρ₁, rfl⟩
    have hρ := hr.trans hrρ
    calc
      score i ρ ≤ 1 / ρ ^ β :=
        div_le_div_of_nonneg_right (hHeight i ρ hρ hρ₁.le) (Real.rpow_nonneg hρ.le _)
      _ ≤ _ := by
        rw [one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hrρ.le hβ₀)
  obtain ⟨k, r, hr, hr₈, hrLim, hT₁, _, hLower, hUpper⟩ :=
    exists_parabolic_projection_envelope_sequence score hScoreBound hUnbounded
  let a (n : ℕ) := parabolicCylinderHeight s (u (k n)) (r n)
  let v (n : ℕ) (z : SpaceTime d) := u (k n) (r n ^ (2 * s) * z.1, r n • z.2) / a n
  let J (n : ℕ) := Ioo (-((r n ^ (2 * s))⁻¹)) 0
  let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
  let C := 2 * (2 : ℝ) ^ β
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hPower (n : ℕ) : 0 < r n ^ β := Real.rpow_pos_of_pos (hr n) _
  have hA (n : ℕ) : T n / 2 * r n ^ β ≤ a n :=
    (le_div_iff₀ (hPower n)).mp (hLower n)
  have hA₁ (n : ℕ) : (1 / 2 : ℝ) * r n ^ β ≤ a n :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hT₁ n) (by norm_num))
      (hPower n).le).trans (hA n)
  have ha (n : ℕ) : 0 < a n := (mul_pos (by norm_num) (hPower n)).trans_le (hA₁ n)
  have hLocalBound (n : ℕ) (R : ℝ) (hR : 1 ≤ R) :
      ∀ᵐ z ∂volume.restrict ((Ioo (-(R ^ (2 * s))) 0 ∩ J n) ×ˢ ball (0 : Space d) R),
        |v n z| ≤ C * R ^ β := by
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    let q := r n * R
    let W := (Ioo (-(q ^ (2 * s))) 0 ∩ Ioo (-1 : ℝ) 0) ×ˢ ball (0 : Space d) q
    have hq : 0 < q := mul_pos (hr n) hR₀
    have hLocal : ∀ᵐ z ∂volume.restrict W,
        |u (k n) z| ≤ C * (a n / r n ^ β) * q ^ β := by
      have hFactor : C * (a n / r n ^ β) * q ^ β =
          (2 : ℝ) * (2 * q) ^ β * (a n / r n ^ β) := by
        dsimp only [C]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.le]
        ring
      rw [hFactor]
      by_cases hqSmall : 2 * q < 1
      · have hLarger : r n < 2 * q := by
          have h := mul_le_mul_of_nonneg_left hR (hr n).le
          dsimp [q] at *
          linarith only [hr n, h]
        have hSource := Interior.ae_abs_le_eLpNorm_top_toReal
          (volume.restrict (cylinder s (univ : Set (Space d)) (2 * q))) (u (k n))
          ((hNorm (k n) (2 * q) (by positivity) hqSmall.le).trans_lt ENNReal.one_lt_top)
        have hSub : W ⊆ cylinder s (univ : Set (Space d)) (2 * q) := by
          rw [cylinder, univ_inter]
          exact prod_mono (inter_subset_left.trans (Ioo_subset_Ioo_left (neg_le_neg
            (Real.rpow_le_rpow hq.le (by linarith) (by positivity)))))
            (ball_subset_ball (by linarith))
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hSource] with z hz
        have hScore := (div_le_iff₀ (Real.rpow_pos_of_pos (show 0 < 2 * q by positivity) β)).mp
          (hUpper n (k n) (2 * q) hLarger hqSmall)
        have hAmp := (le_div_iff₀ (hPower n)).2 (hA n)
        calc
          _ ≤ parabolicCylinderHeight s (u (k n)) (2 * q) := hz
          _ ≤ T n * (2 * q) ^ β := hScore
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hAmp (Real.rpow_nonneg
            (show 0 ≤ 2 * q by positivity) β)]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (prod_mono inter_subset_right (subset_univ _)) (hBound (k n))] with z hz
        have hh : 1 ≤ (2 * q) ^ β := Real.one_le_rpow (le_of_not_gt hqSmall) hβ₀
        have hAmp := (le_div_iff₀ (hPower n)).2 (hA₁ n)
        have hcoef : 0 ≤ (2 * q) ^ β := Real.rpow_nonneg (by positivity) _
        have hmul := mul_le_mul_of_nonneg_right hAmp hcoef
        exact hz.trans (hh.trans (by nlinarith only [hmul]))
    have hTpos : 0 < a n / r n ^ β := div_pos (ha n) (hPower n)
    have hPull := parabolic_old_time_growth_affine_pull (hr n) hR₀ hTpos (u (k n)) hLocal
    have hden : r n ^ β * (a n / r n ^ β) = a n := by
      exact mul_div_cancel₀ _ (hPower n).ne'
    simpa only [hden, v, J] using hPull
  refine ⟨k, r, hr, hr₈, hrLim, ha, ?_, hLocalBound, ?_, ?_⟩
  · intro n
    by_contra! hsmall
    let Q := cylinder s (univ : Set (Space d)) 1
    let Qr := cylinder s (univ : Set (Space d)) (r n)
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine 0 (0 : Space d) (r n) s (hr n) O
    let b := (eLpNorm (v n) ∞ (volume.restrict Q)).toReal
    have hb : b < 1 := by
      simpa only [b, ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal (hsmall.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hsmall
    have hPre : P ⁻¹' Qr = Q := by
      rw [show Qr = centeredCylinder s (univ : Set (Space d)) 0 0 (r n) by
        symm; exact centeredCylinder_zero_eq s univ (r n)]
      dsimp only [P]
      rw [spacetimeAffine_preimage_centeredCylinder]
      simp [Q, cylinder]
    have huv := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict Q) (v n)
      (hsmall.trans ENNReal.one_lt_top)
    rw [← hPre] at huv
    have hPush := spacetimeAffine_ae_push 0 (0 : Space d) (r n) s (hr n) O Qr huv
    change ∀ᵐ z ∂volume.restrict Qr, |v n (P.symm z)| ≤
      (eLpNorm (v n) ∞ (volume.restrict (P ⁻¹' Qr))).toReal at hPush
    rw [hPre] at hPush
    have hAbs : ∀ᵐ z ∂volume.restrict Qr, |u (k n) z| ≤ b * a n := by
      filter_upwards [hPush] with z hz
      change |v n (P.symm z)| ≤ b at hz
      have hPForm (w : SpaceTime d) : P w = (r n ^ (2 * s) * w.1, r n • w.2) := by
        change (timeAffine 0 (r n) s (hr n) w.1, spatialAffine 0 (r n) (hr n) O w.2) = _
        simp [O, timeAffine_apply, spatialAffine_apply]
      have hForm : v n (P.symm z) = u (k n) z / a n := by
        dsimp only [v]
        rw [← hPForm, P.apply_symm_apply]
      rw [hForm, abs_div, abs_of_pos (ha n)] at hz
      exact (div_le_iff₀ (ha n)).mp hz
    let F := eLpNorm (u (k n)) ∞ (volume.restrict Qr)
    have hF : F < ∞ := (hNorm (k n) (r n) (hr n) ((hr₈ n).trans (by norm_num))).trans_lt
      ENNReal.one_lt_top
    have hFMeas := aestronglyMeasurable_of_eLpNorm_ne_top hF.ne
    have hFA : F ≤ ENNReal.ofReal (b * a n) := by
      dsimp only [F]
      rw [eLpNorm_exponent_top hFMeas]
      apply eLpNormEssSup_le_of_ae_bound
      simpa only [Real.norm_eq_abs] using hAbs
    have hBReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFA
    rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (ha n).le)] at hBReal
    have hAt : a n ≤ b * a n := hBReal
    exact (not_lt_of_ge hAt) ((mul_lt_mul_of_pos_right hb (ha n)).trans_eq (one_mul _))
  · intro n
    exact parabolic_cylinder_intersection_growth_full_space hs hβ₀ hC
      (J n) (v n) (hLocalBound n)
  · have hLim : Tendsto (fun n => 2 * r n ^ (2 * s - β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero (sub_pos.mpr hβ₂)).const_mul 2
    refine squeeze_zero (fun n => div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le) ?_ hLim
    intro n
    apply (div_le_iff₀ (ha n)).2
    calc
      _ = (2 * r n ^ (2 * s - β)) * ((1 / 2 : ℝ) * r n ^ β) := by
        rw [Real.rpow_sub (hr n)]
        field_simp [(hPower n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA₁ n)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hr n).le _))

end MathLeanDirichletHeatKernelBounds.Internal
