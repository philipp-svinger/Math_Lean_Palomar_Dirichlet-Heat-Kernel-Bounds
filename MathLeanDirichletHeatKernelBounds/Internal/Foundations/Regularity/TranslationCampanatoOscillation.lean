/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Localized translation/Campanato analytic estimates.
The estimates use actual restricted Lebesgue integrals and actual Lp norms.
The last theorem normalizes the ball volumes and weakens the radius power. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Genuine product integrability, real Fubini, and the L¹ Jensen step.
These conclusions follow from ordinary integrability, with no assumed
oscillation estimate or product-integrability response premise. -/
theorem translation_campanato_jensen
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ] (f : α → ℝ) (hf : Integrable f μ) :
    Integrable (fun z : α × α => |f z.1 - f z.2|) (μ.prod μ) ∧
    (∫ z, |f z.1 - f z.2| ∂μ.prod μ) =
      (∫ x, ∫ y, |f x - f y| ∂μ ∂μ) ∧
    (∫ x, |f x - (⨍ y, f y ∂μ)| ∂μ) ≤
      (μ.real univ)⁻¹ * (∫ z, |f z.1 - f z.2| ∂μ.prod μ) := by
  have hprod : Integrable (fun z : α × α => |f z.1 - f z.2|) (μ.prod μ) :=
    ((hf.comp_fst μ).sub (hf.comp_snd μ)).abs
  refine ⟨hprod, integral_prod _ hprod, ?_⟩
  have hosc : Integrable (fun x => |f x - (⨍ y, f y ∂μ)|) μ :=
    (hf.sub (integrable_const _)).abs
  have hpoint : ∀ x, |f x - (⨍ y, f y ∂μ)| ≤
      (μ.real univ)⁻¹ * (∫ y, |f x - f y| ∂μ) := by
    intro x
    have h := abs_average_sub_le_average_abs μ f hf (f x)
    simpa only [average_eq, smul_eq_mul, abs_sub_comm] using h
  calc
    _ ≤ ∫ x, (μ.real univ)⁻¹ * (∫ y, |f x - f y| ∂μ) ∂μ :=
      integral_mono hosc (hprod.integral_prod_left.const_mul _) hpoint
    _ = (μ.real univ)⁻¹ * (∫ x, ∫ y, |f x - f y| ∂μ ∂μ) :=
      integral_const_mul _ _
    _ = _ := by rw [← integral_prod _ hprod]

/-- The genuine shear localization of the double integral.
The measurable equivalence supplies the change of variables even for an
arbitrary representative f; Tonelli's inequality needs no finiteness premise.
The displaced overlap is enlarged only after the change of variables. -/
theorem translation_campanato_shear (f : Space d → ℝ) (x₀ : Space d)
    {r : ℝ} (_hr : 0 < r) :
    (∫⁻ z, ‖f z.1 - f z.2‖ₑ
      ∂(volume.restrict (ball x₀ r)).prod (volume.restrict (ball x₀ r))) ≤
      ∫⁻ h in ball (0 : Space d) (2 * r),
        ∫⁻ x in ball x₀ r, ‖f (x + h) - f x‖ₑ := by
  let ν : Measure (Space d) := volume
  let A := ball x₀ r
  let H := ball (0 : Space d) (2 * r)
  let F : Space d × Space d → ℝ≥0∞ :=
    (A ×ˢ A).indicator (fun z => ‖f z.1 - f z.2‖ₑ)
  let G : Space d × Space d → ℝ≥0∞ :=
    (A ×ˢ H).indicator (fun z => ‖f (z.1 + z.2) - f z.1‖ₑ)
  have hFG : ∀ z : Space d × Space d, F (z.1, z.1 + z.2) ≤ G z := by
    intro z
    by_cases hz : (z.1, z.1 + z.2) ∈ A ×ˢ A
    · have hh : z.2 ∈ H := by
        change dist z.2 0 < 2 * r
        have hdist : dist (z.1 + z.2) z.1 < r + r :=
          (dist_triangle (z.1 + z.2) x₀ z.1).trans_lt
            (add_lt_add hz.2 (by simpa only [A, mem_ball, dist_comm] using hz.1))
        simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero, two_mul] using hdist
      simp only [F, G, indicator_of_mem hz, indicator_of_mem (show z ∈ A ×ˢ H from
        ⟨hz.1, hh⟩), eNorm_sub_rev]
      exact le_rfl
    · simp only [F, indicator_of_notMem hz, zero_le]
  calc
    _ = ∫⁻ z, F z ∂ν.prod ν := by
      rw [Measure.prod_restrict, ← lintegral_indicator
        (measurableSet_ball.prod measurableSet_ball)]
    _ = ∫⁻ z, F (z.1, z.1 + z.2) ∂ν.prod ν :=
      ((measurePreserving_prod_add ν ν).lintegral_comp_emb
        (MeasurableEquiv.shearAddRight (Space d)).measurableEmbedding F).symm
    _ ≤ ∫⁻ z, G z ∂ν.prod ν := lintegral_mono hFG
    _ = ∫⁻ z, G z.swap ∂ν.prod ν :=
      ((Measure.measurePreserving_swap (μ := ν) (ν := ν)).lintegral_comp_emb
        (MeasurableEquiv.prodComm (α := Space d) (β := Space d)).measurableEmbedding G).symm
    _ ≤ ∫⁻ h, ∫⁻ x, G (x, h) ∂ν ∂ν := lintegral_prod_le _
    _ = _ := by
      change (∫⁻ h, ∫⁻ x, G (x, h) ∂ν ∂ν) =
        ∫⁻ h in H, ∫⁻ x in A, ‖f (x + h) - f x‖ₑ ∂ν ∂ν
      rw [← lintegral_indicator (show MeasurableSet H from measurableSet_ball)]
      apply lintegral_congr
      intro h
      by_cases hh : h ∈ H
      · rw [indicator_of_mem hh]
        calc
          _ = ∫⁻ x, A.indicator (fun x => ‖f (x + h) - f x‖ₑ) x ∂ν := by
            apply lintegral_congr
            intro x
            change (A ×ˢ H).indicator
              (fun z => ‖f (z.1 + z.2) - f z.1‖ₑ) (x, h) =
              A.indicator (fun x => ‖f (x + h) - f x‖ₑ) x
            by_cases hx : x ∈ A
            · rw [indicator_of_mem (show (x, h) ∈ A ×ˢ H from ⟨hx, hh⟩),
                indicator_of_mem hx]
            · rw [indicator_of_notMem (show (x, h) ∉ A ×ˢ H from fun hz => hx hz.1),
                indicator_of_notMem hx]
          _ = _ := lintegral_indicator measurableSet_ball _
      · rw [indicator_of_notMem hh]
        simp [G, mem_prod, hh]

/-- Hölder's finite-measure Lp-to-L¹ comparison, retaining exact norm and
volume factors in ENNReal. This works at zero mass without division. -/
theorem translation_campanato_lintegral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) {p K : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ)
    (hbound : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K) :
    (∫⁻ x, ‖g x‖ₑ ∂μ) ≤
      ENNReal.ofReal K * μ univ ^ (1 - 1 / p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable] at hh
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal (le_of_lt (lt_trans
    (by norm_num : (0 : ℝ) < 1) hp)), div_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hbound bot_le)

/-- The actual local translation data imply a quantitative finite double
integral. No integrability, double-integral or oscillation response is assumed.
The h=0 and M=0 cases are included in the same estimate. -/
theorem translation_campanato_double_lintegral_le
    (f : Space d → ℝ) {p β M : ℝ} (hp : 1 < p) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hdelta : ∀ h : Space d, ‖h‖ ≤ (1 / 2 : ℝ) →
      MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p)
        (volume.restrict (ball (0 : Space d) 1)) ∧
      eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
        (volume.restrict (ball (0 : Space d) 1)) ≤ ENNReal.ofReal (M * ‖h‖ ^ β))
    (x₀ : Space d) (hx₀ : x₀ ∈ ball 0 (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    (∫⁻ z, ‖f z.1 - f z.2‖ₑ
      ∂(volume.restrict (ball x₀ r)).prod (volume.restrict (ball x₀ r))) ≤
      (ENNReal.ofReal (M * (2 * r) ^ β) *
        (volume : Measure (Space d)) (ball x₀ r) ^ (1 - 1 / p)) *
          (volume : Measure (Space d)) (ball 0 (2 * r)) := by
  have hsub : ball x₀ r ⊆ ball (0 : Space d) 1 := by
    apply ball_subset_ball'
    have : dist x₀ 0 < (1 / 2 : ℝ) := hx₀
    linarith
  refine (translation_campanato_shear f x₀ hr).trans ?_
  calc
    _ ≤ ∫⁻ _h in ball (0 : Space d) (2 * r),
        ENNReal.ofReal (M * (2 * r) ^ β) *
          (volume : Measure (Space d)) (ball x₀ r) ^ (1 - 1 / p) := by
      apply setLIntegral_mono' measurableSet_ball
      intro h hh
      have hhnorm : ‖h‖ < 2 * r := by simpa only [mem_ball, dist_zero_right] using hh
      have hhalf : ‖h‖ ≤ (1 / 2 : ℝ) := by linarith
      obtain ⟨hmem, hnorm⟩ := hdelta h hhalf
      have hmeasure : (volume.restrict (ball x₀ r) : Measure (Space d)) ≤
          volume.restrict (ball (0 : Space d) 1) := Measure.restrict_mono hsub le_rfl
      have hmemA := hmem.mono_measure hmeasure
      have hnormA := (eLpNorm_mono_measure
        (fun x => f (x + h) - f x) hmeasure).trans hnorm
      have hnormR : eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ r)) ≤ ENNReal.ofReal (M * (2 * r) ^ β) :=
        hnormA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg h) hhnorm.le hβ) hM))
      simpa only [Measure.restrict_apply_univ] using
        translation_campanato_lintegral_le (volume.restrict (ball x₀ r))
          (fun x => f (x + h) - f x) hp hmemA hnormR
    _ = _ := by rw [setLIntegral_const]

/-- Actual real L¹ oscillation from the stipulated actual local Lp data.
The remaining purely scalar radius-power normalization is exposed in the
volume factors, rather than hidden in an unproved Campanato bridge. -/
theorem translation_campanato_oscillation_volume_bound
    (f : Space d → ℝ) {p β M : ℝ} (hp : 1 < p) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hf : MemLp f (ENNReal.ofReal p)
      (volume.restrict (ball (0 : Space d) 2)))
    (hdelta : ∀ h : Space d, ‖h‖ ≤ (1 / 2 : ℝ) →
      MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p)
        (volume.restrict (ball (0 : Space d) 1)) ∧
      eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
        (volume.restrict (ball (0 : Space d) 1)) ≤ ENNReal.ofReal (M * ‖h‖ ^ β))
    (x₀ : Space d) (hx₀ : x₀ ∈ ball 0 (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    IntegrableOn f (ball x₀ r) volume ∧
    IntegrableOn (fun y => |f y - (⨍ z in ball x₀ r, f z)|) (ball x₀ r) volume ∧
    (∫ y in ball x₀ r, |f y - (⨍ z in ball x₀ r, f z)|) ≤
      ((volume : Measure (Space d)).real (ball x₀ r))⁻¹ *
        ((M * (2 * r) ^ β *
          ((volume : Measure (Space d)).real (ball x₀ r)) ^ (1 - 1 / p)) *
            (volume : Measure (Space d)).real (ball 0 (2 * r))) := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ r)
  have hv := ball_volume_pos_finite x₀ hr
  have hH := ball_volume_pos_finite (0 : Space d) (by positivity : 0 < 2 * r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hv.2.ne
  have : NeZero μ := ⟨by
    intro hz
    have hh : μ univ = 0 := by rw [hz]; simp
    exact hv.1.ne' (by simpa [μ] using hh)⟩
  have hp0 : 0 < p := lt_trans (by norm_num : (0 : ℝ) < 1) hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hsub : ball x₀ r ⊆ ball (0 : Space d) 2 := by
    apply ball_subset_ball'
    have : dist x₀ 0 < (1 / 2 : ℝ) := hx₀
    linarith
  have hi : Integrable f μ :=
    (hf.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable hp1
  have hosc : Integrable (fun y => |f y - (⨍ z, f z ∂μ)|) μ :=
    (hi.sub (integrable_const _)).abs
  obtain ⟨hprod, _, hjensen⟩ := translation_campanato_jensen μ f hi
  have he := translation_campanato_double_lintegral_le f hp hβ hM hdelta x₀ hx₀ hr hrsmall
  have ha : 0 ≤ 1 - 1 / p := by
    have hh : 1 / p ≤ (1 : ℝ) := (div_le_one hp0).2 hp.le
    linarith
  have hfinite : ((ENNReal.ofReal (M * (2 * r) ^ β) *
        (volume : Measure (Space d)) (ball x₀ r) ^ (1 - 1 / p)) *
          (volume : Measure (Space d)) (ball 0 (2 * r))) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha hv.2.ne)) hH.2.ne
  have hreal := ENNReal.toReal_mono hfinite he
  have hid : (∫ z, |f z.1 - f z.2| ∂μ.prod μ) =
      (∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂μ.prod μ).toReal := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (integral_norm_eq_lintegral_eNorm
        (((hi.comp_fst μ).sub (hi.comp_snd μ)).aestronglyMeasurable))
  rw [← hid] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hM (Real.rpow_nonneg (by positivity) _)),
    ← ENNReal.toReal_rpow] at hreal
  refine ⟨hi, hosc, ?_⟩
  simpa only [μ, Measure.real, Measure.restrict_apply_univ] using
    hjensen.trans (mul_le_mul_of_nonneg_left hreal
      (show 0 ≤ (μ.real univ)⁻¹ by positivity))

/-- Exact scalar normalization of the actual ball-volume coefficient. -/
private theorem translation_campanato_volume_normalization
    (hd : 0 < d) (p β M : ℝ) (x₀ : Space d) {r : ℝ} (hr : 0 < r) :
    ((volume : Measure (Space d)).real (ball x₀ r))⁻¹ *
        ((M * (2 * r) ^ β *
          ((volume : Measure (Space d)).real (ball x₀ r)) ^ (1 - 1 / p)) *
            (volume : Measure (Space d)).real (ball 0 (2 * r))) =
      ((2 : ℝ) ^ ((d : ℝ) + β) *
        ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 - 1 / p)) *
          M * r ^ ((d : ℝ) + β - (d : ℝ) / p) := by
  let ω := (volume : Measure (Space d)).real (ball 0 1)
  let a := 1 - 1 / p
  have hω : 0 < ω := unit_ball_volume_real_pos hd
  have hA : 0 < r ^ d * ω := mul_pos (pow_pos hr _) hω
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  rw [ball_volume_real_eq_radius_pow hd x₀ hr,
    ball_volume_real_eq_radius_pow hd 0 (by positivity : 0 < 2 * r), mul_pow]
  change (r ^ d * ω)⁻¹ *
      ((M * (2 * r) ^ β * (r ^ d * ω) ^ a) * ((2 : ℝ) ^ d * r ^ d * ω)) = _
  calc
    _ = (2 : ℝ) ^ d * (M * (2 * r) ^ β * (r ^ d * ω) ^ a) := by
      calc
        _ = ((r ^ d * ω)⁻¹ * (r ^ d * ω)) *
            ((2 : ℝ) ^ d * (M * (2 * r) ^ β * (r ^ d * ω) ^ a)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hA.ne', one_mul]
    _ = (2 : ℝ) ^ d *
        (M * ((2 : ℝ) ^ β * r ^ β) * (r ^ ((d : ℝ) * a) * ω ^ a)) := by
      rw [Real.mul_rpow htwo hr.le,
        Real.mul_rpow (pow_nonneg hr.le _) hω.le,
        ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le]
    _ = _ := by
      have he : (d : ℝ) + β - (d : ℝ) / p = β + (d : ℝ) * a := by
        dsimp [a]
        ring
      change _ = ((2 : ℝ) ^ ((d : ℝ) + β) * ω ^ a) *
        M * r ^ ((d : ℝ) + β - (d : ℝ) / p)
      rw [he, Real.rpow_add hr, Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
        Real.rpow_natCast]
      ring

/-- A localized analytic consequence of actual first-difference Lp bounds.
The positive constant is selected before both f and M. The source-strict
range 0 < γ < β-d/p is retained. This is an L¹ Campanato estimate, with no
PDE assertion and no assertion of a continuous representative or embedding.

All real integrability is derived from the actual local Lp premise. -/
theorem translation_campanato_oscillation
    (hd : 0 < d) (p β γ : ℝ) (hp : 1 < p)
    (hβ : 0 < β) (_hβone : β < 1)
    (_hγ : 0 < γ) (hγβ : γ < β - (d : ℝ) / p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℝ) (M : ℝ),
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : Space d) 2)) →
      0 ≤ M →
      (∀ h : Space d, ‖h‖ ≤ (1 / 2 : ℝ) →
        MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ∧
        eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ≤
            ENNReal.ofReal (M * ‖h‖ ^ β)) →
      ∀ x₀ ∈ ball (0 : Space d) (1 / 2 : ℝ), ∀ r : ℝ,
        0 < r → r ≤ 1 / 4 →
        (∫ y in ball x₀ r, |f y - (⨍ z in ball x₀ r, f z)|) ≤
          C * M * r ^ ((d : ℝ) + γ) := by
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) + β) *
    ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 - 1 / p)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (unit_ball_volume_real_pos hd) _)
  refine ⟨C, hC, ?_⟩
  intro f M hf hM hdelta x₀ hx₀ r hr hrsmall
  obtain ⟨_hi, _hosc, hbound⟩ :=
    translation_campanato_oscillation_volume_bound f hp hβ.le hM hf hdelta x₀ hx₀ hr hrsmall
  rw [translation_campanato_volume_normalization hd p β M x₀ hr] at hbound
  have hrone : r ≤ 1 := by linarith
  have hpow : r ^ ((d : ℝ) + β - (d : ℝ) / p) ≤ r ^ ((d : ℝ) + γ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrone (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hM))

end MathLeanDirichletHeatKernelBounds.Internal
