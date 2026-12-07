/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Prod

/-! Radial integrability and elementary geometry in Euclidean space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Every ball of positive radius has positive, finite Euclidean volume. -/
theorem ball_volume_pos_finite (x : Space d) {R : ℝ} (hR : 0 < R) :
    0 < (volume : Measure (Space d)) (ball x R) ∧
      (volume : Measure (Space d)) (ball x R) < ∞ := by
  exact ⟨measure_ball_pos volume x hR, measure_ball_lt_top⟩

/-- Ball volume scales with the spatial dimension. -/
theorem ball_volume_eq_radius_pow (hd : 0 < d) (x : Space d) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Space d)) (ball x R) =
      ENNReal.ofReal (R ^ d) * (volume : Measure (Space d)) (ball 0 1) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  simpa only [show Module.finrank ℝ (Space d) = d by simp [Space]] using
    (Measure.addHaar_ball (volume : Measure (Space d)) x hR.le)

/-- Real ball volume has the same scaling law. -/
theorem ball_volume_real_eq_radius_pow (hd : 0 < d) (x : Space d)
    {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Space d)).real (ball x R) =
      R ^ d * (volume : Measure (Space d)).real (ball 0 1) := by
  rw [Measure.real_def, ball_volume_eq_radius_pow hd x hR,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rfl

/-- The dimensional ball-volume coefficient is strictly positive. -/
theorem unit_ball_volume_real_pos (hd : 0 < d) :
    0 < (volume : Measure (Space d)).real (ball 0 1) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨hpos, hfin⟩ := ball_volume_pos_finite (0 : Space d) (by norm_num : (0 : ℝ) < 1)
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

/-- The volume of a centered annulus is bounded by that of its outer ball. -/
theorem annulus_volume_le_ball (x : Space d) (r R : ℝ) :
    (volume : Measure (Space d)) (ball x R \ ball x r) ≤
      (volume : Measure (Space d)) (ball x R) := by
  exact measure_mono sdiff_subset

/-- Uniform annulus bound with its outer-radius scale. -/
theorem annulus_volume_le_radius_pow (hd : 0 < d) (x : Space d)
    (r : ℝ) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Space d)) (ball x R \ ball x r) ≤
      ENNReal.ofReal (R ^ d) * (volume : Measure (Space d)) (ball 0 1) := by
  rw [← ball_volume_eq_radius_pow hd x hR]
  exact annulus_volume_le_ball x r R

/-- Exact real volume of an annulus with positive inner and outer radii. -/
theorem annulus_volume_real_eq (hd : 0 < d) (x : Space d)
    {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    (volume : Measure (Space d)).real (ball x R \ ball x r) =
      (R ^ d - r ^ d) * (volume : Measure (Space d)).real (ball 0 1) := by
  have hR : 0 < R := lt_of_lt_of_le hr h
  rw [Measure.real_def, measure_sdiff (ball_subset_ball h)
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
  rw [ENNReal.toReal_sub_of_le (measure_mono (ball_subset_ball h))
    (measure_ball_lt_top.ne : (volume : Measure (Space d)) (ball x R) ≠ ∞)]
  rw [← Measure.real_def, ← Measure.real_def,
    ball_volume_real_eq_radius_pow hd x hR,
    ball_volume_real_eq_radius_pow hd x hr]
  ring

/-- Points outside twice the center displacement have comparable distances. -/
theorem separated_norm_comparison {x x₀ y : Space d}
    (h : ‖x - x₀‖ ≤ ‖y - x₀‖ / 2) :
    ‖y - x₀‖ / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 3 * ‖y - x₀‖ / 2 := by
  have h₁ : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
  have h₂ : ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - y)
  rw [norm_sub_rev y x] at h₁
  rw [norm_sub_rev x₀ y] at h₂
  constructor <;> linarith

/-- The near singular power is integrable whenever its exponent exceeds `-d`. -/
theorem integrableOn_norm_rpow_ball (hd : 0 < d) {a : ℝ} (ha : -(d : ℝ) < a)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : Space d => ‖y - x‖ ^ a) (ball x R) volume := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hzero : IntegrableOn (fun y : Space d => ‖y‖ ^ a) (ball 0 R) volume := by
    apply (integrableOn_fun_norm_addHaar (μ := (volume : Measure (Space d)))
      (f := fun t : ℝ => t ^ a) (r := R)).2
    have he : -1 < (d : ℝ) - 1 + a := by linarith
    have hr : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) - 1 + a)) (Ioo 0 R) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 he
    apply hr.congr_fun _ measurableSet_Ioo
    intro t ht
    simp only [smul_eq_mul, hfin]
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1]
    congr 1
    have hle : 1 ≤ d := by omega
    rw [Nat.cast_sub hle]
    simp
  have htrans :=
    (measurePreserving_add_left (volume : Measure (Space d)) x).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x) (f := fun y : Space d => ‖y - x‖ ^ a)
      (s := ball x R)
  have hb : (fun y : Space d => x + y) ⁻¹' ball x R = ball 0 R := by
    ext y
    simp [dist_eq_norm]
  rw [hb] at htrans
  have hf : (fun y : Space d => ‖y - x‖ ^ a) ∘ (fun y => x + y) =
      (fun y => ‖y‖ ^ a) := by
    funext y
    simp
  rw [hf] at htrans
  exact htrans.mp hzero

/-- A power decaying faster than `‖y‖⁻ᵈ` is integrable outside every positive ball. -/
theorem integrableOn_norm_rpow_compl_ball (hd : 0 < d) {a : ℝ}
    (ha : a < -(d : ℝ)) (x : Space d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : Space d => ‖y - x‖ ^ a) (ball x R)ᶜ volume := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hle : 1 ≤ d := by omega
  have he : (d : ℝ) - 1 + a < -1 := by linarith
  have hr : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) - 1 + a)) (Ici R) volume :=
    (integrableOn_Ioi_rpow_of_lt he hR).congr_set_ae Ioi_ae_eq_Ici.symm
  have hsub : Ici R ⊆ Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le hR ht
  have hr' : IntegrableOn ((Ici R).indicator
      (fun t : ℝ => t ^ ((d : ℝ) - 1 + a))) (Ioi 0) volume := by
    rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    simpa only [Set.inter_eq_left.mpr hsub] using hr
  have hradial : IntegrableOn
      (fun t : ℝ => t ^ (Module.finrank ℝ (Space d) - 1) •
        (Ici R).indicator (fun u : ℝ => u ^ a) t) (Ioi 0) volume := by
    apply hr'.congr_fun _ measurableSet_Ioi
    intro t ht
    by_cases htR : R ≤ t
    · have htR' : t ∈ Ici R := htR
      simp only [Set.indicator_of_mem htR', smul_eq_mul, hfin]
      rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht]
      congr 1
      rw [Nat.cast_sub hle]
      simp
    · have hnot : t ∉ Ici R := htR
      simp [Set.indicator, hnot]
  have hzero : IntegrableOn (fun y : Space d => ‖y‖ ^ a) (ball 0 R)ᶜ volume := by
    rw [← integrable_indicator_iff
      (measurableSet_ball.compl : MeasurableSet (ball (0 : Space d) R)ᶜ)]
    have h := (integrable_fun_norm_addHaar (μ := (volume : Measure (Space d)))
      (f := (Ici R).indicator (fun t : ℝ => t ^ a))).2 hradial
    convert h using 1
    funext y
    by_cases hy : y ∈ ball (0 : Space d) R
    · have hnot : ‖y‖ ∉ Ici R := by simpa [mem_ball_zero_iff] using hy
      simp [Set.indicator, hy, hnot]
    · have hyes : ‖y‖ ∈ Ici R := by
        simp only [mem_ball_zero_iff, not_lt] at hy
        exact hy
      simp [Set.indicator, hy, hyes]
  have htrans :=
    (measurePreserving_add_left (volume : Measure (Space d)) x).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x) (f := fun y : Space d => ‖y - x‖ ^ a)
      (s := (ball x R)ᶜ)
  have hb : (fun y : Space d => x + y) ⁻¹' (ball x R)ᶜ = (ball 0 R)ᶜ := by
    ext y
    simp [dist_eq_norm]
  rw [hb] at htrans
  have hf : (fun y : Space d => ‖y - x‖ ^ a) ∘ (fun y => x + y) =
      (fun y => ‖y‖ ^ a) := by
    funext y
    simp
  rw [hf] at htrans
  exact htrans.mp hzero

/-- Polar integration of a near-field power at the origin. -/
private theorem integral_norm_rpow_ball_zero (hd : 0 < d) {a : ℝ}
    (ha : -(d : ℝ) < a) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in ball 0 R, ‖y‖ ^ a) =
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / ((d : ℝ) + a)) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hle : 1 ≤ d := by omega
  have he : -1 < (d : ℝ) - 1 + a := by linarith
  have hq : 0 < (d : ℝ) + a := by linarith
  have hone : (∫ t : ℝ in Ioo 0 R, t ^ ((d : ℝ) - 1 + a)) =
      R ^ ((d : ℝ) + a) / ((d : ℝ) + a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    rw [integral_rpow (Or.inl he)]
    have hexp : (d : ℝ) - 1 + a + 1 = (d : ℝ) + a := by ring
    rw [hexp, Real.zero_rpow hq.ne', sub_zero]
  let f : ℝ → ℝ := (Iio R).indicator (fun t => t ^ a)
  have hleft : (∫ y : Space d in ball 0 R, ‖y‖ ^ a) =
      ∫ y : Space d, f ‖y‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext y
    by_cases hy : y ∈ ball (0 : Space d) R
    · have hnorm : ‖y‖ ∈ Iio R := by simpa [mem_ball_zero_iff] using hy
      simp [f, Set.indicator, hy, hnorm]
    · have hnorm : ‖y‖ ∉ Iio R := by simpa [mem_ball_zero_iff] using hy
      simp [f, Set.indicator, hy, hnorm]
  rw [hleft, integral_fun_norm_addHaar]
  simp only [hfin, nsmul_eq_mul, smul_eq_mul]
  dsimp only [f]
  have hfun : (fun y : ℝ => y ^ (d - 1) *
      (Iio R).indicator (fun t => t ^ a) y) =
      (Iio R).indicator (fun y => y ^ (d - 1) * y ^ a) := by
    funext y
    rw [Set.indicator_mul_right]
  rw [hfun, setIntegral_indicator measurableSet_Iio]
  have hset : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := by
    ext t
    simp [mem_Ioo, mem_Ioi, mem_Iio]
  rw [hset]
  rw [setIntegral_congr_fun measurableSet_Ioo]
  · rw [hone]
    ring
  · intro t ht
    simp only
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1]
    congr 1
    rw [Nat.cast_sub hle]
    simp

/-- Exact near-field radial integral, including integrability via `integrableOn_norm_rpow_ball`. -/
theorem integral_norm_rpow_ball (hd : 0 < d) {a : ℝ}
    (ha : -(d : ℝ) < a) (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in ball x R, ‖y - x‖ ^ a) =
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / ((d : ℝ) + a)) := by
  let g : Space d → ℝ := (ball x R).indicator (fun y => ‖y - x‖ ^ a)
  have hmp := (measurePreserving_add_left (volume : Measure (Space d)) x).integral_comp
    (measurableEmbedding_addLeft x) g
  have hcomp : (fun y : Space d => g (x + y)) =
      (ball (0 : Space d) R).indicator (fun y => ‖y‖ ^ a) := by
    funext y
    by_cases hy : y ∈ ball (0 : Space d) R
    · have hy' : x + y ∈ ball x R := by simpa [dist_eq_norm] using hy
      simp [g, Set.indicator, hy, hy']
    · have hy' : x + y ∉ ball x R := by simpa [dist_eq_norm] using hy
      simp [g, Set.indicator, hy, hy']
  calc
    _ = ∫ y : Space d, g y := (integral_indicator measurableSet_ball).symm
    _ = ∫ y : Space d, g (x + y) := hmp.symm
    _ = ∫ y : Space d in ball 0 R, ‖y‖ ^ a := by
      rw [hcomp, integral_indicator measurableSet_ball]
    _ = _ := integral_norm_rpow_ball_zero hd ha hR

/-- The near-field formula as an extended nonnegative integral. -/
theorem lintegral_norm_rpow_ball (hd : 0 < d) {a : ℝ}
    (ha : -(d : ℝ) < a) (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y : Space d in ball x R, ENNReal.ofReal (‖y - x‖ ^ a)) =
      ENNReal.ofReal ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / ((d : ℝ) + a))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_norm_rpow_ball hd ha x hR)
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [integral_norm_rpow_ball hd ha x hR]

/-- Polar integration of a far-field power at the origin. -/
private theorem integral_norm_rpow_compl_ball_zero (hd : 0 < d) {a : ℝ}
    (ha : a < -(d : ℝ)) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in (ball 0 R)ᶜ, ‖y‖ ^ a) =
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / (-(d : ℝ) - a)) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hfin : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hle : 1 ≤ d := by omega
  have he : (d : ℝ) - 1 + a < -1 := by linarith
  have hone : (∫ t : ℝ in Ici R, t ^ ((d : ℝ) - 1 + a)) =
      R ^ ((d : ℝ) + a) / (-(d : ℝ) - a) := by
    rw [integral_Ici_eq_integral_Ioi]
    rw [integral_Ioi_rpow_of_lt he hR]
    have hexp : (d : ℝ) - 1 + a + 1 = (d : ℝ) + a := by ring
    rw [hexp]
    rw [show -(d : ℝ) - a = -((d : ℝ) + a) by ring, div_neg]
    ring
  let f : ℝ → ℝ := (Ici R).indicator (fun t => t ^ a)
  have hleft : (∫ y : Space d in (ball 0 R)ᶜ, ‖y‖ ^ a) =
      ∫ y : Space d, f ‖y‖ := by
    rw [← integral_indicator (measurableSet_ball.compl : MeasurableSet (ball (0 : Space d) R)ᶜ)]
    congr 1
    funext y
    by_cases hy : y ∈ ball (0 : Space d) R
    · have hnorm : ‖y‖ ∉ Ici R := by simpa [mem_ball_zero_iff] using hy
      simp [f, Set.indicator, hy, hnorm]
    · have hnorm : ‖y‖ ∈ Ici R := by simpa [mem_ball_zero_iff] using hy
      simp [f, Set.indicator, hy, hnorm]
  rw [hleft, integral_fun_norm_addHaar]
  simp only [hfin, nsmul_eq_mul, smul_eq_mul]
  dsimp only [f]
  have hfun : (fun y : ℝ => y ^ (d - 1) *
      (Ici R).indicator (fun t => t ^ a) y) =
      (Ici R).indicator (fun y => y ^ (d - 1) * y ^ a) := by
    funext y
    rw [Set.indicator_mul_right]
  rw [hfun, setIntegral_indicator measurableSet_Ici]
  have hset : Ioi (0 : ℝ) ∩ Ici R = Ici R := Set.inter_eq_right.mpr (by
    intro t ht
    exact lt_of_lt_of_le hR ht)
  rw [hset]
  rw [setIntegral_congr_fun measurableSet_Ici]
  · rw [hone]
    ring
  · intro t ht
    have ht' : 0 < t := lt_of_lt_of_le hR ht
    change t ^ (d - 1) * t ^ a = t ^ ((d : ℝ) - 1 + a)
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht']
    congr 1
    rw [Nat.cast_sub hle]
    simp

/-- Exact exterior radial integral; the exponent lies strictly below `-d`. -/
theorem integral_norm_rpow_compl_ball (hd : 0 < d) {a : ℝ}
    (ha : a < -(d : ℝ)) (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in (ball x R)ᶜ, ‖y - x‖ ^ a) =
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / (-(d : ℝ) - a)) := by
  let g : Space d → ℝ := (ball x R)ᶜ.indicator (fun y => ‖y - x‖ ^ a)
  have hmp := (measurePreserving_add_left (volume : Measure (Space d)) x).integral_comp
    (measurableEmbedding_addLeft x) g
  have hcomp : (fun y : Space d => g (x + y)) =
      (ball (0 : Space d) R)ᶜ.indicator (fun y => ‖y‖ ^ a) := by
    funext y
    by_cases hy : y ∈ ball (0 : Space d) R
    · have hy' : x + y ∈ ball x R := by simpa [dist_eq_norm] using hy
      simp [g, Set.indicator, hy, hy']
    · have hy' : x + y ∉ ball x R := by simpa [dist_eq_norm] using hy
      simp [g, Set.indicator, hy, hy']
  calc
    _ = ∫ y : Space d, g y :=
      (integral_indicator (measurableSet_ball.compl : MeasurableSet (ball x R)ᶜ)).symm
    _ = ∫ y : Space d, g (x + y) := hmp.symm
    _ = ∫ y : Space d in (ball 0 R)ᶜ, ‖y‖ ^ a := by
      rw [hcomp, integral_indicator (measurableSet_ball.compl :
        MeasurableSet (ball (0 : Space d) R)ᶜ)]
    _ = _ := integral_norm_rpow_compl_ball_zero hd ha hR

/-- The exterior formula as an extended nonnegative integral. -/
theorem lintegral_norm_rpow_compl_ball (hd : 0 < d) {a : ℝ}
    (ha : a < -(d : ℝ)) (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y : Space d in (ball x R)ᶜ, ENNReal.ofReal (‖y - x‖ ^ a)) =
      ENNReal.ofReal ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ ((d : ℝ) + a) / (-(d : ℝ) - a))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_norm_rpow_compl_ball hd ha x hR)
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [integral_norm_rpow_compl_ball hd ha x hR]

/-- One positive constant works for all near-field centers and radii. -/
theorem integral_norm_rpow_ball_bound (hd : 0 < d) {a : ℝ}
    (ha : -(d : ℝ) < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Space d) (R : ℝ), 0 < R →
      IntegrableOn (fun y : Space d => ‖y - x‖ ^ a) (ball x R) volume ∧
      (∫ y : Space d in ball x R, ‖y - x‖ ^ a) ≤ C * R ^ ((d : ℝ) + a) := by
  let C := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / ((d : ℝ) + a)
  have hC : 0 < C := by
    dsimp [C]
    apply div_pos
    · exact mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
    · linarith
  refine ⟨C, hC, ?_⟩
  intro x R hR
  refine ⟨integrableOn_norm_rpow_ball hd ha x hR, ?_⟩
  rw [integral_norm_rpow_ball hd ha x hR]
  dsimp [C]
  apply le_of_eq
  ring

/-- One positive constant works for all exterior centers and radii. -/
theorem integral_norm_rpow_compl_ball_bound (hd : 0 < d) {a : ℝ}
    (ha : a < -(d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Space d) (R : ℝ), 0 < R →
      IntegrableOn (fun y : Space d => ‖y - x‖ ^ a) (ball x R)ᶜ volume ∧
      (∫ y : Space d in (ball x R)ᶜ, ‖y - x‖ ^ a) ≤ C * R ^ ((d : ℝ) + a) := by
  let C := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (-(d : ℝ) - a)
  have hC : 0 < C := by
    dsimp [C]
    apply div_pos
    · exact mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
    · linarith
  refine ⟨C, hC, ?_⟩
  intro x R hR
  refine ⟨integrableOn_norm_rpow_compl_ball hd ha x hR, ?_⟩
  rw [integral_norm_rpow_compl_ball hd ha x hR]
  dsimp [C]
  apply le_of_eq
  ring

end MathLeanDirichletHeatKernelBounds.Internal
