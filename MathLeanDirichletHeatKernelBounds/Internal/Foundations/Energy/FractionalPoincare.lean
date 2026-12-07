/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import Mathlib.MeasureTheory.Integral.Average

/-! Fractional Poincaré on balls: zero-exterior and regional mean estimates,
with uniform radius scaling and the L¹-to-L²-to-Hˢ consequence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- Two points in a radius-`R` ball are at distance at most `2R`. -/
theorem dist_le_two_radius_of_mem_ball {x₀ x y : Space d} {R : ℝ}
    (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) : ‖x - y‖ ≤ 2 * R := by
  have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - x₀‖ < R := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
  apply le_of_lt
  calc
    ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - y)
    _ < 2 * R := by rw [norm_sub_rev x₀ y]; linarith

/-- On a ball, the unweighted squared difference is controlled by the fractional kernel. -/
theorem ball_difference_sq_le_scaled_kernel (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {x₀ x y : Space d} {R : ℝ} (_hR : 0 < R)
    (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) (v : Space d → ℝ) :
    (v x - v y) ^ 2 ≤
      (2 * R) ^ ((d : ℝ) + 2 * s) *
        ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hm : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith
  have hpow : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      (2 * R) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (le_of_lt hnorm)
      (dist_le_two_radius_of_mem_ball hx hy) hm
  have hden : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hnorm _)
  calc
    (v x - v y) ^ 2 =
        ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) *
          ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
            field_simp
    _ ≤ ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) *
          (2 * R) ^ ((d : ℝ) + 2 * s) :=
      mul_le_mul_of_nonneg_left hpow (div_nonneg (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos
        hnorm _)))
    _ = _ := by ring

/-- The double integral of squared differences on a ball is bounded by its regional energy. -/
theorem ball_pair_difference_lintegral_le (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ) :
    (∫⁻ z in (ball x₀ R ×ˢ ball x₀ R),
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2)
        ∂(volume : Measure (Space d × Space d))) ≤
      ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s (ball x₀ R) (ball x₀ R) v := by
  let B := ball x₀ R
  have hset : (B ×ˢ B) \ (Bᶜ ×ˢ Bᶜ) = B ×ˢ B := by
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      exact ⟨hz, fun hc => hc.1 hz.1⟩
  have hpoint : ∀ z ∈ B ×ˢ B,
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2) ≤
        ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergyIntegrand s v z := by
    intro z hz
    have hxy := ball_difference_sq_le_scaled_kernel hd hs hR hz.1 hz.2 v
    calc
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2) ≤
          ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s) *
            ((v z.1 - v z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hxy
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ 2 * R) _)]
        rfl
  calc
    (∫⁻ z in B ×ˢ B, ENNReal.ofReal ((v z.1 - v z.2) ^ 2)
        ∂(volume : Measure (Space d × Space d))) ≤
      ∫⁻ z in B ×ˢ B,
        ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergyIntegrand s v z
        ∂(volume : Measure (Space d × Space d)) :=
          lintegral_mono_ae <| (ae_restrict_mem
            (measurableSet_ball.prod measurableSet_ball)).mono fun z hz => hpoint z hz
    _ = ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergy s B B v := by
      simp only [fractionalEnergy, hset]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A ball point and a point in the outer radius-`3R` annulus are at most `4R` apart. -/
theorem dist_le_four_radius_of_mem_outer_ball {x₀ x y : Space d} {R : ℝ}
    (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ (3 * R)) :
    ‖x - y‖ ≤ 4 * R := by
  have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - x₀‖ < 3 * R := by
    simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
  apply le_of_lt
  calc
    ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - y)
    _ < 4 * R := by rw [norm_sub_rev x₀ y]; linarith

/-- Each exterior annulus interaction controls the interior value of zero-exterior data. -/
theorem zeroExterior_ball_sq_le_annulus_kernel (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {x₀ x y : Space d} {R : ℝ} (_hR : 0 < R)
    (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ (3 * R))
    (hyout : y ∉ ball x₀ R) (v : Space d → ℝ) (hvy : v y = 0) :
    (v x) ^ 2 ≤ (4 * R) ^ ((d : ℝ) + 2 * s) *
      ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  have hxy : x ≠ y := by
    intro heq
    exact hyout (heq ▸ hx)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hm : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    linarith
  have hpow : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      (4 * R) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (le_of_lt hnorm)
      (dist_le_four_radius_of_mem_outer_ball hx hy) hm
  have hden : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hnorm _)
  rw [hvy, sub_zero]
  calc
    (v x) ^ 2 = ((v x) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) *
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by field_simp
    _ ≤ ((v x) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) *
        (4 * R) ^ ((d : ℝ) + 2 * s) :=
      mul_le_mul_of_nonneg_left hpow
        (div_nonneg (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hnorm _)))
    _ = _ := by ring

/-- The annulus estimate applies under the actual a.e. exterior-zero condition. -/
theorem zeroExterior_ball_sq_le_annulus_kernel_ae (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {x₀ x : Space d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ ball x₀ R) (v : Space d → ℝ)
    (hv : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    ∀ᵐ y ∂(volume : Measure (Space d)).restrict
        (ball x₀ (3 * R) \ ball x₀ R),
      (v x) ^ 2 ≤ (4 * R) ^ ((d : ℝ) + 2 * s) *
        ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  have hzero : ∀ᵐ y ∂(volume : Measure (Space d)),
      y ∈ (ball x₀ R)ᶜ → v y = 0 :=
    (ae_restrict_iff' measurableSet_ball.compl).1 hv
  apply (ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).2
  filter_upwards [hzero] with y hy hz
  exact zeroExterior_ball_sq_le_annulus_kernel hd hs hR hx hz.1 hz.2 v
    (hy (Set.mem_compl hz.2))

/-- The separated annulus has positive measure at every radius, including dimension one. -/
theorem separated_annulus_volume_pos (hd : 0 < d) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) :
    0 < (volume : Measure (Space d)).real
      (ball x₀ (3 * R) \ ball x₀ (2 * R)) := by
  rw [annulus_volume_real_eq hd x₀ (by linarith : 0 < 2 * R)
    (by linarith : 2 * R ≤ 3 * R)]
  have hpow : (2 * R) ^ d < (3 * R) ^ d := by
    gcongr
    linarith
  exact mul_pos (sub_pos.mpr hpow) (unit_ball_volume_real_pos hd)

/-- Regional `Hˢ` input has an integrable ball restriction, so its average is genuine. -/
theorem integrableOn_ball_of_memLocalEnergy {s : ℝ} {x₀ : Space d} {R : ℝ}
    (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    IntegrableOn v (ball x₀ R) volume := by
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  exact hv.2.1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Squared differences of regional `Hˢ` data are integrable on the ball pair.
This supplies the finite real double integral used in the variance identity. -/
theorem integrableOn_ball_pair_difference_sq {s : ℝ} {x₀ : Space d} {R : ℝ}
    (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    IntegrableOn (fun z : Space d × Space d => (v z.1 - v z.2) ^ 2)
      (ball x₀ R ×ˢ ball x₀ R) volume := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ R)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have hleft : MemLp (fun z : Space d × Space d => v z.1) 2 (μ.prod μ) :=
    hv.2.1.comp_fst μ
  have hright : MemLp (fun z : Space d × Space d => v z.2) 2 (μ.prod μ) :=
    hv.2.1.comp_snd μ
  change Integrable (fun z : Space d × Space d => (v z.1 - v z.2) ^ 2)
    ((volume : Measure (Space d × Space d)).restrict (ball x₀ R ×ˢ ball x₀ R))
  rw [show (volume : Measure (Space d × Space d)).restrict
      (ball x₀ R ×ˢ ball x₀ R) = μ.prod μ from
        space_pair_restrict_eq_prod _ _]
  exact (hleft.sub hright).integrable_sq

/-- The centered square is integrable under the regional hypotheses. -/
theorem integrableOn_ball_sub_average_sq {s : ℝ} {x₀ : Space d} {R : ℝ}
    (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    IntegrableOn (fun x => (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2)
      (ball x₀ R) volume := by
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  exact (hv.2.1.sub (memLp_const _)).integrable_sq

/-- The centered regional input has integral zero on its ball. -/
theorem integral_ball_sub_average_eq_zero {s : ℝ} {x₀ : Space d} {R : ℝ}
    (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    (∫ x in ball x₀ R,
      (v x - (⨍ y in ball x₀ R, v y ∂volume)) ∂volume) = 0 := by
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have _hint : IntegrableOn v (ball x₀ R) volume :=
    integrableOn_ball_of_memLocalEnergy hR hv
  exact integral_sub_average ((volume : Measure (Space d)).restrict (ball x₀ R)) v


section FiniteMeasureVariance

universe u
variable {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (v : α → ℝ)

/-- The finite-measure variance identity, before specializing to Euclidean balls. -/
theorem finite_measure_variance_identity (hv : MemLp v 2 μ) :
    (∫ z : α × α, (v z.1 - v z.2) ^ 2 ∂μ.prod μ) =
      2 * μ.real Set.univ * (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ) := by
  let M := μ.real Set.univ
  let I := ∫ x, v x ∂μ
  let a := ⨍ x, v x ∂μ
  have hleft : MemLp (fun z : α × α => v z.1) 2 (μ.prod μ) := hv.comp_fst μ
  have hright : MemLp (fun z : α × α => v z.2) 2 (μ.prod μ) := hv.comp_snd μ
  have hsqx := hleft.integrable_sq
  have hsqy := hright.integrable_sq
  have hxy : Integrable (fun z : α × α => v z.1 * v z.2) (μ.prod μ) :=
    hleft.integrable_mul hright
  have hvint : Integrable v μ := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hvsq := hv.integrable_sq
  have ha : M * a = I := by
    simpa only [M, a, I, smul_eq_mul] using measure_smul_average μ v
  have hpair :
      (∫ z : α × α, (v z.1 - v z.2) ^ 2 ∂μ.prod μ) =
      2 * M * (∫ x, v x ^ 2 ∂μ) - 2 * I ^ 2 := by
    have hsplit := integral_sub (hsqx.add hsqy) (hxy.const_mul 2)
    have hadd := integral_add hsqx hsqy
    simp only [Pi.add_apply] at hsplit hadd
    have hfst : (∫ z : α × α, v z.1 ^ 2 ∂μ.prod μ) =
        M * (∫ x, v x ^ 2 ∂μ) := by
      simpa only [smul_eq_mul, M] using
        (integral_fun_fst (μ := μ) (ν := μ) (fun x => v x ^ 2))
    have hsnd : (∫ z : α × α, v z.2 ^ 2 ∂μ.prod μ) =
        M * (∫ x, v x ^ 2 ∂μ) := by
      simpa only [smul_eq_mul, M] using
        (integral_fun_snd (μ := μ) (ν := μ) (fun x => v x ^ 2))
    calc
      _ = ∫ z : α × α,
          ((v z.1 ^ 2 + v z.2 ^ 2) - 2 * (v z.1 * v z.2)) ∂μ.prod μ := by
            congr 1
            ext z
            ring
      _ = (∫ z : α × α, v z.1 ^ 2 ∂μ.prod μ) +
          (∫ z : α × α, v z.2 ^ 2 ∂μ.prod μ) -
          2 * (∫ z : α × α, v z.1 * v z.2 ∂μ.prod μ) := by
            rw [hsplit, hadd, integral_const_mul]
      _ = 2 * M * (∫ x, v x ^ 2 ∂μ) - 2 * I ^ 2 := by
            rw [hfst, hsnd, integral_prod_mul]
            dsimp [I]
            ring
  have hcenter : Integrable (fun x => (v x - a) ^ 2) μ :=
    (hv.sub (memLp_const a)).integrable_sq
  have hcenter_eq :
      (∫ x, (v x - a) ^ 2 ∂μ) =
      (∫ x, v x ^ 2 ∂μ) - 2 * a * I + M * a ^ 2 := by
    have hsub := integral_sub hvsq (hvint.const_mul (2 * a))
    have hadd := integral_add (hvsq.sub (hvint.const_mul (2 * a)))
      (integrable_const (a ^ 2) : Integrable (fun _ : α => a ^ 2) μ)
    simp only [Pi.sub_apply] at hsub hadd
    calc
      _ = ∫ x, (v x ^ 2 - 2 * a * v x + a ^ 2) ∂μ := by
        congr 1
        ext x
        ring
      _ = (∫ x, v x ^ 2 ∂μ) - 2 * a * I + M * a ^ 2 := by
        rw [hadd, hsub, integral_const_mul, integral_const]
        simp only [smul_eq_mul]
        rfl
  rw [hpair, hcenter_eq]
  dsimp [a] at *
  nlinarith [ha]

end FiniteMeasureVariance

/-- The double-integral variance identity on a ball for regional `Hˢ` input. -/
theorem ball_pair_variance_identity {s : ℝ} {x₀ : Space d} {R : ℝ}
    (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    (∫ z in (ball x₀ R ×ˢ ball x₀ R),
      (v z.1 - v z.2) ^ 2 ∂(volume : Measure (Space d × Space d))) =
      2 * (volume : Measure (Space d)).real (ball x₀ R) *
        (∫ x in ball x₀ R,
          (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume) := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ R)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have h := finite_measure_variance_identity μ v hv.2.1
  rw [← space_pair_restrict_eq_prod (ball x₀ R) (ball x₀ R)] at h
  simpa only [μ, measureReal_restrict_apply_univ] using h

/-- The finite real double integral is bounded by the regional fractional energy. -/
theorem ball_pair_difference_integral_le (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ)
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    (∫ z in (ball x₀ R ×ˢ ball x₀ R),
      (v z.1 - v z.2) ^ 2 ∂(volume : Measure (Space d × Space d))) ≤
      (2 * R) ^ ((d : ℝ) + 2 * s) *
        (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal := by
  have hI := integrableOn_ball_pair_difference_sq hR hv
  have hreal :
      (∫ z in (ball x₀ R ×ˢ ball x₀ R),
        (v z.1 - v z.2) ^ 2 ∂(volume : Measure (Space d × Space d))) =
      (∫⁻ z in (ball x₀ R ×ˢ ball x₀ R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2)
          ∂(volume : Measure (Space d × Space d))).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg _) hI.aestronglyMeasurable
  rw [hreal]
  have h := ball_pair_difference_lintegral_le hd hs x₀ hR v
  have hfin : ENNReal.ofReal ((2 * R) ^ ((d : ℝ) + 2 * s)) *
      fractionalEnergy s (ball x₀ R) (ball x₀ R) v < ∞ := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2.2
  have h' := ENNReal.toReal_mono hfin.ne h
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity : 0 ≤ 2 * R) _)] using h'

/-- Fractional Poincaré–Wirtinger on a ball, with a center-independent constant. -/
theorem poincare_mean_ball (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    (∫ x in ball x₀ R,
      (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
        R ^ (2 * s) *
        (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal := by
  let U := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let M := (volume : Measure (Space d)).real (ball x₀ R)
  let P := (2 * R) ^ ((d : ℝ) + 2 * s)
  let E := (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal
  let V := ∫ x in ball x₀ R,
      (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume
  have hU : 0 < U := unit_ball_volume_real_pos hd
  have hM : 0 < M := by
    change 0 < (volume : Measure (Space d)).real (ball x₀ R)
    rw [ball_volume_real_eq_radius_pow hd x₀ hR]
    exact mul_pos (pow_pos hR _) hU
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hbound : M * V ≤ P * E := by
    have h := ball_pair_difference_integral_le hd hs x₀ hR v hv
    rw [ball_pair_variance_identity hR hv] at h
    dsimp [M, P, E, V]
    nlinarith [h]
  have hpow : P = (2 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ d * R ^ (2 * s) := by
    dsimp [P]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
      Real.rpow_add hR, Real.rpow_natCast]
    ring
  have hscale : P / M = ((2 : ℝ) ^ ((d : ℝ) + 2 * s) / U) * R ^ (2 * s) := by
    rw [hpow, show M = R ^ d * U from ball_volume_real_eq_radius_pow hd x₀ hR]
    field_simp [ne_of_gt (pow_pos hR d), ne_of_gt hU]
  have hdiv : V ≤ (P / M) * E := by
    calc
      V ≤ (P * E) / M := (le_div_iff₀ hM).2 (by nlinarith [hbound])
      _ = (P / M) * E := by ring
  simpa only [V, E, U, hscale] using hdiv

/-- The normalization in `eq:PoincareWirtingerInequality`. -/
theorem poincare_mean_ball_scaled (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemLocalEnergy s (ball x₀ R) (ball x₀ R) v) :
    R ^ (-2 * s) * (∫ x in ball x₀ R,
      (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
        (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal := by
  have h := mul_le_mul_of_nonneg_left (poincare_mean_ball hd hs x₀ hR v hv)
    (Real.rpow_nonneg hR.le (-2 * s))
  have hcancel : R ^ (-2 * s) * R ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hR]
    simp
  calc
    _ ≤ R ^ (-2 * s) *
        (((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
          R ^ (2 * s) *
          (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal) := h
    _ = _ := by
      calc
        _ = ((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
          (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal *
          (R ^ (-2 * s) * R ^ (2 * s)) := by ring
        _ = _ := by rw [hcancel, mul_one]

/-- Integrating the separated exterior annulus controls interior squared mass. -/
theorem zeroExterior_ball_sq_lintegral_mul_annulus_le (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    (∫⁻ x in ball x₀ R, ENNReal.ofReal ((v x) ^ 2)
      ∂(volume : Measure (Space d))) *
      (volume : Measure (Space d)) (ball x₀ (3 * R) \ ball x₀ (2 * R)) ≤
        ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergy s Set.univ Set.univ v := by
  let B := ball x₀ R
  let A := ball x₀ (3 * R) \ ball x₀ (2 * R)
  let μB : Measure (Space d) := volume.restrict B
  let μA : Measure (Space d) := volume.restrict A
  have hAB : A ⊆ Bᶜ := by
    intro y hy hyB
    exact hy.2 (ball_subset_ball (by linarith : R ≤ 2 * R) hyB)
  have hzeroA : ∀ᵐ y ∂μA, v y = 0 := by
    have hz : ∀ᵐ y ∂(volume : Measure (Space d)), y ∈ Bᶜ → v y = 0 :=
      (ae_restrict_iff' measurableSet_ball.compl).1 hzero
    apply (ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).2
    filter_upwards [hz] with y hy hyA
    exact hy (hAB hyA)
  have hmemB : ∀ᵐ x ∂μB, x ∈ B := ae_restrict_mem measurableSet_ball
  have hmemA : ∀ᵐ y ∂μA, y ∈ A :=
    ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)
  have hpoint : ∀ᵐ z ∂μB.prod μA,
      ENNReal.ofReal ((v z.1) ^ 2) ≤
        ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
          fractionalEnergyIntegrand s v z := by
    have hpB : ∀ᵐ z ∂μB.prod μA, z.1 ∈ B :=
      (Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μA)).tendsto_ae.eventually hmemB
    have hpA : ∀ᵐ z ∂μB.prod μA, z.2 ∈ A ∧ v z.2 = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μA)).tendsto_ae.eventually
        (hmemA.and hzeroA)
    filter_upwards [hpB, hpA] with z hzB hzA
    have hreal := zeroExterior_ball_sq_le_annulus_kernel hd hs hR
      hzB hzA.1.1 (fun hyB => hAB hzA.1 hyB) v hzA.2
    calc
      ENNReal.ofReal ((v z.1) ^ 2) ≤
          ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s) *
            ((v z.1 - v z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ 4 * R) _)]
        rfl
  have hmeas : AEMeasurable (fun x : Space d => ENNReal.ofReal ((v x) ^ 2)) μB :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hv.1.aemeasurable.pow_const 2)).mono_measure
      (Measure.restrict_le_self)
  have hfactor :
      (∫⁻ z, ENNReal.ofReal ((v z.1) ^ 2) ∂μB.prod μA) =
        (∫⁻ x, ENNReal.ofReal ((v x) ^ 2) ∂μB) * μA Set.univ := by
    simpa only [mul_one, lintegral_one] using
      (lintegral_prod_mul (μ := μB) (ν := μA) hmeas
        (measurable_const : Measurable (fun _ : Space d => (1 : ℝ≥0∞))).aemeasurable)
  have hsub : B ×ˢ A ⊆ energyInteraction Set.univ Set.univ := by
    intro z _
    simp [energyInteraction]
  calc
    (∫⁻ x in B, ENNReal.ofReal ((v x) ^ 2) ∂volume) * volume A =
      ∫⁻ z, ENNReal.ofReal ((v z.1) ^ 2) ∂μB.prod μA := by
        simpa only [μB, μA, Measure.restrict_apply_univ] using hfactor.symm
    _ ≤ ∫⁻ z, ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergyIntegrand s v z ∂μB.prod μA := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
        ∫⁻ z in B ×ˢ A, fractionalEnergyIntegrand s v z
          ∂(volume : Measure (Space d × Space d)) := by
        rw [← space_pair_restrict_eq_prod B A]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v := by
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) bot_le

/-- The integrated annulus estimate in finite real-integral form. -/
theorem zeroExterior_ball_sq_integral_mul_annulus_le (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    (∫ x : Space d, (v x) ^ 2) *
      (volume : Measure (Space d)).real
        (ball x₀ (3 * R) \ ball x₀ (2 * R)) ≤
      (4 * R) ^ ((d : ℝ) + 2 * s) *
        (fractionalEnergy s Set.univ Set.univ v).toReal := by
  let B := ball x₀ R
  have hzero' : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ B → (v x) ^ 2 = 0 := by
    have hz := (ae_restrict_iff' measurableSet_ball.compl).1 hzero
    filter_upwards [hz] with x hx hxb
    simp [hx (Set.mem_compl hxb)]
  have hglobal : (∫ x : Space d, (v x) ^ 2) = ∫ x in B, (v x) ^ 2 := by
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero hzero').symm
  have hreal : (∫ x in B, (v x) ^ 2 ∂volume) =
      (∫⁻ x in B, ENNReal.ofReal ((v x) ^ 2) ∂volume).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (hv.1.integrable_sq.integrableOn).aestronglyMeasurable
  have h := zeroExterior_ball_sq_lintegral_mul_annulus_le hd hs x₀ hR v hv hzero
  have hfin :
      ENNReal.ofReal ((4 * R) ^ ((d : ℝ) + 2 * s)) *
        fractionalEnergy s Set.univ Set.univ v < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2
  have h' := ENNReal.toReal_mono hfin.ne h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (by positivity : 0 ≤ 4 * R) _), ← Measure.real_def] at h'
  simpa only [B, ← hreal, ← hglobal] using h'

/-- Zero-exterior fractional Poincaré inequality on a ball with the full-space energy. -/
theorem poincare_zeroExterior_ball (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    (∫ x : Space d, (v x) ^ 2) ≤
      ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) *
        R ^ (2 * s) * (fractionalEnergy s Set.univ Set.univ v).toReal := by
  let U := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let C := ((3 : ℝ) ^ d - (2 : ℝ) ^ d) * U
  let A := (volume : Measure (Space d)).real
    (ball x₀ (3 * R) \ ball x₀ (2 * R))
  let P := (4 * R) ^ ((d : ℝ) + 2 * s)
  let E := (fractionalEnergy s Set.univ Set.univ v).toReal
  let I := ∫ x : Space d, (v x) ^ 2
  have hC : 0 < C := by
    apply mul_pos _ (unit_ball_volume_real_pos hd)
    have hpow : (2 : ℝ) ^ d < (3 : ℝ) ^ d := by
      gcongr
      norm_num
    exact sub_pos.mpr hpow
  have hAeq : A = R ^ d * C := by
    dsimp [A, C, U]
    rw [annulus_volume_real_eq hd x₀ (by linarith : 0 < 2 * R)
      (by linarith : 2 * R ≤ 3 * R)]
    simp only [mul_pow]
    ring
  have hA : 0 < A := by
    rw [hAeq]
    exact mul_pos (pow_pos hR _) hC
  have hP : P = (4 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ d * R ^ (2 * s) := by
    dsimp [P]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le,
      Real.rpow_add hR, Real.rpow_natCast]
    ring
  have hbound : I * A ≤ P * E :=
    zeroExterior_ball_sq_integral_mul_annulus_le hd hs x₀ hR v hv hzero
  have hscale : P / A = ((4 : ℝ) ^ ((d : ℝ) + 2 * s) / C) * R ^ (2 * s) := by
    rw [hP, hAeq]
    field_simp [ne_of_gt (pow_pos hR d), ne_of_gt hC]
  have hdiv : I ≤ (P / A) * E := by
    calc
      I ≤ (P * E) / A := (le_div_iff₀ hA).2 hbound
      _ = (P / A) * E := by ring
  simpa only [I, E, C, U, hscale] using hdiv

/-- The zero-exterior constant depends on a containing ball, not on the geometry of `D`. -/
theorem poincare_zeroExterior_subdomain (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hDB : D ⊆ ball x₀ R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
      (fun _ => 0)) :
    (∫ x : Space d, (v x) ^ 2) ≤
      ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) *
        R ^ (2 * s) * (fractionalEnergy s Set.univ Set.univ v).toReal := by
  have hzeroD : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ Dᶜ → v x = 0 := (ae_restrict_iff' hD.compl).1 hzero
  have hzeroB : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_ball.compl).2
    filter_upwards [hzeroD] with x hx hxB
    exact hx (fun hxD => hxB (hDB hxD))
  exact poincare_zeroExterior_ball hd hs x₀ hR v hv hzeroB

/-- Hölder's inequality bounds the L¹ integral by the L² norm times the square root of the ball
volume. -/
theorem ball_l1_le_l2_mul_volume (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (v : Space d → ℝ) (hv : MemHs s v) :
    (∫ x in ball x₀ R, |v x| ∂volume) ≤
      (∫ x in ball x₀ R, (v x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
        ((volume : Measure (Space d)).real (ball x₀ R)) ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ R)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have hf : MemLp (fun x => |v x|) 2 μ :=
    hv.1.abs.mono_measure Measure.restrict_le_self
  have hg : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const _
  have hf' : MemLp (fun x => |v x|) (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp (fun _ : Space d => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := fun x => |v x|) (g := fun _ : Space d => (1 : ℝ))
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (v x))
    (Filter.Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 by norm_num)
    hf' hg'
  simpa only [μ, mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul, sq_abs,
    measureReal_restrict_apply_univ]
    using h

/-- The L¹-to-L² estimate on a ball with the radius factor made explicit. -/
theorem ball_l1_le_radius_l2 (hd : 0 < d) {s : ℝ}
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ) (hv : MemHs s v) :
    (∫ x in ball x₀ R, |v x| ∂volume) ≤
      ((volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^
        (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) *
        (∫ x in ball x₀ R, (v x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  have h := ball_l1_le_l2_mul_volume x₀ hR v hv
  rw [ball_volume_real_eq_radius_pow hd x₀ hR] at h
  rw [Real.mul_rpow (pow_nonneg hR.le _) (le_of_lt (unit_ball_volume_real_pos hd))] at h
  rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR.le] at h
  simpa only [show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- Fractional Poincaré in L¹ for functions vanishing almost everywhere outside a ball. -/
theorem poincare_zeroExterior_ball_l1 (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    (∫ x in ball x₀ R, |v x| ∂volume) ≤
      (((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^
          (1 / 2 : ℝ) *
        R ^ ((d : ℝ) / 2 + s) *
        (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) := by
  let U := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let Q := (3 : ℝ) ^ d - (2 : ℝ) ^ d
  let C := (4 : ℝ) ^ ((d : ℝ) + 2 * s) / (Q * U)
  let E := (fractionalEnergy s Set.univ Set.univ v).toReal
  let I := ∫ x : Space d, (v x) ^ 2
  let L := ∫ x in ball x₀ R, |v x| ∂volume
  let M := (volume : Measure (Space d)).real (ball x₀ R)
  have hU : 0 < U := unit_ball_volume_real_pos hd
  have hQ : 0 < Q := by
    dsimp [Q]
    apply sub_pos.mpr
    gcongr
    norm_num
  have hC : 0 ≤ C := div_nonneg
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
    (le_of_lt (mul_pos hQ hU))
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ M := by
    change 0 ≤ (volume : Measure (Space d)).real (ball x₀ R)
    rw [ball_volume_real_eq_radius_pow hd x₀ hR]
    exact le_of_lt (mul_pos (pow_pos hR _) hU)
  have hholder : L ≤ I ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    have hz : ∀ᵐ x ∂(volume : Measure (Space d)),
        x ∉ ball x₀ R → (v x) ^ 2 = 0 := by
      have hz' := (ae_restrict_iff' measurableSet_ball.compl).1 hzero
      filter_upwards [hz'] with x hx hxb
      simp [hx (Set.mem_compl hxb)]
    have hglobal : I = ∫ x in ball x₀ R, (v x) ^ 2 ∂volume := by
      exact (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm
    simpa only [L, I, M, hglobal] using ball_l1_le_l2_mul_volume x₀ hR v hv
  have hpoinc : I ≤ C * R ^ (2 * s) * E := by
    simpa only [I, C, Q, U, E] using
      poincare_zeroExterior_ball hd hs x₀ hR v hv hzero
  have hscale :
      (C * R ^ (2 * s) * E) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) =
        (C * U) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + s) *
          E ^ (1 / 2 : ℝ) := by
    rw [show M = R ^ d * U from ball_volume_real_eq_radius_pow hd x₀ hR]
    rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg hR.le _)) hE,
      Real.mul_rpow hC (Real.rpow_nonneg hR.le _),
      Real.mul_rpow (pow_nonneg hR.le _) hU.le]
    rw [← Real.rpow_mul hR.le, ← Real.rpow_natCast R d,
      ← Real.rpow_mul hR.le]
    rw [show (2 * s) * (1 / 2 : ℝ) = s by ring,
      show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring]
    rw [Real.mul_rpow hC hU.le, Real.rpow_add hR]
    ring
  have hmono : I ^ (1 / 2 : ℝ) ≤
      (C * R ^ (2 * s) * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hI hpoinc (by norm_num)
  calc
    L ≤ I ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := hholder
    _ ≤ (C * R ^ (2 * s) * E) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hM _)
    _ = (C * U) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + s) *
        E ^ (1 / 2 : ℝ) := hscale
    _ = _ := rfl

/-- The L¹ consequence also holds for a subdomain contained in the reference ball. -/
theorem poincare_zeroExterior_subdomain_l1 (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hDB : D ⊆ ball x₀ R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
      (fun _ => 0)) :
    (∫ x in ball x₀ R, |v x| ∂volume) ≤
      (((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^
          (1 / 2 : ℝ) *
        R ^ ((d : ℝ) / 2 + s) *
        (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) := by
  have hzeroD : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ Dᶜ → v x = 0 := (ae_restrict_iff' hD.compl).1 hzero
  have hzeroB : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_ball.compl).2
    filter_upwards [hzeroD] with x hx hxB
    exact hx (fun hxD => hxB (hDB hxD))
  exact poincare_zeroExterior_ball_l1 hd hs x₀ hR v hv hzeroB

/-- Finite L² data supported almost everywhere in a ball is globally integrable. -/
theorem integrable_zeroExterior_ball {s : ℝ} (x₀ : Space d) {R : ℝ}
    (hR : 0 < R) (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) : Integrable v volume := by
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have hB : IntegrableOn v (ball x₀ R) volume :=
    (hv.1.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hBc : IntegrableOn v (ball x₀ R)ᶜ volume :=
    (integrableOn_congr_fun_ae hzero).2 integrableOn_zero
  simpa using hB.union hBc

/-- The zero-exterior L¹ bound is also a global norm bound, with genuine integrability. -/
theorem poincare_zeroExterior_ball_global_l1 (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    Integrable v volume ∧
    (∫ x : Space d, |v x|) ≤
      (((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^
          (1 / 2 : ℝ) *
        R ^ ((d : ℝ) / 2 + s) *
        (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) := by
  refine ⟨integrable_zeroExterior_ball x₀ hR v hv hzero, ?_⟩
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ ball x₀ R → |v x| = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball.compl).1 hzero] with x hx hxb
    simp [hx hxb]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  exact poincare_zeroExterior_ball_l1 hd hs x₀ hR v hv hzero

/-- The square-root L² estimate needed for the middle of the displayed L¹ chain. -/
theorem poincare_zeroExterior_ball_l2 (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (v : Space d → ℝ)
    (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    (∫ x in ball x₀ R, (v x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
      ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1))) ^
          (1 / 2 : ℝ) * R ^ s *
        (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) := by
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ ball x₀ R → (v x) ^ 2 = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball.compl).1 hzero] with x hx hxb
    simp [hx hxb]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  have h := Real.rpow_le_rpow (integral_nonneg fun x : Space d => sq_nonneg (v x))
    (poincare_zeroExterior_ball hd hs x₀ hR v hv hzero) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hQ : 0 ≤ (3 : ℝ) ^ d - (2 : ℝ) ^ d := by
    apply sub_nonneg.mpr
    gcongr
    norm_num
  have hC : 0 ≤ (4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg hQ (unit_ball_volume_real_pos hd).le)
  rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg hR.le _)) ENNReal.toReal_nonneg,
    Real.mul_rpow hC (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
    show (2 * s) * (1 / 2 : ℝ) = s by ring] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal
