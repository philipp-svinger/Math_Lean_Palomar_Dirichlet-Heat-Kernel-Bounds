/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! A bounded Lipschitz multiplier for fractional energy. Splitting pairs at unit distance gives
an explicit error coefficient. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem aemeasurable_gagliardoDifference_of_ae
    (s : ℝ) {v : Space d → ℝ} (hv : AEMeasurable v (volume : Measure (Space d))) :
    AEMeasurable (gagliardoDifference s v)
      (volume : Measure (Space d × Space d)) := by
  let v' := hv.mk v
  have heq : gagliardoDifference s v =ᵐ[
      (volume : Measure (Space d × Space d))] gagliardoDifference s v' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    change (v z.1 - v z.2) / _ = (v' z.1 - v' z.2) / _
    rw [hz.1, hz.2]
  exact ((measurable_gagliardoDifference s hv.measurable_mk).aemeasurable).congr
    heq.symm

/-- The pointwise Gagliardo quotient estimate for a bounded Lipschitz multiplier.
The near part uses the Lipschitz bound; the far part uses `|m x - m y| ≤ 2M`.
-/
theorem boundedLipschitz_gagliardo_sq_le
    {s : ℝ} (hs0 : 0 < s)
    {m f : Space d → ℝ} {M : ℝ} {L : ℝ≥0}
    (hM : ∀ x, |m x| ≤ M) (hLip : LipschitzWith L m)
    (x y : Space d) :
    (gagliardoDifference s (fun x => m x * f x) (x, y)) ^ 2 ≤
      2 * M ^ 2 * (gagliardoDifference s f (x, y)) ^ 2 +
        2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * (f y) ^ 2 *
          cutoffEnergyRadialMajorant s 1 (x - y) := by
  let r : ℝ := ‖x - y‖
  let q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 < q := by dsimp [q]; positivity
  have hLxy : |m x - m y| ≤ (L : ℝ) * r := by
    have h := hLip.dist_le_mul x y
    simpa only [dist_eq_norm, Real.norm_eq_abs, r] using h
  have hMxy : |m x - m y| ≤ 2 * M := by
    calc
      |m x - m y| ≤ |m x - 0| + |0 - m y| := abs_sub_le _ _ _
      _ = |m x| + |m y| := by simp
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = 2 * M := by ring
  have hQ0 : 0 ≤ (L : ℝ) ^ 2 + 4 * M ^ 2 := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hLQ : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 + 4 * M ^ 2 := by
    nlinarith [sq_nonneg M]
  have hMQ : 4 * M ^ 2 ≤ (L : ℝ) ^ 2 + 4 * M ^ 2 := by
    nlinarith [sq_nonneg (L : ℝ)]
  by_cases hr0 : r = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr0)
    subst y
    have hdiag :
        gagliardoDifference s (fun x => m x * f x) (x, x) = 0 := by
      simp [gagliardoDifference, ne_of_gt (show 0 < (d : ℝ) / 2 + s by positivity)]
    rw [hdiag]
    have hterm : 0 ≤
        2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * (f x) ^ 2 *
          cutoffEnergyRadialMajorant s 1 (0 : Space d) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ0)
        (sq_nonneg (f x))) (cutoffEnergyRadialMajorant_nonneg s 1 0)
    have hfirst : 0 ≤ 2 * M ^ 2 *
        (gagliardoDifference s f (x, x)) ^ 2 := by positivity
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self] using add_nonneg hfirst hterm
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
  have hden : 0 < r ^ q := Real.rpow_pos_of_pos hrpos _
  rw [gagliardoDifference_sq, gagliardoDifference_sq]
  change (m x * f x - m y * f y) ^ 2 / r ^ q ≤
    2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
      2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * (f y) ^ 2 *
        cutoffEnergyRadialMajorant s 1 (x - y)
  by_cases hnear : r < 1
  · have hball : x - y ∈ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using hnear
    have hK : cutoffEnergyRadialMajorant s 1 (x - y) = r ^ (2 - q) := by
      simp [cutoffEnergyRadialMajorant, hball, r, q]
      congr 1
      ring
    have hrad : r ^ 2 / r ^ q = r ^ (2 - q) := by
      rw [Real.rpow_sub hrpos, Real.rpow_two]
    have hprod := cutoff_product_sq_le (f x) (f y) (m x) (m y) M
      ((L : ℝ) * r) (hM x) hLxy
    have hLQ2 : 2 * (L : ℝ) ^ 2 ≤
        2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) := by nlinarith [hLQ]
    calc
      _ ≤ (2 * M ^ 2 * (f x - f y) ^ 2 +
          2 * ((L : ℝ) * r) ^ 2 * (f y) ^ 2) / r ^ q :=
        div_le_div_of_nonneg_right hprod hden.le
      _ = 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * (L : ℝ) ^ 2 * (f y) ^ 2 * (r ^ 2 / r ^ q) := by ring
      _ = 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * (L : ℝ) ^ 2 * (f y) ^ 2 * r ^ (2 - q) := by rw [hrad]
      _ ≤ 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * (f y) ^ 2 * r ^ (2 - q) := by
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLQ2 (sq_nonneg (f y)))
          (Real.rpow_nonneg hrpos.le _)
      _ = _ := by rw [hK]
  · have hnotball : x - y ∉ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using (not_lt.mp hnear)
    have hK : cutoffEnergyRadialMajorant s 1 (x - y) = r ^ (-q) := by
      simp [cutoffEnergyRadialMajorant, hnotball, r, q]
      congr 1
      ring
    have hrad : 1 / r ^ q = r ^ (-q) := by
      rw [Real.rpow_neg hrpos.le]
      ring
    have hprod := cutoff_product_sq_le (f x) (f y) (m x) (m y) M
      (2 * M) (hM x) hMxy
    calc
      _ ≤ (2 * M ^ 2 * (f x - f y) ^ 2 +
          2 * (2 * M) ^ 2 * (f y) ^ 2) / r ^ q :=
        div_le_div_of_nonneg_right hprod hden.le
      _ = 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * (2 * M) ^ 2 * (f y) ^ 2 / r ^ q := by ring
      _ = 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * (2 * M) ^ 2 * (f y) ^ 2 * (1 / r ^ q) := by ring
      _ = 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * (2 * M) ^ 2 * (f y) ^ 2 * r ^ (-q) := by rw [hrad]
      _ ≤ 2 * M ^ 2 * ((f x - f y) ^ 2 / r ^ q) +
          2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * (f y) ^ 2 * r ^ (-q) := by
        have hc : 2 * (2 * M) ^ 2 ≤
            2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) := by nlinarith [hMQ]
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (sq_nonneg (f y)))
          (Real.rpow_nonneg hrpos.le _)
      _ = _ := by rw [hK]

/-- A bounded Lipschitz multiplier preserves global `Hˢ`. Its fractional energy
is bounded by the input energy and the exact unit-radius near/far radial mass.
The coefficient depends only on `d`, `s`, `M`, and `L`.
-/
theorem MemHs.mul_boundedLipschitz
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {m f : Space d → ℝ} {M : ℝ} {L : ℝ≥0}
    (hM : ∀ x, |m x| ≤ M) (hLip : LipschitzWith L m)
    (hf : MemHs s f) :
    MemHs s (fun x => m x * f x) ∧
      (fractionalEnergy s Set.univ Set.univ (fun x => m x * f x)).toReal ≤
        2 * M ^ 2 * (fractionalEnergy s Set.univ Set.univ f).toReal +
          2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) *
            ((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
              ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * (∫ x : Space d, (f x) ^ 2) := by
  let w : Space d → ℝ := fun x => m x * f x
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hwLp : MemLp w 2 (volume : Measure (Space d)) := by
    have hwMeas : AEStronglyMeasurable w (volume : Measure (Space d)) := by
      dsimp [w]
      exact hLip.continuous.measurable.aestronglyMeasurable.mul
        hf.1.aestronglyMeasurable
    apply MemLp.of_le_mul (c := M) hf.1 hwMeas
    filter_upwards [] with x
    dsimp [w]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg (f x))
  have hfG : MemLp (gagliardoDifference s f) 2
      (volume : Measure (Space d × Space d)) :=
    (memHs_iff_memLp_gagliardo s f).1 hf |>.2
  have hfI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s f z) ^ 2) (volume : Measure (Space d × Space d)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hfG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have herr := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
    (hR := zero_lt_one) hf.1
  let Q : ℝ := (L : ℝ) ^ 2 + 4 * M ^ 2
  have hsum : Integrable (fun z : Space d × Space d =>
      2 * M ^ 2 * (gagliardoDifference s f z) ^ 2 +
        2 * Q * (f z.2) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2))
      (volume : Measure (Space d × Space d)) := by
    convert (hfI.const_mul (2 * M ^ 2)).add (herr.const_mul (2 * Q)) using 1
    funext z
    dsimp [Q]
    ring
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) (volume : Measure (Space d × Space d)) := by
    apply Integrable.mono' hsum
      ((aemeasurable_gagliardoDifference_of_ae s
        hwLp.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [w, Q]
    exact boundedLipschitz_gagliardo_sq_le hs0 hM hLip z.1 z.2
  have hwG : MemLp (gagliardoDifference s w) 2
      (volume : Measure (Space d × Space d)) :=
    (memLp_two_iff_integrable_sq
      (aemeasurable_gagliardoDifference_of_ae s
        hwLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).2 hwI
  have hwMem : MemHs s w := (memHs_iff_memLp_gagliardo s w).2 ⟨hwLp, hwG⟩
  have hbound := integral_mono hwI hsum (fun z =>
    boundedLipschitz_gagliardo_sq_le hs0 hM hLip z.1 z.2)
  have hsplit :
      (∫ z : Space d × Space d,
        2 * M ^ 2 * (gagliardoDifference s f z) ^ 2 +
          2 * Q * (f z.2) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2)) =
        2 * M ^ 2 * (∫ z : Space d × Space d,
          (gagliardoDifference s f z) ^ 2) +
          2 * Q * (∫ z : Space d × Space d,
            (f z.2) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2)) := by
    calc
      _ = ∫ z : Space d × Space d,
          2 * M ^ 2 * (gagliardoDifference s f z) ^ 2 +
            2 * Q * ((f z.2) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2)) := by
        congr 1
        funext z
        ring
      _ = _ := by
        rw [integral_add (hfI.const_mul (2 * M ^ 2)) (herr.const_mul (2 * Q)),
          integral_const_mul, integral_const_mul]
  have herrEq := integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
    (hR := zero_lt_one) hf.1
  have hradEq : (∫ z : Space d,
      cutoffEnergyRadialMajorant s 1 z) = A := by
    rw [integral_cutoffEnergyRadialMajorant hd hs0 hs1 (R := 1) zero_lt_one]
    dsimp [A]
    simp
  rw [hsplit, herrEq, hradEq] at hbound
  have henergy :
      (fractionalEnergy s Set.univ Set.univ w).toReal ≤
        2 * M ^ 2 * (fractionalEnergy s Set.univ Set.univ f).toReal +
          2 * Q * ((∫ x : Space d, (f x) ^ 2) * A) := by
    rw [fractionalEnergy_toReal_eq_integral_gagliardo_sq s w hwI,
      fractionalEnergy_toReal_eq_integral_gagliardo_sq s f hfI]
    exact hbound
  refine ⟨?_, ?_⟩
  · simpa only [w] using hwMem
  · calc
      (fractionalEnergy s Set.univ Set.univ (fun x => m x * f x)).toReal =
          (fractionalEnergy s Set.univ Set.univ w).toReal := by simp [w]
      _ ≤ 2 * M ^ 2 * (fractionalEnergy s Set.univ Set.univ f).toReal +
          2 * Q * ((∫ x : Space d, (f x) ^ 2) * A) := henergy
      _ = 2 * M ^ 2 * (fractionalEnergy s Set.univ Set.univ f).toReal +
          2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) * A *
            (∫ x : Space d, (f x) ^ 2) := by dsimp [Q, A]; ring

end MathLeanDirichletHeatKernelBounds.Internal
