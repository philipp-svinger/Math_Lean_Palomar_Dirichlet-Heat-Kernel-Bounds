/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Smooth spatial cutoffs and algebraic product-energy identities. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open scoped ENNReal
open MeasureTheory

variable {d : ℕ}

/-- A smooth cutoff equal to one on the half ball and supported in the three-quarter ball. -/
def ballCutoffBump (x₀ : Space d) (R : ℝ) (hR : 0 < R) : ContDiffBump x₀ :=
  ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩

def ballCutoff (x₀ : Space d) (R : ℝ) (hR : 0 < R) : Space d → ℝ :=
  ballCutoffBump x₀ R hR

theorem ballCutoff_scale (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (x : Space d) :
    ballCutoff x₀ R hR x =
      ballCutoff (0 : Space d) 1 zero_lt_one (R⁻¹ • (x - x₀)) := by
  simp only [ballCutoff, ContDiffBump.apply]
  congr 1
  · dsimp [ballCutoffBump]
    field_simp
  · dsimp [ballCutoffBump]
    simp only [sub_zero]
    rw [← smul_assoc]
    congr 1
    field_simp
    simp only [smul_eq_mul, one_div]
    calc
      2 = (R * R⁻¹) * 2 := by simp [ne_of_gt hR]
      _ = R * (2 * R⁻¹) := by ring

theorem ballCutoff_one (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {x : Space d} (hx : x ∈ Metric.closedBall x₀ (R / 2)) :
    ballCutoff x₀ R hR x = 1 := by
  exact (ballCutoffBump x₀ R hR).one_of_mem_closedBall hx

theorem ballCutoff_mem_Icc (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (x : Space d) : ballCutoff x₀ R hR x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨(ballCutoffBump x₀ R hR).nonneg,
    (ballCutoffBump x₀ R hR).le_one⟩

theorem ballCutoff_support (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    Function.support (ballCutoff x₀ R hR) = Metric.ball x₀ (3 * R / 4) := by
  exact (ballCutoffBump x₀ R hR).support_eq

theorem ballCutoff_contDiff (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (ballCutoff x₀ R hR) := by
  simpa only [ballCutoff] using
    ((ballCutoffBump x₀ R hR).contDiff (n := ⊤))

theorem ballCutoff_hasCompactSupport (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (ballCutoff x₀ R hR) := by
  exact (ballCutoffBump x₀ R hR).hasCompactSupport

/-- The Lipschitz constant is fixed at unit scale and grows like the reciprocal radius. -/
theorem ballCutoff_lipschitz_scale :
    ∃ C : NNReal, ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R),
      LipschitzWith (C * ‖R⁻¹‖₊) (ballCutoff x₀ R hR) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (ballCutoff_hasCompactSupport (0 : Space d) 1 zero_lt_one)
    (ballCutoff_contDiff (0 : Space d) 1 zero_lt_one) (by simp)
  refine ⟨C, ?_⟩
  intro x₀ R hR
  have hscale : LipschitzWith ‖R⁻¹‖₊
      (fun x : Space d => R⁻¹ • (x - x₀)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa only [dist_sub_right, coe_nnNorm] using
      dist_smul_le (R⁻¹) (x - x₀) (y - x₀)
  have heq : ballCutoff x₀ R hR =
      (ballCutoff (0 : Space d) 1 zero_lt_one ∘
        fun x : Space d => R⁻¹ • (x - x₀)) := by
    funext x
    exact ballCutoff_scale x₀ R hR x
  rw [heq]
  exact hC.comp hscale

/-- The cutoff increment has both its Lipschitz bound and the global range bound.
The minimum is what makes the product error integrable at both distance scales. -/
theorem ballCutoff_increment_le :
    ∃ C : NNReal, ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (x y : Space d),
      |ballCutoff x₀ R hR x - ballCutoff x₀ R hR y| ≤
        min ((C : ℝ) * ‖R⁻¹‖ * dist x y) 1 := by
  obtain ⟨C, hC⟩ := ballCutoff_lipschitz_scale (d := d)
  refine ⟨C, ?_⟩
  intro x₀ R hR x y
  apply le_min
  · simpa only [Real.dist_eq, NNReal.coe_mul, coe_nnNorm] using
      (hC x₀ R hR).dist_le_mul x y
  · have hx := ballCutoff_mem_Icc x₀ R hR x
    have hy := ballCutoff_mem_Icc x₀ R hR y
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    rw [abs_le]
    constructor <;> linarith

/-- The constructed smooth cutoff itself has finite global Gagliardo energy. -/
theorem ballCutoff_memHs (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    MemHs s (ballCutoff x₀ R hR) :=
  memHs_of_contDiff_compact hd hs0 hs1 _
    (ballCutoff_contDiff x₀ R hR) (ballCutoff_hasCompactSupport x₀ R hR)

/-- The cutoff lies in the zero-exterior graph space on the larger ball. -/
def ballCutoff_HsZero (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    HsZero d s (Metric.ball x₀ (2 * R)) :=
  HsZero.ofMemHs_support s _ Metric.isOpen_ball.measurableSet _
    (ballCutoff_memHs hd s hs0 hs1 x₀ R hR) (by
      rw [ballCutoff_support]
      intro x hx
      change dist x x₀ < 2 * R
      have h : dist x x₀ < 3 * R / 4 := hx
      linarith)

/-- Exact polarization identity behind cutoff energy testing. -/
theorem cutoff_two_point_identity (a b ηx ηy : ℝ) :
    (a - b) * (ηx ^ 2 * a - ηy ^ 2 * b) =
      (ηx * a - ηy * b) ^ 2 - a * b * (ηx - ηy) ^ 2 := by
  ring

/-- Squared product difference controlled by the input difference and cutoff increment. -/
theorem cutoff_product_sq_le (a b ηx ηy M L : ℝ)
    (hM : |ηx| ≤ M) (hL : |ηx - ηy| ≤ L) :
    (ηx * a - ηy * b) ^ 2 ≤
      2 * M ^ 2 * (a - b) ^ 2 + 2 * L ^ 2 * b ^ 2 := by
  have hη : ηx ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg ηx) ((abs_nonneg ηx).trans hM)).2 hM
  have hδ : (ηx - ηy) ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (ηx - ηy))
        ((abs_nonneg (ηx - ηy)).trans hL)).2 hL
  have h₁ : ηx ^ 2 * (a - b) ^ 2 ≤ M ^ 2 * (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right hη (sq_nonneg _)
  have h₂ : (ηx - ηy) ^ 2 * b ^ 2 ≤ L ^ 2 * b ^ 2 :=
    mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  nlinarith [sq_nonneg (ηx * (a - b) - (ηx - ηy) * b)]

/-- Scale-correct two-point product estimate for the constructed smooth cutoff. -/
theorem ballCutoff_product_sq_le :
    ∃ C : NNReal, ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ) (x y : Space d),
      (ballCutoff x₀ R hR x * v x - ballCutoff x₀ R hR y * v y) ^ 2 ≤
        2 * (v x - v y) ^ 2 +
          2 * ((C : ℝ) * ‖R⁻¹‖ * dist x y) ^ 2 * (v y) ^ 2 := by
  obtain ⟨C, hC⟩ := ballCutoff_lipschitz_scale (d := d)
  refine ⟨C, ?_⟩
  intro x₀ R hR v x y
  have hb : |ballCutoff x₀ R hR x| ≤ 1 := by
    have h := ballCutoff_mem_Icc x₀ R hR x
    rw [abs_of_nonneg h.1]
    exact h.2
  have hl : |ballCutoff x₀ R hR x - ballCutoff x₀ R hR y| ≤
      ((C : ℝ) * ‖R⁻¹‖) * dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_mul, coe_nnNorm] using
      (hC x₀ R hR).dist_le_mul x y
  simpa only [one_pow, mul_one] using
    cutoff_product_sq_le (v x) (v y) (ballCutoff x₀ R hR x)
      (ballCutoff x₀ R hR y) 1 _ hb hl

/-- The product estimate with the integrable near/far cutoff increment. -/
theorem ballCutoff_product_sq_le_min :
    ∃ C : NNReal, ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ) (x y : Space d),
      (ballCutoff x₀ R hR x * v x - ballCutoff x₀ R hR y * v y) ^ 2 ≤
        2 * (v x - v y) ^ 2 +
          2 * (min ((C : ℝ) * ‖R⁻¹‖ * dist x y) 1) ^ 2 * (v y) ^ 2 := by
  obtain ⟨C, hC⟩ := ballCutoff_increment_le (d := d)
  refine ⟨C, ?_⟩
  intro x₀ R hR v x y
  have hb : |ballCutoff x₀ R hR x| ≤ 1 := by
    have h := ballCutoff_mem_Icc x₀ R hR x
    rw [abs_of_nonneg h.1]
    exact h.2
  simpa only [one_pow, mul_one] using
    cutoff_product_sq_le (v x) (v y) (ballCutoff x₀ R hR x)
      (ballCutoff x₀ R hR y) 1 _ hb (hC x₀ R hR x y)

/-- The near/far radial kernel for a cutoff at radius `R`. -/
def cutoffEnergyRadialMajorant (s R : ℝ) (z : Space d) : ℝ :=
  (Metric.ball (0 : Space d) R).indicator
      (fun z => ‖R⁻¹‖ ^ 2 * ‖z‖ ^ (2 - (d : ℝ) - 2 * s)) z +
    (Metric.ball (0 : Space d) R)ᶜ.indicator
      (fun z => ‖z‖ ^ (-(d : ℝ) - 2 * s)) z

theorem cutoffEnergyRadialMajorant_nonneg (s R : ℝ) (z : Space d) :
    0 ≤ cutoffEnergyRadialMajorant s R z := by
  unfold cutoffEnergyRadialMajorant
  by_cases hz : z ∈ Metric.ball (0 : Space d) R
  · simp only [Set.indicator_of_mem hz,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz), add_zero]
    exact mul_nonneg (sq_nonneg ‖R⁻¹‖)
      (Real.rpow_nonneg (norm_nonneg z) _)
  · simp [hz, Real.rpow_nonneg (norm_nonneg z)]

/-- The squared cutoff increment over the fractional kernel is bounded by the
scaled integrable radial profile. -/
theorem ballCutoff_increment_sq_div_le_majorant :
    ∃ C : NNReal, ∀ (s : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (x y : Space d),
      (ballCutoff x₀ R hR x - ballCutoff x₀ R hR y) ^ 2 /
          ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        ((C : ℝ) ^ 2 + 1) * cutoffEnergyRadialMajorant s R (x - y) := by
  obtain ⟨C, hC⟩ := ballCutoff_increment_le (d := d)
  refine ⟨C, ?_⟩
  intro s x₀ R hR x y
  let r := ‖x - y‖
  let q := (d : ℝ) + 2 * s
  by_cases hr : r = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr)
    subst y
    have hzero :
        (ballCutoff x₀ R hR x - ballCutoff x₀ R hR x) ^ 2 /
            ‖x - x‖ ^ ((d : ℝ) + 2 * s) = 0 := by simp
    rw [hzero]
    simpa only [sub_self] using
      mul_nonneg (by positivity : 0 ≤ (C : ℝ) ^ 2 + 1)
        (cutoffEnergyRadialMajorant_nonneg s R 0)
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hqpos : 0 < r ^ q := Real.rpow_pos_of_pos hrpos _
  have hδ := hC x₀ R hR x y
  have hnearBound :
      (ballCutoff x₀ R hR x - ballCutoff x₀ R hR y) ^ 2 ≤
        ((C : ℝ) * ‖R⁻¹‖ * r) ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [dist_eq_norm] using le_trans hδ (min_le_left _ _)
  have hfarBound :
      (ballCutoff x₀ R hR x - ballCutoff x₀ R hR y) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (le_trans hδ (min_le_right _ _)) 2
  change _ / r ^ q ≤ _
  by_cases hnear : r < R
  · have hmem : x - y ∈ Metric.ball (0 : Space d) R := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [cutoffEnergyRadialMajorant, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), add_zero]
    rw [show 2 - (d : ℝ) - 2 * s = 2 - q by simp [q]; ring,
      Real.rpow_sub hrpos]
    calc
      _ ≤ ((C : ℝ) * ‖R⁻¹‖ * r) ^ 2 / r ^ q :=
        div_le_div_of_nonneg_right hnearBound hqpos.le
      _ = (C : ℝ) ^ 2 * (‖R⁻¹‖ ^ 2 * (r ^ 2 / r ^ q)) := by ring
      _ ≤ ((C : ℝ) ^ 2 + 1) * (‖R⁻¹‖ ^ 2 * (r ^ 2 / r ^ q)) := by
        gcongr
        norm_num
    simp
  · have hnot : x - y ∉ Metric.ball (0 : Space d) R := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [cutoffEnergyRadialMajorant, Set.indicator_of_notMem hnot,
      Set.indicator_of_mem (Set.mem_compl hnot), zero_add]
    rw [show -(d : ℝ) - 2 * s = -q by simp [q]; ring,
      Real.rpow_neg hrpos.le]
    calc
      _ ≤ 1 / r ^ q := div_le_div_of_nonneg_right hfarBound hqpos.le
      _ = (r ^ q)⁻¹ := by ring
      _ ≤ ((C : ℝ) ^ 2 + 1) * (r ^ q)⁻¹ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ (C : ℝ) ^ 2 + 1 by nlinarith [sq_nonneg (C : ℝ)])
            (inv_nonneg.mpr hqpos.le)

/-- The product Gagliardo square has an input-energy term and an integrable
cutoff-error term. -/
theorem ballCutoff_gagliardo_sq_le_majorant :
    ∃ C : NNReal, ∀ (s : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ) (x y : Space d),
      (gagliardoDifference s (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
        2 * (gagliardoDifference s v (x, y)) ^ 2 +
          2 * ((C : ℝ) ^ 2 + 1) * (v y) ^ 2 *
            cutoffEnergyRadialMajorant s R (x - y) := by
  obtain ⟨C, hC⟩ := ballCutoff_increment_sq_div_le_majorant (d := d)
  refine ⟨C, ?_⟩
  intro s x₀ R hR v x y
  let ηx := ballCutoff x₀ R hR x
  let ηy := ballCutoff x₀ R hR y
  let t := ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have ht : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
  have hb : |ηx| ≤ 1 := by
    have h := ballCutoff_mem_Icc x₀ R hR x
    rw [abs_of_nonneg h.1]
    exact h.2
  have hprod : (ηx * v x - ηy * v y) ^ 2 ≤
      2 * (v x - v y) ^ 2 + 2 * (ηx - ηy) ^ 2 * (v y) ^ 2 := by
    simpa only [one_pow, mul_one, sq_abs] using
      cutoff_product_sq_le (v x) (v y) ηx ηy 1 |ηx - ηy| hb le_rfl
  rw [gagliardoDifference_sq, gagliardoDifference_sq]
  change (ηx * v x - ηy * v y) ^ 2 / t ≤
    2 * ((v x - v y) ^ 2 / t) +
      2 * ((C : ℝ) ^ 2 + 1) * (v y) ^ 2 *
        cutoffEnergyRadialMajorant s R (x - y)
  calc
    _ ≤ (2 * (v x - v y) ^ 2 + 2 * (ηx - ηy) ^ 2 * (v y) ^ 2) / t :=
      div_le_div_of_nonneg_right hprod ht
    _ = 2 * ((v x - v y) ^ 2 / t) +
        2 * (v y) ^ 2 * ((ηx - ηy) ^ 2 / t) := by ring
    _ ≤ 2 * ((v x - v y) ^ 2 / t) +
        2 * ((C : ℝ) ^ 2 + 1) * (v y) ^ 2 *
          cutoffEnergyRadialMajorant s R (x - y) := by
      have hk := hC s x₀ R hR x y
      dsimp [ηx, ηy, t] at *
      nlinarith [mul_nonneg (show 0 ≤ 2 * (v y) ^ 2 by positivity)
        (sub_nonneg.mpr hk)]

/-- Both singular and exterior parts of the scaled cutoff kernel are integrable. -/
theorem integrable_cutoffEnergyRadialMajorant (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (hR : 0 < R) :
    MeasureTheory.Integrable (cutoffEnergyRadialMajorant (d := d) s R)
      MeasureTheory.volume := by
  open MeasureTheory in
  have hnear := integrableOn_norm_rpow_ball hd
    (a := 2 - (d : ℝ) - 2 * s) (by linarith) (0 : Space d) hR
  open MeasureTheory in
  have hfar := integrableOn_norm_rpow_compl_ball hd
    (a := -(d : ℝ) - 2 * s) (by linarith) (0 : Space d) hR
  open MeasureTheory in
  unfold cutoffEnergyRadialMajorant
  convert ((hnear.integrable_indicator Metric.isOpen_ball.measurableSet).const_mul
    (‖R⁻¹‖ ^ 2)).add
      (hfar.integrable_indicator Metric.isOpen_ball.measurableSet.compl) using 1;
    funext z; by_cases hz : z ∈ Metric.ball (0 : Space d) R <;>
      simp [hz]

/-- The radial cutoff error is integrable against the square of any global L² input. -/
theorem integrable_sq_mul_cutoffEnergyRadialMajorant (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (hR : 0 < R) {v : Space d → ℝ}
    (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (fun z : Space d × Space d =>
      (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2))
        MeasureTheory.volume := by
  open MeasureTheory in
  have hsq : Integrable (fun y : Space d => (v y) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  open MeasureTheory in
  have hprod := hsq.mul_prod
    (integrable_cutoffEnergyRadialMajorant hd hs0 hs1 hR)
  open MeasureTheory in
  have hshear := (measurePreserving_prod_sub_swap
    (volume : Measure (Space d)) (volume : Measure (Space d))).integrable_comp_of_integrable
      hprod
  rw [← space_pair_volume_eq_prod] at hshear
  convert hshear using 1
  rfl

/-- The cutoff-error kernel only needs L² data on the larger ball when the
input is first restricted there. -/
theorem integrable_sq_mul_cutoffEnergyRadialMajorant_of_ball (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) {v : Space d → ℝ}
    (hv : MeasureTheory.MemLp v 2
      ((MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict
        (Metric.ball x₀ (2 * R)))) :
    MeasureTheory.Integrable (fun z : Space d × Space d =>
      ((Metric.ball x₀ (2 * R)).indicator v z.2) ^ 2 *
        cutoffEnergyRadialMajorant s R (z.1 - z.2))
          MeasureTheory.volume := by
  have hglob : MeasureTheory.MemLp
      ((Metric.ball x₀ (2 * R)).indicator v) 2 MeasureTheory.volume :=
    (MeasureTheory.memLp_indicator_iff_restrict
      Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hv
  exact integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hglob

private theorem aemeasurable_gagliardoDifference_of_ae
    (s : ℝ) {v : Space d → ℝ}
    (hv : AEMeasurable v MeasureTheory.volume) :
    AEMeasurable (gagliardoDifference s v)
      (MeasureTheory.volume : MeasureTheory.Measure (Space d × Space d)) := by
  let v' := hv.mk v
  have heq : gagliardoDifference s v =ᵐ[
      (MeasureTheory.volume : MeasureTheory.Measure (Space d × Space d))]
      gagliardoDifference s v' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    change (v z.1 - v z.2) / _ = (v' z.1 - v' z.2) / _
    rw [hz.1, hz.2]
  exact ((measurable_gagliardoDifference s hv.measurable_mk).aemeasurable).congr heq.symm

/-- Multiplication by the cutoff preserves the global L² part of Hˢ. -/
theorem ballCutoff_mul_memLp (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ} (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
    MeasureTheory.MemLp (fun x => ballCutoff x₀ R hR x * v x)
      2 MeasureTheory.volume := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x => ballCutoff x₀ R hR x * v x) MeasureTheory.volume :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  apply MeasureTheory.MemLp.of_le_mul (c := 1) hv hmeas
  filter_upwards [] with x
  have hb := ballCutoff_mem_Icc x₀ R hR x
  simpa only [Real.norm_eq_abs, abs_mul, one_mul, abs_of_nonneg hb.1] using
    mul_le_of_le_one_left (abs_nonneg (v x)) hb.2

theorem ballCutoff_mul_support (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) :
    Function.support (fun x => ballCutoff x₀ R hR x * v x) ⊆
      Metric.ball x₀ (3 * R / 4) := by
  rw [← ballCutoff_support x₀ R hR]
  intro x hx
  exact fun hz => hx (by simp [hz])

/-- The cutoff globalizes the L² part from the larger ball alone. -/
theorem ballCutoff_mul_memLp_of_ball (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ}
    (hv : MeasureTheory.MemLp v 2
      ((MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict
        (Metric.ball x₀ (2 * R)))) :
    MeasureTheory.MemLp (fun x => ballCutoff x₀ R hR x * v x)
      2 MeasureTheory.volume := by
  let D : Set (Space d) := Metric.ball x₀ (2 * R)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x => ballCutoff x₀ R hR x * v x)
        ((MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict D) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  have hlocal : MeasureTheory.MemLp (fun x => ballCutoff x₀ R hR x * v x)
      2 ((MeasureTheory.volume : MeasureTheory.Measure (Space d)).restrict D) := by
    apply MeasureTheory.MemLp.of_le_mul (c := 1) hv hmeas
    filter_upwards [] with x
    have hb := ballCutoff_mem_Icc x₀ R hR x
    simpa only [Real.norm_eq_abs, abs_mul, one_mul, abs_of_nonneg hb.1] using
      mul_le_of_le_one_left (abs_nonneg (v x)) hb.2
  have hsupp : Function.support (fun x => ballCutoff x₀ R hR x * v x) ⊆ D := by
    intro x hx
    have hx' := ballCutoff_mul_support x₀ R hR v hx
    change dist x x₀ < 2 * R
    have h : dist x x₀ < 3 * R / 4 := hx'
    linarith
  have hglobal := (MeasureTheory.memLp_indicator_iff_restrict
    Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hlocal
  have heq : D.indicator (fun x => ballCutoff x₀ R hR x * v x) =
      (fun x => ballCutoff x₀ R hR x * v x) := Set.indicator_eq_self.mpr hsupp
  rw [heq] at hglobal
  exact hglobal

/-- Multiplication by the smooth ball cutoff preserves concrete global Hˢ. -/
theorem MemHs.mul_cutoff (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ} (hv : MemHs s v) :
    MemHs s (fun x => ballCutoff x₀ R hR x * v x) := by
  open MeasureTheory in
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  open MeasureTheory in
  have hwLp : MemLp w 2 volume := ballCutoff_mul_memLp x₀ R hR hv.1
  open MeasureTheory in
  have hvG : MemLp (gagliardoDifference s v) 2
      (volume : Measure (Space d × Space d)) :=
    (memHs_iff_memLp_gagliardo s v).1 hv |>.2
  open MeasureTheory in
  have hvGsq : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hvG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  obtain ⟨C, hC⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  open MeasureTheory in
  have herr := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hv.1
  open MeasureTheory in
  have hsum : Integrable (fun z : Space d × Space d =>
      2 * (gagliardoDifference s v z) ^ 2 +
        2 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
          cutoffEnergyRadialMajorant s R (z.1 - z.2)) volume := by
    convert (hvGsq.const_mul 2).add
      (herr.const_mul (2 * ((C : ℝ) ^ 2 + 1))) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  open MeasureTheory in
  have hwGsq : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    apply Integrable.mono' hsum
      ((aemeasurable_gagliardoDifference_of_ae s
        hwLp.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hC s x₀ R hR v z.1 z.2
  apply (memHs_iff_memLp_gagliardo s w).2
  refine ⟨hwLp, ?_⟩
  exact (memLp_two_iff_integrable_sq
    (aemeasurable_gagliardoDifference_of_ae s
      hwLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).2 hwGsq

/-- On a regional ball the squared fractional difference is integrable under
the concrete local energy hypothesis. -/
theorem integrableOn_ball_gagliardo_sq {s : ℝ} {x₀ : Space d} {R : ℝ}
    (_hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) v) :
    MeasureTheory.IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2)
      (Metric.ball x₀ R ×ˢ Metric.ball x₀ R) MeasureTheory.volume := by
  open MeasureTheory in
  let B : Set (Space d) := Metric.ball x₀ R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hpair : (volume : Measure (Space d × Space d)).restrict (B ×ˢ B) =
      (volume.restrict B).prod (volume.restrict B) :=
    space_pair_restrict_eq_prod B B
  have hmeas : AEStronglyMeasurable
      (fun z : Space d × Space d => (gagliardoDifference s v z) ^ 2)
      ((volume : Measure (Space d × Space d)).restrict (B ×ˢ B)) := by
    rw [hpair]
    have hv' : AEMeasurable v (volume.restrict B) := hv.1
    have hl : AEMeasurable (fun z : Space d × Space d => v z.1)
        ((volume.restrict B).prod (volume.restrict B)) := hv'.comp_fst
    have hr : AEMeasurable (fun z : Space d × Space d => v z.2)
        ((volume.restrict B).prod (volume.restrict B)) := hv'.comp_snd
    have hden : Measurable (fun z : Space d × Space d =>
        ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) := by fun_prop
    change AEStronglyMeasurable
      (fun z : Space d × Space d =>
        (((v z.1 - v z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s))) ^ 2) _
    exact (((hl.sub hr).div hden.aemeasurable).pow_const 2).aestronglyMeasurable
  have henergy : (∫⁻ z in B ×ˢ B,
      ENNReal.ofReal ((gagliardoDifference s v z) ^ 2)) < ∞ := by
    have hset : energyInteraction B B = B ×ˢ B := by
      ext z
      constructor
      · exact fun hz => hz.1
      · intro hz
        exact ⟨hz, fun hc => hc.1 hz.1⟩
    have hG (z : Space d × Space d) :
        ENNReal.ofReal ((gagliardoDifference s v z) ^ 2) =
          fractionalEnergyIntegrand s v z := by
      rw [fractionalEnergyIntegrand_eq_gagliardo,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    calc
      _ = ∫⁻ z in energyInteraction B B, fractionalEnergyIntegrand s v z := by
        rw [hset]
        exact lintegral_congr fun z => hG z
      _ = fractionalEnergy s B B v := rfl
      _ < ∞ := hv.2.2
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun z => sq_nonneg (gagliardoDifference s v z))).2 henergy⟩

/-- The cutoff kernel is the exterior fractional kernel beyond its radius. -/
theorem cutoffEnergyRadialMajorant_far (s : ℝ) {R : ℝ} (_hR : 0 < R)
    {z : Space d} (hz : R ≤ ‖z‖) :
    cutoffEnergyRadialMajorant s R z = ‖z‖ ^ (-(d : ℝ) - 2 * s) := by
  have hnot : z ∉ Metric.ball (0 : Space d) R := by
    simpa [Metric.mem_ball] using hz.not_gt
  simp [cutoffEnergyRadialMajorant, hnot]

/-- A point in the support of the cutoff is separated from the complement
of the larger ball by more than one cutoff radius. -/
theorem ballCutoff_support_buffer (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    {x y : Space d} (hx : x ∉ Metric.ball x₀ (2 * R))
    (hy : y ∈ Metric.ball x₀ (3 * R / 4)) : R ≤ ‖x - y‖ := by
  have hx' : 2 * R ≤ dist x x₀ := le_of_not_gt hx
  have hy' : dist y x₀ < 3 * R / 4 := hy
  have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
  simp only [dist_eq_norm] at hx' hy' htri
  linarith

theorem cutoffEnergyRadialMajorant_neg (s R : ℝ) (z : Space d) :
    cutoffEnergyRadialMajorant s R (-z) = cutoffEnergyRadialMajorant s R z := by
  have hb : (-z ∈ Metric.ball (0 : Space d) R) ↔
      z ∈ Metric.ball (0 : Space d) R := by simp [Metric.mem_ball]
  by_cases hz : z ∈ Metric.ball (0 : Space d) R
  · simp [cutoffEnergyRadialMajorant, hz, hb.mpr hz]
  · simp [cutoffEnergyRadialMajorant, hz, (not_congr hb).mpr hz]

/-- Crossing pairs see only the far kernel because the cutoff vanishes in
an open neighborhood of the boundary of the larger ball. -/
theorem ballCutoff_gagliardo_sq_cross_le (s : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (v : Space d → ℝ) (x y : Space d)
    (hcross : (x, y) ∉ Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R)) :
    (gagliardoDifference s (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
      (ballCutoff x₀ R hR x * v x) ^ 2 *
        cutoffEnergyRadialMajorant s R (x - y) +
      (ballCutoff x₀ R hR y * v y) ^ 2 *
        cutoffEnergyRadialMajorant s R (x - y) := by
  let w : Space d → ℝ := fun z => ballCutoff x₀ R hR z * v z
  have hzero {z : Space d} (hz : z ∉ Metric.ball x₀ (2 * R)) : w z = 0 := by
    have hzS : z ∉ Metric.ball x₀ (3 * R / 4) := by
      intro h
      have h' : dist z x₀ < 3 * R / 4 := h
      have hz' : dist z x₀ < 2 * R := by linarith
      exact hz hz'
    have hη : ballCutoff x₀ R hR z = 0 := by
      by_contra hn
      exact hzS (by rw [← ballCutoff_support x₀ R hR]; exact hn)
    simp [w, hη]
  have hkernel {a b : Space d} (hab : R ≤ ‖a - b‖) :
      1 / ‖a - b‖ ^ ((d : ℝ) + 2 * s) =
        cutoffEnergyRadialMajorant s R (a - b) := by
    rw [cutoffEnergyRadialMajorant_far s hR hab]
    have hp : 0 < ‖a - b‖ := lt_of_lt_of_le hR hab
    rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
      Real.rpow_neg hp.le]
    ring
  have hK : 0 ≤ cutoffEnergyRadialMajorant s R (x - y) :=
    cutoffEnergyRadialMajorant_nonneg s R _
  have hcase (a b : Space d)
      (ha : a ∉ Metric.ball x₀ (2 * R))
      (hwb : w b = 0 ∨ b ∈ Metric.ball x₀ (3 * R / 4)) :
      (gagliardoDifference s w (a, b)) ^ 2 ≤
        (w a) ^ 2 * cutoffEnergyRadialMajorant s R (a - b) +
        (w b) ^ 2 * cutoffEnergyRadialMajorant s R (a - b) := by
    have hwa := hzero ha
    rcases hwb with hwb | hb
    · simp [gagliardoDifference, hwa, hwb]
    · have hdist := ballCutoff_support_buffer x₀ hR ha hb
      rw [gagliardoDifference_sq, hwa, zero_sub, neg_sq,
        div_eq_mul_one_div, hkernel hdist]
      nlinarith [mul_nonneg (sq_nonneg (w a))
        (cutoffEnergyRadialMajorant_nonneg s R (a - b))]
  have hsupport (z : Space d) :
      w z = 0 ∨ z ∈ Metric.ball x₀ (3 * R / 4) := by
    by_cases hz : w z = 0
    · exact Or.inl hz
    · exact Or.inr (ballCutoff_mul_support x₀ R hR v hz)
  by_cases hx : x ∈ Metric.ball x₀ (2 * R)
  · have hy : y ∉ Metric.ball x₀ (2 * R) := by
      intro hy
      exact hcross ⟨hx, hy⟩
    have h := hcase y x hy (hsupport x)
    simpa only [w, gagliardoDifference_sq, sub_sq_comm,
      show y - x = -(x - y) by abel, norm_neg,
      cutoffEnergyRadialMajorant_neg, add_comm] using h
  · exact hcase x y hx (hsupport y)

/-- The cutoff-error convolution is integrable with the L² factor in the first coordinate. -/
theorem integrable_sq_mul_cutoffEnergyRadialMajorant_fst (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (hR : 0 < R) {v : Space d → ℝ}
    (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (fun z : Space d × Space d =>
      (v z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2))
      MeasureTheory.volume := by
  open MeasureTheory in
  have h := (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hv)
  rw [space_pair_volume_eq_prod] at h ⊢
  have h' := h.swap
  convert h' using 1
  funext z
  simp only [Function.comp_apply, Prod.swap]
  rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
    cutoffEnergyRadialMajorant_neg]

/-- The near/far cutoff kernel has exactly the fractional scaling `R⁻²ˢ`. -/
theorem integral_cutoffEnergyRadialMajorant (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (hR : 0 < R) :
    (∫ z : Space d, cutoffEnergyRadialMajorant s R z) =
      ((d : ℝ) * (volume : Measure (Space d)).real
          (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * R ^ (-2 * s) := by
  let a : ℝ := 2 - (d : ℝ) - 2 * s
  let b : ℝ := -(d : ℝ) - 2 * s
  have ha : -(d : ℝ) < a := by dsimp [a]; linarith
  have hb : b < -(d : ℝ) := by dsimp [b]; linarith
  have hnear := integrableOn_norm_rpow_ball hd ha (0 : Space d) hR
  have hfar := integrableOn_norm_rpow_compl_ball hd hb (0 : Space d) hR
  have hnear' : IntegrableOn (fun z : Space d => ‖z‖ ^ a)
      (Metric.ball (0 : Space d) R) volume := by simpa only [sub_zero] using hnear
  have hfar' : IntegrableOn (fun z : Space d => ‖z‖ ^ b)
      (Metric.ball (0 : Space d) R)ᶜ volume := by simpa only [sub_zero] using hfar
  have hI : (∫ z : Space d, cutoffEnergyRadialMajorant s R z) =
      ‖R⁻¹‖ ^ 2 * (∫ z : Space d in Metric.ball 0 R, ‖z‖ ^ a) +
        (∫ z : Space d in (Metric.ball 0 R)ᶜ, ‖z‖ ^ b) := by
    change (∫ z : Space d,
      (Metric.ball (0 : Space d) R).indicator
        (fun z => ‖R⁻¹‖ ^ 2 * ‖z‖ ^ a) z +
      (Metric.ball (0 : Space d) R)ᶜ.indicator (fun z => ‖z‖ ^ b) z) = _
    simp_rw [Set.indicator_const_mul]
    rw [integral_add
      ((hnear'.integrable_indicator Metric.isOpen_ball.measurableSet).const_mul _)
      (hfar'.integrable_indicator Metric.isOpen_ball.measurableSet.compl)]
    rw [integral_const_mul,
      integral_indicator Metric.isOpen_ball.measurableSet,
      integral_indicator Metric.isOpen_ball.measurableSet.compl]
  have hnearEq : (∫ z : Space d in Metric.ball 0 R, ‖z‖ ^ a) =
      (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
        (R ^ ((d : ℝ) + a) / ((d : ℝ) + a)) := by
    simpa only [sub_zero] using integral_norm_rpow_ball hd ha (0 : Space d) hR
  have hfarEq : (∫ z : Space d in (Metric.ball 0 R)ᶜ, ‖z‖ ^ b) =
      (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
        (R ^ ((d : ℝ) + b) / (-(d : ℝ) - b)) := by
    simpa only [sub_zero] using integral_norm_rpow_compl_ball hd hb (0 : Space d) hR
  rw [hI, hnearEq, hfarEq]
  have hnorm : ‖R⁻¹‖ ^ 2 = R ^ (-2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), Real.rpow_neg hR.le]
    norm_num
  rw [hnorm]
  have hrpow : R ^ (-2 : ℝ) * R ^ ((d : ℝ) + a) = R ^ (-2 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    dsimp [a]
    ring
  have hrpow' : R ^ ((d : ℝ) + b) = R ^ (-2 * s) := by
    congr 1
    dsimp [b]
    ring
  rw [hrpow']
  have hden : (d : ℝ) + a = 2 - 2 * s := by dsimp [a]; ring
  have hden' : -(d : ℝ) - b = 2 * s := by dsimp [b]; ring
  rw [hden, hden']
  have hrpow2 : R ^ (-2 : ℝ) * R ^ (2 - 2 * s) = R ^ (-2 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc
    _ = ((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1)) *
        ((R ^ (-2 : ℝ) * R ^ (2 - 2 * s)) / (2 - 2 * s) +
          R ^ (-2 * s) / (2 * s)) := by ring
    _ = _ := by rw [hrpow2]; ring

/-- The cutoff error factors into the spatial L² mass and its radial kernel. -/
theorem integral_sq_mul_cutoffEnergyRadialMajorant (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {R : ℝ} (hR : 0 < R) {v : Space d → ℝ}
    (hv : MemLp v 2 volume) :
    (∫ z : Space d × Space d,
      (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
      (∫ y : Space d, (v y) ^ 2) *
        (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
  have hsq : Integrable (fun y : Space d => (v y) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hK := integrable_cutoffEnergyRadialMajorant hd hs0 hs1 hR
  have hprod := hsq.mul_prod hK
  have hφ : Measurable (fun z : Space d × Space d => (z.2, z.1 - z.2)) := by
    fun_prop
  have hmp := measurePreserving_prod_sub_swap
    (volume : Measure (Space d)) (volume : Measure (Space d))
  have hprod' : AEStronglyMeasurable
      (fun z : Space d × Space d =>
        (v z.1) ^ 2 * cutoffEnergyRadialMajorant s R z.2)
      (Measure.map (fun z : Space d × Space d => (z.2, z.1 - z.2))
        ((volume : Measure (Space d)).prod volume)) := by
    rw [hmp.map_eq]
    exact hprod.aestronglyMeasurable
  have hmap := integral_map (μ := (volume : Measure (Space d)).prod volume)
    hφ.aemeasurable hprod'
  rw [hmp.map_eq] at hmap
  rw [space_pair_volume_eq_prod]
  calc
    (∫ z : Space d × Space d,
      (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
        ∂(volume : Measure (Space d)).prod volume) =
        ∫ z : Space d × Space d,
          (v z.1) ^ 2 * cutoffEnergyRadialMajorant s R z.2
            ∂(volume : Measure (Space d)).prod volume := hmap.symm
    _ = _ := by
      simpa only using (integral_prod_mul
        (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
        (fun y : Space d => (v y) ^ 2)
        (fun z : Space d => cutoffEnergyRadialMajorant s R z))

/-- Both orientations of the radial majorant give the same cutoff error mass. -/
theorem integral_sum_sq_mul_cutoffEnergyRadialMajorant_indicator (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {R : ℝ} (hR : 0 < R)
    {B : Set (Space d)} (hB : MeasurableSet B) {u : Space d → ℝ}
    (hu : MemLp (B.indicator u) 2 volume) :
    let v := B.indicator u
    (∫ z : Space d × Space d,
      (v z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2) +
        (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
      2 * (∫ y in B, (u y) ^ 2) * (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
  let v := B.indicator u
  let g : Space d × Space d → ℝ := fun z =>
    (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
  have hfst := integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hR hu
  have hsnd := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hu
  have hsndEq := integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hu
  have hmass : (∫ y : Space d, (v y) ^ 2) = ∫ y in B, (u y) ^ 2 := by
    rw [← integral_indicator hB]
    congr 1
    funext y
    by_cases hy : y ∈ B <;> simp [v, hy]
  have hswap := Measure.measurePreserving_swap
    (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
  have hswapInt := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding g
  rw [← space_pair_volume_eq_prod] at hswapInt
  have hfstEq :
      (∫ z : Space d × Space d,
        (v z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
        (∫ y : Space d, (v y) ^ 2) * (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
    calc
      _ = ∫ z : Space d × Space d, g z.swap := by
        congr 1
        funext z
        dsimp [g]
        rw [show z.2 - z.1 = -(z.1 - z.2) by abel, cutoffEnergyRadialMajorant_neg]
      _ = ∫ z : Space d × Space d, g z := hswapInt
      _ = _ := hsndEq
  change (∫ z : Space d × Space d, _) = _
  rw [integral_add hfst hsnd, hfstEq, hsndEq, hmass]
  ring

/-- The real Gagliardo integral is the finite concrete fractional energy. -/
theorem fractionalEnergy_toReal_eq_integral_gagliardo_sq (s : ℝ)
    (v : Space d → ℝ)
    (hv : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume) :
    (fractionalEnergy s Set.univ Set.univ v).toReal =
      ∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => sq_nonneg (gagliardoDifference s v z))
    hv.aestronglyMeasurable]
  congr 1
  change (∫⁻ z in energyInteraction (Set.univ : Set (Space d)) Set.univ,
    fractionalEnergyIntegrand s v z) = _
  have hset : energyInteraction (Set.univ : Set (Space d)) Set.univ = Set.univ := by
    ext z
    simp [energyInteraction]
  rw [hset]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro z
  rw [fractionalEnergyIntegrand_eq_gagliardo,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The real regional Gagliardo integral is the finite concrete regional energy. -/
theorem fractionalEnergy_ball_toReal_eq_integral_gagliardo_sq (s : ℝ)
    (x₀ : Space d) (R : ℝ) (v : Space d → ℝ)
    (hv : IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2)
      (Metric.ball x₀ R ×ˢ Metric.ball x₀ R) volume) :
    (fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) v).toReal =
      ∫ z : Space d × Space d in Metric.ball x₀ R ×ˢ Metric.ball x₀ R,
        (gagliardoDifference s v z) ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => sq_nonneg (gagliardoDifference s v z))
    hv.aestronglyMeasurable]
  congr 1
  change (∫⁻ z in energyInteraction (Metric.ball x₀ R) (Metric.ball x₀ R),
    fractionalEnergyIntegrand s v z) = _
  have hset : energyInteraction (Metric.ball x₀ R) (Metric.ball x₀ R) =
      Metric.ball x₀ R ×ˢ Metric.ball x₀ R := by
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      exact ⟨hz, fun hc => hc.1 hz.1⟩
  rw [hset]
  apply lintegral_congr
  intro z
  rw [fractionalEnergyIntegrand_eq_gagliardo,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The global product energy has a scale-correct L² error. All integrals
are finite under the concrete global Hˢ hypothesis. -/
theorem ballCutoff_energy_integral_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ), MemHs s v →
      (∫ z : Space d × Space d,
        (gagliardoDifference s (fun x => ballCutoff x₀ R hR x * v x) z) ^ 2) ≤
        2 * (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) +
          C * R ^ (-2 * s) * (∫ y : Space d, (v y) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    apply mul_pos
    · exact mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
    · apply add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith))
  refine ⟨2 * ((C₀ : ℝ) ^ 2 + 1) * A, by positivity, ?_⟩
  intro x₀ R hR v hv
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  have hw := hv.mul_cutoff hd hs0 hs1 x₀ R hR
  have hvG : MemLp (gagliardoDifference s v) 2
      (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hwG : MemLp (gagliardoDifference s w) 2
      (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hvI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hvG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hwG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have herr := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hv.1
  have hsum : Integrable (fun z : Space d × Space d =>
      2 * (gagliardoDifference s v z) ^ 2 +
        2 * ((C₀ : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
          cutoffEnergyRadialMajorant s R (z.1 - z.2)) volume := by
    convert (hvI.const_mul 2).add
      (herr.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1))) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  have hbound := integral_mono hwI hsum
    (fun z => hC₀ s x₀ R hR v z.1 z.2)
  have hsplit :
      (∫ z : Space d × Space d,
        2 * (gagliardoDifference s v z) ^ 2 +
          2 * ((C₀ : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
            cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
        2 * (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) +
          2 * ((C₀ : ℝ) ^ 2 + 1) *
            (∫ z : Space d × Space d,
              (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) := by
    calc
      _ = ∫ z : Space d × Space d,
          2 * (gagliardoDifference s v z) ^ 2 +
            2 * ((C₀ : ℝ) ^ 2 + 1) *
              ((v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) := by
            congr 1
            funext z
            ring
      _ = _ := by
        rw [integral_add (hvI.const_mul 2)
          (herr.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1))),
          integral_const_mul, integral_const_mul]
  rw [hsplit] at hbound
  have herrEq := integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hv.1
  rw [herrEq, integral_cutoffEnergyRadialMajorant hd hs0 hs1 hR] at hbound
  dsimp [A] at *
  convert hbound using 1; ring

/-- Multiplication by the cutoff only reads the input on the larger ball. -/
theorem ballCutoff_mul_indicator (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (x : Space d) :
    ballCutoff x₀ R hR x *
      (Metric.ball x₀ (2 * R)).indicator v x =
        ballCutoff x₀ R hR x * v x := by
  by_cases hx : x ∈ Metric.ball x₀ (2 * R)
  · simp [Set.indicator_of_mem hx]
  · have hxS : x ∉ Metric.ball x₀ (3 * R / 4) := by
      intro h
      have h' : dist x x₀ < 3 * R / 4 := h
      have h'' : dist x x₀ < 2 * R := by linarith
      exact hx h''
    have hη : ballCutoff x₀ R hR x = 0 := by
      by_contra hn
      exact hxS (by rw [← ballCutoff_support x₀ R hR]; exact hn)
    simp [hη]

theorem ballCutoff_mul_indicator_sq_le (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (x : Space d) :
    (ballCutoff x₀ R hR x * v x) ^ 2 ≤
      ((Metric.ball x₀ (2 * R)).indicator v x) ^ 2 := by
  rw [← ballCutoff_mul_indicator x₀ R hR v x]
  have hη := ballCutoff_mem_Icc x₀ R hR x
  nlinarith [sq_nonneg ((Metric.ball x₀ (2 * R)).indicator v x),
    mul_nonneg (sub_nonneg.mpr hη.2) (add_nonneg hη.1 (by positivity : 0 ≤ (1 : ℝ)))]

/-- One pointwise majorant works on both regional and crossing pairs. -/
theorem ballCutoff_regional_gagliardo_sq_le :
    ∃ C : NNReal, ∀ (s : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ) (x y : Space d),
      (gagliardoDifference s (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
        2 * ((Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R)).indicator
          (fun z : Space d × Space d => (gagliardoDifference s v z) ^ 2) (x, y)) +
        2 * ((C : ℝ) ^ 2 + 1) *
          (((Metric.ball x₀ (2 * R)).indicator v x) ^ 2 +
            ((Metric.ball x₀ (2 * R)).indicator v y) ^ 2) *
              cutoffEnergyRadialMajorant s R (x - y) := by
  obtain ⟨C, hC⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  refine ⟨C, ?_⟩
  intro s x₀ R hR v x y
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let K := cutoffEnergyRadialMajorant s R (x - y)
  have hK : 0 ≤ K := cutoffEnergyRadialMajorant_nonneg s R _
  by_cases hxy : (x, y) ∈ P
  · have hx : x ∈ B := hxy.1
    have hy : y ∈ B := hxy.2
    change (x, y) ∈ Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R) at hxy
    change x ∈ Metric.ball x₀ (2 * R) at hx
    change y ∈ Metric.ball x₀ (2 * R) at hy
    have h := hC s x₀ R hR v x y
    simp only [Set.indicator_of_mem hxy, Set.indicator_of_mem hx,
      Set.indicator_of_mem hy]
    nlinarith [mul_nonneg (sq_nonneg (v x)) hK,
      mul_nonneg (sq_nonneg (v y)) hK]
  · have h := ballCutoff_gagliardo_sq_cross_le s x₀ R hR v x y hxy
    change (x, y) ∉ Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R) at hxy
    have hx := ballCutoff_mul_indicator_sq_le x₀ R hR v x
    have hy := ballCutoff_mul_indicator_sq_le x₀ R hR v y
    simp only [Set.indicator_of_notMem hxy, mul_zero, zero_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hK,
      mul_nonneg (sub_nonneg.mpr hy) hK,
      mul_nonneg (sq_nonneg ((Metric.ball x₀ (2 * R)).indicator v x)) hK,
      mul_nonneg (sq_nonneg ((Metric.ball x₀ (2 * R)).indicator v y)) hK,
      sq_nonneg (C : ℝ)]

/-- The regional cutoff error is exactly the local L² mass times the
`R⁻²ˢ` radial factor. -/
theorem integral_local_cutoff_error (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ}
    (hv : MemLp v 2 (volume.restrict (Metric.ball x₀ (2 * R)))) :
    (∫ z : Space d × Space d,
      ((Metric.ball x₀ (2 * R)).indicator v z.2) ^ 2 *
        cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
      (∫ y : Space d in Metric.ball x₀ (2 * R), (v y) ^ 2) *
        (((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * R ^ (-2 * s)) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hvD : MemLp (B.indicator v) 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hv
  rw [integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hvD,
    integral_cutoffEnergyRadialMajorant hd hs0 hs1 hR]
  congr 1
  rw [← integral_indicator hB]
  congr 1
  funext y
  by_cases hy : y ∈ B <;> simp [Set.indicator, hy]

/-- The same local error occurs with the L² factor in the first coordinate. -/
theorem integral_local_cutoff_error_fst (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ}
    (hv : MemLp v 2 (volume.restrict (Metric.ball x₀ (2 * R)))) :
    (∫ z : Space d × Space d,
      ((Metric.ball x₀ (2 * R)).indicator v z.1) ^ 2 *
        cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
      (∫ y : Space d in Metric.ball x₀ (2 * R), (v y) ^ 2) *
        (((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * R ^ (-2 * s)) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  have hvD : MemLp (B.indicator v) 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hv
  let f : Space d × Space d → ℝ := fun z =>
    (B.indicator v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
  have hmp := Measure.measurePreserving_swap
    (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
  have hswap := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f
  rw [← space_pair_volume_eq_prod] at hswap
  have hEq : (∫ z : Space d × Space d,
      (B.indicator v z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
        ∫ z : Space d × Space d, f z := by
    calc
      _ = ∫ z : Space d × Space d, f z.swap := by
        congr 1
        funext z
        dsimp [f]
        rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
          cutoffEnergyRadialMajorant_neg]
      _ = _ := hswap
  rw [hEq]
  exact integral_local_cutoff_error hd hs0 hs1 x₀ R hR hv

/-- A finite regional energy on the larger ball globalizes after multiplication
by the smooth cutoff supported strictly inside it. -/
theorem MemLocalEnergy.mul_cutoff_memHs (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ}
    (hv : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) v) :
    MemHs s (fun x => ballCutoff x₀ R hR x * v x) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  have hP : MeasurableSet P := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  have hwLp : MemLp w 2 volume := ballCutoff_mul_memLp_of_ball x₀ R hR hv.2.1
  have hmeas : AEStronglyMeasurable
      (fun z : Space d × Space d => (gagliardoDifference s w z) ^ 2) volume :=
    ((aemeasurable_gagliardoDifference_of_ae s
      hwLp.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable
  obtain ⟨C, hC⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  have hlocV : IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) P volume :=
    integrableOn_ball_gagliardo_sq (R := 2 * R) (by positivity) hv
  have herr : Integrable (fun z : Space d × Space d =>
      (B.indicator v z.2) ^ 2 *
        cutoffEnergyRadialMajorant s R (z.1 - z.2)) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant_of_ball hd hs0 hs1 x₀ hR hv.2.1
  have hlocErr : IntegrableOn (fun z : Space d × Space d =>
      (v z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) P volume := by
    apply herr.integrableOn.congr_fun _ hP
    intro z hz
    simp only [P, Set.mem_prod] at hz
    simp [Set.indicator_of_mem hz.2]
  have hlocSum : IntegrableOn (fun z : Space d × Space d =>
      2 * (gagliardoDifference s v z) ^ 2 +
        2 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
          cutoffEnergyRadialMajorant s R (z.1 - z.2)) P volume := by
    change Integrable _ (volume.restrict P)
    convert (hlocV.const_mul 2).add
      (hlocErr.const_mul (2 * ((C : ℝ) ^ 2 + 1))) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  have hloc : IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) P volume := by
    apply Integrable.mono' hlocSum hmeas.restrict
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hC s x₀ R hR v z.1 z.2
  have hfarFst : Integrable (fun z : Space d × Space d =>
      (w z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hR hwLp
  have hfarSnd : Integrable (fun z : Space d × Space d =>
      (w z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hwLp
  have hcross : IntegrableOn (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) Pᶜ volume := by
    apply Integrable.mono' (hfarFst.add hfarSnd).integrableOn hmeas.restrict
    filter_upwards [ae_restrict_mem hP.compl] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ballCutoff_gagliardo_sq_cross_le s x₀ R hR v z.1 z.2 hz
  have hwGsq : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    have h := hloc.union hcross
    simpa only [Set.union_compl_self, integrableOn_univ] using h
  apply (memHs_iff_memLp_gagliardo s w).2
  refine ⟨hwLp, ?_⟩
  exact (memLp_two_iff_integrable_sq
    (aemeasurable_gagliardoDifference_of_ae s
      hwLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).2 hwGsq

/-- Regional energy on the larger ball controls the full energy of the
localized function, with only the local L² mass in the scale-correct error. -/
theorem ballCutoff_regional_energy_integral_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ),
      MemLocalEnergy s (Metric.ball x₀ (2 * R))
        (Metric.ball x₀ (2 * R)) v →
      (∫ z : Space d × Space d,
        (gagliardoDifference s (fun x => ballCutoff x₀ R hR x * v x) z) ^ 2) ≤
        2 * (∫ z : Space d × Space d in
          Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R),
          (gagliardoDifference s v z) ^ 2) +
          C * R ^ (-2 * s) *
            (∫ y : Space d in Metric.ball x₀ (2 * R), (v y) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := ballCutoff_regional_gagliardo_sq_le (d := d)
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  refine ⟨4 * ((C₀ : ℝ) ^ 2 + 1) * A, by positivity, ?_⟩
  intro x₀ R hR v hv
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let u : Space d → ℝ := B.indicator v
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  let K : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s R (z.1 - z.2)
  let F : Space d × Space d → ℝ := fun z => (gagliardoDifference s v z) ^ 2
  have hP : MeasurableSet P := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  have huLp : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hv.2.1
  have hw := hv.mul_cutoff_memHs hd hs0 hs1 x₀ R hR
  have hwG : MemLp (gagliardoDifference s w) 2
      (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hwG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hloc : IntegrableOn F P volume :=
    integrableOn_ball_gagliardo_sq (R := 2 * R) (by positivity) hv
  have hreg : Integrable (P.indicator F) volume :=
    hloc.integrable_indicator hP
  have hfst : Integrable (fun z : Space d × Space d =>
      (u z.1) ^ 2 * K z) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hR huLp
  have hsnd : Integrable (fun z : Space d × Space d =>
      (u z.2) ^ 2 * K z) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR huLp
  let T : Space d × Space d → ℝ := fun z =>
    2 * P.indicator F z +
      2 * ((C₀ : ℝ) ^ 2 + 1) * (u z.1) ^ 2 * K z +
      2 * ((C₀ : ℝ) ^ 2 + 1) * (u z.2) ^ 2 * K z
  have hTI : Integrable T volume := by
    dsimp [T]
    convert ((hreg.const_mul 2).add
      (hfst.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1)))).add
        (hsnd.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1))) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  have hpoint (z : Space d × Space d) :
      (gagliardoDifference s w z) ^ 2 ≤ T z := by
    have h := hC₀ s x₀ R hR v z.1 z.2
    dsimp [T, K, F, u, P, B, w]
    nlinarith [h]
  have hbound := integral_mono hwI hTI hpoint
  have hT : (∫ z : Space d × Space d, T z) =
      2 * (∫ z : Space d × Space d in P, F z) +
        2 * ((C₀ : ℝ) ^ 2 + 1) *
          (∫ z : Space d × Space d, (u z.1) ^ 2 * K z) +
        2 * ((C₀ : ℝ) ^ 2 + 1) *
          (∫ z : Space d × Space d, (u z.2) ^ 2 * K z) := by
    dsimp [T]
    calc
      _ = ∫ z : Space d × Space d,
          (2 * P.indicator F z +
            2 * ((C₀ : ℝ) ^ 2 + 1) * ((u z.1) ^ 2 * K z)) +
            2 * ((C₀ : ℝ) ^ 2 + 1) * ((u z.2) ^ 2 * K z) := by
          congr 1
          funext z
          ring
      _ = _ := by
        have houter := integral_add ((hreg.const_mul 2).add
          (hfst.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1))))
          (hsnd.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1)))
        have hinner := integral_add (hreg.const_mul 2)
          (hfst.const_mul (2 * ((C₀ : ℝ) ^ 2 + 1)))
        simp only [Pi.add_apply] at houter hinner
        rw [houter, hinner, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_indicator hP]
  rw [hT] at hbound
  have hfstEq := integral_local_cutoff_error_fst hd hs0 hs1 x₀ R hR hv.2.1
  have hsndEq := integral_local_cutoff_error hd hs0 hs1 x₀ R hR hv.2.1
  rw [hfstEq, hsndEq] at hbound
  dsimp [A] at *
  convert hbound using 1; ring

/-- Scale-correct estimate in the repository's concrete fractional-energy API. -/
theorem ballCutoff_energy_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ), MemHs s v →
      (fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * v x)).toReal ≤
        2 * (fractionalEnergy s Set.univ Set.univ v).toReal +
          C * R ^ (-2 * s) * (∫ y : Space d, (v y) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_energy_integral_bound hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR v hv
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  have hw := hv.mul_cutoff hd hs0 hs1 x₀ R hR
  have hvG := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hwG := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hvI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hvG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hwG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [fractionalEnergy_toReal_eq_integral_gagliardo_sq s w hwI,
    fractionalEnergy_toReal_eq_integral_gagliardo_sq s v hvI]
  exact hbound x₀ R hR v hv

/-- The regional-to-full energy estimate in the concrete fractional-energy API. -/
theorem ballCutoff_regional_energy_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ),
      MemLocalEnergy s (Metric.ball x₀ (2 * R))
        (Metric.ball x₀ (2 * R)) v →
      (fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * v x)).toReal ≤
        2 * (fractionalEnergy s (Metric.ball x₀ (2 * R))
          (Metric.ball x₀ (2 * R)) v).toReal +
          C * R ^ (-2 * s) *
            (∫ y : Space d in Metric.ball x₀ (2 * R), (v y) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_regional_energy_integral_bound hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR v hv
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  have hw := hv.mul_cutoff_memHs hd hs0 hs1 x₀ R hR
  have hwG := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hwI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hwG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hvI := integrableOn_ball_gagliardo_sq
    (R := 2 * R) (by positivity) hv
  rw [fractionalEnergy_toReal_eq_integral_gagliardo_sq s w hwI,
    fractionalEnergy_ball_toReal_eq_integral_gagliardo_sq s x₀ (2 * R) v hvI]
  exact hbound x₀ R hR v hv

end MathLeanDirichletHeatKernelBounds.Internal
