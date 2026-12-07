/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Exact-radius localization of regional fractional energy by a ball cutoff. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem exactRadius_gagliardoDifference_ae_measurable
    (s : ℝ) {v : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    AEMeasurable (gagliardoDifference s v)
      (volume : Measure (Space d × Space d)) := by
  let v' := hv.mk v
  have heq : gagliardoDifference s v =ᵐ[
      (volume : Measure (Space d × Space d))]
      gagliardoDifference s v' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk] with z hz
    change (v z.1 - v z.2) / _ = (v' z.1 - v' z.2) / _
    rw [hz.1, hz.2]
  exact ((measurable_gagliardoDifference s hv.measurable_mk).aemeasurable).congr
    heq.symm

private theorem ballCutoff_exactRadius_support_gap (x₀ : Space d)
    {R : ℝ} (_hR : 0 < R) {x y : Space d}
    (hx : x ∉ Metric.ball x₀ R)
    (hy : y ∈ Metric.ball x₀ (3 * R / 4)) :
    R / 4 ≤ ‖x - y‖ := by
  have hx' : R ≤ dist x x₀ := le_of_not_gt hx
  have hy' : dist y x₀ < 3 * R / 4 := hy
  have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
  simp only [dist_eq_norm] at hx' hy' htri
  linarith

private theorem inv_gagliardo_kernel_le_cutoffMajorant_of_gap
    (s R : ℝ) (hR : 0 < R) (z : Space d)
    (hz : R / 4 ≤ ‖z‖) :
    1 / ‖z‖ ^ ((d : ℝ) + 2 * s) ≤
      16 * cutoffEnergyRadialMajorant s R z := by
  let r : ℝ := ‖z‖
  let q : ℝ := (d : ℝ) + 2 * s
  have hzR : R / 4 ≤ r := by simpa [r] using hz
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hzR
  have hq : 0 < r ^ q := Real.rpow_pos_of_pos hr q
  by_cases hnear : r < R
  · have hmem : z ∈ Metric.ball (0 : Space d) R := by
      simpa [Metric.mem_ball, r] using hnear
    have hRle : R ≤ 4 * r := by linarith
    have hsq : R ^ 2 ≤ 16 * r ^ 2 := by
      have hsq' := (sq_le_sq₀ (by positivity) (by positivity)).2 hRle
      nlinarith [hsq']
    have hbase : 1 ≤ 16 * (R⁻¹) ^ 2 * r ^ 2 := by
      field_simp [ne_of_gt hR]
      nlinarith [hsq]
    have hexp : 2 - (d : ℝ) - 2 * s = 2 - q := by
      dsimp [q]
      ring
    have hnot : z ∉ (Metric.ball (0 : Space d) R)ᶜ := by
      simpa using hmem
    have hnearEq : cutoffEnergyRadialMajorant s R z =
        ‖R⁻¹‖ ^ 2 * r ^ (2 - q) := by
      unfold cutoffEnergyRadialMajorant
      rw [Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot, hexp,
        show ‖z‖ = r by rfl]
      simp only [add_zero]
    have hnorm : ‖R⁻¹‖ ^ 2 = (R⁻¹) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    have hdiv' : 1 / r ^ q ≤
        (16 * (R⁻¹) ^ 2 * r ^ 2) / r ^ q := by
      have h := mul_le_mul_of_nonneg_right hbase (inv_nonneg.mpr hq.le)
      simpa only [div_eq_mul_inv, mul_assoc, one_mul] using h
    have hdiv : 1 / r ^ q ≤
        16 * ((R⁻¹) ^ 2 * (r ^ 2 / r ^ q)) := by
      calc
        _ ≤ (16 * (R⁻¹) ^ 2 * r ^ 2) / r ^ q := hdiv'
        _ = _ := by ring
    rw [hnearEq, hnorm, Real.rpow_sub hr]
    simpa only [r, q, inv_pow, Real.rpow_two] using hdiv
  · have hfar : R ≤ r := le_of_not_gt hnear
    rw [cutoffEnergyRadialMajorant_far s hR hfar]
    have hpow : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
    rw [hpow, Real.rpow_neg hr.le]
    have hone : (1 : ℝ) ≤ 16 := by norm_num
    have h := mul_le_mul_of_nonneg_right hone (inv_nonneg.mpr hq.le)
    simpa only [div_eq_mul_inv, mul_assoc] using h

private theorem ballCutoff_sq_le_ball_indicator_sq (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (v : Space d → ℝ) (x : Space d) :
    (ballCutoff x₀ R hR x * v x) ^ 2 ≤
      (Metric.ball x₀ R).indicator v x ^ 2 := by
  by_cases hx : x ∈ Metric.ball x₀ R
  · simp only [Set.indicator_of_mem hx]
    have hη := ballCutoff_mem_Icc x₀ R hR x
    have hηsq : (ballCutoff x₀ R hR x) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
    calc
      (ballCutoff x₀ R hR x * v x) ^ 2 =
          (ballCutoff x₀ R hR x) ^ 2 * (v x) ^ 2 := by ring
      _ ≤ 1 * (v x) ^ 2 :=
        mul_le_mul_of_nonneg_right hηsq (sq_nonneg (v x))
      _ = (v x) ^ 2 := by ring
  · have hη : ballCutoff x₀ R hR x = 0 := by
      by_contra hn
      have hsupp : x ∈ Metric.ball x₀ (3 * R / 4) := by
        rw [← ballCutoff_support x₀ R hR]
        exact Function.mem_support.mpr hn
      have hsupp' : dist x x₀ < 3 * R / 4 := hsupp
      have hxBall : x ∈ Metric.ball x₀ R := by
        apply Metric.mem_ball.mpr
        linarith
      exact hx hxBall
    simp [Set.indicator_of_notMem hx, hη]

private theorem ballCutoff_exactRadius_cross_gagliardo_sq_le
    (s : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (x y : Space d)
    (hcross : (x, y) ∉
      Metric.ball x₀ R ×ˢ Metric.ball x₀ R) :
    (gagliardoDifference s
      (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
      16 * (((Metric.ball x₀ R).indicator v x) ^ 2 +
        ((Metric.ball x₀ R).indicator v y) ^ 2) *
          cutoffEnergyRadialMajorant s R (x - y) := by
  let B : Set (Space d) := Metric.ball x₀ R
  let w : Space d → ℝ := fun z => ballCutoff x₀ R hR z * v z
  change (gagliardoDifference s w (x, y)) ^ 2 ≤
    16 * (((Metric.ball x₀ R).indicator v x) ^ 2 +
      ((Metric.ball x₀ R).indicator v y) ^ 2) *
        cutoffEnergyRadialMajorant s R (x - y)
  have hK : 0 ≤ cutoffEnergyRadialMajorant s R (x - y) :=
    cutoffEnergyRadialMajorant_nonneg s R _
  by_cases hxw : w x = 0
  · by_cases hyw : w y = 0
    · rw [gagliardoDifference_sq, hxw, hyw]
      simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      positivity
    · have hysupp : y ∈ Metric.ball x₀ (3 * R / 4) :=
        ballCutoff_mul_support x₀ R hR v (Function.mem_support.mpr hyw)
      have hyB : y ∈ B := by
        change dist y x₀ < R
        have hyB' : dist y x₀ < 3 * R / 4 := hysupp
        linarith
      have hxB : x ∉ B := by
        intro hxB
        exact hcross ⟨hxB, hyB⟩
      have hgap := ballCutoff_exactRadius_support_gap x₀ hR hxB hysupp
      have hkernel := inv_gagliardo_kernel_le_cutoffMajorant_of_gap
        s R hR (x - y) hgap
      have hsq := ballCutoff_sq_le_ball_indicator_sq x₀ R hR v y
      rw [gagliardoDifference_sq, hxw, zero_sub, neg_sq]
      calc
        (ballCutoff x₀ R hR y * v y) ^ 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * s) =
            (ballCutoff x₀ R hR y * v y) ^ 2 *
              (1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
        _ ≤ (ballCutoff x₀ R hR y * v y) ^ 2 *
              (16 * cutoffEnergyRadialMajorant s R (x - y)) :=
          mul_le_mul_of_nonneg_left hkernel (sq_nonneg _)
        _ ≤ 16 * (((Metric.ball x₀ R).indicator v x) ^ 2 +
              ((Metric.ball x₀ R).indicator v y) ^ 2) *
                cutoffEnergyRadialMajorant s R (x - y) := by
          have hnonneg : 0 ≤ 16 * cutoffEnergyRadialMajorant s R (x - y) :=
            mul_nonneg (by norm_num) hK
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hnonneg,
            sq_nonneg ((Metric.ball x₀ R).indicator v x)]
  · have hxsupp : x ∈ Metric.ball x₀ (3 * R / 4) :=
      ballCutoff_mul_support x₀ R hR v (Function.mem_support.mpr hxw)
    have hxB : x ∈ B := by
      change dist x x₀ < R
      have hxB' : dist x x₀ < 3 * R / 4 := hxsupp
      linarith
    have hyw : w y = 0 := by
      by_contra hyw
      have hysupp : y ∈ Metric.ball x₀ (3 * R / 4) :=
        ballCutoff_mul_support x₀ R hR v (Function.mem_support.mpr hyw)
      have hyB : y ∈ B := by
        change dist y x₀ < R
        have hyB' : dist y x₀ < 3 * R / 4 := hysupp
        linarith
      exact hcross ⟨hxB, hyB⟩
    have hyB : y ∉ B := by
      intro hyB
      exact hcross ⟨hxB, hyB⟩
    have hgap := ballCutoff_exactRadius_support_gap x₀ hR hyB hxsupp
    have hgap' : R / 4 ≤ ‖x - y‖ := by
      rw [show ‖x - y‖ = ‖y - x‖ by
        rw [show x - y = -(y - x) by abel, norm_neg]]
      exact hgap
    have hkernel := inv_gagliardo_kernel_le_cutoffMajorant_of_gap
      s R hR (x - y) hgap'
    have hsq := ballCutoff_sq_le_ball_indicator_sq x₀ R hR v x
    rw [gagliardoDifference_sq, hyw, sub_zero]
    calc
      (ballCutoff x₀ R hR x * v x) ^ 2 /
          ‖x - y‖ ^ ((d : ℝ) + 2 * s) =
          (ballCutoff x₀ R hR x * v x) ^ 2 *
            (1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ ≤ (ballCutoff x₀ R hR x * v x) ^ 2 *
            (16 * cutoffEnergyRadialMajorant s R (x - y)) :=
        mul_le_mul_of_nonneg_left hkernel (sq_nonneg _)
      _ ≤ 16 * (((Metric.ball x₀ R).indicator v x) ^ 2 +
            ((Metric.ball x₀ R).indicator v y) ^ 2) *
              cutoffEnergyRadialMajorant s R (x - y) := by
        have hnonneg : 0 ≤ 16 * cutoffEnergyRadialMajorant s R (x - y) :=
          mul_nonneg (by norm_num) hK
        nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hnonneg,
          sq_nonneg ((Metric.ball x₀ R).indicator v y)]

private theorem ballCutoff_exactRadius_pointwise_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (x₀ : Space d) (R : ℝ)
      (hR : 0 < R) (v : Space d → ℝ) (x y : Space d),
      (gagliardoDifference s
        (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
        2 * ((Metric.ball x₀ R ×ˢ Metric.ball x₀ R).indicator
          (fun z : Space d × Space d =>
            (gagliardoDifference s v z) ^ 2) (x, y)) +
        C * (((Metric.ball x₀ R).indicator v x) ^ 2 +
          ((Metric.ball x₀ R).indicator v y) ^ 2) *
            cutoffEnergyRadialMajorant s R (x - y) := by
  obtain ⟨Cη, hCη⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  let Q : ℝ := 2 * ((Cη : ℝ) ^ 2 + 1)
  refine ⟨Q + 16, by dsimp [Q]; positivity, ?_⟩
  intro s x₀ R hR v x y
  let B : Set (Space d) := Metric.ball x₀ R
  let P : Set (Space d × Space d) := B ×ˢ B
  have hK : 0 ≤ cutoffEnergyRadialMajorant s R (x - y) :=
    cutoffEnergyRadialMajorant_nonneg s R _
  by_cases hxy : (x, y) ∈ P
  · have hx : x ∈ B := hxy.1
    have hy : y ∈ B := hxy.2
    change x ∈ Metric.ball x₀ R at hx
    change y ∈ Metric.ball x₀ R at hy
    have hprod := hCη s x₀ R hR v x y
    have hprod' :
        (gagliardoDifference s
          (fun z => ballCutoff x₀ R hR z * v z) (x, y)) ^ 2 ≤
          2 * (gagliardoDifference s v (x, y)) ^ 2 +
            Q * (v y) ^ 2 * cutoffEnergyRadialMajorant s R (x - y) := by
      simpa [Q] using hprod
    have hregional :
        2 * (gagliardoDifference s v (x, y)) ^ 2 =
          2 * (P.indicator
            (fun z : Space d × Space d =>
              (gagliardoDifference s v z) ^ 2) (x, y)) := by
      simp [P, hxy]
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    rw [← hregional]
    have herr :
        Q * (v y) ^ 2 * cutoffEnergyRadialMajorant s R (x - y) ≤
          (Q + 16) * ((v x) ^ 2 + (v y) ^ 2) *
            cutoffEnergyRadialMajorant s R (x - y) := by
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      have hQx : 0 ≤ Q * (v x) ^ 2 * cutoffEnergyRadialMajorant s R (x - y) :=
        by positivity
      have h16mass : 0 ≤ 16 * ((v x) ^ 2 + (v y) ^ 2) *
          cutoffEnergyRadialMajorant s R (x - y) := by positivity
      nlinarith [hQx, h16mass]
    exact hprod'.trans (add_le_add le_rfl herr)
  · have hcross := ballCutoff_exactRadius_cross_gagliardo_sq_le
      s x₀ R hR v x y hxy
    have hP : (x, y) ∉
        Metric.ball x₀ R ×ˢ Metric.ball x₀ R := hxy
    simp only [Set.indicator_of_notMem hP, mul_zero, zero_add]
    have hcoeff : 16 ≤ Q + 16 := by
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      linarith
    have hmass : 0 ≤
        ((Metric.ball x₀ R).indicator v x) ^ 2 +
          ((Metric.ball x₀ R).indicator v y) ^ 2 := by positivity
    exact hcross.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff hmass) hK)

private theorem ballCutoff_exactRadius_energy_core (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ),
      MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) v →
      MemHs s (fun x => ballCutoff x₀ R hR x * v x) ∧
      (fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * v x)).toReal ≤
        2 * (fractionalEnergy s (Metric.ball x₀ R)
          (Metric.ball x₀ R) v).toReal +
          C * R ^ (-2 * s) *
            (∫ y : Space d in Metric.ball x₀ R, (v y) ^ 2) := by
  obtain ⟨Cpoint, hCpoint, hpoint⟩ :=
    ballCutoff_exactRadius_pointwise_majorant (d := d)
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  let C : ℝ := 2 * Cpoint * A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR v hv
  let B : Set (Space d) := Metric.ball x₀ R
  let P : Set (Space d × Space d) := B ×ˢ B
  let u : Space d → ℝ := B.indicator v
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  let F : Space d × Space d → ℝ := fun z =>
    (gagliardoDifference s v z) ^ 2
  let K : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s R (z.1 - z.2)
  let T : Space d × Space d → ℝ := fun z =>
    2 * P.indicator F z + Cpoint *
      ((u z.1) ^ 2 + (u z.2) ^ 2) * K z
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  have huLp : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hv.2.1
  have hwLocalMeas : AEStronglyMeasurable w (volume.restrict B) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.aestronglyMeasurable.mul
      hv.2.1.aestronglyMeasurable
  have hwLocal : MemLp w 2 (volume.restrict B) := by
    apply MemLp.of_le_mul (c := 1) hv.2.1 hwLocalMeas
    filter_upwards [] with x
    have hη := ballCutoff_mem_Icc x₀ R hR x
    simpa only [w, Real.norm_eq_abs, abs_mul, one_mul, abs_of_nonneg hη.1] using
      mul_le_of_le_one_left (abs_nonneg (v x)) hη.2
  have hwsupport : Function.support w ⊆ B := by
    intro x hx
    have hxsupp := ballCutoff_mul_support x₀ R hR v hx
    change dist x x₀ < R
    have hxsupp' : dist x x₀ < 3 * R / 4 := hxsupp
    linarith
  have hwLp : MemLp w 2 volume := by
    have hglobal := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hwLocal
    have heq : B.indicator w = w := Set.indicator_eq_self.mpr hwsupport
    rw [heq] at hglobal
    exact hglobal
  have hregion : IntegrableOn F P volume := by
    exact integrableOn_ball_gagliardo_sq (s := s) (x₀ := x₀) hR hv
  have hreg : Integrable (P.indicator F) volume :=
    hregion.integrable_indicator hP
  have hfst : Integrable (fun z : Space d × Space d =>
      (u z.1) ^ 2 * K z) volume := by
    simpa only [u, K] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hR huLp)
  have hsnd : Integrable (fun z : Space d × Space d =>
      (u z.2) ^ 2 * K z) volume := by
    simpa only [u, K] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR huLp)
  have hT : Integrable T volume := by
    convert (hreg.const_mul 2).add ((hfst.add hsnd).const_mul Cpoint) using 1
    funext z
    dsimp [T]
    ring
  have hGmeas : AEStronglyMeasurable
      (fun z : Space d × Space d =>
        (gagliardoDifference s w z) ^ 2) volume :=
    ((exactRadius_gagliardoDifference_ae_measurable s
      hwLp.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable
  have hpointwise (z : Space d × Space d) :
      (gagliardoDifference s w z) ^ 2 ≤ T z := by
    simpa [T, P, F, u, w, K] using hpoint s x₀ R hR v z.1 z.2
  have hGsq : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) volume := by
    apply Integrable.mono' hT hGmeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpointwise z
  have hwHs : MemHs s w := by
    apply (memHs_iff_memLp_gagliardo s w).2
    refine ⟨hwLp, ?_⟩
    exact (memLp_two_iff_integrable_sq
      (exactRadius_gagliardoDifference_ae_measurable s
        hwLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).2 hGsq
  have hbound := integral_mono hGsq hT hpointwise
  have hTval : (∫ z : Space d × Space d, T z) =
      2 * (∫ z : Space d × Space d in P, F z) + Cpoint *
        ((∫ z : Space d × Space d, (u z.1) ^ 2 * K z) +
          (∫ z : Space d × Space d, (u z.2) ^ 2 * K z)) := by
    calc
      _ = ∫ z : Space d × Space d,
          (2 * P.indicator F z + Cpoint * ((u z.1) ^ 2 * K z)) +
            Cpoint * ((u z.2) ^ 2 * K z) := by
          congr 1
          funext z
          dsimp [T]
          ring
      _ = (∫ z : Space d × Space d,
            2 * P.indicator F z + Cpoint * ((u z.1) ^ 2 * K z)) +
          ∫ z : Space d × Space d, Cpoint * ((u z.2) ^ 2 * K z) := by
        exact integral_add
          ((hreg.const_mul 2).add (hfst.const_mul Cpoint))
          (hsnd.const_mul Cpoint)
      _ = _ := by
        rw [integral_add (hreg.const_mul 2) (hfst.const_mul Cpoint),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_indicator hP]
        ring
  have hmass : (∫ y : Space d, (u y) ^ 2) =
      ∫ y : Space d in B, (v y) ^ 2 := by
    rw [← integral_indicator hB]
    congr 1
    funext y
    by_cases hy : y ∈ B <;> simp [u, hy]
  have hsndEq := integral_sq_mul_cutoffEnergyRadialMajorant
    hd hs0 hs1 hR huLp
  let g : Space d × Space d → ℝ := fun z =>
    (u z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
  have hmp := Measure.measurePreserving_swap
    (μ := (volume : Measure (Space d)))
    (ν := (volume : Measure (Space d)))
  have hswap := hmp.integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding g
  rw [← space_pair_volume_eq_prod] at hswap
  have hfstEq :
      (∫ z : Space d × Space d,
        (u z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)) =
        (∫ y : Space d, (u y) ^ 2) *
          (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
    calc
      _ = ∫ z : Space d × Space d, g z.swap := by
            congr 1
            funext z
            dsimp [g]
            rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
              cutoffEnergyRadialMajorant_neg]
      _ = ∫ z : Space d × Space d, g z := hswap
      _ = (∫ y : Space d, (u y) ^ 2) *
            (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := hsndEq
  have hfstEqK :
      (∫ z : Space d × Space d, (u z.1) ^ 2 * K z) =
        (∫ y : Space d, (u y) ^ 2) *
          (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
    simpa only [K] using hfstEq
  have hsndEqK :
      (∫ z : Space d × Space d, (u z.2) ^ 2 * K z) =
        (∫ y : Space d, (u y) ^ 2) *
          (∫ z : Space d, cutoffEnergyRadialMajorant s R z) := by
    simpa only [K] using hsndEq
  have hradial := integral_cutoffEnergyRadialMajorant hd hs0 hs1 hR
  have hTbound : (∫ z : Space d × Space d, T z) =
      2 * (∫ z : Space d × Space d in P, F z) +
        C * R ^ (-2 * s) * (∫ y : Space d in B, (v y) ^ 2) := by
    rw [hTval, hfstEqK, hsndEqK, hradial, hmass]
    dsimp [C, A]
    ring
  have hGbound : (∫ z : Space d × Space d,
      (gagliardoDifference s w z) ^ 2) ≤
      2 * (∫ z : Space d × Space d in P, F z) +
        C * R ^ (-2 * s) * (∫ y : Space d in B, (v y) ^ 2) := by
    exact hbound.trans_eq hTbound
  have hregionalI : IntegrableOn F P volume := hregion
  have hglobalReal := fractionalEnergy_toReal_eq_integral_gagliardo_sq s w hGsq
  have hregionalReal := fractionalEnergy_ball_toReal_eq_integral_gagliardo_sq
    s x₀ R v hregionalI
  refine ⟨hwHs, ?_⟩
  rw [hglobalReal, hregionalReal]
  exact hGbound

/-- Multiplication by the supported cutoff converts regional `Hˢ` data on the outer ball into a
global `Hˢ` representative. -/
theorem MemLocalEnergy.mul_cutoff_memHs_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {v : Space d → ℝ}
    (hv : MemLocalEnergy s (Metric.ball x₀ R)
      (Metric.ball x₀ R) v) :
    MemHs s (fun x => ballCutoff x₀ R hR x * v x) := by
  obtain ⟨_, _, hbound⟩ :=
    ballCutoff_exactRadius_energy_core hd hs0 hs1
  exact (hbound x₀ R hR v hv).1

/-- The full cutoff energy is controlled by regional energy on the same outer
ball and its local squared mass, with a constant chosen before the data. -/
theorem ballCutoff_regional_energy_bound_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
      (v : Space d → ℝ),
      MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) v →
      (fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * v x)).toReal ≤
        2 * (fractionalEnergy s (Metric.ball x₀ R)
          (Metric.ball x₀ R) v).toReal +
          C * R ^ (-2 * s) *
            (∫ y : Space d in Metric.ball x₀ R, (v y) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_exactRadius_energy_core hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR v hv
  exact (hbound x₀ R hR v hv).2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
