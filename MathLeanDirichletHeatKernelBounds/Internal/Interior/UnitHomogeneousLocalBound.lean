/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousDeGiorgiStep
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ModifiedLevelHeightIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLevelMass
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unit local boundedness for homogeneous weak solutions from the two-level mass estimate and
modified-level height iteration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem unitHomogeneousLocalBound_dyadic_core (D delta : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
        ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ delta *
        ((1 / 2 : ℝ) ^ (n + 1))⁻¹ =
      2 ^ (4 * D + 2 * delta + 1) *
        (2 ^ (D + 2 * delta + 1)) ^ n := by
  have hp (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  have hi : ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ delta =
      (2 : ℝ) ^ (2 * ((n : ℝ) + 1) * delta) := by
    rw [hp (n + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hj : ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = (2 : ℝ) ^ ((n : ℝ) + 1) := by
    rw [hp (n + 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hp (n + 4), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hi, hj,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (D + 2 * delta + 1)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

private theorem unitHomogeneousLocalBound_dyadic_mass_factor
    (M q Y delta : ℝ) (hM : 0 < M) (hY : 0 ≤ Y) (hdelta : 0 ≤ delta) :
    (Y / (M * q) ^ 2) ^ delta * Y =
      M ^ (-2 * delta) * ((q ^ 2)⁻¹) ^ delta * Y ^ (1 + delta) := by
  have heq : Y / (M * q) ^ 2 = Y * ((M ^ 2)⁻¹ * (q ^ 2)⁻¹) := by
    rw [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have hMp : ((M ^ 2)⁻¹) ^ delta = M ^ (-2 * delta) := by
    calc
      _ = (M ^ 2) ^ (-delta) := (Real.rpow_neg_eq_inv_rpow (M ^ 2) delta).symm
      _ = M ^ ((2 : ℝ) * (-delta)) :=
        (Real.rpow_natCast_mul hM.le 2 (-delta)).symm
      _ = _ := by congr 1; ring
  rw [heq,
    Real.mul_rpow hY (mul_nonneg (inv_nonneg.mpr (sq_nonneg M))
      (inv_nonneg.mpr (sq_nonneg q))),
    Real.mul_rpow (inv_nonneg.mpr (sq_nonneg M)) (inv_nonneg.mpr (sq_nonneg q)),
    hMp, Real.rpow_add_of_nonneg hY zero_le_one hdelta, Real.rpow_one]
  ring

private theorem unitHomogeneousLocalBound_dyadic_coefficient
    (C D delta M Y R : ℝ) (hC : 0 ≤ C) (hM : 0 < M)
    (hY : 0 ≤ Y) (hdelta : 0 ≤ delta) (n : ℕ)
    (hR : R ≤ 2 / ((1 / 2 : ℝ) ^ (n + 1))) :
    C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) * R *
        (Y / (M * ((1 / 2 : ℝ) ^ (n + 1))) ^ 2) ^ delta * Y ≤
      (2 * C * 2 ^ (4 * D + 2 * delta + 1)) * M ^ (-2 * delta) *
        (2 ^ (D + 2 * delta + 1)) ^ n * Y ^ (1 + delta) := by
  let q : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hq : 0 < q := pow_pos (by norm_num) _
  have hscale := unitHomogeneousLocalBound_dyadic_mass_factor
    M q Y delta hM hY hdelta
  have hgapNonneg : 0 ≤ ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) :=
    Real.rpow_nonneg (pow_nonneg (by norm_num) _) _
  have hpowerNonneg : 0 ≤ (Y / (M * q) ^ 2) ^ delta :=
    Real.rpow_nonneg (div_nonneg hY (sq_nonneg (M * q))) _
  have hratio : R ≤ 2 / q := by simpa only [q] using hR
  calc
    _ = (C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) * R) *
        ((Y / (M * q) ^ 2) ^ delta * Y) := by
          dsimp only [q]
          ring
    _ ≤ (C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) * (2 / q)) *
        ((Y / (M * q) ^ 2) ^ delta * Y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hgapNonneg))
            (mul_nonneg hpowerNonneg hY)
    _ = (2 * C * M ^ (-2 * delta)) *
        (((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
          ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ delta *
            ((1 / 2 : ℝ) ^ (n + 1))⁻¹) * Y ^ (1 + delta) := by
          rw [hscale]
          dsimp only [q]
          field_simp [hq.ne']
    _ = (2 * C * 2 ^ (4 * D + 2 * delta + 1)) * M ^ (-2 * delta) *
        (2 ^ (D + 2 * delta + 1)) ^ n * Y ^ (1 + delta) := by
          rw [unitHomogeneousLocalBound_dyadic_core D delta n]
          ring

theorem unitHalfCylinder_dyadic_mass_step {Cstep m delta M H Y Z L : ℝ}
    (hCstep : 0 ≤ Cstep) (hM : 0 < M) (hH : 0 ≤ H) (hY : 0 ≤ Y)
    (hdelta : 0 ≤ delta) (n : ℕ) (hL : L ≤ 2 * M)
    (h : Z ≤ Cstep * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-m) *
      (L / (M * (1 / 2 : ℝ) ^ (n + 1))) * (Y / (M * (1 / 2 : ℝ) ^ (n + 1)) ^ 2) ^ delta * Y) :
    Z ≤ (2 * Cstep * 2 ^ (4 * m + 2 * delta + 1)) * M ^ (-2 * delta) *
      (1 + H / M) * (2 ^ (m + 2 * delta + 1)) ^ n * Y ^ (1 + delta) := by
  let q : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hq : 0 < q := pow_pos (by norm_num) _
  have hRatio : L / (M * q) ≤ 2 / q := by
    apply (div_le_iff₀ (mul_pos hM hq)).2
    exact hL.trans_eq (by field_simp [hq.ne'])
  have hCoefficient := unitHomogeneousLocalBound_dyadic_coefficient
    Cstep m delta M Y (L / (M * q)) hCstep hM hY hdelta n (by simpa only [q] using hRatio)
  have hBound := h.trans hCoefficient
  have hFactor : 1 ≤ 1 + H / M := le_add_of_nonneg_right (div_nonneg hH hM.le)
  refine hBound.trans ((le_mul_of_one_le_right (by positivity) hFactor).trans_eq ?_)
  ring

theorem unitHalfCylinder_iteration_geometry {d : ℕ} {s M : ℝ} (hs0 : 0 < s) (hM : 0 < M) :
    let radius : ℕ → ℝ := fun n => 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    let level : ℕ → ℝ := fun n => M + M * (1 - (1 / 2 : ℝ) ^ n)
    let Q : ℕ → Set (SpaceTime d) := fun n =>
      Ioo (-(radius n) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (radius n)
    let Qhalf := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
    (∀ n, 1 / 2 < radius (n + 1) ∧ radius (n + 1) < radius n ∧ radius n < 3 / 4 ∧
      M ≤ level n ∧ level n < level (n + 1) ∧ level (n + 1) < 2 * M ∧
      level (n + 1) - level n = M * (1 / 2 : ℝ) ^ (n + 1) ∧
      radius n - radius (n + 1) = (1 / 2 : ℝ) ^ (n + 4) ∧ Qhalf ⊆ Q n) ∧
      Q 0 ⊆ Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1 := by
  intro radius level Q Qhalf
  have geom := unit_nested_iteration_geometry (1 / 2) (3 / 4) M
    (by norm_num) (by norm_num) (by norm_num) hM
  dsimp only at geom
  simp only [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 from by norm_num] at geom
  have hn := geom.2.2.2.1
  have ht := geom.2.2.2.2.1 s hs0
  have hrnext (n : ℕ) : 1 / 2 < radius (n + 1) := (hn n).1
  have hrdec (n : ℕ) : radius (n + 1) < radius n :=
    (hn n).2.1.trans (hn n).2.2.1
  have hrupper (n : ℕ) : radius n < 3 / 4 := (hn n).2.2.2.1
  have hlevel (n : ℕ) : M ≤ level n := (hn n).2.2.2.2.2.2.2.1
  have hlevelNext (n : ℕ) : level n < level (n + 1) :=
    (hn n).2.2.2.2.2.2.2.2.1
  have hlevelUpper (n : ℕ) : level (n + 1) < 2 * M :=
    (hn n).2.2.2.2.2.2.2.2.2.1
  have hlevelgap (n : ℕ) : level (n + 1) - level n =
      M * (1 / 2 : ℝ) ^ (n + 1) :=
    (hn n).2.2.2.2.2.2.2.2.2.2
  have hradiusgap (n : ℕ) : radius n - radius (n + 1) =
      (1 / 2 : ℝ) ^ (n + 4) := by
    calc
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) := (hn n).2.2.2.2.2.1
      _ = _ := by
        rw [show n + 4 = (n + 2) + 2 from (Nat.add_assoc n 2 2).symm, pow_add]
        norm_num
        ring
  have hQhalf (n : ℕ) : Qhalf ⊆ Q n := by
    have hr : 1 / 2 ≤ radius n := by
      dsimp only [radius]
      exact le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
    exact Set.prod_mono (ht n).1 (Metric.ball_subset_ball hr)
  have houterPow : (3 / 4 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have houterTime : Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg houterPow) le_rfl
  have hQ0sub : Q 0 ⊆ Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1 := by
    have htime0 : Ioo (-(radius 0) ^ (2 * s)) 0 ⊆ Ioo (-1 : ℝ) 0 := by
      exact ((ht 0).2.2.2.1).trans houterTime
    have hr0 : radius 0 ≤ 1 := by
      have hradius0 : radius 0 = 5 / 8 := by norm_num [radius]
      rw [hradius0]
      norm_num
    exact Set.prod_mono htime0 (Metric.ball_subset_ball hr0)
  exact ⟨fun n => ⟨hrnext n, hrdec n, hrupper n, hlevel n, hlevelNext n,
    hlevelUpper n, hlevelgap n, hradiusgap n, hQhalf n⟩, hQ0sub⟩

/-- Generic positive unit local boundedness from the homogeneous two-level
mass recurrence. The constant is fixed before the function, its L² mass, or
the finite-range tail height. This is the iteration used when a finite-range
tail is substituted for the full tail in the mass step. -/
theorem unit_positive_local_bound_of_mass_step_exists
    {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (tailControl : ℝ → (SpaceTime d → ℝ) → ℝ → ℝ≥0∞)
    (Cstep : ℝ) (hCstep : 0 < Cstep)
    (delta : ℝ) (hdelta : 0 < delta) (_hdelta1 : delta < 1)
    (m : ℝ) (hm0 : 0 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 (volume.restrict
          (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)) →
        ∀ H : ℝ, 0 ≤ H →
          (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
            tailControl s u t ≤ ENNReal.ofReal H) →
          (∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
            ∀ k l : ℝ, 0 < k → k < l → H ≤ k →
              (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
                tailControl s u t ≤ ENNReal.ofReal k) →
              let Qsigma := Ioo (-sigma ^ (2 * s)) 0 ×ˢ
                Metric.ball (0 : Space d) sigma
              let Qrho := Ioo (-rho ^ (2 * s)) 0 ×ˢ
                Metric.ball (0 : Space d) rho
              let Yk := ∫ z in Qsigma, levelPositivePart k (u z) ^ 2
              let Yl := ∫ z in Qrho, levelPositivePart l (u z) ^ 2
              Integrable (fun z => levelPositivePart k (u z) ^ 2)
                (volume.restrict Qsigma) ∧
              Integrable (fun z => levelPositivePart l (u z) ^ 2)
                (volume.restrict Qrho) ∧
              0 ≤ Yk ∧ 0 ≤ Yl ∧
              Yl ≤ Cstep * (sigma - rho) ^ (-m) * (l / (l - k)) *
                (Yk / (l - k) ^ 2) ^ delta * Yk) →
          u ≤ᵐ[volume.restrict
            (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
              Metric.ball (0 : Space d) (1 / 2))] fun _ =>
                C * ((eLpNorm u 2 (volume.restrict
                  (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  let Citer : ℝ := 2 * Cstep * 2 ^ (4 * m + 2 * delta + 1)
  let b : ℝ := 2 ^ (m + 2 * delta + 1)
  have hCiter : 0 < Citer := by
    dsimp only [Citer]
    exact mul_pos (mul_pos (by norm_num) hCstep)
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hbExponent : 0 < m + 2 * delta + 1 := by
    linarith only [hm0, hdelta]
  have hb : 1 < b := by
    dsimp only [b]
    exact Real.one_lt_rpow (by norm_num) hbExponent
  obtain ⟨Kheight, hKheight, hheight⟩ :=
    modifiedLevel_height_iteration_exists Citer b delta hCiter hb hdelta
  let C : ℝ := max 2 (2 * Kheight)
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro u hL2 H hH htail hmassStep
  let I1 : Set ℝ := Ioo (-1) 0
  let D1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Q1 : Set (SpaceTime d) := I1 ×ˢ D1
  let μQ1 : Measure (SpaceTime d) := volume.restrict Q1
  let Qhalf : Set (SpaceTime d) :=
    Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  have hAint : Integrable (fun z => u z ^ 2) μQ1 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.integrable_sq
  let A : ℝ := ∫ z in Q1, u z ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg (u z)
  have hhalfPow : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hhalfTime : Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆ I1 := by
    exact Ioo_subset_Ioo (neg_le_neg hhalfPow) le_rfl
  have hhalfUnit : Qhalf ⊆ Q1 :=
    Set.prod_mono hhalfTime (Metric.ball_subset_ball (by norm_num))
  have huHalfMeas : AEStronglyMeasurable u (volume.restrict Qhalf) :=
    hL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hhalfUnit le_rfl)
  have hnormSq : (eLpNorm u 2 μQ1).toReal ^ 2 = A := by
    change (eLpNorm u 2 μQ1).toReal ^ 2 = ∫ z, u z ^ 2 ∂μQ1
    have hIu : 0 ≤ ∫ z, u z ^ 2 ∂μQ1 := integral_nonneg fun z => sq_nonneg (u z)
    have hformula := hL2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    norm_num at hformula
    rw [hformula, ENNReal.toReal_ofReal]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hIu]
      norm_num
    · exact Real.rpow_nonneg hIu _
  have hnormReal : (eLpNorm u 2 μQ1).toReal = Real.sqrt A := by
    nlinarith only [hnormSq, Real.sq_sqrt hA0,
      (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm u 2 μQ1).toReal), Real.sqrt_nonneg A]
  change u ≤ᵐ[volume.restrict Qhalf] fun _ =>
    C * ((eLpNorm u 2 μQ1).toReal + H)
  by_cases hAzero : A = 0
  · have hsqZero : (fun z => u z ^ 2) =ᵐ[μQ1] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (u z)) hAint).mp hAzero
    have huZero : u =ᵐ[μQ1] 0 := by
      filter_upwards [hsqZero] with z hz
      exact (sq_eq_zero_iff.mp hz)
    have huHalfZero : u =ᵐ[volume.restrict Qhalf] 0 :=
      ae_restrict_of_ae_restrict_of_subset hhalfUnit huZero
    have hboundNonneg : 0 ≤ C * ((eLpNorm u 2 μQ1).toReal + H) :=
      mul_nonneg (le_trans (by norm_num) hC)
        (add_nonneg ENNReal.toReal_nonneg hH)
    filter_upwards [huHalfZero] with z hz
    rw [hz]
    exact hboundNonneg
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
    let M : ℝ := (1 : ℝ) * H +
      Kheight * (1 : ℝ) ^ (-1 / (2 * delta)) * Real.sqrt A
    have hMformula : M = H + Kheight * Real.sqrt A := by
      dsimp only [M]
      simp only [one_mul, Real.one_rpow, mul_one]
    have hM : 0 < M := by
      rw [hMformula]
      exact add_pos_of_nonneg_of_pos hH
        (mul_pos hKheight (Real.sqrt_pos.mpr hApos))
    have hHM : H ≤ M := by
      rw [hMformula]
      exact le_add_of_nonneg_right
        (mul_nonneg hKheight.le (Real.sqrt_nonneg A))
    let radius : ℕ → ℝ := fun n =>
      1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    let level : ℕ → ℝ := fun n => M + M * (1 - (1 / 2 : ℝ) ^ n)
    let Q : ℕ → Set (SpaceTime d) := fun n =>
      Ioo (-(radius n) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (radius n)
    let Y : ℕ → ℝ := fun n => ∫ z in Q n, levelPositivePart (level n) (u z) ^ 2
    obtain ⟨hGeometry, hQ0sub⟩ := unitHalfCylinder_iteration_geometry (d := d) hs0 hM
    have hleaf (n : ℕ) : Qhalf ⊆ Q n ∧ level n ≤ 2 * M ∧
        Integrable (fun z => levelPositivePart (level n) (u z) ^ 2)
          (volume.restrict (Q n)) ∧ 0 ≤ Y n ∧
        Y (n + 1) ≤ Citer * M ^ (-2 * delta) * (1 + H / M) * b ^ n * Y n ^ (1 + delta) := by
      obtain ⟨hnr, hdec, hupper, hlevel, hnext, htop, hgap, hrgap, hhalf⟩ := hGeometry n
      have htailLevel : ∀ᵐ t ∂volume.restrict I1, tailControl s u t ≤ ENNReal.ofReal (level n) := by
        filter_upwards [htail] with t ht
        exact ht.trans (ENNReal.ofReal_le_ofReal (hHM.trans hlevel))
      obtain ⟨hInt, _, hNonneg, _, hStep⟩ :=
        hmassStep (radius (n + 1)) (radius n) hnr.le hdec (hupper.le.trans (by norm_num))
          (level n) (level (n + 1)) (hM.trans_le hlevel) hnext (hHM.trans hlevel) htailLevel
      refine ⟨hhalf, hnext.le.trans htop.le, hInt, hNonneg, ?_⟩
      change Y (n + 1) ≤ Cstep * (radius n - radius (n + 1)) ^ (-m) *
        (level (n + 1) / (level (n + 1) - level n)) *
        (Y n / (level (n + 1) - level n) ^ 2) ^ delta * Y n at hStep
      rw [hrgap, hgap] at hStep
      exact unitHalfCylinder_dyadic_mass_step hCstep.le hM hH hNonneg hdelta.le n htop.le hStep
    have hY0Int := (hleaf 0).2.2.1
    have hY0Nonneg := (hleaf 0).2.2.2.1
    have hU2Q0 : Integrable (fun z => u z ^ 2) (volume.restrict (Q 0)) :=
      hAint.mono_measure (Measure.restrict_mono hQ0sub le_rfl)
    have hpoint : ∀ᵐ z ∂volume.restrict (Q 0), levelPositivePart (level 0) (u z) ^ 2 ≤ u z ^ 2 := by
      filter_upwards [] with z
      have hlevel0 : level 0 = M := by simp [level]
      rw [hlevel0, ← sq_abs (u z), ← sq_abs (levelPositivePart M (u z))]
      exact pow_le_pow_left₀ (abs_nonneg _) (levelPositivePart_abs_le_abs M (u z) hM.le) 2
    have hY0A : Y 0 ≤ A := by
      calc
        Y 0 ≤ ∫ z in Q 0, u z ^ 2 := integral_mono_ae hY0Int hU2Q0 hpoint
        _ ≤ A := setIntegral_mono_set hAint
          (Eventually.of_forall fun z => sq_nonneg (u z))
          (Eventually.of_forall fun z hz => hQ0sub hz)
    have hheightResult := hheight H A 1 hH hA0 zero_lt_one
      (by norm_num : (1 : ℝ) ≤ 1) hM Y
      (fun n => (hleaf n).2.2.2.1) hY0A
      (fun n => (hleaf n).2.2.2.2)
    have hlimit : Tendsto Y atTop (nhds 0) := hheightResult.2
    let mass : ℕ → ℝ≥0∞ := fun n =>
      ∫⁻ z in Q n, ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
    have hmassEq (n : ℕ) : mass n = ENNReal.ofReal (Y n) :=
      (ofReal_integral_eq_lintegral_ofReal ((hleaf n).2.2.1)
        (Eventually.of_forall fun z => sq_nonneg (levelPositivePart (level n) (u z)))).symm
    have hmassFinite (n : ℕ) : mass n < ∞ := by
      rw [hmassEq n]
      exact ENNReal.ofReal_lt_top
    have hmassReal (n : ℕ) : (mass n).toReal = Y n := by
      rw [hmassEq n, ENNReal.toReal_ofReal ((hleaf n).2.2.2.1)]
    have hmassLimit : Tendsto (fun n => (mass n).toReal) atTop (nhds 0) := by
      simpa only [hmassReal] using hlimit
    have hupper : u ≤ᵐ[volume.restrict Qhalf] fun _ => 2 * M :=
      ae_le_of_level_mass_tendsto_zero volume Qhalf Q
        (fun n => (hleaf n).1) u huHalfMeas level (2 * M)
        (fun n => (hleaf n).2.1) hmassFinite hmassLimit
    have hC2 : 2 ≤ C := le_max_left _ _
    have hCheight : 2 * Kheight ≤ C := le_max_right _ _
    have hMbound : 2 * M ≤ C * ((eLpNorm u 2 μQ1).toReal + H) := by
      rw [hnormReal]
      calc
        2 * M = 2 * H + 2 * Kheight * Real.sqrt A := by
          rw [hMformula]
          ring
        _ ≤ C * H + C * Real.sqrt A :=
          add_le_add (mul_le_mul_of_nonneg_right hC2 hH)
            (mul_le_mul_of_nonneg_right hCheight (Real.sqrt_nonneg A))
        _ = C * (Real.sqrt A + H) := by ring
    filter_upwards [hupper] with z hz
    exact hz.trans hMbound
/-- Actual positive unit local boundedness for the original homogeneous
weak solution. The constant depends only on d,s,lambda,Lambda and is chosen
before the domain, kernel, solution, and ordinary tail height. -/
theorem publicWeak_unit_homogeneous_positive_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (u : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1) 0)
            (Ω ∩ Metric.ball (0 : Space d) 1) u (fun _ => 0) →
          u =ᵐ[volume.restrict
            (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
          ∀ H : ℝ, 0 ≤ H →
            (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
              tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
            u ≤ᵐ[volume.restrict
              (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2))] fun _ =>
                  C * ((eLpNorm u 2 (volume.restrict
                    (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  obtain ⟨Cstep, hCstep, delta, _hdeltaEq, hdelta, hdelta1,
    m, _hmEq, hm0, hmassStep⟩ :=
      publicWeak_unit_homogeneous_deGiorgi_mass_step_exists
        hd hs0 hs1 hlambda hLambda
  obtain ⟨C, hC, hlocal⟩ :=
    unit_positive_local_bound_of_mass_step_exists
      hs0 (fun s u t => tail s (1 / 2) (0 : Space d) u t)
      Cstep hCstep delta hdelta hdelta1 m hm0
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u hu hzero H hH htail
  let I1 : Set ℝ := Ioo (-1) 0
  let D1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Q1 : Set (SpaceTime d) := I1 ×ˢ D1
  let μQ1 : Measure (SpaceTime d) := volume.restrict Q1
  have hzeroUnit : u =ᵐ[volume.restrict (I1 ×ˢ
      (D1 \ (Ω ∩ D1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ D1) D1 u (fun _ => 0) hu Metric.isOpen_ball.measurableSet hzeroUnit
  have hL2 : MemLp u 2 μQ1 := by
    simpa only [I1, D1, Q1, μQ1] using regional.1
  exact hlocal u hL2 H hH htail (by
    intro rho sigma hrho hrs hsigma k l hk hkl _hHk htailk
    exact hmassStep K hK Ω hΩ u hu hzero rho sigma hrho hrs hsigma
      k l hk hkl htailk)

/-- The signed homogeneous local bound follows from the positive theorem for
the original solution and its negation. No sign or source-norm premise is
added to the public PDE statement. -/
theorem publicWeak_unit_homogeneous_signed_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (u : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1) 0)
            (Ω ∩ Metric.ball (0 : Space d) 1) u (fun _ => 0) →
          u =ᵐ[volume.restrict
            (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
          ∀ H : ℝ, 0 ≤ H →
            (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
              tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
            ∀ᵐ z ∂volume.restrict
              (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2)),
              |u z| ≤ C * ((eLpNorm u 2 (volume.restrict
                (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  obtain ⟨C, hC, hpositive⟩ :=
    publicWeak_unit_homogeneous_positive_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u hweak hzero H hH htail
  let I : Set ℝ := Ioo (-1) 0
  let D : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) 1
  let Qhalf : Set (SpaceTime d) :=
    Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  let μQ1 : Measure (SpaceTime d) := volume.restrict
    (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)
  have hupper := hpositive Ω hΩ K hK u hweak hzero H hH htail
  have hweakNegRaw := publicWeak_neg s K I D u (fun _ => 0) hweak
  have hweakNeg : IsWeakSolution s K I D (fun z => -u z) (fun _ => 0) := by
    simpa only [neg_zero] using hweakNegRaw
  have hzeroNeg : (fun z => -u z) =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 := by
    filter_upwards [hzero] with z hz
    change -u z = 0
    rw [hz]
    norm_num
  have htailNeg : ∀ᵐ t ∂volume.restrict I,
      tail s (1 / 2) (0 : Space d) (fun z => -u z) t ≤ ENNReal.ofReal H := by
    simpa only [tail_neg] using htail
  have hnegative := hpositive Ω hΩ K hK (fun z => -u z)
    hweakNeg hzeroNeg H hH htailNeg
  have hnormNeg : (eLpNorm (fun z => -u z) 2 μQ1).toReal =
      (eLpNorm u 2 μQ1).toReal := by
    change (eLpNorm (-u) 2 μQ1).toReal = (eLpNorm u 2 μQ1).toReal
    rw [eLpNorm_neg]
  have hnegative' : (fun z => -u z) ≤ᵐ[volume.restrict Qhalf] fun _ =>
      C * ((eLpNorm u 2 μQ1).toReal + H) := by
    change (fun z => -u z) ≤ᵐ[volume.restrict Qhalf] fun _ =>
      C * ((eLpNorm (fun z => -u z) 2 μQ1).toReal + H) at hnegative
    rw [hnormNeg] at hnegative
    exact hnegative
  change u ≤ᵐ[volume.restrict Qhalf] fun _ =>
    C * ((eLpNorm u 2 μQ1).toReal + H) at hupper
  filter_upwards [hupper, hnegative'] with z huBound hnegBound
  apply abs_le.mpr
  constructor
  · change -(C * ((eLpNorm u 2 μQ1).toReal + H)) ≤ u z
    linarith only [hnegBound]
  · exact huBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
