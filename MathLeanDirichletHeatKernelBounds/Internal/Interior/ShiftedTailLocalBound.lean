/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailDyadicRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ModifiedLevelHeightIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalTailPrimitiveShift
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLevelMass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Modified-level local boundedness for unforced symmetric weak solutions on an open cylinder,
with the mixed `L∞_t L²_x` norm retained. See `Kassmann2024-v2-main.tex`, lines 779–793, and
`Kassmann2023-main.tex`, lines 508–531. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem shifted_local_bound_exponent (d s delta : ℝ)
    (hs : 0 < s) (hden : 0 < d + 2 * s)
    (hdelta : delta = 2 * s / (d + 2 * s)) :
    1 / (2 * delta) = (d + 2 * s) / (4 * s) := by
  rw [hdelta]
  field_simp [hs.ne', hden.ne']
  ring

/-- Scalar normalization only: the PDE context is deliberately absent. -/
private theorem shifted_local_bound_half_height (N K tau alpha A : ℝ)
    (htau : 0 < tau) :
    2 * ((tau / 2) * N + K * (tau / 2) ^ (-alpha) * Real.sqrt A) =
      tau * N + (2 ^ (1 + alpha) * K) * tau ^ (-alpha) * Real.sqrt A := by
  have hp : (tau / 2) ^ (-alpha) = tau ^ (-alpha) * (2 : ℝ) ^ alpha := by
    rw [Real.div_rpow htau.le (by norm_num : (0 : ℝ) ≤ 2) (-alpha),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have htwo : (2 : ℝ) ^ (1 + alpha) = 2 * (2 : ℝ) ^ alpha := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hp, htwo]
  ring

/-- Actual modified-level local boundedness, with the original mixed norm
still present as a quantity. The data constants precede the kernel, solution,
tail exponent and every interpolation parameter. Original extended-tail
finiteness and the PDE internally produce every mass, norm and primitive
input. In particular no positive-height or recurrence premise is supplied. -/
theorem publicWeak_original_shiftedTail_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cstatic : ℝ, 0 < Cstatic ∧ ∃ Cdata : ℝ, 0 < Cdata ∧
    ∃ alpha : ℝ, alpha = ((d : ℝ) + 2 * s) / (4 * s) ∧ 0 < alpha ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let N : ℝ := (mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u).toReal
    let Qouter : Set (SpaceTime d) :=
      Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (3 / 4)
    let A : ℝ := ∫ z in Qouter, u z ^ 2
    let T : ℝ := ∫ t in Ioo (-1 : ℝ) 0, (tail s 1 0 u t).toReal
    let Qhalf : Set (SpaceTime d) :=
      Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
    mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u < ∞ ∧
    0 ≤ N ∧ Integrable (fun z => u z ^ 2) (volume.restrict Qouter) ∧ 0 ≤ A ∧
    (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0), tail s 1 0 u t < ∞) ∧
    MemLp (fun t => (tail s 1 0 u t).toReal) 2
      (volume.restrict (Ioo (-1 : ℝ) 0)) ∧
    Integrable (fun t => (tail s 1 0 u t).toReal)
      (volume.restrict (Ioo (-1 : ℝ) 0)) ∧ 0 ≤ T ∧
    ∀ tau : ℝ, 0 < tau → tau ≤ 1 →
      (u ≤ᵐ[volume.restrict Qhalf] fun _ =>
        tau * N + Cdata * tau ^ (-alpha) * Real.sqrt A + Cstatic * T) ∧
      eLpNorm u ∞ (volume.restrict Qhalf) ≤
        ENNReal.ofReal (tau * N + Cdata * tau ^ (-alpha) * Real.sqrt A + Cstatic * T) ∧
      eLpNorm u ∞ (volume.restrict Qhalf) < ∞ := by
  -- Select one common primitive coefficient and the entire PDE recurrence
  -- factory before the kernel, solution, tail exponent and tau.
  obtain ⟨Cstatic, hCstatic, Cstep, _hCstep, delta, hdeltaEq, hdelta, _hdelta1,
    kappa, _hkappaEq, _hkappa, Citer, _hCiterEq, hCiter, b, _hbEq, hb, hPDE⟩ :=
    publicWeak_original_shiftedTail_dyadic_recurrence_exists
      hd hs0 hs1 hds hlambda hLambda
  obtain ⟨Kheight, hKheight, hheight⟩ :=
    modifiedLevel_height_iteration_exists Citer b delta hCiter hb hdelta
  let alpha : ℝ := 1 / (2 * delta)
  let Cdata : ℝ := 2 ^ (1 + alpha) * Kheight
  have hAlpha : 0 < alpha := div_pos zero_lt_one (mul_pos zero_lt_two hdelta)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAlphaEq : alpha = ((d : ℝ) + 2 * s) / (4 * s) :=
    shifted_local_bound_exponent (d : ℝ) s delta hs0 (by positivity) hdeltaEq
  have hCdata : 0 < Cdata :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hKheight
  have hexponent : -1 / (2 * delta) = -alpha := by dsimp only [alpha]; ring
  refine ⟨Cstatic, hCstatic, Cdata, hCdata, alpha, hAlphaEq, hAlpha, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail N Qouter A T Qhalf
  let H : ℝ → ℝ := fun t => Cstatic * ∫ q in (-1 : ℝ)..t, (tail s 1 0 u q).toReal
  let v : SpaceTime d → ℝ := fun z => u z - H z.1
  have hactual := hPDE K hK u hu hu0 pTail hpTail htail
  change ContinuousOn H (Icc (-1) 0) ∧ _ at hactual
  obtain ⟨_hHcont, _hH0, hNfin, hN0, hAint, hA0, hdyadic⟩ := hactual
  obtain ⟨hTfin, hT2, _hHcont', _hHstart, hHcap, hv, _hv1, _hf, _hvtail, _hvtail2⟩ :=
    publicWeak_original_tailPrimitive_shift_data hd hs0 hs1 Cstatic hCstatic.le
      K u hu hu0 pTail hpTail htail
  let : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hTint : Integrable (fun t => (tail s 1 0 u t).toReal)
      (volume.restrict (Ioo (-1 : ℝ) 0)) :=
    memLp_one_iff_integrable.mp (hT2.mono_exponent (by norm_num))
  have hT0 : 0 ≤ T := integral_nonneg fun _ => ENNReal.toReal_nonneg
  have hhalfPow : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (mul_nonneg zero_le_two hs0.le)
  have hhalfTime : Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg hhalfPow) le_rfl
  have hhalfGlobal : Qhalf ⊆ Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)) :=
    prod_mono hhalfTime (subset_univ _)
  have hhalfOuterPow : (1 / 2 : ℝ) ^ (2 * s) ≤ (3 / 4 : ℝ) ^ (2 * s) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (mul_nonneg zero_le_two hs0.le)
  have hhalfOuter : Qhalf ⊆ Qouter :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg hhalfOuterPow) le_rfl)
      (Metric.ball_subset_ball (by norm_num))
  have hhalfMeas : MeasurableSet Qhalf :=
    measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have huMeas : AEStronglyMeasurable u (volume.restrict Qhalf) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono hhalfGlobal le_rfl)
  have hvMeas : AEStronglyMeasurable v (volume.restrict Qhalf) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono hhalfGlobal le_rfl)
  have huHalf0 : ∀ᵐ z ∂volume.restrict Qhalf, 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset hhalfGlobal hu0
  refine And.intro hNfin (And.intro hN0 (And.intro hAint (And.intro hA0
    (And.intro hTfin (And.intro hT2 (And.intro hTint (And.intro hT0 ?_)))))))
  intro tau htau htau1
  let B : ℝ := tau * N + Cdata * tau ^ (-alpha) * Real.sqrt A + Cstatic * T
  have hB0 : 0 ≤ B :=
    add_nonneg (add_nonneg (mul_nonneg htau.le hN0)
      (mul_nonneg (mul_nonneg hCdata.le (Real.rpow_nonneg htau.le _))
        (Real.sqrt_nonneg A))) (mul_nonneg hCstatic.le hT0)
  have hbound : u ≤ᵐ[volume.restrict Qhalf] fun _ => B := by
    by_cases hAzero : A = 0
    · -- No positive iteration height is needed when actual square mass is zero.
      have hsqZero : (fun z => u z ^ 2) =ᵐ[volume.restrict Qouter] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (u z)) hAint).mp hAzero
      have huZeroOuter : u =ᵐ[volume.restrict Qouter] 0 := by
        filter_upwards [hsqZero] with z hz
        exact sq_eq_zero_iff.mp hz
      have huZeroHalf : u =ᵐ[volume.restrict Qhalf] 0 :=
        ae_restrict_of_ae_restrict_of_subset hhalfOuter huZeroOuter
      filter_upwards [huZeroHalf] with z hz
      exact hz.le.trans hB0
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
      let eta : ℝ := tau / 2
      have heta : 0 < eta := div_pos htau zero_lt_two
      have heta1 : eta ≤ 1 := by dsimp only [eta]; linarith only [htau1]
      let M : ℝ := eta * N + Kheight * eta ^ (-1 / (2 * delta)) * Real.sqrt A
      have hM : 0 < M :=
        add_pos_of_nonneg_of_pos (mul_nonneg heta.le hN0)
          (mul_pos (mul_pos hKheight (Real.rpow_pos_of_pos heta _))
            (Real.sqrt_pos.mpr hApos))
      let radius : ℕ → ℝ := fun n => 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
      let level : ℕ → ℝ := fun n => M + M * (1 - (1 / 2 : ℝ) ^ n)
      let Q : ℕ → Set (SpaceTime d) := fun n =>
        Ioo (-(radius n) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (radius n)
      let Y : ℕ → ℝ := fun n => ∫ z in Q n, levelPositivePart (level n) (v z) ^ 2
      have hdata := hdyadic M hM
      change radius 0 = 5 / 8 ∧ level 0 = M ∧ _ at hdata
      obtain ⟨_hr0, _hl0, _hrlim, _hllim, hY0, hsteps⟩ := hdata
      have hleaf (n : ℕ) : Qhalf ⊆ Q n ∧ level n ≤ 2 * M ∧
          Integrable (fun z => levelPositivePart (level n) (v z) ^ 2)
            (volume.restrict (Q n)) ∧ 0 ≤ Y n ∧
          Y (n + 1) ≤ Citer * M ^ (-2 * delta) * (1 + N / M) * b ^ n *
            (Y n) ^ (1 + delta) := by
        obtain ⟨_hrnext, _hrdec, _hrupper, _hrgap, _hlower, hldec, hlupper,
          _hlgap, hsubset, _hLp, hint, hY, hrec⟩ := hsteps n
        exact ⟨hsubset, (hldec.trans hlupper).le, hint, hY, hrec⟩
      have hlimit : Tendsto Y atTop (nhds 0) :=
        (hheight N A eta hN0 hA0 heta heta1 hM Y
          (fun n => (hleaf n).2.2.2.1) hY0 (fun n => (hleaf n).2.2.2.2)).2
      let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in Q n,
        ENNReal.ofReal (levelPositivePart (level n) (v z) ^ 2)
      have hmassEq (n : ℕ) : mass n = ENNReal.ofReal (Y n) :=
        (ofReal_integral_eq_lintegral_ofReal (hleaf n).2.2.1
          (Eventually.of_forall fun z => sq_nonneg (levelPositivePart (level n) (v z)))).symm
      -- Actual ENNReal mass finiteness precedes every toReal limit conversion.
      have hmassFinite (n : ℕ) : mass n < ∞ := by
        rw [hmassEq n]
        exact ENNReal.ofReal_lt_top
      have hmassReal (n : ℕ) : (mass n).toReal = Y n := by
        rw [hmassEq n, ENNReal.toReal_ofReal ((hleaf n).2.2.2.1)]
      have hmassLimit : Tendsto (fun n => (mass n).toReal) atTop (nhds 0) := by
        simpa only [hmassReal] using hlimit
      have hvBound : v ≤ᵐ[volume.restrict Qhalf] fun _ => 2 * M :=
        ae_le_of_level_mass_tendsto_zero volume Qhalf Q
          (fun n => (hleaf n).1) v hvMeas level (2 * M)
          (fun n => (hleaf n).2.1) hmassFinite hmassLimit
      have hMnormalize : 2 * M = tau * N + Cdata * tau ^ (-alpha) * Real.sqrt A := by
        dsimp only [M, eta]
        rw [hexponent]
        exact shifted_local_bound_half_height N Kheight tau alpha A htau
      filter_upwards [hvBound, ae_restrict_mem hhalfMeas] with z hz hzin
      have hzt : z.1 ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self (hhalfTime hzin.1)
      have hHbound : H z.1 ≤ Cstatic * T := (hHcap z.1 hzt).2
      calc
        u z = v z + H z.1 := (sub_add_cancel _ _).symm
        _ ≤ 2 * M + Cstatic * T := add_le_add hz hHbound
        _ = B := by rw [hMnormalize]
  have habs : ∀ᵐ z ∂volume.restrict Qhalf, ‖u z‖ ≤ B := by
    filter_upwards [hbound, huHalf0] with z hz hz0
    simpa only [Real.norm_eq_abs, abs_of_nonneg hz0] using hz
  have hnorm : eLpNorm u ∞ (volume.restrict Qhalf) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top huMeas]
    exact eLpNormEssSup_le_of_ae_bound habs
  exact And.intro hbound (And.intro hnorm (hnorm.trans_lt ENNReal.ofReal_lt_top))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
