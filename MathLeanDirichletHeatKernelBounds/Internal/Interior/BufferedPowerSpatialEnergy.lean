/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerSpatialCoercivity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Buffered spatial power energy for a supplied cutoff. The local mass
is on `B(R)` and the cutoff support is in `B(R-delta)`, with radial profile
at the positive gap `delta ≤ R`. The signed exterior split follows KW2022I, MSgen, lines 1298–1425.
No PDE identity or Harnack conclusion is used here. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal

private theorem measurable_rpow_of_positive {d : ℕ} {f : Space d → ℝ}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    Measurable (fun x => f x ^ p) := by
  have hEq : (fun x => f x ^ p) = fun x => Real.exp (p * Real.log (f x)) := by
    funext x
    simpa only [mul_comm] using Real.rpow_def_of_pos (hpos x) p
  rw [hEq]
  exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hf))

/-- Retain the scalar cutoff error before converting the main term to the
energy of the product. Its coefficient has no inverse power of `theta`. -/
private theorem buffered_power_scalar_signed_lower (a b theta tauA tauB : ℝ)
    (ha : 0 < a) (hb : 0 < b) (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB)
    (htheta : theta < 1) :
    -(1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * (a ^ theta + b ^ theta) ≤
      -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) := by
  have hscalar := power_cutoff_coercivity a b theta tauA tauB
    ha hb htauA htauB htheta
  have hden : 0 < 1 - theta := sub_pos.mpr htheta
  have hcoeff : 0 ≤ powerCutoffMainCoeff theta := by
    by_cases hzero : theta = 0
    · rw [powerCutoffMainCoeff, ite_eq_left hzero]
    · rw [powerCutoffMainCoeff, ite_eq_right hzero]
      exact div_nonneg (mul_nonneg (by norm_num) hden.le) (sq_nonneg theta)
  have hmain : 0 ≤ powerCutoffMainCoeff theta * (min tauA tauB) ^ 2 *
      (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 :=
    mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (sq_nonneg _)
  calc
    _ = 0 - (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 *
        (a ^ theta + b ^ theta) := by ring
    _ ≤ powerCutoffMainCoeff theta * (min tauA tauB) ^ 2 *
        (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 -
          (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 *
            (a ^ theta + b ^ theta) := sub_le_sub_right hmain _
    _ ≤ _ := hscalar

private theorem buffered_power_cutoff_zero {d : ℕ}
    (x₀ : Space d) {R delta : ℝ} (hdelta : 0 < delta) (eta : Space d → ℝ)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R - delta))
    {x : Space d} (hx : x ∉ Metric.ball x₀ R) : eta x = 0 := by
  by_contra hne
  have hi : dist x x₀ < R - delta := hsupport hne
  exact hx (show dist x x₀ < R by linarith only [hi, hdelta])

private theorem buffered_power_support_gap {d : ℕ}
    (x₀ : Space d) {R delta : ℝ} (_hR : 0 < R) (_hdeltaR : delta ≤ R)
    {x y : Space d} (hx : x ∈ Metric.ball x₀ (R - delta))
    (hy : y ∉ Metric.ball x₀ R) : delta ≤ ‖x - y‖ := by
  have hi : dist x x₀ < R - delta := hx
  have ho : R ≤ dist y x₀ := le_of_not_gt hy
  have htri := dist_triangle y x x₀
  have hnorm : dist y x = ‖x - y‖ := by
    rw [dist_eq_norm, show y - x = -(x - y) by abel, norm_neg]
  rw [hnorm] at htri
  linarith only [hi, ho, htri]

/-- The cutoff product is pointwise dominated by the local indicator. -/
private theorem bufferedCutoff_mul_indicator_sq_le {d : ℕ}
    (x₀ : Space d) {R delta : ℝ} (hdelta : 0 < delta) (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R - delta))
    (G : Space d → ℝ) (x : Space d) :
    (eta x * G x) ^ 2 ≤
      ((Metric.ball x₀ R).indicator G x) ^ 2 := by
  let B : Set (Space d) := Metric.ball x₀ R
  by_cases hx : x ∈ B
  · have hηsq : eta x ^ 2 ≤ 1 := by
      rcases hrange x with ⟨hη0, hη1⟩
      nlinarith
    calc
      (eta x * G x) ^ 2 = eta x ^ 2 * (G x) ^ 2 := by ring
      _ ≤ 1 * (G x) ^ 2 :=
        mul_le_mul_of_nonneg_right hηsq (sq_nonneg (G x))
      _ = (B.indicator G x) ^ 2 := by
        rw [Set.indicator_of_mem hx, one_mul]
  · have hηx := buffered_power_cutoff_zero x₀ hdelta eta hsupport hx
    simp [B, hx, hηx]

/-- A point crossing the outer ball sees only the exterior radial kernel. -/
private theorem bufferedCutoff_gagliardo_sq_cross_le {d : ℕ}
    (s : ℝ) (x₀ : Space d) {R delta : ℝ}
    (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (eta : Space d → ℝ) (hrange : ∀ z, eta z ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R - delta))
    (G : Space d → ℝ) (x y : Space d)
    (hx : x ∈ Metric.ball x₀ R)
    (hy : y ∉ Metric.ball x₀ R) :
    (gagliardoDifference s (fun z => eta z * G z) (x, y)) ^ 2 ≤
      ((Metric.ball x₀ R).indicator G x) ^ 2 *
        cutoffEnergyRadialMajorant s delta (x - y) := by
  let B : Set (Space d) := Metric.ball x₀ R
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hy hx
  have hηy : eta y = 0 :=
    buffered_power_cutoff_zero x₀ hdelta eta hsupport hy
  by_cases hηx : eta x = 0
  · calc
      (gagliardoDifference s (fun z => eta z * G z) (x, y)) ^ 2 = 0 := by
        simp [gagliardoDifference, hηx, hηy]
      _ ≤ (B.indicator G x) ^ 2 *
          cutoffEnergyRadialMajorant s delta (x - y) :=
        mul_nonneg (sq_nonneg _) (cutoffEnergyRadialMajorant_nonneg s delta _)
  · have hxSupport : x ∈ Function.support eta := by
      change eta x ≠ 0
      exact hηx
    have hfar : delta ≤ ‖x - y‖ :=
      buffered_power_support_gap x₀ hR hdeltaR (hsupport hxSupport) hy
    have hnorm : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let q : ℝ := (d : ℝ) + 2 * s
    have hden : 0 < ‖x - y‖ ^ q := Real.rpow_pos_of_pos hnorm q
    have hnum := bufferedCutoff_mul_indicator_sq_le
      x₀ hdelta eta hrange hsupport G x
    rw [gagliardoDifference_sq]
    simp only [hηy, zero_mul, sub_zero]
    calc
      (eta x * G x) ^ 2 / ‖x - y‖ ^ q ≤
          (B.indicator G x) ^ 2 / ‖x - y‖ ^ q :=
        div_le_div_of_nonneg_right hnum hden.le
      _ = (B.indicator G x) ^ 2 *
          cutoffEnergyRadialMajorant s delta (x - y) := by
        rw [cutoffEnergyRadialMajorant_far s hdelta hfar]
        rw [show -(d : ℝ) - 2 * s = -q by dsimp [q]; ring,
          Real.rpow_neg hnorm.le]
        ring

/-- A measurable nested cutoff globalizes local L² without global measurability
of its input. -/
private theorem bufferedCutoff_mul_memLp_of_ball {d : ℕ}
    (x₀ : Space d) {R delta : ℝ} (hdelta : 0 < delta) (eta : Space d → ℝ)
    (hηmeas : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R - delta))
    (G : Space d → ℝ)
    (hG : MemLp G 2
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ R))) :
    MemLp (fun x => eta x * G x) 2 (volume : Measure (Space d)) := by
  let B : Set (Space d) := Metric.ball x₀ R
  have hB : MeasurableSet B := by
    dsimp [B]
    exact Metric.isOpen_ball.measurableSet
  have hGglobal : MemLp (B.indicator G) 2 (volume : Measure (Space d)) :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hG
  have heq : (fun x => eta x * G x) = (fun x => eta x * B.indicator G x) := by
    funext x
    by_cases hx : x ∈ B
    · simp [B, hx]
    · have hηx := buffered_power_cutoff_zero x₀ hdelta eta hsupport hx
      simp [B, hx, hηx]
  have hmeas : AEStronglyMeasurable (fun x => eta x * G x)
      (volume : Measure (Space d)) := by
    rw [heq]
    exact hηmeas.aestronglyMeasurable.mul hGglobal.aestronglyMeasurable
  have hbound : ∀ x, ‖eta x * G x‖ ≤ ‖B.indicator G x‖ := by
    intro x
    by_cases hx : x ∈ B
    · have hη := hrange x
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1,
        Set.indicator_of_mem hx, one_mul] using
        (mul_le_of_le_one_left (abs_nonneg (G x)) hη.2)
    · have hηx := buffered_power_cutoff_zero x₀ hdelta eta hsupport hx
      simp [Set.indicator_of_notMem hx, hηx]
  exact hGglobal.norm.mono' hmeas (Filter.Eventually.of_forall hbound)

variable {d : ℕ}

private theorem buffered_power_inside_bounds
    {d : ℕ} {s lambda Lambda theta delta M : ℝ} {B : Set (Space d)}
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (t : ℝ)
    (htheta : theta < 1) (htheta0 : theta ≠ 0) (hM : 0 < M)
    (U τ V : Space d → ℝ) (hUpos : ∀ x, 0 < U x)
    (hrange : ∀ x, τ x ∈ Icc (0 : ℝ) 1)
    (hVx : ∀ x ∈ B, (V x) ^ 2 = U x ^ theta)
    (hcut : ∀ x y : Space d, (τ x - τ y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      M * cutoffEnergyRadialMajorant s delta (x - y)) :
    let qθ := (1 - theta) / theta ^ 2
    let Bθ := 1 + 2 / (1 - theta)
    let Qθ := 2 * qθ + Bθ
    let radial := fun z : Space d × Space d => cutoffEnergyRadialMajorant s delta (z.1 - z.2)
    let cross := fun z : Space d × Space d =>
      (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
    let Pscalar := fun z : Space d × Space d =>
      -(U z.1 - U z.2) *
        ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
          (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
    let F := fun z : Space d × Space d => Pscalar z * (K t z.1 z.2).toReal
    let W := fun x => τ x * U x ^ (theta / 2)
    (∀ z ∈ B ×ˢ B, -Lambda * Bθ * M * cross z ≤ F z) ∧
    (∀ z ∈ B ×ˢ B, (lambda * qθ) * (gagliardoDifference s W z) ^ 2 ≤
      F z + ((Lambda * Qθ * M) * cross z)) := by
  let P := B ×ˢ B
  let qθ : ℝ := (1 - theta) / theta ^ 2
  let Bθ : ℝ := 1 + 2 / (1 - theta)
  let Qθ : ℝ := 2 * qθ + Bθ
  let cθ : ℝ := lambda * qθ
  let W : Space d → ℝ := fun x => τ x * U x ^ (theta / 2)
  let Pscalar : Space d × Space d → ℝ := fun z =>
    -(U z.1 - U z.2) *
      ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
        (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
  let F : Space d × Space d → ℝ := fun z => Pscalar z * (K t z.1 z.2).toReal
  let radial : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let cross : Space d × Space d → ℝ := fun z =>
    (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
  let err : Space d × Space d → ℝ := fun z =>
    (Lambda * Qθ * M) * cross z
  have hqPos : 0 < qθ := by
    dsimp [qθ]
    exact div_pos (sub_pos.mpr htheta) (sq_pos_of_ne_zero htheta0)
  have hBPos : 0 < Bθ := by dsimp [Bθ]; positivity
  have hQPos : 0 < Qθ := by dsimp [Qθ]; positivity
  have hLambdaPos : 0 < Lambda := hlambda.trans_le hLambda
  have hCrossNonneg (z : Space d × Space d) : 0 ≤ cross z := by
    have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
    exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
      (mul_nonneg (sq_nonneg _) hrad)
  have hInsideCoarse (z : Space d × Space d) (hz : z ∈ P) :
      -Lambda * Bθ * M * cross z ≤ F z := by
    rcases hz with ⟨hx, hy⟩
    by_cases hxy : z.1 = z.2
    · have hFzero : F z = 0 := by simp [F, Pscalar, hxy]
      rw [hFzero]
      have hnonneg : 0 ≤ Lambda * Bθ * M * cross z :=
        mul_nonneg (mul_nonneg (mul_nonneg hLambdaPos.le hBPos.le) hM.le)
          (hCrossNonneg z)
      calc
        _ = -(Lambda * Bθ * M * cross z) := by ring
        _ ≤ 0 := neg_nonpos.mpr hnonneg
    · have hscalar : -Bθ * (τ z.1 - τ z.2) ^ 2 *
          (U z.1 ^ theta + U z.2 ^ theta) ≤ Pscalar z :=
        buffered_power_scalar_signed_lower (U z.1) (U z.2) theta (τ z.1) (τ z.2)
          (hUpos z.1) (hUpos z.2) (hrange z.1).1 (hrange z.2).1 htheta
      have hk := kernel_toReal_bounds hK hlambda hLambda t hxy
      have hKernelErr : (τ z.1 - τ z.2) ^ 2 * (K t z.1 z.2).toReal ≤
          Lambda * M * radial z := by
        calc
          _ ≤ (τ z.1 - τ z.2) ^ 2 *
              (Lambda / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
          _ = Lambda * ((τ z.1 - τ z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ Lambda * (M * radial z) :=
            mul_le_mul_of_nonneg_left (hcut z.1 z.2) hLambdaPos.le
          _ = _ := by ring
      have hsum : 0 ≤ U z.1 ^ theta + U z.2 ^ theta :=
        add_nonneg (Real.rpow_nonneg (hUpos z.1).le _)
          (Real.rpow_nonneg (hUpos z.2).le _)
      have hscaled := mul_le_mul_of_nonneg_left hKernelErr
        (mul_nonneg hBPos.le hsum)
      have hpair := mul_le_mul_of_nonneg_right hscalar
        (ENNReal.toReal_nonneg : 0 ≤ (K t z.1 z.2).toReal)
      calc
        -Lambda * Bθ * M * cross z =
            -(Bθ * (U z.1 ^ theta + U z.2 ^ theta) *
              (Lambda * M * radial z)) := by
          dsimp only [cross]
          rw [hVx z.1 hx, hVx z.2 hy]
          ring
        _ ≤ -(Bθ * (U z.1 ^ theta + U z.2 ^ theta) *
            ((τ z.1 - τ z.2) ^ 2 * (K t z.1 z.2).toReal)) := neg_le_neg hscaled
        _ = (-Bθ * (τ z.1 - τ z.2) ^ 2 *
            (U z.1 ^ theta + U z.2 ^ theta)) * (K t z.1 z.2).toReal := by ring
        _ ≤ F z := hpair
  have hInsidePoint (z : Space d × Space d) (hz : z ∈ P) :
      cθ * (gagliardoDifference s W z) ^ 2 ≤ F z + err z := by
    rcases hz with ⟨hx, hy⟩
    have hτx := (hrange z.1)
    have hτy := (hrange z.2)
    have hscalar := power_cutoff_product_coercivity (U z.1) (U z.2) theta (τ z.1) (τ z.2)
      (hUpos z.1) (hUpos z.2) hτx.1 hτy.1 htheta htheta0
    by_cases hxy : z.1 = z.2
    · have hD : (gagliardoDifference s W z) ^ 2 = 0 := by
        simp only [gagliardoDifference, hxy, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0)]
      have hFzero : F z = 0 := by simp [F, Pscalar, hxy]
      have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
      have herr : 0 ≤ err z := by
        dsimp [err, cross]
        positivity
      rw [hD, hFzero, mul_zero, zero_add]
      exact herr
    · have hk := kernel_toReal_bounds hK hlambda hLambda t hxy
      have hscalar' : qθ *
          (τ z.1 * U z.1 ^ (theta / 2) - τ z.2 * U z.2 ^ (theta / 2)) ^ 2 ≤
          Pscalar z + Qθ * (τ z.1 - τ z.2) ^ 2 *
            (U z.1 ^ theta + U z.2 ^ theta) := by
        dsimp [qθ, Qθ, Bθ, Pscalar]
        nlinarith only [hscalar]
      have hinc := hcut z.1 z.2
      have hdelta : 0 ≤ (τ z.1 - τ z.2) ^ 2 := sq_nonneg _
      have hsum : 0 ≤ U z.1 ^ theta + U z.2 ^ theta :=
        add_nonneg (Real.rpow_nonneg (hUpos z.1).le _) (Real.rpow_nonneg (hUpos z.2).le _)
      have hmain : 0 ≤ qθ *
          (τ z.1 * U z.1 ^ (theta / 2) - τ z.2 * U z.2 ^ (theta / 2)) ^ 2 := by
        positivity
      have hpairk := mul_le_mul_of_nonneg_right hscalar'
        (ENNReal.toReal_nonneg : 0 ≤ (K t z.1 z.2).toReal)
      have hKernelErr : (τ z.1 - τ z.2) ^ 2 * (K t z.1 z.2).toReal ≤
          Lambda * M * radial z := by
        calc
          _ ≤ (τ z.1 - τ z.2) ^ 2 * (Lambda /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
              mul_le_mul_of_nonneg_left hk.2 hdelta
          _ = Lambda * ((τ z.1 - τ z.2) ^ 2 /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ Lambda * (M * radial z) := by
              exact mul_le_mul_of_nonneg_left hinc (le_of_lt hLambdaPos)
          _ = _ := by dsimp [radial]; ring
      have hErrK := mul_le_mul_of_nonneg_left hKernelErr
        (mul_nonneg hQPos.le hsum)
      have hmainK := mul_le_mul_of_nonneg_left hk.1 hmain
      have hD : (gagliardoDifference s W z) ^ 2 =
          (τ z.1 * U z.1 ^ (theta / 2) - τ z.2 * U z.2 ^ (theta / 2)) ^ 2 /
            ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
        rw [gagliardoDifference_sq]
      have hErrModel :
          Qθ * (U z.1 ^ theta + U z.2 ^ theta) * (Lambda * M * radial z) = err z := by
        dsimp only [err, cross]
        rw [hVx z.1 hx, hVx z.2 hy]
        ring
      calc
        cθ * (gagliardoDifference s W z) ^ 2 =
            qθ * (τ z.1 * U z.1 ^ (theta / 2) - τ z.2 * U z.2 ^ (theta / 2)) ^ 2 *
              (lambda / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
          rw [hD]
          dsimp only [cθ]
          ring
        _ ≤ qθ * (τ z.1 * U z.1 ^ (theta / 2) - τ z.2 * U z.2 ^ (theta / 2)) ^ 2 *
              (K t z.1 z.2).toReal := hmainK
        _ ≤ (Pscalar z + Qθ * (τ z.1 - τ z.2) ^ 2 *
              (U z.1 ^ theta + U z.2 ^ theta)) * (K t z.1 z.2).toReal := hpairk
        _ = F z + Qθ * (U z.1 ^ theta + U z.2 ^ theta) *
              ((τ z.1 - τ z.2) ^ 2 * (K t z.1 z.2).toReal) := by
          dsimp only [F]
          ring
        _ ≤ F z + Qθ * (U z.1 ^ theta + U z.2 ^ theta) *
              (Lambda * M * radial z) := add_le_add le_rfl hErrK
        _ = F z + err z := by rw [hErrModel]
  exact ⟨hInsideCoarse, hInsidePoint⟩

private theorem buffered_power_outside_bound
    {d : ℕ} {s lambda Lambda theta R delta : ℝ}
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (t : ℝ)
    (x₀ : Space d) (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (U τ V : Space d → ℝ) (hUpos : ∀ x, 0 < U x)
    (hrange : ∀ x, τ x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support τ ⊆ Metric.ball x₀ (R - delta))
    (hCutoffMass : ∀ x, (τ x) ^ 2 * U x ^ theta ≤ (V x) ^ 2) :
    let B := Metric.ball x₀ R
    let P := B ×ˢ B
    let radial := fun z : Space d × Space d => cutoffEnergyRadialMajorant s delta (z.1 - z.2)
    let cross := fun z : Space d × Space d =>
      (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
    let Pscalar := fun z : Space d × Space d =>
      -(U z.1 - U z.2) *
        ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
          (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
    let F := fun z : Space d × Space d => Pscalar z * (K t z.1 z.2).toReal
    ∀ z ∉ P, F z ≥ -Lambda * cross z := by
  let B := Metric.ball x₀ R
  let P := B ×ˢ B
  let Pscalar : Space d × Space d → ℝ := fun z =>
    -(U z.1 - U z.2) *
      ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
        (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
  let F : Space d × Space d → ℝ := fun z => Pscalar z * (K t z.1 z.2).toReal
  let radial : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let cross : Space d × Space d → ℝ := fun z =>
    (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
  have hLambdaPos : 0 < Lambda := hlambda.trans_le hLambda
  have hTauZero {x : Space d} (hx : x ∉ B) : τ x = 0 :=
    buffered_power_cutoff_zero x₀ hdelta τ hsupport hx
  have hOutsidePoint (z : Space d × Space d) (hz : z ∉ P) :
      F z ≥ -Lambda * cross z := by
    have hk0 : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    have hKbound (x y : Space d) (hxy : x ≠ y) (hgap : delta ≤ ‖x - y‖) :
        (K t x y).toReal ≤ Lambda * cutoffEnergyRadialMajorant s delta (x - y) := by
      have hku := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
      have hrad : 1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) =
          cutoffEnergyRadialMajorant s delta (x - y) := by
        rw [cutoffEnergyRadialMajorant_far s hdelta hgap]
        rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
          Real.rpow_neg (le_of_lt (lt_of_lt_of_le hdelta hgap))]
        ring
      calc
        _ ≤ Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := hku
        _ = Lambda * (1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
        _ = _ := by rw [hrad]
    have hZero (x : Space d) (hx : x ∉ B) : τ x = 0 := hTauZero hx
    have hPairError (x y : Space d) (hyout : y ∉ B) :
        Pscalar (x, y) ≥ -(τ x) ^ 2 * U x ^ theta := by
      have h := power_cutoff_pair_nonnegative_error_lower
        (U x) (U y) theta (τ x) (τ y) (hUpos x) (hUpos y)
        (hrange x).1 (hrange y).1
      rw [hZero y hyout] at h
      simpa only [Pscalar, hZero y hyout, zero_pow (by decide : 2 ≠ 0),
        zero_mul, sub_zero, zero_add, add_zero, neg_mul] using h
    by_cases hx : z.1 ∈ B
    · have hy : z.2 ∉ B := by
        intro hy
        exact hz ⟨hx, hy⟩
      by_cases hτ : τ z.1 = 0
      · have hτy := hZero z.2 hy
        have hFzero : F z = 0 := by simp [F, Pscalar, hτ, hτy]
        have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
        have hcross : 0 ≤ cross z := by
          dsimp [cross]
          exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
            (mul_nonneg (sq_nonneg _) hrad)
        rw [hFzero]
        have hΛcross : 0 ≤ Lambda * cross z :=
          mul_nonneg (le_of_lt hLambdaPos) hcross
        nlinarith only [hΛcross]
      · have hinner : z.1 ∈ Metric.ball x₀ (R - delta) := hsupport hτ
        have hgap : delta ≤ ‖z.1 - z.2‖ :=
          buffered_power_support_gap x₀ hR hdeltaR hinner hy
        have hxy : z.1 ≠ z.2 := by
          intro hEq
          exact hy (hEq ▸ hx)
        have hku := hKbound z.1 z.2 hxy hgap
        have hmass := hCutoffMass z.1
        have hp := hPairError z.1 z.2 hy
        have hmassK := mul_le_mul_of_nonneg_right hmass hk0
        have hKscaled := mul_le_mul_of_nonneg_left hku (by positivity :
          0 ≤ (V z.1) ^ 2)
        have hprod : (τ z.1) ^ 2 * U z.1 ^ theta * (K t z.1 z.2).toReal ≤
            (V z.1) ^ 2 * (Lambda * radial z) := by
          calc
            _ ≤ (V z.1) ^ 2 * (K t z.1 z.2).toReal := hmassK
            _ ≤ (V z.1) ^ 2 * (Lambda * radial z) := hKscaled
            _ = _ := by ring
        have hneg := neg_le_neg hprod
        have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
        have hcrossPos : 0 ≤ (V z.2) ^ 2 * radial z :=
          mul_nonneg (sq_nonneg _) hrad
        have hFbound : F z ≥ -Lambda * (V z.1) ^ 2 * radial z := by
          dsimp [F]
          calc
            Pscalar z * (K t z.1 z.2).toReal ≥
                (-(τ z.1) ^ 2 * U z.1 ^ theta) * (K t z.1 z.2).toReal :=
              mul_le_mul_of_nonneg_right hp hk0
            _ ≥ -Lambda * (V z.1) ^ 2 * radial z := by
              nlinarith only [hneg]
        dsimp [cross]
        nlinarith only [hFbound, hcrossPos, le_of_lt hLambdaPos]
    · have hy : z.2 ∈ B ∨ z.2 ∉ B := em _
      rcases hy with hy | hy
      · by_cases hτ : τ z.2 = 0
        · have hτx := hZero z.1 hx
          have hFzero : F z = 0 := by simp [F, Pscalar, hτ, hτx]
          have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
          have hcross : 0 ≤ cross z := by
            dsimp [cross]
            exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
              (mul_nonneg (sq_nonneg _) hrad)
          rw [hFzero]
          have hΛcross : 0 ≤ Lambda * cross z :=
            mul_nonneg (le_of_lt hLambdaPos) hcross
          nlinarith only [hΛcross]
        · have hinner : z.2 ∈ Metric.ball x₀ (R - delta) := hsupport hτ
          have hgap : delta ≤ ‖z.1 - z.2‖ := by
            simpa only [norm_sub_rev] using
              (buffered_power_support_gap x₀ hR hdeltaR hinner hx)
          have hxy : z.1 ≠ z.2 := by
            intro hEq
            exact hx (hEq.symm ▸ hy)
          have hku := hKbound z.1 z.2 hxy hgap
          have hmass := hCutoffMass z.2
          have hp : Pscalar z ≥ -(τ z.2) ^ 2 * U z.2 ^ theta := by
            have h := power_cutoff_pair_nonnegative_error_lower
              (U z.1) (U z.2) theta (τ z.1) (τ z.2)
              (hUpos z.1) (hUpos z.2)
              (hrange z.1).1
              (hrange z.2).1
            rw [hZero z.1 hx] at h
            simpa only [Pscalar, hZero z.1 hx, zero_pow (by decide : 2 ≠ 0),
              zero_mul, zero_sub, zero_add, add_zero, neg_mul] using h
          have hmassK := mul_le_mul_of_nonneg_right hmass hk0
          have hKscaled := mul_le_mul_of_nonneg_left hku (by positivity :
            0 ≤ (V z.2) ^ 2)
          have hprod : (τ z.2) ^ 2 * U z.2 ^ theta * (K t z.1 z.2).toReal ≤
              (V z.2) ^ 2 * (Lambda * radial z) := by
            calc
              _ ≤ (V z.2) ^ 2 * (K t z.1 z.2).toReal := hmassK
              _ ≤ (V z.2) ^ 2 * (Lambda * radial z) := hKscaled
              _ = _ := by ring
          have hneg := neg_le_neg hprod
          have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
          have hcrossPos : 0 ≤ (V z.1) ^ 2 * radial z :=
            mul_nonneg (sq_nonneg _) hrad
          have hFbound : F z ≥ -Lambda * (V z.2) ^ 2 * radial z := by
            dsimp [F]
            calc
              Pscalar z * (K t z.1 z.2).toReal ≥
                  (-(τ z.2) ^ 2 * U z.2 ^ theta) * (K t z.1 z.2).toReal :=
                mul_le_mul_of_nonneg_right hp hk0
              _ ≥ -Lambda * (V z.2) ^ 2 * radial z := by nlinarith only [hneg]
          dsimp [cross]
          nlinarith only [hFbound, hcrossPos, le_of_lt hLambdaPos]
      · have hτx := hZero z.1 hx
        have hτy := hZero z.2 hy
        have hFzero : F z = 0 := by simp [F, Pscalar, hτx, hτy]
        have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
        have hcross : 0 ≤ cross z := by
          dsimp [cross]
          exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
            (mul_nonneg (sq_nonneg _) hrad)
        rw [hFzero]
        have hΛcross : 0 ≤ Lambda * cross z :=
          mul_nonneg (le_of_lt hLambdaPos) hcross
        nlinarith only [hΛcross]
  exact hOutsidePoint

private theorem integrate_buffered_power_inequality
    {d : ℕ} {s cθ Lambda Lerr base energy : ℝ}
    (W : Space d → ℝ) (hWmeas : Measurable W)
    (P : Set (Space d × Space d)) (hP : MeasurableSet P)
    (F err cross : Space d × Space d → ℝ)
    (hcPos : 0 < cθ) (hLambdaNonneg : 0 ≤ Lambda)
    (hF : Integrable F volume) (hErr : Integrable err volume) (hCross : Integrable cross volume)
    (hErrNonneg : ∀ z, 0 ≤ err z) (hCrossNonneg : ∀ z, 0 ≤ cross z)
    (hInsidePoint : ∀ z ∈ P, cθ * (gagliardoDifference s W z) ^ 2 ≤ F z + err z)
    (hCrossPoint : ∀ z ∉ P, (gagliardoDifference s W z) ^ 2 ≤ cross z)
    (hOutsidePoint : ∀ z ∉ P, -Lambda * cross z ≤ F z)
    (hTotal : (∫ z, F z) = 2 * energy)
    (hErrEq : (∫ z, err z) = Lerr * base)
    (hCrossEq : (∫ z, cross z) = 2 * base) :
    Integrable (fun z : Space d × Space d => (gagliardoDifference s W z) ^ 2) volume ∧
      cθ * (∫ z : Space d × Space d, (gagliardoDifference s W z) ^ 2) ≤
        2 * energy + (Lerr + 2 * Lambda + 2 * cθ) * base := by
  let T : Space d × Space d → ℝ :=
    P.indicator (fun z => (F z + err z) / cθ) + Pᶜ.indicator cross
  have hInsideInt : Integrable (fun z : Space d × Space d =>
      (F z + err z) / cθ) volume := by
    exact (hF.add hErr).div_const cθ
  have hTInt : Integrable T volume := by
    have hFirst := hInsideInt.indicator hP
    have hSecond := hCross.indicator
      (hP.compl)
    dsimp [T]
    exact hFirst.add hSecond
  have hDmeas : AEStronglyMeasurable
      (fun z : Space d × Space d => (gagliardoDifference s W z) ^ 2) volume :=
    ((measurable_gagliardoDifference s hWmeas).pow_const 2).aestronglyMeasurable
  have hTpoint (z : Space d × Space d) :
      (gagliardoDifference s W z) ^ 2 ≤ T z := by
    by_cases hz : z ∈ P
    · have h := hInsidePoint z hz
      simp only [T, Pi.add_apply, Set.indicator_of_mem hz,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz), add_zero]
      exact (le_div_iff₀ hcPos).2 (by simpa only [mul_comm] using h)
    · have h := hCrossPoint z hz
      simp only [T, Pi.add_apply, Set.indicator_of_notMem hz,
        Set.indicator_of_mem (Set.mem_compl hz), zero_add]
      exact h
  have hDInt : Integrable
      (fun z : Space d × Space d => (gagliardoDifference s W z) ^ 2) volume := by
    apply Integrable.mono' hTInt hDmeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hTpoint z
  have hTIntegral :
      (∫ z : Space d × Space d, T z) =
        ((∫ z in P, F z) + (∫ z in P, err z)) / cθ +
          (∫ z in Pᶜ, cross z) := by
    have hscale :
        (∫ z in P, (F z + err z) / cθ) =
          ((∫ z in P, F z) + (∫ z in P, err z)) / cθ := by
      have hsum := integral_add (hF.integrableOn (s := P)) (hErr.integrableOn (s := P))
      have hfactor : (fun z : Space d × Space d => (F z + err z) / cθ) =
          fun z => cθ⁻¹ * (F z + err z) := by
        ext z
        simp only [div_eq_mul_inv]
        ring
      rw [hfactor, integral_const_mul, hsum]
      simp only [div_eq_mul_inv, mul_comm]
    dsimp [T]
    rw [integral_add
      (hInsideInt.indicator hP)
      (hCross.indicator (hP.compl)),
      integral_indicator hP,
      integral_indicator (hP.compl), hscale]
  have hDTotal :
      (∫ z : Space d × Space d, (gagliardoDifference s W z) ^ 2) ≤
        ∫ z : Space d × Space d, T z := integral_mono hDInt hTInt hTpoint
  have hErrInsideLe : (∫ z in P, err z) ≤ ∫ z : Space d × Space d, err z := by
    have hIndInt := hErr.indicator (hP)
    rw [← integral_indicator (hP)]
    apply integral_mono hIndInt hErr
    intro z
    by_cases hz : z ∈ P
    · simp [hz]
    · simp only [Set.indicator_of_notMem hz]
      exact hErrNonneg z
  have hCrossOutsideLe : (∫ z in Pᶜ, cross z) ≤ ∫ z : Space d × Space d, cross z := by
    have hIndInt := hCross.indicator (hP.compl)
    rw [← integral_indicator (hP.compl)]
    apply integral_mono hIndInt hCross
    intro z
    by_cases hz : z ∈ Pᶜ
    · simp [hz]
    · simp only [Set.indicator_of_notMem hz]
      exact hCrossNonneg z
  have hOutsideLower :
      -Lambda * (∫ z in Pᶜ, cross z) ≤ ∫ z in Pᶜ, F z := by
    have hint := setIntegral_mono_on
      ((hCross.const_mul (-Lambda)).integrableOn (s := Pᶜ))
      (hF.integrableOn (s := Pᶜ)) hP.compl
      (fun z hz => hOutsidePoint z hz)
    rwa [integral_const_mul] at hint
  have hSplit :
      (∫ z in P, F z) + (∫ z in Pᶜ, F z) = ∫ z : Space d × Space d, F z :=
    integral_add_compl (hP) hF
  have hErrUpper : (∫ z in P, err z) ≤ (Lerr) * base := by
    calc
      _ ≤ ∫ z : Space d × Space d, err z := hErrInsideLe
      _ = (Lerr) * base := hErrEq
  have hCrossOutUpper : (∫ z in Pᶜ, cross z) ≤ 2 * base := by
    calc
      _ ≤ ∫ z : Space d × Space d, cross z := hCrossOutsideLe
      _ = 2 * base := hCrossEq
  have hEnergyRaw :
      cθ * (∫ z : Space d × Space d, (gagliardoDifference s W z) ^ 2) ≤
        2 * energy +
          (Lerr + 2 * Lambda + 2 * cθ) * base := by
    have hScaled := mul_le_mul_of_nonneg_left hDTotal hcPos.le
    have hScaled' :
        cθ * (∫ z : Space d × Space d, (gagliardoDifference s W z) ^ 2) ≤
          (∫ z in P, F z) + (∫ z in P, err z) +
            cθ * (∫ z in Pᶜ, cross z) := by
      rw [hTIntegral] at hScaled
      have hcancel : cθ * (((∫ z in P, F z) + (∫ z in P, err z)) / cθ +
          (∫ z in Pᶜ, cross z)) =
          (∫ z in P, F z) + (∫ z in P, err z) +
            cθ * (∫ z in Pᶜ, cross z) := by
        field_simp [ne_of_gt hcPos]
      rw [hcancel] at hScaled
      exact hScaled
    have hCrossScaled := mul_le_mul_of_nonneg_left hCrossOutUpper hcPos.le
    have hErrorScale := mul_le_mul_of_nonneg_left hCrossOutUpper
      (add_nonneg (hLambdaNonneg) hcPos.le)
    rw [hTotal] at hSplit
    nlinarith only [hScaled', hSplit, hOutsideLower, hErrUpper,
      hCrossScaled, hErrorScale]
  exact ⟨hDInt, hEnergyRaw⟩

private theorem compare_buffered_power_budgets
    {lambda Lambda A M qθ Bθ mass value energy : ℝ}
    (hlambda : 0 < lambda) (hLambdaPos : 0 < Lambda) (hA : 0 < A) (hM : 0 < M)
    (hqPos : 0 < qθ) (hBOne : 1 ≤ Bθ) (hmass : 0 ≤ mass) :
    let Qθ := 2 * qθ + Bθ
    let facθ := qθ + Bθ
    let cθ := lambda * qθ
    let base := A * mass
    cθ * value ≤ 2 * energy + (2 * Lambda * Qθ * M + 2 * Lambda + 2 * cθ) * base →
    -Lambda * Bθ * M * base ≤ energy →
    (lambda * qθ / 4) * value ≤
      energy + (1 + A * (Lambda * (2 * M + 1) + lambda / 2)) * facθ * mass ∧
    -(1 + A * (Lambda * (2 * M + 1) + lambda / 2)) * Bθ * mass ≤ energy := by
  intro Qθ facθ cθ base hEnergyRaw hCoarseEnergy
  have hBPos : 0 < Bθ := zero_lt_one.trans_le hBOne
  have hAlpha : 0 < lambda * qθ / 4 := by positivity
  have hEnergyScaled :
      (lambda * qθ / 4) * value ≤
        energy +
          (Lambda * (Qθ * M + 1) + lambda * qθ / 2) * base := by
    have hbaseNonneg : 0 ≤ base := mul_nonneg hA.le hmass
    have hcoeff : lambda * qθ = cθ := rfl
    have hMain := hEnergyRaw
    rw [← hcoeff] at hMain
    have hdiff : 0 ≤ Qθ - Bθ := by dsimp only [Qθ]; linarith only [hqPos]
    have hslack : 0 ≤ Lambda * ((Qθ - Bθ) * M + 1) * base :=
      mul_nonneg (mul_nonneg hLambdaPos.le (by positivity)) hbaseNonneg
    have hBudget : 0 ≤ energy + Lambda * (Qθ * M + 1) * base := by
      nlinarith only [hCoarseEnergy, hslack]
    nlinarith only [hMain, hBudget]
  have hFactor :
      Lambda * (Qθ * M + 1) + lambda * qθ / 2 ≤
        (Lambda * (2 * M + 1) + lambda / 2) * facθ := by
    have hQ : Qθ ≤ 2 * facθ := by
      change 2 * qθ + Bθ ≤ 2 * (qθ + Bθ)
      linarith only [hBPos]
    have hfacOne : 1 ≤ facθ := by
      dsimp only [facθ]
      linarith only [hqPos, hBOne]
    have hqfac : qθ ≤ facθ := by
      change qθ ≤ qθ + Bθ
      exact le_add_of_nonneg_right hBPos.le
    have hQM := mul_le_mul_of_nonneg_right hQ hM.le
    have hLQM := mul_le_mul_of_nonneg_left hQM hLambdaPos.le
    have hLone := mul_le_mul_of_nonneg_left hfacOne hLambdaPos.le
    have hqTerm := mul_le_mul_of_nonneg_left hqfac (by positivity : 0 ≤ lambda / 2)
    calc
      _ = Lambda * (Qθ * M) + Lambda + (lambda / 2) * qθ := by ring
      _ ≤ Lambda * ((2 * facθ) * M) + Lambda * facθ + (lambda / 2) * facθ := by
        nlinarith only [hLQM, hLone, hqTerm]
      _ = (Lambda * (2 * M + 1) + lambda / 2) * facθ := by ring
  have hEnergyFinal :
      (lambda * qθ / 4) * value ≤
        energy +
          (1 + A * (Lambda * (2 * M + 1) + lambda / 2)) * facθ *
            mass := by
    have hscaleNonneg : 0 ≤ A * mass := mul_nonneg hA.le hmass
    have hcoef := mul_le_mul_of_nonneg_right hFactor hscaleNonneg
    have hslack : 0 ≤ facθ * mass := by positivity
    have hbound :
        (Lambda * (Qθ * M + 1) + lambda * qθ / 2) *
            (A * mass) ≤
          (1 + A * (Lambda * (2 * M + 1) + lambda / 2)) * facθ *
            mass := by
      calc
        _ ≤ (Lambda * (2 * M + 1) + lambda / 2) * facθ *
            (A * mass) := hcoef
        _ = (A * (Lambda * (2 * M + 1) + lambda / 2)) *
            (facθ * mass) := by ring
        _ ≤ (1 + A * (Lambda * (2 * M + 1) + lambda / 2)) *
            (facθ * mass) := by
              nlinarith only [hslack]
        _ = _ := by ring
    calc
      _ ≤ energy +
          (Lambda * (Qθ * M + 1) + lambda * qθ / 2) * base := hEnergyScaled
      _ ≤ _ := add_le_add le_rfl (by simpa only [base, mul_assoc] using hbound)
  have hCoarseFinal :
      -(1 + A * (Lambda * (2 * M + 1) + lambda / 2)) * Bθ *
          mass ≤
        energy := by
    have hMscale : M ≤ 2 * M + 1 := by linarith only [hM]
    have hDataScale : Lambda * M ≤ Lambda * (2 * M + 1) + lambda / 2 := by
      calc
        _ ≤ Lambda * (2 * M + 1) :=
          mul_le_mul_of_nonneg_left hMscale hLambdaPos.le
        _ ≤ _ := le_add_of_nonneg_right (by positivity : 0 ≤ lambda / 2)
    have hData : A * (Lambda * M) ≤
        1 + A * (Lambda * (2 * M + 1) + lambda / 2) := by
      calc
        _ ≤ A * (Lambda * (2 * M + 1) + lambda / 2) :=
          mul_le_mul_of_nonneg_left hDataScale hA.le
        _ ≤ _ := le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    have hscale : 0 ≤ Bθ * mass :=
      mul_nonneg hBPos.le
        hmass
    calc
      _ = -((1 + A * (Lambda * (2 * M + 1) + lambda / 2)) *
          (Bθ * mass)) := by ring
      _ ≤ -((A * (Lambda * M)) *
          (Bθ * mass)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hData hscale)
      _ = -Lambda * Bθ * M * base := by dsimp only [base]; ring
      _ ≤ energy := hCoarseEnergy
  exact ⟨hEnergyFinal, hCoarseFinal⟩

private theorem buffered_power_memLp_two
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {theta ε : ℝ} (htheta : theta < 1) (htheta0 : theta ≠ 0) (hε : 0 < ε)
    (U : X → ℝ) (hUmem : MemLp U 2 μ) (hεU : ∀ x, ε ≤ U x)
    (hGmeas : Measurable (fun x => U x ^ (theta / 2))) :
    MemLp (fun x => U x ^ (theta / 2)) 2 μ := by
  let G : X → ℝ := fun x => U x ^ (theta / 2)
  have hUpos (x : X) : 0 < U x := hε.trans_le (hεU x)
  have hHmem : MemLp (fun x => 1 + U x) 2 μ := (memLp_const (1 : ℝ)).add hUmem
  by_cases hthetaPos : 0 < theta
  · have hpow : ∀ x, G x ≤ 1 + U x := by
      intro x
      by_cases hUx : U x ≤ 1
      · calc
          G x ≤ 1 := Real.rpow_le_one (hUpos x).le hUx (by positivity)
          _ ≤ 1 + U x := by linarith [hUpos x]
      · have h1U : 1 ≤ U x := le_of_not_ge hUx
        calc
          G x ≤ U x := Real.rpow_le_self_of_one_le h1U (by linarith)
          _ ≤ 1 + U x := by linarith
    apply MemLp.of_le_mul (c := 1) hHmem hGmeas.aestronglyMeasurable
    filter_upwards [] with x
    have hGnonneg : 0 ≤ U x ^ (theta / 2) := Real.rpow_nonneg (hUpos x).le _
    have hHnonneg : 0 ≤ 1 + U x := add_nonneg zero_le_one (hUpos x).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg hGnonneg,
      abs_of_nonneg hHnonneg, one_mul] using hpow x
  · have hthetaNeg : theta < 0 := lt_of_le_of_ne (le_of_not_gt hthetaPos) htheta0
    let cε : ℝ := ε ^ (theta / 2)
    have hcε : 0 < cε := Real.rpow_pos_of_pos hε _
    have hconst : MemLp (fun _ : X => cε) 2 μ :=
      memLp_const cε
    apply MemLp.of_le_mul (c := 1) hconst hGmeas.aestronglyMeasurable
    filter_upwards [] with x
    have hpow : G x ≤ cε := by
      dsimp [G, cε]
      exact Real.rpow_le_rpow_of_nonpos hε (hεU x) (by linarith)
    have hGnonneg : 0 ≤ U x ^ (theta / 2) := Real.rpow_nonneg (hUpos x).le _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hGnonneg,
      Real.norm_eq_abs, abs_of_pos hcε, one_mul] using hpow

private theorem buffered_power_gagliardo_cross_le {d : ℕ} (s : ℝ) (x₀ : Space d)
    {R delta : ℝ} (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (τ : Space d → ℝ) (hrange : ∀ x, τ x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support τ ⊆ Metric.ball x₀ (R - delta)) (G : Space d → ℝ) :
    let B := Metric.ball x₀ R
    let W := fun x => τ x * G x
    let V := B.indicator G
    ∀ (z : Space d × Space d), z ∉ B ×ˢ B →
      (gagliardoDifference s W z) ^ 2 ≤
        (V z.1) ^ 2 * cutoffEnergyRadialMajorant s delta (z.1 - z.2) +
        (V z.2) ^ 2 * cutoffEnergyRadialMajorant s delta (z.1 - z.2) := by
  let B := Metric.ball x₀ R
  let P := B ×ˢ B
  let W := fun x => τ x * G x
  let V := B.indicator G
  let radial := fun z : Space d × Space d => cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let cross := fun z : Space d × Space d => (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
  have hTauZero {x : Space d} (hx : x ∉ B) : τ x = 0 :=
    buffered_power_cutoff_zero x₀ hdelta τ hsupport hx
  have hCrossPoint (z : Space d × Space d) (hz : z ∉ P) :
      (gagliardoDifference s W z) ^ 2 ≤ cross z := by
    have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
    by_cases hx : z.1 ∈ B
    · have hy : z.2 ∉ B := fun hy => hz ⟨hx, hy⟩
      have h := bufferedCutoff_gagliardo_sq_cross_le
        s x₀ hR hdelta hdeltaR τ hrange hsupport G z.1 z.2 hx hy
      calc
        _ ≤ (V z.1) ^ 2 * radial z := by simpa only [W, V, B, radial] using h
        _ ≤ cross z := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hrad)
    · by_cases hy : z.2 ∈ B
      · have h := bufferedCutoff_gagliardo_sq_cross_le
          s x₀ hR hdelta hdeltaR τ hrange hsupport G z.2 z.1 hy hx
        have hsym : (gagliardoDifference s W z) ^ 2 =
            (gagliardoDifference s W (z.2, z.1)) ^ 2 := by
          rw [gagliardoDifference_sq, gagliardoDifference_sq]
          simp only [sub_sq_comm, norm_sub_rev]
        have h' : (gagliardoDifference s W z) ^ 2 ≤ (V z.2) ^ 2 * radial z := by
          rw [hsym]
          simpa only [W, V, B, radial,
            show z.2 - z.1 = -(z.1 - z.2) by abel,
            cutoffEnergyRadialMajorant_neg] using h
        exact h'.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hrad))
      · have hzero : (gagliardoDifference s W z) ^ 2 = 0 := by
          simp only [gagliardoDifference, W, hTauZero hx, hTauZero hy,
            zero_mul, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0)]
        rw [hzero]
        exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
          (mul_nonneg (sq_nonneg _) hrad)
  exact hCrossPoint

private theorem buffered_power_model_integrand {d : ℕ} (K : Kernel d) (t : ℝ)
    (u v : Space d → ℝ) (hRep : u =ᵐ[volume] v) (τ : Space d → ℝ) (ε theta : ℝ)
    (huEnergy : Integrable
      (energyIntegrand K t u (fun x => -(τ x) ^ 2 * (u x + ε) ^ (theta - 1))) volume) :
    let U := fun x => v x + ε
    let F := fun z : Space d × Space d => -(U z.1 - U z.2) *
      ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) - (τ z.2) ^ 2 * U z.2 ^ (theta - 1)) *
      (K t z.1 z.2).toReal
    Integrable F volume ∧ (∫ z, F z) = 2 * energyForm K t u
      (fun x => -(τ x) ^ 2 * (u x + ε) ^ (theta - 1)) := by
  let U : Space d → ℝ := fun x => v x + ε
  let rawTest : Space d → ℝ := fun x => -(τ x) ^ 2 * (u x + ε) ^ (theta - 1)
  let modelTest : Space d → ℝ := fun x => -(τ x) ^ 2 * U x ^ (theta - 1)
  let Pscalar : Space d × Space d → ℝ := fun z =>
    -(U z.1 - U z.2) *
      ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
        (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
  let F : Space d × Space d → ℝ := fun z => Pscalar z * (K t z.1 z.2).toReal
  have hRawTestAE : rawTest =ᵐ[volume] modelTest := by
    filter_upwards [hRep] with x hx
    dsimp [rawTest, modelTest, U]
    rw [hx]
  have hPairAE := ae_pair_difference_product hRep hRawTestAE
  have hFEq : F =ᵐ[volume] energyIntegrand K t u rawTest := by
    filter_upwards [hPairAE] with z hz
    have hmodel : Pscalar z =
        (v z.1 - v z.2) * (modelTest z.1 - modelTest z.2) := by
      dsimp [Pscalar, modelTest, U]
      ring
    calc
      F z = (v z.1 - v z.2) * (modelTest z.1 - modelTest z.2) *
          (K t z.1 z.2).toReal := by dsimp [F]; rw [hmodel]
      _ = (u z.1 - u z.2) * (rawTest z.1 - rawTest z.2) *
          (K t z.1 z.2).toReal := by rw [← hz]
      _ = energyIntegrand K t u rawTest z := rfl
  have hF : Integrable F volume := huEnergy.congr hFEq.symm
  have hTotal : (∫ z : Space d × Space d, F z) =
      2 * energyForm K t u rawTest := by
    rw [integral_congr_ae hFEq, integral_space_pair_eq_iterated _ huEnergy]
    unfold energyForm
    dsimp only [energyIntegrand]
    ring
  exact ⟨hF, hTotal⟩

private theorem buffered_power_coarse_energy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Lambda Bθ M base energy : ℝ}
    (hLambda : 0 ≤ Lambda) (hBPos : 0 ≤ Bθ) (hBOne : 1 ≤ Bθ) (hMOne : 1 ≤ M)
    (P : Set X) (F cross : X → ℝ) (hCrossNonneg : ∀ z, 0 ≤ cross z)
    (hF : Integrable F μ) (hCross : Integrable cross μ)
    (hInsideCoarse : ∀ z ∈ P, -Lambda * Bθ * M * cross z ≤ F z)
    (hOutsidePoint : ∀ z ∉ P, -Lambda * cross z ≤ F z)
    (hTotal : (∫ z, F z ∂μ) = 2 * energy)
    (hCrossEq : (∫ z, cross z ∂μ) = 2 * base) :
    -Lambda * Bθ * M * base ≤ energy := by
  have hGlobalCoarse (z : X) :
      -Lambda * Bθ * M * cross z ≤ F z := by
    by_cases hz : z ∈ P
    · exact hInsideCoarse z hz
    · have hBM : 1 ≤ Bθ * M := by
        calc
          1 ≤ Bθ := hBOne
          _ = Bθ * 1 := (mul_one Bθ).symm
          _ ≤ Bθ * M := mul_le_mul_of_nonneg_left hMOne hBPos
      have hscale := mul_le_mul_of_nonneg_left hBM
        (mul_nonneg hLambda (hCrossNonneg z))
      calc
        -Lambda * Bθ * M * cross z = -((Lambda * cross z) * (Bθ * M)) := by ring
        _ ≤ -((Lambda * cross z) * 1) := neg_le_neg hscale
        _ = -Lambda * cross z := by ring
        _ ≤ F z := hOutsidePoint z hz
  have hCoarseIntegral :
      (-Lambda * Bθ * M) * (2 * base) ≤ 2 * energy := by
    have hint := integral_mono (hCross.const_mul (-Lambda * Bθ * M)) hF
      hGlobalCoarse
    rwa [integral_const_mul, hCrossEq, hTotal] at hint
  have hCoarseEnergy :
      -Lambda * Bθ * M * base ≤ energy := by
    linarith only [hCoarseIntegral]
  exact hCoarseEnergy

private theorem buffered_power_cross_integral {d : ℕ} (hd : 0 < d)
    {s delta : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hdelta : 0 < delta)
    {B : Set (Space d)} (hB : MeasurableSet B) {G : Space d → ℝ} {mass : ℝ}
    (hVlp : MemLp (B.indicator G) 2 volume)
    (hmassG : (∫ x in B, (G x) ^ 2) = mass) :
    let V := B.indicator G
    let cross := fun z : Space d × Space d =>
      (V z.1) ^ 2 * cutoffEnergyRadialMajorant s delta (z.1 - z.2) +
      (V z.2) ^ 2 * cutoffEnergyRadialMajorant s delta (z.1 - z.2)
    Integrable cross volume ∧ (∫ z, cross z) =
      2 * ((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) * delta ^ (-2 * s) * mass) := by
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let base := A * delta ^ (-2 * s) * mass
  let V := B.indicator G
  let radial := fun z : Space d × Space d => cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let cross := fun z : Space d × Space d => (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
  have hRadY : Integrable (fun z : Space d × Space d =>
      (V z.2) ^ 2 * radial z) volume := by
    simpa only [V, radial] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta hVlp)
  have hRadX : Integrable (fun z : Space d × Space d =>
      (V z.1) ^ 2 * radial z) volume := by
    simpa only [V, radial] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hdelta hVlp)
  have hCross : Integrable cross volume := by
    dsimp [cross]
    exact hRadX.add hRadY
  have hCrossEq : (∫ z : Space d × Space d, cross z) = 2 * base := by
    dsimp only [cross, radial]
    rw [integral_sum_sq_mul_cutoffEnergyRadialMajorant_indicator hd hs0 hs1 hdelta hB hVlp,
      hmassG, integral_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta]
    dsimp only [base, A]
    ring
  exact ⟨hCross, hCrossEq⟩

private theorem buffered_power_transport_raw {d : ℕ} (s theta ε : ℝ)
    {u v : Space d → ℝ} (hRep : u =ᵐ[volume] v) (τ : Space d → ℝ) (B : Set (Space d))
    (hW : MemHs s (fun x => τ x * (v x + ε) ^ (theta / 2))) :
    let wRaw := fun x => τ x * (u x + ε) ^ (theta / 2)
    let W := fun x => τ x * (v x + ε) ^ (theta / 2)
    MemHs s wRaw ∧
      (fractionalEnergy s Set.univ Set.univ wRaw).toReal =
        (fractionalEnergy s Set.univ Set.univ W).toReal ∧
      (∫ x in B, (u x + ε) ^ theta) = ∫ x in B, (v x + ε) ^ theta := by
  let U : Space d → ℝ := fun x => v x + ε
  let W : Space d → ℝ := fun x => τ x * U x ^ (theta / 2)
  let wRaw : Space d → ℝ := fun x => τ x * (u x + ε) ^ (theta / 2)
  have hWae : wRaw =ᵐ[volume] W := by
    filter_upwards [hRep] with x hx
    dsimp [wRaw, W, U]
    rw [hx]
  have hRawLp : MemLp wRaw 2 volume := (memLp_congr_ae hWae).2 hW.1
  have hRawHs : MemHs s wRaw := by
    constructor
    · exact hRawLp
    · rw [fractionalEnergy_congr_ae s Set.univ Set.univ hWae]
      exact hW.2
  have hRawEnergy :
      (fractionalEnergy s Set.univ Set.univ wRaw).toReal =
        (fractionalEnergy s Set.univ Set.univ W).toReal := by
    rw [fractionalEnergy_congr_ae s Set.univ Set.univ hWae]
  have hMassRaw :
      (∫ x in B, (u x + ε) ^ theta) = ∫ x in B, U x ^ theta := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hRep] with x hx
    dsimp [U]
    rw [hx]
  exact ⟨hRawHs, hRawEnergy, hMassRaw⟩

/-- Joint data-only spatial power Caccioppoli estimate and coarse signed
lower bound for a given nested cutoff. The signed lower bound retains the
scalar cutoff error without the inverse-square power coefficient.
The raw function is
only almost everywhere nonnegative; the proof replaces it by a measurable
nonnegative representative and transfers the original signed integrability. -/
theorem buffered_power_spatial_energy_exists
    (hd : 0 < d) {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {Cchi : ℝ} (hCchi : 0 ≤ Cchi) :
    ∃ Cdata : ℝ, 0 < Cdata ∧
      ∀ (theta : ℝ), theta < 1 → theta ≠ 0 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
        (delta : ℝ), 0 < delta → delta ≤ R →
        ∀ (eta : Space d → ℝ), Measurable eta →
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) →
        Function.support eta ⊆ Metric.ball x₀ (R - delta) →
        LipschitzWith (Real.toNNReal (Cchi / delta)) eta →
        ∀ (u : Space d → ℝ), AEMeasurable u volume →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        MemLp u 2 (volume.restrict (Metric.ball x₀ R)) →
        ∀ (ε : ℝ), 0 < ε →
        let τ := eta
        let U := fun x => u x + ε
        let w := fun x => τ x * U x ^ (theta / 2)
        Integrable (energyIntegrand K t u
          (fun x => -(τ x) ^ 2 * U x ^ (theta - 1))) volume →
        MemHs s w ∧
          (lambda * (1 - theta) / (4 * theta ^ 2)) *
              (fractionalEnergy s Set.univ Set.univ w).toReal ≤
            energyForm K t u (fun x => -(τ x) ^ 2 * U x ^ (theta - 1)) +
              Cdata * (1 + 2 / (1 - theta) + (1 - theta) / theta ^ 2) *
                delta ^ (-2 * s) *
                  (∫ x in Metric.ball x₀ R, U x ^ theta) ∧
          -Cdata * (1 + 2 / (1 - theta)) * delta ^ (-2 * s) *
              (∫ x in Metric.ball x₀ R, U x ^ theta) ≤
            energyForm K t u (fun x => -(τ x) ^ 2 * U x ^ (theta - 1)) := by
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let M : ℝ := Cchi ^ 2 + 1
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hLambdaPos : 0 < Lambda := hlambda.trans_le hLambda
  refine ⟨1 + A * (Lambda * (2 * M + 1) + lambda / 2), by positivity, ?_⟩
  intro theta htheta htheta0 K hK t x₀ R hR delta hdelta hdeltaR
    eta hetaMeas hrange hsupport hlip u hu hu0 hu2 ε hε
  dsimp only
  intro huEnergy
  let B : Set (Space d) := Metric.ball x₀ R
  let P : Set (Space d × Space d) := B ×ˢ B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  let τ : Space d → ℝ := eta
  let m := hu.mk u
  let v : Space d → ℝ := fun x => max (m x) 0
  let U : Space d → ℝ := fun x => v x + ε
  let G : Space d → ℝ := fun x => U x ^ (theta / 2)
  let W : Space d → ℝ := fun x => τ x * G x
  let V : Space d → ℝ := B.indicator G
  let qθ : ℝ := (1 - theta) / theta ^ 2
  let Bθ : ℝ := 1 + 2 / (1 - theta)
  let Qθ : ℝ := 2 * qθ + Bθ
  let cθ : ℝ := lambda * qθ
  let base : ℝ := A * delta ^ (-2 * s) *
    (∫ x in B, U x ^ theta)
  let rawTest : Space d → ℝ := fun x => -(τ x) ^ 2 * (u x + ε) ^ (theta - 1)
  let Pscalar : Space d × Space d → ℝ := fun z =>
    -(U z.1 - U z.2) *
      ((τ z.1) ^ 2 * U z.1 ^ (theta - 1) -
        (τ z.2) ^ 2 * U z.2 ^ (theta - 1))
  let F : Space d × Space d → ℝ := fun z => Pscalar z * (K t z.1 z.2).toReal
  let radial : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let cross : Space d × Space d → ℝ := fun z =>
    (V z.1) ^ 2 * radial z + (V z.2) ^ 2 * radial z
  let err : Space d × Space d → ℝ := fun z =>
    (Lambda * Qθ * M) * cross z
  let finiteBall : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hRep : u =ᵐ[volume] v := by
    filter_upwards [hu.ae_eq_mk, hu0] with x hx hx0
    change u x = max (m x) 0
    change u x = m x at hx
    rw [← hx, max_eq_left hx0]
  have hRepB : u =ᵐ[volume.restrict B] v := ae_restrict_of_ae hRep
  have hmMeas : Measurable m := hu.measurable_mk
  have hvMeas : Measurable v := hmMeas.max measurable_const
  have hvLp : MemLp v 2 (volume.restrict B) := (memLp_congr_ae hRepB).1 hu2
  have hU : Measurable U := hvMeas.add measurable_const
  have hUpos (x : Space d) : 0 < U x := add_pos_of_nonneg_of_pos
    (le_max_right _ _) hε
  have hUmem : MemLp U 2 (volume.restrict B) :=
    hvLp.add (memLp_const ε)
  have hGmeas : Measurable G := measurable_rpow_of_positive hU hUpos (theta / 2)
  have hGloc : MemLp G 2 (volume.restrict B) :=
    buffered_power_memLp_two _ htheta htheta0 hε U hUmem
      (fun _ => le_add_of_nonneg_left (le_max_right _ _)) hGmeas
  have hGpow (x : Space d) : (G x) ^ 2 = U x ^ theta := by
    dsimp [G]
    calc
      _ = U x ^ ((theta / 2) * 2) :=
        (Real.rpow_mul_natCast (le_of_lt (hUpos x)) (theta / 2) 2).symm
      _ = _ := by congr 1; ring
  have hmassG : (∫ x in B, (G x) ^ 2) = ∫ x in B, U x ^ theta := by
    apply integral_congr_ae
    exact ae_of_all _ hGpow
  have hMassNonneg : 0 ≤ ∫ x in B, U x ^ theta := by
    rw [← hmassG]
    exact integral_nonneg fun x => sq_nonneg (G x)
  have hVlp : MemLp V 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hGloc
  have hWlp : MemLp W 2 volume :=
    bufferedCutoff_mul_memLp_of_ball
      x₀ hdelta eta hetaMeas hrange hsupport G hGloc
  have hWmeas : Measurable W := hetaMeas.mul hGmeas
  have hVx (x : Space d) (hx : x ∈ B) : (V x) ^ 2 = U x ^ theta := by
    simp only [V, Set.indicator_of_mem hx]
    exact hGpow x
  have hCutoffMass (x : Space d) : (τ x) ^ 2 * U x ^ theta ≤ (V x) ^ 2 := by
    have h := bufferedCutoff_mul_indicator_sq_le
      x₀ hdelta eta hrange hsupport G x
    calc
      (τ x) ^ 2 * U x ^ theta = (eta x * G x) ^ 2 := by
        rw [mul_pow, hGpow]
      _ ≤ (V x) ^ 2 := h
  obtain ⟨hCross, hCrossEq⟩ := buffered_power_cross_integral
    hd hs0 hs1 hdelta hB hVlp hmassG
  have hErr : Integrable err volume := hCross.const_mul (Lambda * Qθ * M)
  have hErrEq : (∫ z : Space d × Space d, err z) = (2 * Lambda * Qθ * M) * base := by
    dsimp [err]
    rw [integral_const_mul, hCrossEq]
    ring
  obtain ⟨hF, hTotal⟩ := buffered_power_model_integrand K t u v hRep τ ε theta huEnergy
  have hqPos : 0 < qθ := by
    dsimp [qθ]
    exact div_pos (sub_pos.mpr htheta) (sq_pos_of_ne_zero htheta0)
  have hBPos : 0 < Bθ := by dsimp [Bθ]; positivity
  have hQPos : 0 < Qθ := by dsimp [Qθ]; positivity
  have hcPos : 0 < cθ := by dsimp [cθ]; positivity
  have hcut (x y : Space d) :
      (τ x - τ y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        M * cutoffEnergyRadialMajorant s delta (x - y) := by
    simpa only [M, τ] using
      (Variational.cutoff_increment_sq_div_le_majorant
        (s := s) hCchi hdelta eta hrange hlip x y)
  have hBOne : 1 ≤ Bθ := by
    have hquot : 0 ≤ 2 / (1 - theta) :=
      div_nonneg (by norm_num) (sub_pos.mpr htheta).le
    exact le_add_of_nonneg_right hquot
  have hMOne : 1 ≤ M := le_add_of_nonneg_left (sq_nonneg Cchi)
  have hCrossNonneg (z : Space d × Space d) : 0 ≤ cross z := by
    have hrad : 0 ≤ radial z := cutoffEnergyRadialMajorant_nonneg s delta _
    exact add_nonneg (mul_nonneg (sq_nonneg _) hrad)
      (mul_nonneg (sq_nonneg _) hrad)
  obtain ⟨hInsideCoarse, hInsidePoint⟩ :=
    buffered_power_inside_bounds (B := B) K hK hlambda hLambda t htheta htheta0 hM
      U τ V hUpos hrange hVx hcut
  have hCrossPoint := buffered_power_gagliardo_cross_le s x₀ hR hdelta hdeltaR
    τ hrange hsupport G
  have hOutsidePoint :=
    buffered_power_outside_bound K hK hlambda hLambda t x₀ hR hdelta hdeltaR
      U τ V hUpos hrange hsupport hCutoffMass
  have hCoarseEnergy :=
    buffered_power_coarse_energy hLambdaPos.le hBPos.le hBOne hMOne P F cross hCrossNonneg
      hF hCross hInsideCoarse hOutsidePoint hTotal hCrossEq
  have hErrNonneg (z : Space d × Space d) : 0 ≤ err z := by
    dsimp only [err]
    exact mul_nonneg (mul_nonneg (mul_nonneg hLambdaPos.le hQPos.le) hM.le) (hCrossNonneg z)
  obtain ⟨hDInt, hEnergyRaw⟩ :=
    integrate_buffered_power_inequality W hWmeas P hP F err cross hcPos hLambdaPos.le
      hF hErr hCross hErrNonneg hCrossNonneg hInsidePoint hCrossPoint hOutsidePoint
      hTotal hErrEq hCrossEq
  have hW : MemHs s W := by
    apply (memHs_iff_memLp_gagliardo s W).2
    refine ⟨hWlp, ?_⟩
    exact (memLp_two_iff_integrable_sq
      (measurable_gagliardoDifference s hWmeas).aestronglyMeasurable).2 hDInt
  have hEnergy := fractionalEnergy_toReal_eq_integral_gagliardo_sq s W hDInt
  have hmass : 0 ≤ delta ^ (-2 * s) * ∫ x in B, U x ^ theta :=
    mul_nonneg (Real.rpow_nonneg hdelta.le _) hMassNonneg
  rw [← hEnergy] at hEnergyRaw
  obtain ⟨hEnergyFinal, hCoarseFinal⟩ :=
    compare_buffered_power_budgets (value := (fractionalEnergy s Set.univ Set.univ W).toReal)
      (energy := energyForm K t u rawTest) hlambda hLambdaPos hA hM hqPos hBOne hmass
      (by simpa only [base, cθ, Qθ, mul_assoc] using hEnergyRaw)
      (by simpa only [base, A, mul_assoc] using hCoarseEnergy)
  obtain ⟨hRawHs, hRawEnergy, hMassRaw⟩ :=
    buffered_power_transport_raw s theta ε hRep τ B hW
  have hfinal := hEnergyFinal
  rw [← hRawEnergy, ← hMassRaw] at hfinal
  have hfacDef : qθ + Bθ = 1 + 2 / (1 - theta) + (1 - theta) / theta ^ 2 := by
    dsimp [qθ, Bθ]
    ring
  have hcoeff : lambda * qθ / 4 = lambda * (1 - theta) / (4 * theta ^ 2) := by
    dsimp [qθ]
    ring
  rw [hfacDef, hcoeff] at hfinal
  have hcoarse := hCoarseFinal
  rw [← hMassRaw] at hcoarse
  exact ⟨hRawHs, by simpa only [mul_assoc] using hfinal,
    by simpa only [mul_assoc] using hcoarse⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
