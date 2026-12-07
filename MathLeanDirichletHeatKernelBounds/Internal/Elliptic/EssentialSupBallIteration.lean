/-
Copyright (c) 2026.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGRadiusIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackRadiusYoung
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Essential-supremum radius iteration

This is the measurable counterpart of
`Internal.Elliptic.continuous_ball_sup_radius_iteration_exists`. The local
buffer supplies only an almost-everywhere bound. The two-radius estimate is
also an explicit almost-everywhere input; this module performs the same Young
absorption and BG radius iteration, without choosing a continuous
representative.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds
open scoped ENNReal

/-- An almost-everywhere two-radius estimate controls the essential supremum on the inner
eighth-ball. The closed quarter-ball contains the entire iteration, and the constant depends only
on `d` and `C0`. -/
theorem essential_sup_ball_radius_iteration_exists
    (d : ℕ) (hd : 0 < d) (C0 : ℝ) (hC0 : 0 < C0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (u : Space d → ℝ) (L T M : ℝ),
        AEMeasurable u (volume : Measure (Space d)) →
        0 ≤ L → 0 ≤ T →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (closedBall x₀ (1 / 4 : ℝ)),
          |u x| ≤ M) →
        (∀ rho sigma A : ℝ,
          (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
          0 ≤ A →
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict
            (ball x₀ (sigma / 4)), |u x| ≤ A) →
          ∀ᵐ x ∂(volume : Measure (Space d)).restrict
            (closedBall x₀ (rho / 4)),
            |u x| ≤ C0 * (
              ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (A * L) +
              ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T)) →
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (closedBall x₀ (1 / 8 : ℝ)),
          |u x| ≤ C * (L + T) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨kappa, hkappa, _hkappa_pos, hYoungEta⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Interior.harnack_radius_young_exists
      (q := (d : ℝ)) (c := (1 / 8 : ℝ)) (beta := (1 : ℝ)) (C0 := C0)
      hdR (by norm_num) (by norm_num) hC0
  have hkappaD : kappa = (d : ℝ) := by
    simpa only [one_mul] using hkappa
  obtain ⟨Ceta, hCeta, hYoung⟩ := hYoungEta (3 / 4 : ℝ) (by norm_num)
  obtain ⟨Cbg, hCbg, hBG⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Interior.bg_radius_iteration_exists
      (d : ℝ) (1 / 2 : ℝ) hdR (by norm_num)
  refine ⟨Cbg * Ceta, mul_pos hCbg hCeta, ?_⟩
  intro x₀ u L T M hu hL hT hbuffer hchild
  classical
  let ballSet : ℝ → Set (Space d) := fun r => closedBall x₀ (r / 4)
  let F : ℝ → ℝ := fun r =>
    (eLpNorm u ∞ (volume.restrict (ballSet r))).toReal
  have hbufferLp :
      eLpNorm u ∞ (volume.restrict (closedBall x₀ (1 / 4 : ℝ))) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (hu.aestronglyMeasurable.restrict)]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hbuffer] with x hx
    simpa only [Real.norm_eq_abs] using hx
  have hballSubset (r : ℝ) (hr : r ≤ 1) :
      ballSet r ⊆ closedBall x₀ (1 / 4 : ℝ) :=
    closedBall_subset_closedBall (by linarith)
  have hFboundNorm (r : ℝ) (hr : r ≤ 1) :
      eLpNorm u ∞ (volume.restrict (ballSet r)) ≤ ENNReal.ofReal M := by
    calc
      eLpNorm u ∞ (volume.restrict (ballSet r)) ≤
          eLpNorm u ∞ (volume.restrict (closedBall x₀ (1 / 4 : ℝ))) :=
        eLpNorm_mono_measure u
          (Measure.restrict_mono_set volume (hballSubset r hr))
      _ ≤ ENNReal.ofReal M := hbufferLp
  have hFboundClosed (r : ℝ) (hr : r ≤ 1) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ballSet r),
        |u x| ≤ F r := by
    have hess := ae_le_eLpNormEssSup (f := u)
      (μ := (volume : Measure (Space d)).restrict (ballSet r))
    rw [← eLpNorm_exponent_top (hu.aestronglyMeasurable.restrict)] at hess
    have hfinite : eLpNorm u ∞ (volume.restrict (ballSet r)) < ⊤ := by
      exact lt_of_le_of_lt (hFboundNorm r hr) ENNReal.ofReal_lt_top
    filter_upwards [hess] with x hx
    have he : ENNReal.ofReal |u x| ≤ eLpNorm u ∞
        (volume.restrict (ballSet r)) := by
      simpa only [Real.eNorm_eq_ofReal_abs] using hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp he
  have hFboundOpen (r : ℝ) (hr : r ≤ 1) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (r / 4)),
        |u x| ≤ F r := by
    have hsub : ball x₀ (r / 4) ⊆ ballSet r := by
      intro x hx
      apply Metric.mem_closedBall.mpr
      exact (Metric.mem_ball.mp hx).le
    exact (hFboundClosed r hr).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub))
  have hFnonneg (r : ℝ) : 0 ≤ F r := ENNReal.toReal_nonneg
  have hFmono : MonotoneOn F (Set.Ico (1 / 2 : ℝ) 1) := by
    intro r hr s hs hrs
    have hsub : ballSet r ⊆ ballSet s := by
      intro x hx
      apply Metric.mem_closedBall.mpr
      have hx' : dist x x₀ ≤ r / 4 := by
        simpa only [ballSet, Metric.mem_closedBall] using hx
      have hrs' : r / 4 ≤ s / 4 := by linarith
      exact hx'.trans hrs'
    have hnorm := eLpNorm_mono_measure (p := ∞) u
      (Measure.restrict_mono_set volume hsub)
    have hfinite : eLpNorm u ∞ (volume.restrict (ballSet s)) < ⊤ :=
      lt_of_le_of_lt (hFboundNorm s hs.2.le) ENNReal.ofReal_lt_top
    dsimp [F]
    exact ENNReal.toReal_mono hfinite.ne hnorm
  have hcontract :
      ∀ rho sigma : ℝ, (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma < 1 →
        F rho ≤ (3 / 4 : ℝ) * F sigma +
          (Ceta * (L + T)) * (sigma - rho) ^ (-(d : ℝ)) := by
    intro rho sigma hrho hrs hsigma
    have hrhoLe : rho ≤ 1 := (le_of_lt hrs).trans hsigma.le
    have hFs : 0 ≤ F sigma := hFnonneg sigma
    have hopen := hFboundOpen sigma hsigma.le
    have hgapPos : 0 < sigma - rho := sub_pos.mpr hrs
    have hgapLeSigma : sigma - rho ≤ sigma := by linarith
    have hsigmaPos : 0 < sigma := lt_trans
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hrho) hrs
    have hdeltaPos : 0 < (sigma - rho) / sigma := div_pos hgapPos hsigmaPos
    have hdeltaLeOne : (sigma - rho) / sigma ≤ 1 :=
      (div_le_one hsigmaPos).2 hgapLeSigma
    have hdeltaPow :
        1 ≤ ((sigma - rho) / sigma) ^ (-(d : ℝ)) := by
      calc
        1 = ((sigma - rho) / sigma) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ ((sigma - rho) / sigma) ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hdeltaPos hdeltaLeOne (by linarith)
    have hTle : T ≤ ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T := by
      calc
        T = 1 * T := by ring
        _ ≤ ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T :=
          mul_le_mul_of_nonneg_right hdeltaPow hT
    have hscale : (sigma - rho) / 8 =
        (1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      ring
    have hpoint := hchild rho sigma (F sigma) hrho hrs hsigma.le hFs hopen
    have hgap8 : 0 < (sigma - rho) / 8 := div_pos hgapPos (by norm_num)
    have hpowHalf : 0 ≤ ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) :=
      (Real.rpow_pos_of_pos hgap8 _).le
    have hpowFull : 0 ≤ ((sigma - rho) / 8) ^ (-(d : ℝ)) :=
      (Real.rpow_pos_of_pos hgap8 _).le
    have hbracket : 0 ≤
        ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (F sigma * L) +
          ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T :=
      add_nonneg
        (add_nonneg (mul_nonneg hpowHalf (Real.sqrt_nonneg _))
          (mul_nonneg hpowFull hL)) hT
    have hBnonneg : 0 ≤ C0 * (
        ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (F sigma * L) +
          ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T) :=
      mul_nonneg hC0.le hbracket
    have hEssBound :
        eLpNormEssSup u (volume.restrict (ballSet rho)) ≤ ENNReal.ofReal
          (C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) *
            Real.sqrt (F sigma * L) +
            ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T)) := by
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [hpoint] with x hx
      simpa only [Real.norm_eq_abs] using hx
    have hnormBound : eLpNorm u ∞ (volume.restrict (ballSet rho)) ≤ ENNReal.ofReal
        (C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) *
          Real.sqrt (F sigma * L) +
          ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T)) := by
      rw [eLpNorm_exponent_top (hu.aestronglyMeasurable.restrict)]
      exact hEssBound
    have hscalarSup :
        F rho ≤ C0 * (
          ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (F sigma * L) +
            ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T) := by
      dsimp [F]
      calc
        (eLpNorm u ∞ (volume.restrict (ballSet rho))).toReal ≤
            (ENNReal.ofReal (C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) *
              Real.sqrt (F sigma * L) +
              ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormBound
        _ = C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) *
            Real.sqrt (F sigma * L) +
            ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T) :=
          ENNReal.toReal_ofReal hBnonneg
    calc
      F rho ≤ (3 / 4 : ℝ) * F sigma +
          Ceta * (sigma - rho) ^ (-kappa) * (L + T) :=
        calc
          _ ≤ _ := hscalarSup
          _ ≤ C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (F sigma * L) +
                ((sigma - rho) / 8) ^ (-(d : ℝ)) * L +
                ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hTle) hC0.le
          _ ≤ _ := by
            rw [hscale]
            exact hYoung rho sigma (F sigma) L T hrho hrs hsigma.le hFs hL hT
      _ = (3 / 4 : ℝ) * F sigma +
          (Ceta * (L + T)) * (sigma - rho) ^ (-(d : ℝ)) := by
        rw [hkappaD]
        ring
  have hresult := hBG (Ceta * (L + T))
    (mul_nonneg hCeta.le (add_nonneg hL hT)) F hFmono hcontract
  have hunit := hFboundClosed (1 / 2 : ℝ) (by norm_num)
  have hunit' :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (closedBall x₀ (1 / 8 : ℝ)), |u x| ≤ F (1 / 2 : ℝ) := by
    simpa only [ballSet, show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] using hunit
  have hresultFinal : F (1 / 2 : ℝ) ≤ (Cbg * Ceta) * (L + T) := by
    calc
      F (1 / 2 : ℝ) ≤ Cbg * (Ceta * (L + T)) := hresult
      _ = (Cbg * Ceta) * (L + T) := by ring
  filter_upwards [hunit'] with x hx
  exact hx.trans hresultFinal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
