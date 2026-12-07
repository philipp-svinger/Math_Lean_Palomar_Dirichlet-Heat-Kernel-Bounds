/-
Copyright (c) 2026.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGRadiusIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackRadiusYoung
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Compact-supremum radius iteration

This file is an ordinary conditional interpolation lemma for a continuous,
nonnegative real-valued function on a Euclidean closed ball. Its pointwise
two-radius estimate is an explicit input; this file derives no PDE estimate.
-/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MathLeanDirichletHeatKernelBounds

/-- A pointwise child estimate on concentric balls implies a fixed inner-ball
bound after taking compact spatial suprema, applying scalar Young absorption,
and iterating the resulting radius recurrence. The child estimate is an
explicit analytic hypothesis, not a PDE conclusion. The constant depends only
on `d` and `C0`, and is chosen before `u`, `L`, and `T`. -/
theorem continuous_ball_sup_radius_iteration_exists
    (d : ℕ) (hd : 0 < d) (C0 : ℝ) (hC0 : 0 < C0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space d → ℝ) (L T : ℝ),
        ContinuousOn u (Metric.closedBall (0 : Space d) (1 / 4 : ℝ)) →
        (∀ x ∈ Metric.closedBall (0 : Space d) (1 / 4 : ℝ), 0 ≤ u x) →
        0 ≤ L → 0 ≤ T →
        (∀ rho sigma A : ℝ,
          (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
          0 ≤ A →
          (∀ x ∈ Metric.ball (0 : Space d) (sigma / 4), u x ≤ A) →
          ∀ x ∈ Metric.closedBall (0 : Space d) (rho / 4),
            u x ≤ C0 * (
              ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (A * L) +
              ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T)) →
        ∀ x ∈ Metric.closedBall (0 : Space d) (1 / 8 : ℝ),
          u x ≤ C * (L + T) := by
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
  intro u L T hu hnonneg hL hT hchild
  classical
  let F : ℝ → ℝ := fun r =>
    sSup (u '' Metric.closedBall (0 : Space d) (r / 4))
  have hzeroQuarter : (0 : Space d) ∈
      Metric.closedBall (0 : Space d) (1 / 4 : ℝ) := by
    exact Metric.mem_closedBall_self (by norm_num)
  have hcompact : IsCompact (Metric.closedBall (0 : Space d) (1 / 4 : ℝ)) :=
    isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hu
  have hupperQuarter : ∀ x ∈ Metric.closedBall (0 : Space d) (1 / 4 : ℝ),
      u x ≤ M := by
    intro x hx
    exact hM ⟨x, hx, rfl⟩
  have hclosedSubset (r : ℝ) (hr : r ≤ 1) :
      Metric.closedBall (0 : Space d) (r / 4) ⊆
        Metric.closedBall (0 : Space d) (1 / 4 : ℝ) := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    have hx' : dist x (0 : Space d) ≤ r / 4 := Metric.mem_closedBall.mp hx
    have hr' : r / 4 ≤ (1 / 4 : ℝ) := by linarith
    exact hx'.trans hr'
  have hFbounded (r : ℝ) (hrhi : r ≤ 1) :
      BddAbove (u '' Metric.closedBall (0 : Space d) (r / 4)) := by
    refine ⟨M, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hupperQuarter x (hclosedSubset r hrhi hx)
  have hzeroAt (r : ℝ) (hrlo : (1 / 2 : ℝ) ≤ r) :
      (0 : Space d) ∈ Metric.closedBall (0 : Space d) (r / 4) := by
    apply Metric.mem_closedBall_self
    linarith
  have hFnonempty (r : ℝ) (hrlo : (1 / 2 : ℝ) ≤ r) :
      (u '' Metric.closedBall (0 : Space d) (r / 4)).Nonempty := by
    exact ⟨u 0, ⟨0, hzeroAt r hrlo, rfl⟩⟩
  have hFnonneg (r : ℝ) (hrlo : (1 / 2 : ℝ) ≤ r) (hrhi : r ≤ 1) :
      0 ≤ F r := by
    dsimp [F]
    calc
      0 ≤ u 0 := hnonneg 0 hzeroQuarter
      _ ≤ sSup (u '' Metric.closedBall (0 : Space d) (r / 4)) :=
        le_csSup (hFbounded r hrhi) ⟨0, hzeroAt r hrlo, rfl⟩
  have hFboundClosed (r : ℝ) (hrhi : r ≤ 1) :
      ∀ x ∈ Metric.closedBall (0 : Space d) (r / 4), u x ≤ F r := by
    intro x hx
    dsimp [F]
    exact le_csSup (hFbounded r hrhi) ⟨x, hx, rfl⟩
  have hFboundOpen (r : ℝ) (hrhi : r ≤ 1) :
      ∀ x ∈ Metric.ball (0 : Space d) (r / 4), u x ≤ F r := by
    intro x hx
    apply hFboundClosed r hrhi x
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le)
  have hFmono : MonotoneOn F (Set.Ico (1 / 2 : ℝ) 1) := by
    intro r hr s hs hrs
    dsimp [F]
    apply csSup_le_csSup
    · exact hFbounded s hs.2.le
    · exact hFnonempty r hr.1
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      apply Metric.mem_closedBall.mpr
      have hx' : dist x (0 : Space d) ≤ r / 4 := Metric.mem_closedBall.mp hx
      have hrs' : r / 4 ≤ s / 4 := by linarith
      exact hx'.trans hrs'
  have hcontract :
      ∀ rho sigma : ℝ, (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma < 1 →
        F rho ≤ (3 / 4 : ℝ) * F sigma +
          (Ceta * (L + T)) * (sigma - rho) ^ (-(d : ℝ)) := by
    intro rho sigma hrho hrs hsigma
    have hrhoLe : rho ≤ 1 := (le_of_lt hrs).trans hsigma.le
    have hsigmaLo : (1 / 2 : ℝ) ≤ sigma := hrho.trans hrs.le
    have hFs : 0 ≤ F sigma := hFnonneg sigma hsigmaLo hsigma.le
    have hopen : ∀ x ∈ Metric.ball (0 : Space d) (sigma / 4),
        u x ≤ F sigma := hFboundOpen sigma hsigma.le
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
    have hpointAdapted :
        ∀ x ∈ Metric.closedBall (0 : Space d) (rho / 4),
          u x ≤ C0 * (
            ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ) / 2) *
                Real.sqrt (F sigma * L) +
              ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ)) * L +
              ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T) := by
      intro x hx
      have hpoint :=
        hchild rho sigma (F sigma) hrho hrs hsigma.le hFs hopen x hx
      simp only [hscale] at hpoint
      calc
        u x ≤ C0 * (
            ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ) / 2) *
                Real.sqrt (F sigma * L) +
              ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ)) * L + T) := hpoint
        _ ≤ C0 * (
            ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ) / 2) *
                Real.sqrt (F sigma * L) +
              ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ)) * L +
              ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T) := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          exact add_le_add le_rfl hTle
    have hscalarSup :
        F rho ≤ C0 * (
          ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ) / 2) *
              Real.sqrt (F sigma * L) +
            ((1 / 8 : ℝ) * (sigma - rho) ^ (1 : ℝ)) ^ (-(d : ℝ)) * L +
            ((sigma - rho) / sigma) ^ (-(d : ℝ)) * T) := by
      change sSup (u '' Metric.closedBall (0 : Space d) (rho / 4)) ≤ _
      apply csSup_le (hFnonempty rho hrho)
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hpointAdapted x hx
    calc
      F rho ≤ (3 / 4 : ℝ) * F sigma +
          Ceta * (sigma - rho) ^ (-kappa) * (L + T) :=
        hscalarSup.trans (hYoung rho sigma (F sigma) L T
          hrho hrs hsigma.le hFs hL hT)
      _ = (3 / 4 : ℝ) * F sigma +
          (Ceta * (L + T)) * (sigma - rho) ^ (-(d : ℝ)) := by
        rw [hkappaD]
        ring
  have hresult := hBG (Ceta * (L + T))
    (mul_nonneg hCeta.le (add_nonneg hL hT)) F hFmono hcontract
  intro x hx
  have hxhalf : x ∈ Metric.closedBall (0 : Space d) ((1 / 2 : ℝ) / 4) := by
    simpa only [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] using hx
  have hux : u x ≤ F (1 / 2 : ℝ) :=
    hFboundClosed (1 / 2 : ℝ) (by norm_num) x hxhalf
  calc
    u x ≤ F (1 / 2 : ℝ) := hux
    _ ≤ Cbg * (Ceta * (L + T)) := hresult
    _ = (Cbg * Ceta) * (L + T) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
