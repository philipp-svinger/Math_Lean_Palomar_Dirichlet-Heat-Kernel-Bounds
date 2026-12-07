/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Controlled smooth cutoffs for arbitrary nested balls. This is spatial
cutoff construction for the two-radius energy argument, not that inequality
or its absorption iteration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set Filter
open scoped Topology ContDiff

private theorem nestedBallCutoff_scalar_bound {B rho sigma m : ℝ}
    (hB : 0 ≤ B) (hrho : 0 ≤ rho) (hrs : rho < sigma)
    (hm : m = (rho + sigma) / 2) :
    B / (m ^ 2 - rho ^ 2) * (2 * sigma) ≤ 8 * B / (sigma - rho) := by
  have hrm : rho < m := by rw [hm]; linarith
  have hm0 : 0 ≤ m := hrho.trans hrm.le
  have hA : 0 < m ^ 2 - rho ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hrho hm0).mpr hrm)
  have hdelta : 0 < sigma - rho := sub_pos.mpr hrs
  have hgeom : sigma * (sigma - rho) ≤ 4 * (m ^ 2 - rho ^ 2) := by
    rw [hm]
    nlinarith only [mul_nonneg hrho hdelta.le]
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hA hdelta).mpr
  calc
    B * (2 * sigma) * (sigma - rho) = (2 * B) * (sigma * (sigma - rho)) := by ring
    _ ≤ (2 * B) * (4 * (m ^ 2 - rho ^ 2)) :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) hB)
    _ = (8 * B) * (m ^ 2 - rho ^ 2) := by ring

/-- One constant, chosen before the center and radii, controls a smooth
compactly supported cutoff for every pair of nested balls. The cutoff equals
one on the inner closed ball, and its topological support lies strictly in
the outer open ball. The Lipschitz cost is the reciprocal radius gap. -/
theorem exists_nested_ball_cutoff {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (x0 : Space d) (rho sigma : ℝ),
      0 ≤ rho → rho < sigma →
      ∃ eta : Space d → ℝ,
        ContDiff ℝ ∞ eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall x0 rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball x0 sigma ∧
        LipschitzWith (Real.toNNReal (C / (sigma - rho))) eta := by
  obtain ⟨B, hB, hbound⟩ := risingTimeCutoff_deriv_bound
  refine ⟨8 * B, by positivity, ?_⟩
  intro x0 rho sigma hrho hrs
  let m : ℝ := (rho + sigma) / 2
  have hrm : rho < m := by dsimp [m]; linarith
  have hms : m < sigma := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := hrho.trans hrm.le
  have hs0 : 0 < sigma := lt_of_le_of_lt hrho hrs
  have hpow : rho ^ 2 < m ^ 2 := (sq_lt_sq₀ hrho hm0).mpr hrm
  have hgap : 0 < m ^ 2 - rho ^ 2 := sub_pos.mpr hpow
  have hdelta : 0 < sigma - rho := sub_pos.mpr hrs
  let psi : ℝ → ℝ := risingTimeCutoff (rho ^ 2) (m ^ 2) hpow
  let gamma : Space d → ℝ := fun x => ‖x - x0‖ ^ 2
  let eta : Space d → ℝ := fun x => 1 - psi (gamma x)
  have hpsi : ContDiff ℝ ∞ psi := risingTimeCutoff_contDiff _ _ hpow
  have hgamma : ContDiff ℝ ∞ gamma :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have heta : ContDiff ℝ ∞ eta := contDiff_const.sub (hpsi.comp hgamma)
  have hpsiDiff : Differentiable ℝ psi := hpsi.differentiable (by simp)
  have hetaDiff : Differentiable ℝ eta := heta.differentiable (by simp)
  have hetaIcc (x : Space d) : eta x ∈ Icc (0 : ℝ) 1 := by
    have h := risingTimeCutoff_mem_Icc (rho ^ 2) (m ^ 2) hpow (gamma x)
    change 0 ≤ 1 - psi (gamma x) ∧ 1 - psi (gamma x) ≤ 1
    constructor <;> linarith only [h.1, h.2]
  have hetaOne (x : Space d) (hx : x ∈ Metric.closedBall x0 rho) : eta x = 1 := by
    have hn : ‖x - x0‖ ≤ rho := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hn2 : ‖x - x0‖ ^ 2 ≤ rho ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hrho).mpr hn
    change 1 - risingTimeCutoff (rho ^ 2) (m ^ 2) hpow (‖x - x0‖ ^ 2) = 1
    rw [risingTimeCutoff_zero _ _ hpow hn2, sub_zero]
  have hetaZero (x : Space d) (hx : x ∉ Metric.closedBall x0 m) : eta x = 0 := by
    have hn : m ≤ ‖x - x0‖ := by
      have hnot : ¬ ‖x - x0‖ ≤ m := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
      exact (lt_of_not_ge hnot).le
    have hn2 : m ^ 2 ≤ ‖x - x0‖ ^ 2 :=
      (sq_le_sq₀ hm0 (norm_nonneg _)).mpr hn
    change 1 - risingTimeCutoff (rho ^ 2) (m ^ 2) hpow (‖x - x0‖ ^ 2) = 0
    rw [risingTimeCutoff_one _ _ hpow hn2, sub_self]
  have hsupport : Function.support eta ⊆ Metric.closedBall x0 m := by
    intro x hx
    by_contra hnot
    exact hx (hetaZero x hnot)
  have htsupport : tsupport eta ⊆ Metric.closedBall x0 m :=
    closure_minimal hsupport Metric.isClosed_closedBall
  have hcompact : HasCompactSupport eta :=
    HasCompactSupport.intro' (isCompact_closedBall x0 m)
      Metric.isClosed_closedBall hetaZero
  have houter : tsupport eta ⊆ Metric.ball x0 sigma := by
    intro x hx
    exact lt_of_le_of_lt (htsupport hx) hms
  have hL : 0 ≤ (8 * B) / (sigma - rho) := by positivity
  have hderivBound (x : Space d) :
      ‖fderiv ℝ eta x‖ ≤ (8 * B) / (sigma - rho) := by
    by_cases hx : ‖x - x0‖ ≤ sigma
    · have hg : HasFDerivAt gamma (2 • innerSL ℝ (x - x0)) x := by
        simpa only [gamma, id_eq, ContinuousLinearMap.comp_id] using
          ((hasFDerivAt_id x).sub_const x0).norm_sq
      have hp := (hpsiDiff (gamma x)).hasDerivAt.comp_hasFDerivAt x hg
      have he : HasFDerivAt eta
          (0 - deriv psi (gamma x) • (2 • innerSL ℝ (x - x0))) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub hp
      have hn : ‖2 • innerSL ℝ (x - x0)‖ = 2 * ‖x - x0‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
        norm_num
      calc
        ‖fderiv ℝ eta x‖ = |deriv psi (gamma x)| * (2 * ‖x - x0‖) := by
          rw [he.fderiv]
          simp only [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hn]
        _ ≤ (B / (m ^ 2 - rho ^ 2)) * (2 * sigma) :=
          mul_le_mul (hbound _ _ hpow (gamma x))
            (mul_le_mul_of_nonneg_left hx (by norm_num))
            (mul_nonneg (by norm_num) (norm_nonneg _)) (by positivity)
        _ ≤ (8 * B) / (sigma - rho) :=
          nestedBallCutoff_scalar_bound hB.le hrho hrs rfl
    · have hxout : x ∈ (Metric.closedBall x0 m)ᶜ := by
        change x ∉ Metric.closedBall x0 m
        intro hxmem
        have hn : ‖x - x0‖ ≤ m := by
          simpa only [Metric.mem_closedBall, dist_eq_norm] using hxmem
        exact hx (hn.trans hms.le)
      have heq : eta =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxout] with y hy
        exact hetaZero y hy
      rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hL
  have hLip : LipschitzWith (Real.toNNReal ((8 * B) / (sigma - rho))) eta := by
    apply lipschitzWith_of_nnNorm_fderiv_le hetaDiff
    intro x
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnNorm, Real.coe_toNNReal _ hL] using hderivBound x
  exact ⟨eta, heta, hetaIcc, hetaOne, hcompact, houter, hLip⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
