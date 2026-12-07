/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeLowSetRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TimeScaledDeGiorgiIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLowSet
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small actual low-set measure implies positivity on the inner cylinder. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- A small actual low set forces a positive lower bound on the inner unit
cylinder. The threshold has a time exponent strictly larger than one.
This is the unforced quadratic auxiliary with preliminary absolute-tail L². -/
theorem publicWeak_unit_negative_measure_to_point_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ nu c : ℝ, 0 < nu ∧ nu < 1 ∧ 0 < c ∧ c < 1 ∧ 1 < 1 / nu ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
          u (fun _ => 0) →
        MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
          (volume.restrict (Ioo (-delta) 0)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z) →
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
        (((volume : Measure (SpaceTime d)).restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1)) {z | u z < M}).toReal /
            delta ≤ c * delta ^ (1 / nu) →
        ∀ᵐ z ∂volume.restrict
          (Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
            Metric.ball (0 : Space d) (1 / 2)), M / 2 ≤ u z := by
  obtain ⟨q, C, B, hq2, hq4, hC, hB, hRec⟩ :=
    publicWeak_unit_negative_lowSet_recurrence_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  let nu : ℝ := q / 2 - 1
  have hnu : 0 < nu := by dsimp [nu]; linarith only [hq2]
  have hnu1 : nu < 1 := by dsimp [nu]; linarith only [hq4]
  obtain ⟨c, hc, hc1, hSmall⟩ :=
    time_scaled_nonlinear_small_data_recurrence C B nu hC hB hnu hnu1
  refine ⟨nu, c, hnu, hnu1, hc, hc1,
    time_scaled_nonlinear_iteration_exponent_gt_one nu hnu hnu1, ?_⟩
  intro delta hdelta hdelta1 K hK u hu hTail2 hNonneg M hM hTailMinus hInitial
  let rho : ℕ → ℝ := fun n => 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)
  let level : ℕ → ℝ := fun n => M / 2 + M * (1 / 2 : ℝ) ^ (n + 1)
  let Q : ℕ → Set (SpaceTime d) := fun n =>
    Ioo (-delta * rho n ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (rho n)
  let Y : ℕ → ℝ := fun n =>
    (((volume : Measure (SpaceTime d)).restrict (Q n)) {z | u z < level n}).toReal / delta
  have hRecData := hRec delta hdelta hdelta1 K hK u hu hTail2 hNonneg M hM hTailMinus
  change (∀ n, 0 ≤ Y n) ∧
    (∀ n, Y (n + 1) ≤ C * delta ^ (-1 : ℝ) * B ^ n * (Y n) ^ (q / 2)) at hRecData
  have hrho0 : rho 0 = 1 := by norm_num [rho]
  have hlevel0 : level 0 = M := by dsimp [level]; norm_num; ring
  have hY0 : Y 0 ≤ c * delta ^ (1 / nu) := by
    simpa only [Y, Q, hrho0, hlevel0, Real.one_rpow, mul_one] using hInitial
  have hexp : q / 2 = 1 + nu := by dsimp [nu]; ring
  have hStep : ∀ n, Y (n + 1) ≤
      C * delta ^ (-1 : ℝ) * B ^ n * (Y n) ^ (1 + nu) := by
    intro n
    simpa only [hexp] using hRecData.2 n
  have hYlim := (hSmall delta hdelta hdelta1 Y hRecData.1 hY0 hStep).2
  let D : Set (SpaceTime d) :=
    Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  have hQmeas (n : ℕ) : MeasurableSet (Q n) :=
    measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D :=
    measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hrho (n : ℕ) : (1 / 2 : ℝ) ≤ rho n := by
    change (1 / 2 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)
    exact le_add_of_nonneg_right (pow_nonneg (by norm_num) _)
  have hDQ (n : ℕ) : D ⊆ Q n := by
    intro z hz
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hrho n) (by positivity : 0 ≤ 2 * s)
    exact ⟨⟨(mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hdelta.le)).trans_lt hz.1.1,
      hz.1.2⟩, Metric.ball_subset_ball (hrho n) hz.2⟩
  have hlevels (n : ℕ) : M / 2 ≤ level n := by
    change M / 2 ≤ M / 2 + M * (1 / 2 : ℝ) ^ (n + 1)
    exact le_add_of_nonneg_right (mul_nonneg hM.le (pow_nonneg (by norm_num) _))
  have hFinite (n : ℕ) :
      (volume : Measure (SpaceTime d)) (Q n ∩ {z | u z < level n}) < ∞ := by
    apply (measure_mono (Set.inter_subset_left : Q n ∩ {z | u z < level n} ⊆ Q n)).trans_lt
    dsimp only [Q]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  have hMassEq (n : ℕ) :
      ((volume : Measure (SpaceTime d)) (Q n ∩ {z | u z < level n})).toReal = delta * Y n := by
    rw [Set.inter_comm, ← Measure.restrict_apply' (hQmeas n)]
    dsimp only [Y]
    field_simp [hdelta.ne']
  have hMassLim : Tendsto
      (fun n => ((volume : Measure (SpaceTime d)) (Q n ∩ {z | u z < level n})).toReal)
      Filter.atTop (nhds 0) := by
    simp_rw [hMassEq]
    simpa only [mul_zero] using tendsto_const_nhds.mul hYlim
  exact ae_ge_of_lowSet_measure_tendsto_zero volume D hDmeas Q hDQ u level (M / 2)
    hlevels hFinite hMassLim

end MathLeanDirichletHeatKernelBounds.Internal.Interior
