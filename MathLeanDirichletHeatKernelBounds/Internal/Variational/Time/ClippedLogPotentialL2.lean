/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ClippedLogPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring

/-! Concrete weighted clipped-log potentials on real L² of a finite measure.
No weak time chain rule or energy-space compatibility is asserted here. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

theorem clippedLogGradient_nonneg_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ clippedLogGradient ε r ∧ clippedLogGradient ε r ≤ 1 / ε := by
  have hden : ε ≤ ε + max r 0 := le_add_of_nonneg_right (le_max_right r 0)
  exact ⟨one_div_nonneg.mpr (hε.le.trans hden),
    one_div_le_one_div_of_le hε hden⟩

theorem clippedLogPotential_abs_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |clippedLogPotential ε b - clippedLogPotential ε a| ≤ (1 / ε) * |b - a| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hasDerivAt_clippedLogPotential hε r).hasDerivWithinAt)
      (fun r _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (clippedLogGradient_nonneg_le hε r).1]
        exact (clippedLogGradient_nonneg_le hε r).2)
      (Set.mem_univ a) (Set.mem_univ b)
  simpa only [Real.norm_eq_abs] using h

theorem clippedLogPotential_abs_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |clippedLogPotential ε r| ≤ (1 / ε) * |r| := by
  simpa only [clippedLogPotential_zero, sub_zero] using
    clippedLogPotential_abs_sub_le hε 0 r

private theorem weight_abs_mul_le {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (z : ℝ) :
    |c * z| ≤ |z| := by
  rw [abs_mul, abs_of_nonneg hc.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.2 (abs_nonneg z)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable (w : α → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
variable {ε : ℝ} (hε : 0 < ε)

/-- The literal weighted spatial integral, with its integrability proved below. -/
def weightedClippedLogPotential (ε : ℝ) (w : α → ℝ) (u : Lp ℝ 2 μ) : ℝ :=
  ∫ x, w x * clippedLogPotential ε (u x) ∂μ

include hw hw01 hε in
theorem weightedClippedLogGradient_memLp (u : Lp ℝ 2 μ) :
    MemLp (fun x => w x * clippedLogGradient ε (u x)) 2 μ := by
  refine MemLp.of_bound
    (hw.aestronglyMeasurable.mul
      ((clippedLogGradient_continuous hε).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))) (1 / ε) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact (weight_abs_mul_le (hw01 x) _).trans (by
      rw [abs_of_nonneg (clippedLogGradient_nonneg_le hε (u x)).1]
      exact (clippedLogGradient_nonneg_le hε (u x)).2)

include hw hw01 hε in
theorem weightedClippedLogGradient_integrable (u : Lp ℝ 2 μ) :
    Integrable (fun x => w x * clippedLogGradient ε (u x)) μ :=
  (weightedClippedLogGradient_memLp w hw hw01 hε u).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)

/-- The actual L² reciprocal test, constructed from bounded measurable representatives. -/
def weightedClippedLogGradientL2 (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (weightedClippedLogGradient_memLp w hw hw01 hε u).toLp
    (fun x => w x * clippedLogGradient ε (u x))

include hw hw01 hε

theorem weightedClippedLogGradientL2_ae (u : Lp ℝ 2 μ) :
    (weightedClippedLogGradientL2 w hw hw01 hε u : α → ℝ) =ᵐ[μ]
      fun x => w x * clippedLogGradient ε (u x) :=
  (weightedClippedLogGradient_memLp w hw hw01 hε u).coeFn_toLp

theorem weightedClippedLogPotential_integrable (u : Lp ℝ 2 μ) :
    Integrable (fun x => w x * clippedLogPotential ε (u x)) μ := by
  have hu : Integrable (fun x => (1 / ε) * ‖u x‖) μ :=
    ((Lp.memLp u).integrable (by norm_num : (1 : ENNReal) ≤ 2)).norm.const_mul _
  refine hu.mono'
    (hw.aestronglyMeasurable.mul
      ((contDiff_clippedLogPotential hε).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (weight_abs_mul_le (hw01 x) _).trans (clippedLogPotential_abs_le hε (u x))

theorem weightedClippedLogGradientL2_norm_sub_le (u v : Lp ℝ 2 μ) :
    ‖weightedClippedLogGradientL2 w hw hw01 hε u -
      weightedClippedLogGradientL2 w hw hw01 hε v‖ ≤ (1 / ε ^ 2) * ‖u - v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (weightedClippedLogGradientL2 w hw hw01 hε u)
      (weightedClippedLogGradientL2 w hw hw01 hε v),
    weightedClippedLogGradientL2_ae w hw hw01 hε u,
    weightedClippedLogGradientL2_ae w hw hw01 hε v, Lp.coeFn_sub u v]
    with x hsub hu hv huv
  simp only [hsub, hu, hv, huv, Pi.sub_apply, Real.norm_eq_abs]
  rw [← mul_sub]
  exact (weight_abs_mul_le (hw01 x) _).trans
    (clippedLogGradient_abs_sub_le hε (u x) (v x))

theorem weightedClippedLogGradientL2_lipschitz :
    LipschitzWith (Real.toNNReal (1 / ε ^ 2))
      (weightedClippedLogGradientL2 w hw hw01 hε : Lp ℝ 2 μ → Lp ℝ 2 μ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.toNNReal_of_nonneg
    (div_nonneg zero_le_one (sq_nonneg ε))]
  exact weightedClippedLogGradientL2_norm_sub_le w hw hw01 hε u v

theorem weightedClippedLogGradientL2_continuous :
    Continuous (weightedClippedLogGradientL2 w hw hw01 hε : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  (weightedClippedLogGradientL2_lipschitz w hw hw01 hε).continuous

/-- Integrating the concrete scalar Taylor remainder yields the L² remainder. -/
theorem weightedClippedLogPotential_remainder (u v : Lp ℝ 2 μ) :
    |weightedClippedLogPotential ε w v - weightedClippedLogPotential ε w u -
      ⟪weightedClippedLogGradientL2 w hw hw01 hε u, v - u⟫_ℝ| ≤
        (1 / ε ^ 2) * ‖v - u‖ ^ 2 := by
  let G := weightedClippedLogGradientL2 w hw hw01 hε u
  let R : α → ℝ := fun x => w x * clippedLogPotential ε (v x) -
    w x * clippedLogPotential ε (u x) - G x * ((v - u) x)
  have hv := weightedClippedLogPotential_integrable w hw hw01 hε v
  have hu := weightedClippedLogPotential_integrable w hw hw01 hε u
  have hp := l2_integrable_mul G (v - u)
  have hR : Integrable R μ := (hv.sub hu).sub hp
  have hD : Integrable (fun x => (1 / ε ^ 2) * ((v - u) x) ^ 2) μ :=
    (Lp.memLp (v - u)).integrable_sq.const_mul _
  have heq : (∫ x, R x ∂μ) = weightedClippedLogPotential ε w v -
      weightedClippedLogPotential ε w u - ⟪G, v - u⟫_ℝ := by
    have hsubint : (∫ x, w x * clippedLogPotential ε (v x) -
        w x * clippedLogPotential ε (u x) ∂μ) =
        weightedClippedLogPotential ε w v - weightedClippedLogPotential ε w u := by
      simpa only [Pi.sub_def, weightedClippedLogPotential] using integral_sub hv hu
    calc
      _ = (∫ x, w x * clippedLogPotential ε (v x) -
          w x * clippedLogPotential ε (u x) ∂μ) -
          ∫ x, G x * ((v - u) x) ∂μ := by
            simpa only [R, Pi.sub_def] using integral_sub (hv.sub hu) hp
      _ = _ := by rw [hsubint, ← l2_inner_eq_integral_mul]
  have hbound : ∀ᵐ x ∂μ, ‖R x‖ ≤ (1 / ε ^ 2) * ((v - u) x) ^ 2 := by
    filter_upwards [weightedClippedLogGradientL2_ae w hw hw01 hε u,
      Lp.coeFn_sub v u] with x hg hsub
    have hRx : R x = w x * (clippedLogPotential ε (v x) -
        clippedLogPotential ε (u x) - clippedLogGradient ε (u x) * (v x - u x)) := by
      dsimp only [R, G]
      rw [hg, hsub]
      simp only [Pi.sub_apply]
      ring
    rw [hRx, Real.norm_eq_abs, hsub, Pi.sub_apply, ← sq_abs (v x - u x)]
    exact (weight_abs_mul_le (hw01 x) _).trans
      (clippedLogPotential_quadratic_remainder hε (u x) (v x))
  have h := norm_integral_le_of_norm_le hD hbound
  rw [heq, Real.norm_eq_abs, integral_const_mul, ← l2_norm_sq_eq_integral_sq] at h
  exact h

theorem hasFDerivAt_weightedClippedLogPotential (u : Lp ℝ 2 μ) :
    HasFDerivAt (weightedClippedLogPotential ε w)
      (innerSL ℝ (weightedClippedLogGradientL2 w hw hw01 hε u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig :
      (fun h : Lp ℝ 2 μ => weightedClippedLogPotential ε w (u + h) -
        weightedClippedLogPotential ε w u -
        innerSL ℝ (weightedClippedLogGradientL2 w hw hw01 hε u) h)
        =O[𝓝 0] (fun h : Lp ℝ 2 μ => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (1 / ε ^ 2)
    apply Filter.Eventually.of_forall
    intro h
    have hrem := weightedClippedLogPotential_remainder w hw hw01 hε u (u + h)
    simp only [add_sub_cancel_left] at hrem
    rw [innerSL_apply_apply, Real.norm_eq_abs, norm_pow, norm_norm]
    exact hrem
  exact hbig.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

theorem continuous_weightedClippedLogPotential :
    Continuous (weightedClippedLogPotential ε w : Lp ℝ 2 μ → ℝ) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hasFDerivAt_weightedClippedLogPotential w hw hw01 hε u).continuousAt

theorem contDiff_weightedClippedLogPotential :
    ContDiff ℝ 1 (weightedClippedLogPotential ε w : Lp ℝ 2 μ → ℝ) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u => innerSL ℝ (weightedClippedLogGradientL2 w hw hw01 hε u), ?_,
      hasFDerivAt_weightedClippedLogPotential w hw hw01 hε⟩
  exact (innerSL ℝ).continuous.comp
    (weightedClippedLogGradientL2_continuous w hw hw01 hε)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
