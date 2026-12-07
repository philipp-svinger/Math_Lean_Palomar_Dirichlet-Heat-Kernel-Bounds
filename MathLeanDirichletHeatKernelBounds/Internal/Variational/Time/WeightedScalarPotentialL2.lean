/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring

/-! Weighted scalar potentials on real L² of any finite measure. Scalar
derivative bounds and Lipschitz gradients yield the actual Fréchet derivative.
No weak PDE or energy-space time chain rule is asserted here. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Asymptotics
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

variable {Φ g : ℝ → ℝ} {L B : ℝ≥0}

/-- The derivative bound gives the scalar Lipschitz estimate by the mean value theorem. -/
theorem scalarPotential_abs_sub_le
    (hΦ : ∀ r, HasDerivAt Φ (g r) r) (hB : ∀ r, ‖g r‖ ≤ (B : ℝ))
    (a b : ℝ) : |Φ b - Φ a| ≤ (B : ℝ) * |b - a| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hΦ r).hasDerivWithinAt) (fun r _ => hB r)
    (Set.mem_univ a) (Set.mem_univ b)
  simpa only [Real.norm_eq_abs] using h

theorem scalarPotential_lipschitz
    (hΦ : ∀ r, HasDerivAt Φ (g r) r) (hB : ∀ r, ‖g r‖ ≤ (B : ℝ)) :
    LipschitzWith B Φ := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  simpa only [Real.dist_eq] using scalarPotential_abs_sub_le hΦ hB b a

/-- The constant Φ(0) is retained; no normalization of the primitive is assumed. -/
theorem scalarPotential_abs_le
    (hΦ : ∀ r, HasDerivAt Φ (g r) r) (hB : ∀ r, ‖g r‖ ≤ (B : ℝ))
    (r : ℝ) : |Φ r| ≤ (B : ℝ) * |r| + |Φ 0| := by
  calc
    |Φ r| = |(Φ r - Φ 0) + Φ 0| := by rw [sub_add_cancel]
    _ ≤ |Φ r - Φ 0| + |Φ 0| := abs_add_le _ _
    _ ≤ (B : ℝ) * |r| + |Φ 0| :=
      add_le_add (by simpa only [sub_zero] using
        scalarPotential_abs_sub_le hΦ hB 0 r) le_rfl

/-- FTC and the Lipschitz bound on the actual scalar derivative give Taylor's bound. -/
theorem scalarPotential_quadratic_remainder
    (hΦ : ∀ r, HasDerivAt Φ (g r) r) (hg : LipschitzWith L g) (a b : ℝ) :
    |Φ b - Φ a - g a * (b - a)| ≤ (L : ℝ) * |b - a| ^ 2 := by
  let F : ℝ → ℝ := fun x => Φ x - g a * (x - a)
  have hd (x : ℝ) : HasDerivAt F (g x - g a) x := by
    simpa only [F, mul_one, id_eq, Pi.sub_def] using
      (hΦ x).sub (((hasDerivAt_id x).sub_const a).const_mul (g a))
  have heq : (∫ x in a..b, g x - g a) = Φ b - Φ a - g a * (b - a) := by
    calc
      _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) ((hg.continuous.sub continuous_const).intervalIntegrable a b)
      _ = _ := by dsimp only [F]; ring
  have hbound : ∀ x ∈ Ι a b, ‖g x - g a‖ ≤ (L : ℝ) * |b - a| := by
    intro x hx
    have hga : ‖g x - g a‖ ≤ (L : ℝ) * |x - a| := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul x a
    exact hga.trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)) L.coe_nonneg)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [heq, Real.norm_eq_abs] at h
  simpa only [pow_two, mul_assoc] using h

private theorem scalar_weight_abs_mul_le {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (z : ℝ) :
    |c * z| ≤ |z| := by
  rw [abs_mul, abs_of_nonneg hc.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.2 (abs_nonneg z)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable (w : α → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
variable (hΦ : ∀ r, HasDerivAt Φ (g r) r)
variable (hg : LipschitzWith L g) (hB : ∀ r, ‖g r‖ ≤ (B : ℝ))

include hΦ hB in
/-- Linear growth, including the constant term, gives actual L² membership. -/
theorem scalarPotential_memLp (u : Lp ℝ 2 μ) : MemLp (fun x => Φ (u x)) 2 μ := by
  have hu : MemLp (fun x => (B : ℝ) * ‖u x‖ + |Φ 0|) 2 μ :=
    ((Lp.memLp u).norm.const_mul _).add (memLp_const _)
  refine hu.mono'
    ((scalarPotential_lipschitz hΦ hB).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using scalarPotential_abs_le hΦ hB (u x)

include hΦ hB in
theorem scalarPotential_integrable (u : Lp ℝ 2 μ) :
    Integrable (fun x => Φ (u x)) μ :=
  (scalarPotential_memLp hΦ hB u).integrable (by norm_num : (1 : ENNReal) ≤ 2)

/-- The literal weighted spatial integral, with its integrability proved below. -/
def weightedScalarPotential (Φ : ℝ → ℝ) (w : α → ℝ) (u : Lp ℝ 2 μ) : ℝ :=
  ∫ x, w x * Φ (u x) ∂μ

include hw hw01 hg hB in
theorem weightedScalarGradient_memLp (u : Lp ℝ 2 μ) :
    MemLp (fun x => w x * g (u x)) 2 μ := by
  refine MemLp.of_bound
    (hw.aestronglyMeasurable.mul
      (hg.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))) (B : ℝ) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact (scalar_weight_abs_mul_le (hw01 x) _).trans (by
      simpa only [Real.norm_eq_abs] using hB (u x))

include hw hw01 hg hB in
theorem weightedScalarGradient_integrable (u : Lp ℝ 2 μ) :
    Integrable (fun x => w x * g (u x)) μ :=
  (weightedScalarGradient_memLp w hw hw01 hg hB u).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)

/-- The actual weighted scalar gradient, constructed by `MemLp.toLp` on every input. -/
def weightedScalarGradientL2 (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (weightedScalarGradient_memLp w hw hw01 hg hB u).toLp
    (fun x => w x * g (u x))

include hw hw01 hg hB

theorem weightedScalarGradientL2_ae (u : Lp ℝ 2 μ) :
    (weightedScalarGradientL2 w hw hw01 hg hB u : α → ℝ) =ᵐ[μ]
      fun x => w x * g (u x) :=
  (weightedScalarGradient_memLp w hw hw01 hg hB u).coeFn_toLp

include hΦ in
omit hg hB in
theorem weightedScalarPotential_memLp (_hg : LipschitzWith L g)
    (hB : ∀ r, ‖g r‖ ≤ (B : ℝ)) (u : Lp ℝ 2 μ) :
    MemLp (fun x => w x * Φ (u x)) 2 μ := by
  refine (scalarPotential_memLp hΦ hB u).mono
    (hw.aestronglyMeasurable.mul
      ((scalarPotential_lipschitz hΦ hB).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u))) ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using scalar_weight_abs_mul_le (hw01 x) (Φ (u x))

include hΦ in
theorem weightedScalarPotential_integrable (u : Lp ℝ 2 μ) :
    Integrable (fun x => w x * Φ (u x)) μ :=
  (weightedScalarPotential_memLp w hw hw01 hΦ hg hB u).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)

theorem weightedScalarGradientL2_norm_sub_le (u v : Lp ℝ 2 μ) :
    ‖weightedScalarGradientL2 w hw hw01 hg hB u -
      weightedScalarGradientL2 w hw hw01 hg hB v‖ ≤ (L : ℝ) * ‖u - v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (weightedScalarGradientL2 w hw hw01 hg hB u)
      (weightedScalarGradientL2 w hw hw01 hg hB v),
    weightedScalarGradientL2_ae w hw hw01 hg hB u,
    weightedScalarGradientL2_ae w hw hw01 hg hB v, Lp.coeFn_sub u v]
    with x hsub hu hv huv
  simp only [hsub, hu, hv, huv, Pi.sub_apply, Real.norm_eq_abs]
  rw [← mul_sub]
  exact (scalar_weight_abs_mul_le (hw01 x) _).trans (by
    simpa only [Real.dist_eq] using hg.dist_le_mul (u x) (v x))

theorem weightedScalarGradientL2_lipschitz :
    LipschitzWith L
      (weightedScalarGradientL2 w hw hw01 hg hB : Lp ℝ 2 μ → Lp ℝ 2 μ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact weightedScalarGradientL2_norm_sub_le w hw hw01 hg hB u v

theorem weightedScalarGradientL2_continuous :
    Continuous (weightedScalarGradientL2 w hw hw01 hg hB : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  (weightedScalarGradientL2_lipschitz w hw hw01 hg hB).continuous

include hΦ in
/-- Integrating the proved scalar Taylor remainder yields the L² remainder. -/
theorem weightedScalarPotential_remainder (u v : Lp ℝ 2 μ) :
    |weightedScalarPotential Φ w v - weightedScalarPotential Φ w u -
      ⟪weightedScalarGradientL2 w hw hw01 hg hB u, v - u⟫_ℝ| ≤
        (L : ℝ) * ‖v - u‖ ^ 2 := by
  let G : Lp ℝ 2 μ := weightedScalarGradientL2 w hw hw01 hg hB u
  let R : α → ℝ := fun x => w x * Φ (v x) -
    w x * Φ (u x) - G x * ((v - u) x)
  have hv := weightedScalarPotential_integrable w hw hw01 hΦ hg hB v
  have hu := weightedScalarPotential_integrable w hw hw01 hΦ hg hB u
  have hp := l2_integrable_mul G (v - u)
  have hR : Integrable R μ := (hv.sub hu).sub hp
  have hD : Integrable (fun x => (L : ℝ) * ((v - u) x) ^ 2) μ :=
    (Lp.memLp (v - u)).integrable_sq.const_mul _
  have heq : (∫ x, R x ∂μ) = weightedScalarPotential Φ w v -
      weightedScalarPotential Φ w u - ⟪G, v - u⟫_ℝ := by
    have hsubint : (∫ x, w x * Φ (v x) -
        w x * Φ (u x) ∂μ) =
        weightedScalarPotential Φ w v - weightedScalarPotential Φ w u := by
      simpa only [Pi.sub_def, weightedScalarPotential] using integral_sub hv hu
    calc
      _ = (∫ x, w x * Φ (v x) -
          w x * Φ (u x) ∂μ) -
          ∫ x, G x * ((v - u) x) ∂μ := by
            simpa only [R, Pi.sub_def] using integral_sub (hv.sub hu) hp
      _ = _ := by rw [hsubint, ← l2_inner_eq_integral_mul]
  have hbound : ∀ᵐ x ∂μ, ‖R x‖ ≤ (L : ℝ) * ((v - u) x) ^ 2 := by
    filter_upwards [weightedScalarGradientL2_ae w hw hw01 hg hB u,
      Lp.coeFn_sub v u] with x hgrad hsub
    have hRx : R x = w x * (Φ (v x) -
        Φ (u x) - g (u x) * (v x - u x)) := by
      dsimp only [R, G]
      rw [hgrad, hsub]
      simp only [Pi.sub_apply]
      ring
    rw [hRx, Real.norm_eq_abs, hsub, Pi.sub_apply, ← sq_abs (v x - u x)]
    exact (scalar_weight_abs_mul_le (hw01 x) _).trans
      (scalarPotential_quadratic_remainder hΦ hg (u x) (v x))
  have h := norm_integral_le_of_norm_le hD hbound
  rw [heq, Real.norm_eq_abs, integral_const_mul, ← l2_norm_sq_eq_integral_sq] at h
  exact h

include hΦ in
theorem hasFDerivAt_weightedScalarPotential (u : Lp ℝ 2 μ) :
    HasFDerivAt (weightedScalarPotential Φ w)
      (innerSL ℝ (weightedScalarGradientL2 w hw hw01 hg hB u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig :
      (fun h : Lp ℝ 2 μ => weightedScalarPotential Φ w (u + h) -
        weightedScalarPotential Φ w u -
        innerSL ℝ (weightedScalarGradientL2 w hw hw01 hg hB u) h)
        =O[𝓝 0] (fun h : Lp ℝ 2 μ => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (L : ℝ)
    apply Filter.Eventually.of_forall
    intro h
    have hrem := weightedScalarPotential_remainder w hw hw01 hΦ hg hB u (u + h)
    simp only [add_sub_cancel_left] at hrem
    rw [innerSL_apply_apply, Real.norm_eq_abs, norm_pow, norm_norm]
    exact hrem
  exact hbig.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

include hΦ in
theorem continuous_weightedScalarPotential :
    Continuous (weightedScalarPotential Φ w : Lp ℝ 2 μ → ℝ) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hasFDerivAt_weightedScalarPotential w hw hw01 hΦ hg hB u).continuousAt

include hΦ in
theorem contDiff_weightedScalarPotential :
    ContDiff ℝ 1 (weightedScalarPotential Φ w : Lp ℝ 2 μ → ℝ) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u => innerSL ℝ (weightedScalarGradientL2 w hw hw01 hg hB u), ?_,
      hasFDerivAt_weightedScalarPotential w hw hw01 hΦ hg hB⟩
  exact (innerSL ℝ).continuous.comp
    (weightedScalarGradientL2_continuous w hw hw01 hg hB)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
