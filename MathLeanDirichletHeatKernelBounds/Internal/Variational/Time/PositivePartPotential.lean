/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The squared positive-part norm is differentiable on real L² even though the positive-part map
need not be. A scalar quadratic remainder gives the chain rule for differentiable L² paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The scalar positive-part energy has a nonnegative quadratic remainder. -/
theorem positive_part_quadratic_remainder (a b : ℝ) :
    0 ≤ (1 / 2 : ℝ) * (max b 0) ^ 2 - (1 / 2 : ℝ) * (max a 0) ^ 2 -
        max a 0 * (b - a) ∧
    (1 / 2 : ℝ) * (max b 0) ^ 2 - (1 / 2 : ℝ) * (max a 0) ^ 2 -
        max a 0 * (b - a) ≤ (1 / 2 : ℝ) * (b - a) ^ 2 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simp only [max_eq_left ha, max_eq_left hb]
      constructor <;> nlinarith only [sq_nonneg (b - a)]
    · have hb' : b ≤ 0 := (lt_of_not_ge hb).le
      simp only [max_eq_left ha, max_eq_right hb']
      constructor <;>
        nlinarith only [sq_nonneg a, sq_nonneg b,
          mul_nonpos_of_nonneg_of_nonpos ha hb']
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    by_cases hb : 0 ≤ b
    · simp only [max_eq_right ha', max_eq_left hb]
      constructor <;>
        nlinarith only [sq_nonneg a, sq_nonneg b,
          mul_nonpos_of_nonpos_of_nonneg ha' hb]
    · have hb' : b ≤ 0 := (lt_of_not_ge hb).le
      simp only [max_eq_right ha', max_eq_right hb']
      constructor <;> nlinarith only [sq_nonneg (b - a)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The actual positive part in `L²`, implemented by Mathlib's zero-preserving
Lipschitz composition. -/
def positivePartL2 (u : Lp ℝ 2 μ) : Lp ℝ 2 μ := Lp.posPart u

/-- The representative of the constructed positive part is the scalar maximum. -/
theorem positivePartL2_ae (u : Lp ℝ 2 μ) :
    (positivePartL2 u : α → ℝ) =ᵐ[μ] fun x => max (u x) 0 :=
  Lp.coeFn_posPart u

/-- An explicit identification with the existing Mathlib construction. -/
theorem positivePartL2_eq_posPart (u : Lp ℝ 2 μ) :
    positivePartL2 u = Lp.posPart u := rfl

theorem positivePartL2_lipschitz :
    LipschitzWith 1 (positivePartL2 : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)

theorem positivePartL2_continuous :
    Continuous (positivePartL2 : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  positivePartL2_lipschitz.continuous

theorem positivePartL2_norm_sub_le (u v : Lp ℝ 2 μ) :
    ‖positivePartL2 u - positivePartL2 v‖ ≤ ‖u - v‖ := by
  simpa only [positivePartL2, Lp.posPart, NNReal.coe_one, one_mul] using
    Lp.lipschitzWith_pos_part.norm_compLp_sub_le (max_eq_right le_rfl) u v

/-- One-half the squared `L²` norm of the actual positive part. -/
def positivePartPotential (u : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖positivePartL2 u‖ ^ 2

/-- Real `L²` inner products are actual integrals of products. -/
theorem l2_inner_eq_integral_mul (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  simpa only [Real.inner_apply] using
    (L2.inner_def (𝕜 := ℝ) u v)

/-- The square of the real `L²` norm is the actual integral of the square. -/
theorem l2_norm_sq_eq_integral_sq (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul]
  simp only [pow_two]

/-- Products of real `L²` representatives are integrable, without a finite
measure assumption. -/
theorem l2_integrable_mul (u v : Lp ℝ 2 μ) :
    Integrable (fun x => u x * v x) μ := by
  simpa only [Real.inner_apply] using
    (L2.integrable_inner (𝕜 := ℝ) u v)

/-- The potential equals the spatial integral of the literal scalar energy. -/
theorem positivePartPotential_eq_integral (u : Lp ℝ 2 μ) :
    positivePartPotential u = ∫ x, (1 / 2 : ℝ) * (max (u x) 0) ^ 2 ∂μ := by
  rw [positivePartPotential, l2_norm_sq_eq_integral_sq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [positivePartL2_ae u] with x hx
  rw [hx]

/-- Integrating the scalar remainder gives a quadratic bound in the genuine
`L²` norm. The linear term is the genuine `L²` inner product. -/
theorem positivePartPotential_remainder (u v : Lp ℝ 2 μ) :
    0 ≤ positivePartPotential v - positivePartPotential u -
        ⟪positivePartL2 u, v - u⟫_ℝ ∧
    positivePartPotential v - positivePartPotential u -
        ⟪positivePartL2 u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  let R : α → ℝ := fun x =>
    (1 / 2 : ℝ) * (positivePartL2 v x) ^ 2 -
      (1 / 2 : ℝ) * (positivePartL2 u x) ^ 2 -
      positivePartL2 u x * ((v - u) x)
  have hv : Integrable (fun x => (1 / 2 : ℝ) * (positivePartL2 v x) ^ 2) μ :=
    (Lp.memLp (positivePartL2 v)).integrable_sq.const_mul _
  have hu : Integrable (fun x => (1 / 2 : ℝ) * (positivePartL2 u x) ^ 2) μ :=
    (Lp.memLp (positivePartL2 u)).integrable_sq.const_mul _
  have hp := l2_integrable_mul (positivePartL2 u) (v - u)
  have hR : Integrable R μ := (hv.sub hu).sub hp
  have hD : Integrable (fun x => (1 / 2 : ℝ) * ((v - u) x) ^ 2) μ :=
    (Lp.memLp (v - u)).integrable_sq.const_mul _
  have hR_eq : (∫ x, R x ∂μ) = positivePartPotential v -
      positivePartPotential u - ⟪positivePartL2 u, v - u⟫_ℝ := by
    dsimp only [R]
    have hsub := integral_sub (hv.sub hu) hp
    have hsub' := integral_sub hv hu
    simp only [Pi.sub_apply] at hsub hsub'
    rw [hsub, hsub',
      integral_const_mul, integral_const_mul,
      ← l2_norm_sq_eq_integral_sq, ← l2_norm_sq_eq_integral_sq,
      ← l2_inner_eq_integral_mul]
    rfl
  have hbounds : ∀ᵐ x ∂μ, 0 ≤ R x ∧
      R x ≤ (1 / 2 : ℝ) * ((v - u) x) ^ 2 := by
    filter_upwards [positivePartL2_ae u, positivePartL2_ae v,
      Lp.coeFn_sub v u] with x hux hvx hsub
    simpa only [R, hux, hvx, hsub, Pi.sub_apply] using
      positive_part_quadratic_remainder (u x) (v x)
  constructor
  · rw [← hR_eq]
    exact integral_nonneg_of_ae (hbounds.mono fun _ hx => hx.1)
  · have hle := integral_mono_ae hR hD (hbounds.mono fun _ hx => hx.2)
    rw [hR_eq, integral_const_mul, ← l2_norm_sq_eq_integral_sq] at hle
    exact hle

/-- The positive-part energy is Fréchet differentiable even where its argument
vanishes on a set of positive measure. -/
theorem hasFDerivAt_positivePartPotential (u : Lp ℝ 2 μ) :
    HasFDerivAt positivePartPotential (innerSL ℝ (positivePartL2 u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig :
      (fun h : Lp ℝ 2 μ => positivePartPotential (u + h) -
        positivePartPotential u - innerSL ℝ (positivePartL2 u) h)
        =O[𝓝 0] (fun h : Lp ℝ 2 μ => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (1 / 2 : ℝ)
    apply Filter.Eventually.of_forall
    intro h
    have hrem := positivePartPotential_remainder u (u + h)
    simp only [add_sub_cancel_left] at hrem
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hrem.1,
      norm_pow, norm_norm]
    exact hrem.2
  exact hbig.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

/-- The derivative of the positive-part potential is continuous. -/
theorem continuous_positivePartPotential_derivative :
    Continuous (fun u : Lp ℝ 2 μ => innerSL ℝ (positivePartL2 u)) :=
  (innerSL ℝ).continuous.comp positivePartL2_continuous

/-- The positive-part potential is `C¹` on all of real `L²`. -/
theorem contDiff_positivePartPotential :
    ContDiff ℝ 1 (positivePartPotential : Lp ℝ 2 μ → ℝ) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u => innerSL ℝ (positivePartL2 u),
      continuous_positivePartPotential_derivative, hasFDerivAt_positivePartPotential⟩

/-- Chain rule along an `L²`-differentiable path. This does not assume that a
weak solution's time derivative belongs to `L²`. -/
theorem hasDerivAt_positivePartPotential {U : ℝ → Lp ℝ 2 μ}
    {U' : Lp ℝ 2 μ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun r => positivePartPotential (U r))
      ⟪positivePartL2 (U t), U'⟫_ℝ t := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hasFDerivAt_positivePartPotential (U t)).comp_hasDerivAt t hU

/-- The negative-part potential is obtained by reflecting the argument. -/
def negativePartPotential (u : Lp ℝ 2 μ) : ℝ := positivePartPotential (-u)

/-- The reflected potential is literally one-half the squared norm of the
nonnegative negative part. -/
theorem negativePartPotential_eq_norm (u : Lp ℝ 2 μ) :
    negativePartPotential u = (1 / 2 : ℝ) * ‖Lp.negPart u‖ ^ 2 := rfl

theorem hasFDerivAt_negativePartPotential (u : Lp ℝ 2 μ) :
    HasFDerivAt negativePartPotential (-innerSL ℝ (Lp.negPart u)) u := by
  change HasFDerivAt (fun v : Lp ℝ 2 μ => positivePartPotential (-v))
    (-innerSL ℝ (Lp.negPart u)) u
  simpa only [positivePartL2, Lp.negPart,
    Function.comp_def, Pi.neg_apply, id_eq,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using
    (hasFDerivAt_positivePartPotential (-u)).comp u (hasFDerivAt_id u).neg

theorem continuous_negativePartPotential_derivative :
    Continuous (fun u : Lp ℝ 2 μ => -innerSL ℝ (Lp.negPart u)) :=
  ((innerSL ℝ).continuous.comp Lp.continuous_negPart).neg

theorem contDiff_negativePartPotential :
    ContDiff ℝ 1 (negativePartPotential : Lp ℝ 2 μ → ℝ) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u => -innerSL ℝ (Lp.negPart u),
      continuous_negativePartPotential_derivative, hasFDerivAt_negativePartPotential⟩

/-- The negative-part time term has the required minus sign. -/
theorem hasDerivAt_negativePartPotential {U : ℝ → Lp ℝ 2 μ}
    {U' : Lp ℝ 2 μ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun r => negativePartPotential (U r))
      (-⟪Lp.negPart (U t), U'⟫_ℝ) t := by
  simpa only [Function.comp_def, neg_apply,
    innerSL_apply_apply] using
    (hasFDerivAt_negativePartPotential (U t)).comp_hasDerivAt t hU

end MathLeanDirichletHeatKernelBounds.Internal.Variational
