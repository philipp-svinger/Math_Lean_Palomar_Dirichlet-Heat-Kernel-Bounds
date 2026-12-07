/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Ring

/-! Scalar weighted testing obtained from an integrable energy balance. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology Interval

/-- An integrable density and its endpoint primitive identity give absolute
continuity of the scalar energy, including both endpoints. -/
theorem energyBalance_absolutelyContinuous {a b : ℝ} (E ρ : ℝ → ℝ)
    (hρ : IntervalIntegrable ρ volume a b)
    (hE : ∀ t ∈ uIcc a b, E t = E a + ∫ x in a..t, ρ x) :
    AbsolutelyContinuousOnInterval E a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => E a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => E a)).contDiffOn.absolutelyContinuousOnInterval
  have hp := hρ.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  exact (hc.fun_add hp).congr (fun t ht => (hE t ht).symm)

/-- Integrate a pointwise energy comparison against a nonnegative time weight. -/
theorem weighted_energy_integral_le {I : Set ℝ} {c e C : ℝ} {η cut raw err : ℝ → ℝ}
    (hce : c ≤ e) (hsub : Ioo c e ⊆ I) (hη : ContinuousOn η (Icc c e))
    (hη0 : ∀ t ∈ Icc c e, 0 ≤ η t)
    (hcut : IntegrableOn cut I volume) (herr : IntegrableOn err I volume)
    (hraw : IntervalIntegrable (fun t => η t * raw t) volume c e)
    (hpoint : ∀ᵐ t ∂volume.restrict I, cut t - C * err t ≤ raw t) :
    (∫ t in c..e, η t * cut t) ≤
      (∫ t in c..e, η t * raw t) + C * (∫ t in c..e, η t * err t) := by
  have hcutOn := IntegrableOn.continuousOn_mul_of_subset hη (hcut.mono_set hsub) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self
  have herrOn := IntegrableOn.continuousOn_mul_of_subset hη (herr.mono_set hsub) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self
  have hrawOn := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hraw
  have hpoint' : ∀ᵐ t ∂volume.restrict (Ioo c e),
      η t * cut t ≤ η t * raw t + C * (η t * err t) := by
    filter_upwards [hpoint.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t hlt ht
    calc
      _ ≤ η t * (raw t + C * err t) :=
        mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hlt) (hη0 t (Ioo_subset_Icc_self ht))
      _ = _ := by ring
  simp only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ t in Ioo c e, (η t * raw t + C * (η t * err t)) :=
      integral_mono_ae hcutOn (hrawOn.add (herrOn.const_mul C)) hpoint'
    _ = _ := by rw [integral_add hrawOn (herrOn.const_mul C), integral_const_mul]

/-- Weighted testing is a scalar consequence of the actual endpoint balance.
The two weighted densities are explicitly integrable; the weight may be
nonzero at either endpoint. -/
theorem energyBalance_weighted_identity {a b : ℝ} (E ρ : ℝ → ℝ)
    (hρ : IntervalIntegrable ρ volume a b)
    (hE : ∀ t ∈ uIcc a b, E t = E a + ∫ x in a..t, ρ x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    IntervalIntegrable (fun t => deriv η t * E t) volume a b ∧
    IntervalIntegrable (fun t => η t * ρ t) volume a b ∧
    η b * E b - η a * E a =
      (∫ t in a..b, deriv η t * E t) + ∫ t in a..b, η t * ρ t := by
  let P : ℝ → ℝ := fun t => E a + ∫ x in a..t, ρ x
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => E a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => E a)).contDiffOn.absolutelyContinuousOnInterval
  have hp : AbsolutelyContinuousOnInterval P a b :=
    hc.fun_add (hρ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have heq : EqOn P E (uIcc a b) := fun t ht => (hE t ht).symm
  have hEc := energyBalance_absolutelyContinuous E ρ hρ hE
  have hderiv : ∀ᵐ t, t ∈ uIcc a b → deriv P t = ρ t := by
    filter_upwards [hρ.ae_hasDerivAt_integral] with t ht hmem
    exact ((ht hmem a left_mem_uIcc).const_add (E a)).deriv
  have hfirst : (∫ t in a..b, η t * deriv P t) =
      ∫ t in a..b, η t * ρ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with t ht hmem
    exact congrArg (fun x : ℝ => η t * x) (ht (uIoc_subset_uIcc hmem))
  have hsecond : (∫ t in a..b, deriv η t * P t) =
      ∫ t in a..b, deriv η t * E t :=
    intervalIntegral.integral_congr fun t ht =>
      congrArg (fun x : ℝ => deriv η t * x) (heq ht)
  have hb := (hη.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul hp
  rw [hfirst, hsecond, heq right_mem_uIcc, heq left_mem_uIcc] at hb
  refine ⟨(hη.continuous_deriv_one.continuousOn.mul hEc.continuousOn).intervalIntegrable,
    hρ.continuousOn_mul hη.continuous.continuousOn, ?_⟩
  linarith only [hb]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
