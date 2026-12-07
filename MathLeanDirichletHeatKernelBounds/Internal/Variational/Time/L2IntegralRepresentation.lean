/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! Bochner integration of L² paths on finite measure spaces, identified through
their actual product representatives. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

/-- Integration over a measurable set is a continuous linear map on L² when
the ambient measure is finite. -/
def l2SetIntegralCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (S : Set ℝ) (hS : MeasurableSet S) : Lp E 2 μ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing μ 2 2
    (((memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ).indicator
      hS.nullMeasurableSet).toLp
      (S.indicator (fun _ : ℝ => (1 : ℝ))))

/-- The L² integration operator is the literal set integral. -/
theorem l2SetIntegralCLM_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp E 2 μ) : l2SetIntegralCLM μ S hS f = ∫ x in S, f x ∂μ := by
  rw [l2SetIntegralCLM, ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [((memLp_const (1 : ℝ) :
    MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ).indicator hS.nullMeasurableSet).coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]
  by_cases hs : x ∈ S
  · simp only [indicator_of_mem hs, one_smul]
  · simp only [indicator_of_notMem hs, zero_smul]

/-- The integral of an integrable L²-valued curve is identified by a jointly
integrable representative. This is an actual Fubini statement, with no
point-evaluation map on L² used. -/
theorem l2_integral_eq_of_rep {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SFinite ν]
    (F : ℝ → Lp E 2 μ) (hF : Integrable F ν)
    (f : ℝ × ℝ → E) (hf : Integrable f (ν.prod μ))
    (hrep : ∀ᵐ t ∂ν, (F t : ℝ → E) =ᵐ[μ] fun x => f (t, x))
    (g : Lp E 2 μ) (hg : (g : ℝ → E) =ᵐ[μ] fun x => ∫ t, f (t, x) ∂ν) :
    (∫ t, F t ∂ν) = g := by
  apply Lp.ext
  apply Lp.ae_eq_of_forall_setIntegral_eq _ _ (by norm_num)
  · intro S _ _
    exact ((Lp.memLp (∫ t, F t ∂ν)).integrable (by norm_num)).integrableOn
  · intro S _ _
    exact ((Lp.memLp g).integrable (by norm_num)).integrableOn
  intro S hS _
  have hfs : Integrable f (ν.prod (μ.restrict S)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    (∫ x in S, (∫ t, F t ∂ν) x ∂μ) =
        l2SetIntegralCLM μ S hS (∫ t, F t ∂ν) :=
      (l2SetIntegralCLM_apply μ S hS _).symm
    _ = ∫ t, l2SetIntegralCLM μ S hS (F t) ∂ν :=
      ((l2SetIntegralCLM μ S hS).integral_comp_comm hF).symm
    _ = ∫ t, ∫ x in S, f (t, x) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep] with t ht
      rw [l2SetIntegralCLM_apply]
      exact integral_congr_ae (ae_restrict_of_ae ht)
    _ = ∫ x in S, ∫ t, f (t, x) ∂ν ∂μ := integral_integral_swap hfs
    _ = ∫ x in S, g x ∂μ := integral_congr_ae (ae_restrict_of_ae hg.symm)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
