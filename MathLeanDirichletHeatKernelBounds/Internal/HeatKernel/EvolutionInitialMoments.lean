/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity

/-! The actual initial moment and energy budgets of a homogeneous evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace

/-- Pairing with a fixed energy test gives the exact moment increment
through the two genuine endpoints. The same energy path gives the exact
integrated quadratic form budget. -/
theorem homogeneous_evolution_moments_and_energy
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (f : H) :
    let u := evolution T A a b hab.le f
    ∃ p : energyTimeSubmodule T a b,
      (∀ v : V, IntegrableOn (fun r => A.form r (p.val.1 r) v) (Ioo a b) ∧
        ⟪u, T.inclusion v⟫_ℝ - ⟪f, T.inclusion v⟫_ℝ =
          -(∫ r in Ioo a b, A.form r (p.val.1 r) v)) ∧
      IntegrableOn (fun r => A.form r (p.val.1 r) (p.val.1 r)) (Ioo a b) ∧
      (∫ r in Ioo a b, A.form r (p.val.1 r) (p.val.1 r)) =
        (1 / 2 : ℝ) * ‖f‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  intro u
  obtain ⟨p, h, hEq, hCont, hRep, hInit, hEvo⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hh : h b = u := hEvo b hb
  have hZero : ∀ᵐ r ∂μ, ∀ v : V, p.val.2 r v = -A.form r (p.val.1 r) v := by
    filter_upwards [hEq, Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ] with r he hz v
    have hz' : (0 : Lp (V →L[ℝ] ℝ) 2 μ) r = 0 := by simpa only [Pi.zero_apply] using hz
    have hv := he v
    rw [hz', zero_apply] at hv
    linarith only [hv]
  obtain ⟨F, hAC, hDual, hIncrement⟩ :=
    HasEnergyTimeDerivative.dual_representative T a b hab.le p.val.1 p.val.2 p.property
  have hPivotCont : ContinuousOn (fun r => T.pivot (h r)) (Icc a b) :=
    T.pivotCLM.continuous.comp_continuousOn hCont
  have hDualCont : ContinuousOn F (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hAC.continuousOn
  have hSameAE : F =ᵐ[μ] (fun r => T.pivot (h r)) := by
    filter_upwards [hDual, hRep] with r hf hr
    exact hf.symm.trans (congrArg T.pivot hr.symm)
  have hSame := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hSameAE) hDualCont hPivotCont
  have hG : Integrable (p.val.2 : ℝ → V →L[ℝ] ℝ) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp p.val.2).mono_exponent (by norm_num))
  refine ⟨p, ?_, ?_, ?_⟩
  · intro v
    have hAux : Integrable (fun r => p.val.2 r v) μ :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hG
    have hNeg : (fun r => -(p.val.2 r v)) =ᵐ[μ] (fun r => A.form r (p.val.1 r) v) := by
      filter_upwards [hZero] with r hr
      simp only [hr v, neg_neg]
    refine ⟨hAux.neg.congr hNeg, ?_⟩
    have hInc := congrArg (fun L : V →L[ℝ] ℝ => L v) (hIncrement a ha b hb)
    rw [hSame hb, hSame ha, _root_.sub_apply,
      HilbertTriple.pivot_apply, HilbertTriple.pivot_apply, hh, hInit] at hInc
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ContinuousLinearMap.integral_apply hG v] at hInc
    refine hInc.trans ?_
    rw [← integral_neg]
    exact integral_congr_ae (hNeg.mono fun r hr => (neg_eq_iff_eq_neg.mp hr))
  · have hNeg : (fun r => -(p.val.2 r (p.val.1 r))) =ᵐ[μ]
        (fun r => A.form r (p.val.1 r) (p.val.1 r)) := by
      filter_upwards [hZero] with r hr
      simp only [hr (p.val.1 r), neg_neg]
    exact (dualPair_integrable p.val.2 p.val.1).neg.congr hNeg
  · have hBudget := energy_identity T a b hab p.val.1 p.val.2 p.property a b ha hb hab.le
    have hTrace := energyTrace_unique T a b hab p.val.1 h (energyTraceRep T a b hab p)
      hCont (energyTraceRep_spec T a b hab p).1 hRep (energyTraceRep_spec T a b hab p).2
    change (∫ s in a..b, p.val.2 s (p.val.1 s)) =
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p b‖ ^ 2 -
        (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p a‖ ^ 2 at hBudget
    rw [← hTrace hb, ← hTrace ha, hh, hInit, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] at hBudget
    have hNeg : (fun r => -(p.val.2 r (p.val.1 r))) =ᵐ[μ]
        (fun r => A.form r (p.val.1 r) (p.val.1 r)) := by
      filter_upwards [hZero] with r hr
      simp only [hr (p.val.1 r), neg_neg]
    rw [← integral_congr_ae hNeg, integral_neg]
    linarith only [hBudget]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
