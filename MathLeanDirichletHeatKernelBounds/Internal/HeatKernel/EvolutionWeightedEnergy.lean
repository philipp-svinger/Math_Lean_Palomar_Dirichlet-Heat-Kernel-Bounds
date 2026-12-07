/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EnergyFixedMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.IntegralGronwall

/-! Weighted energy control for the actual homogeneous evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

/-- A fixed positive multiplier satisfying the displayed form inequality
controls the weighted quadratic energy of the actual homogeneous evolution. -/
theorem homogeneous_evolution_weighted_energy_le
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (L : V →L[ℝ] V) (M : H →L[ℝ] H)
    (hInt : ∀ v : V, T.inclusion (L v) = M (T.inclusion v))
    (hAdj : ∀ v w : H, ⟪M v, w⟫_ℝ = ⟪v, M w⟫_ℝ)
    (hNonneg : ∀ v : H, 0 ≤ ⟪v, M v⟫_ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hForm : ∀ t (v : V),
        -2 * A.form t v (L v) ≤ c * ⟪T.inclusion v, M (T.inclusion v)⟫_ℝ)
    (f : H) (t : ℝ) (ht : t ∈ Icc a b) :
    let u := evolution T A a t ht.1 f
    ⟪u, M u⟫_ℝ ≤ Real.exp (c * (t - a)) * ⟪f, M f⟫_ℝ := by
  obtain ⟨p, h, hEq, hCont, hRep, hInit, hEvo⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let F (r : ℝ) := ⟪h r, M (h r)⟫_ℝ
  have hFcont : ContinuousOn F (Icc a b) := hCont.inner (M.continuous.comp_continuousOn hCont)
  have hFInt : IntegrableOn (fun r => c * F r) (Icc a b) volume :=
    (continuousOn_const.mul hFcont).integrableOn_compact isCompact_Icc
  have hRepTrace := energyTrace_unique T a b hab p.val.1 h (energyTraceRep T a b hab p)
    hCont (energyTraceRep_spec T a b hab p).1 hRep (energyTraceRep_spec T a b hab p).2
  let Lu : Lp V 2 μ := L.compLp p.val.1
  have hLu : (Lu : ℝ → V) =ᵐ[μ] fun r => L (p.val.1 r) :=
    ContinuousLinearMap.coeFn_compLp L p.val.1
  have hPair : Integrable (fun r => p.val.2 r (L (p.val.1 r))) μ :=
    (dualPair_integrable p.val.2 Lu).congr (hLu.mono fun r hr =>
      congrArg (fun v : V => p.val.2 r v) hr)
  have hPoint : ∀ᵐ r ∂μ, 2 * p.val.2 r (L (p.val.1 r)) ≤ c * F r := by
    filter_upwards [hEq, hRep, Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ] with r hr hRep' hZero
    have hZero' : (0 : Lp (V →L[ℝ] ℝ) 2 μ) r = 0 := by
      simpa only [Pi.zero_apply] using hZero
    have hG := hr (L (p.val.1 r))
    rw [hZero', zero_apply] at hG
    have he : p.val.2 r (L (p.val.1 r)) = -A.form r (p.val.1 r) (L (p.val.1 r)) := by
      linarith only [hG]
    rw [he, show F r = ⟪h r, M (h r)⟫_ℝ from rfl, hRep']
    simpa only [mul_neg, neg_mul] using hForm r (p.val.1 r)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hIntegral (r : ℝ) (hr : r ∈ Icc a b) :
      F r ≤ F a + ∫ τ in a..r, c * F τ := by
    have hSub : Ioo a r ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hr.2
    have hSub' : Ioo a r ⊆ Icc a b := hSub.trans Ioo_subset_Icc_self
    have hId := energy_identity_fixed_multiplier T a b hab p L M hInt hAdj a r ha hr hr.1
    rw [← hRepTrace hr, ← hRepTrace ha] at hId
    change 2 * (∫ τ in a..r, p.val.2 τ (L (p.val.1 τ))) = F r - F a at hId
    have hM : (∫ τ in a..r, 2 * p.val.2 τ (L (p.val.1 τ))) ≤ ∫ τ in a..r, c * F τ := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae ((hPair.const_mul 2).mono_measure (Measure.restrict_mono_set _ hSub))
        (hFInt.mono_set hSub') (ae_restrict_of_ae_restrict_of_subset hSub hPoint)
    rw [intervalIntegral.integral_const_mul, hId] at hM
    linarith only [hM]
  have hBound := integral_gronwall_exp_bound hab hc (F := F) hFcont
    (fun r _ => hNonneg (h r)) hIntegral t ht
  change ⟪h t, M (h t)⟫_ℝ ≤ Real.exp (c * (t - a)) * ⟪h a, M (h a)⟫_ℝ at hBound
  rw [hEvo t ht, hInit] at hBound
  exact hBound

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
