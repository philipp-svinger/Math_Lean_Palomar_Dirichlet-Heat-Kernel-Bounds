/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension

/-! Variation of constants in scalar endpoint pairings for the canonical
variational solve. The energy integration by parts is in physical time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem forced_pairing_transport
    (T : HilbertTriple V H) (A B : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v)
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (F : Lp (V →L[ℝ] ℝ) 2 μ) (h₀ g : H)
    (u : Lp V 2 μ) (r : Lp (V →L[ℝ] ℝ) 2 μ) (h : ℝ → H)
    (hDerivative : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
      -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂μ) =
        ∫ t, η t * r t v ∂μ)
    (hEq : ∀ᵐ t ∂μ, ∀ v : V, r t v + A.form t (u t) v = F t v)
    (hCont : ContinuousOn h (Icc a b))
    (hAE : h =ᵐ[μ] (fun t => T.inclusion (u t))) (hInit : h a = h₀) :
    ∃ q : Lp V 2 μ,
      (∀ᵐ t ∂μ, ∃ ht : t ∈ Ioo a b,
        T.inclusion (q t) = evolution T B a (a + b - t)
          (by linarith only [ht.2]) g) ∧
      Integrable (fun t => F t (q t)) μ ∧
      ⟪h b, g⟫_ℝ = ⟪evolution T A a b hab.le h₀, g⟫_ℝ +
        ∫ t, F t (q t) ∂μ := by
  subst μ
  let p : energyTimeSubmodule T a b := ⟨(u, r), hDerivative⟩
  obtain ⟨q, k, hqEq, hqCont, hqAE, hqInit, hqEvol⟩ :=
    parabolicSolve_open_homogeneous_path T B hab g
  let c := a + b
  have hca : c - b = a := by dsimp [c]; ring
  have hcb : c - a = b := by dsimp [c]; ring
  have hRef := energyTime_reflect_W T a b c hab.le q.val.1 q.val.2 q.property
  rw [hca, hcb] at hRef
  obtain ⟨w, s, hsDerivative, hW, hS, _, _⟩ := hRef
  let qᵣ : energyTimeSubmodule T a b := ⟨(w, s), hsDerivative⟩
  have hMP := energyTime_reflect_measurePreserving a b c
  rw [hca, hcb] at hMP
  have hMaps : MapsTo (fun t : ℝ => c - t) (Icc a b) (Icc a b) := by
    intro t ht
    change a ≤ c - t ∧ c - t ≤ b
    constructor <;> dsimp only [c] <;> linarith [ht.1, ht.2]
  have hkCont : ContinuousOn (fun t => k (c - t)) (Icc a b) :=
    hqCont.comp (continuous_const.sub continuous_id).continuousOn hMaps
  have hkAE : (fun t => k (c - t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t => T.inclusion (qᵣ.val.1 t) := by
    have h := hMP.quasiMeasurePreserving.ae_eq_comp hqAE
    filter_upwards [h, hW] with t ht hw
    change k (c - t) = T.inclusion (q.val.1 (c - t)) at ht
    exact ht.trans (congrArg T.inclusion hw.symm)
  have hTraceP := energyTraceRep_spec T a b hab p
  have hTraceQ := energyTraceRep_spec T a b hab qᵣ
  have hpTrace := energyTrace_unique T a b hab p.val.1 h _
    hCont hTraceP.1 hAE hTraceP.2
  have hqTrace := energyTrace_unique T a b hab qᵣ.val.1 (fun t => k (c - t)) _
    hkCont hTraceQ.1 hkAE hTraceQ.2
  have hEqQ := hMP.quasiMeasurePreserving.ae hqEq
  have hZero : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t = 0 :=
    Lp.coeFn_zero _ _ _
  have hZeroRef := hMP.quasiMeasurePreserving.ae hZero
  have hBalance : (fun t => p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t))
      =ᵐ[volume.restrict (Ioo a b)] (fun t => F t (qᵣ.val.1 t)) := by
    filter_upwards [hEq, hEqQ, hW, hS, hZeroRef] with t hp hq hw hs hzero
    change qᵣ.val.1 t = q.val.1 (c - t) at hw
    change qᵣ.val.2 t = -(q.val.2 (c - t)) at hs
    change r t (qᵣ.val.1 t) + qᵣ.val.2 t (u t) = F t (qᵣ.val.1 t)
    rw [hw, hs, _root_.neg_apply]
    have hp' := hp (q.val.1 (c - t))
    have hq' := hq (u t)
    change q.val.2 (c - t) (u t) + B.form (c - t) (q.val.1 (c - t)) (u t) =
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (c - t) (u t) at hq'
    rw [hzero, _root_.zero_apply, show c - t = a + b - t from rfl,
      hForm] at hq'
    linarith only [hp', hq']
  refine ⟨qᵣ.val.1, ?_, dualPair_integrable F qᵣ.val.1, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hkAE] with t ht htq
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    exact ⟨ht, htq.symm.trans (hqEvol (c - t) (hMaps htI))⟩
  · let ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    let hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hPair := energy_integration_by_parts T a b hab p qᵣ a b ha hb hab.le
    rw [← hpTrace hb, ← hpTrace ha, ← hqTrace hb, ← hqTrace ha,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hBalance] at hPair
    change (∫ t in Ioo a b, F t (qᵣ.val.1 t)) =
      ⟪h b, k (c - b)⟫_ℝ - ⟪h a, k (c - a)⟫_ℝ at hPair
    rw [hca, hcb, hInit, hqInit, hqEvol b hb,
      ← homogeneous_evolution_reflected_adjoint T A B hab hForm h₀ g] at hPair
    exact (eq_sub_iff_add_eq.mp hPair).symm.trans (add_comm _ _)

/-- The canonical forced trace paired with any terminal datum is the
homogeneous endpoint pairing plus the forcing paired against the reflected
homogeneous energy path. The solver time measure is Lebesgue measure
restricted to the slab, by `timeAverageMeasure_eq_open`. -/
theorem parabolicSolve_reflected_forcing_pairing
    (T : HilbertTriple V H) (A B : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ g : H) :
    ∃ q : Lp V 2 (timeAverageMeasure a b),
      (∀ᵐ t ∂timeAverageMeasure a b, ∃ ht : t ∈ Ioo a b,
        T.inclusion (q t) = evolution T B a (a + b - t)
          (by linarith only [ht.2]) g) ∧
      Integrable (fun t => F t (q t)) (timeAverageMeasure a b) ∧
      ⟪(parabolicSolve T A a b hab F h₀).2.2 b, g⟫_ℝ =
        ⟪evolution T A a b hab.le h₀, g⟫_ℝ + ∫ t, F t (q t) ∂timeAverageMeasure a b := by
  let p := parabolicSolve T A a b hab F h₀
  have hp := parabolicSolve_spec T A a b hab F h₀
  exact forced_pairing_transport T A B hab hForm (timeAverageMeasure_eq_open a b)
    F h₀ g p.1 p.2.1 p.2.2 hp.1 hp.equation_ae hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

/-- For a pivot-valued source, the physical-time integrand is the pivot
inner product with the reflected evolution of the terminal datum. -/
theorem parabolicSolve_reflected_pivot_forcing_pairing
    (T : HilbertTriple V H) (A B : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v)
    (F : Lp H 2 (timeAverageMeasure a b)) (h₀ g : H) :
    let pairing : ℝ → ℝ := fun t =>
      if ht : t ∈ Ioo a b then
        ⟪F t, evolution T B a (a + b - t) (by linarith only [ht.2]) g⟫_ℝ
      else 0
    Integrable pairing (timeAverageMeasure a b) ∧
      ⟪(parabolicSolve T A a b hab (T.pivotCLM.compLp F) h₀).2.2 b, g⟫_ℝ =
        ⟪evolution T A a b hab.le h₀, g⟫_ℝ + ∫ t in Ioo a b, pairing t := by
  intro pairing
  obtain ⟨q, hSections, hIntegrable, hPair⟩ :=
    parabolicSolve_reflected_forcing_pairing T A B hab hForm (T.pivotCLM.compLp F) h₀ g
  have hAE : (fun t => (T.pivotCLM.compLp F) t (q t))
      =ᵐ[timeAverageMeasure a b] pairing := by
    filter_upwards [hSections, T.pivotCLM.coeFn_compLp F] with t hSection hF
    obtain ⟨ht, hq⟩ := hSection
    simp only [pairing, dite_eq_left ht, hF, HilbertTriple.pivotCLM_apply,
      HilbertTriple.pivot_apply, hq]
  refine ⟨hIntegrable.congr hAE, ?_⟩
  rw [hPair, integral_congr_ae hAE, timeAverageMeasure_eq_open a b]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
