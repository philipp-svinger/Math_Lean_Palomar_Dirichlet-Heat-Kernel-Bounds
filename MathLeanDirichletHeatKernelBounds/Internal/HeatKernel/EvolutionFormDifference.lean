/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension

/-! Pairing the whole evolution with the truncated evolution via the
backward whole evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal InnerProductSpace

/-- The endpoint difference is the integral of the form difference on
the actual short-jump forward and full backward energy paths. Each path
has the corresponding canonical L² section almost everywhere. -/
theorem homogeneous_evolution_form_difference_pairing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A Ashort Arev : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (hForm : ∀ t v w, Arev.form (a + b - t) v w = A.form t w v)
    (f g : H) :
    let μ := (volume : Measure ℝ).restrict (Ioo a b)
    ∃ p q : Lp V 2 μ,
      (∀ᵐ t ∂μ, ∃ ht : t ∈ Ioo a b,
        T.inclusion (p t) = evolution T Ashort a t ht.1.le f ∧
        T.inclusion (q t) = evolution T Arev a (a + b - t)
          (by linarith only [ht.2]) g) ∧
      Integrable (fun t => Ashort.form t (p t) (q t) - A.form t (p t) (q t)) μ ∧
      ⟪evolution T A a b hab.le f, g⟫_ℝ -
          ⟪evolution T Ashort a b hab.le f, g⟫_ℝ =
        ∫ t in Ioo a b, Ashort.form t (p t) (q t) - A.form t (p t) (q t) := by
  obtain ⟨p, h, hpEq, hpCont, hpAE, hpInit, hpEvol⟩ :=
    parabolicSolve_open_homogeneous_path T Ashort hab f
  obtain ⟨q, k, hqEq, hqCont, hqAE, hqInit, hqEvol⟩ :=
    parabolicSolve_open_homogeneous_path T Arev hab g
  let c := a + b
  have hca : c - b = a := by dsimp [c]; ring
  have hcb : c - a = b := by dsimp [c]; ring
  have hRef := energyTime_reflect_W T a b c hab.le q.val.1 q.val.2 q.property
  rw [hca, hcb] at hRef
  obtain ⟨u, r, hDerivative, hU, hR, _, _⟩ := hRef
  let qᵣ : energyTimeSubmodule T a b := ⟨(u, r), hDerivative⟩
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
    filter_upwards [h, hU] with t ht hu
    change k (c - t) = T.inclusion (q.val.1 (c - t)) at ht
    exact ht.trans (congrArg T.inclusion hu.symm)
  have hTraceP := energyTraceRep_spec T a b hab p
  have hTraceQ := energyTraceRep_spec T a b hab qᵣ
  have hpTrace := energyTrace_unique T a b hab p.val.1 h _ hpCont hTraceP.1 hpAE hTraceP.2
  have hqTrace := energyTrace_unique T a b hab qᵣ.val.1 (fun t => k (c - t)) _
    hkCont hTraceQ.1 hkAE hTraceQ.2
  have hEqQ := hMP.quasiMeasurePreserving.ae hqEq
  have hZ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t = 0 :=
    Lp.coeFn_zero _ _ _
  have hZRef := hMP.quasiMeasurePreserving.ae hZ
  have hBalance : (fun t => -(p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t)))
      =ᵐ[volume.restrict (Ioo a b)]
        (fun t => Ashort.form t (p.val.1 t) (qᵣ.val.1 t) - A.form t (p.val.1 t) (qᵣ.val.1 t)) := by
    filter_upwards [hpEq, hEqQ, hU, hR, hZ, hZRef] with t hp hq hU' hR' h0 h0'
    change qᵣ.val.1 t = q.val.1 (c - t) at hU'
    change qᵣ.val.2 t = -(q.val.2 (c - t)) at hR'
    rw [hU', hR', _root_.neg_apply]
    have hp' := hp (q.val.1 (c - t))
    have hq' := hq (p.val.1 t)
    rw [h0, _root_.zero_apply] at hp'
    change q.val.2 (c - t) (p.val.1 t) + Arev.form (c - t) (q.val.1 (c - t)) (p.val.1 t) =
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (c - t) (p.val.1 t) at hq'
    rw [h0', _root_.zero_apply,
      show c - t = a + b - t from rfl, hForm] at hq'
    linarith only [hp', hq']
  refine ⟨p.val.1, qᵣ.val.1, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hpAE, hkAE] with t ht hp' hq'
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    exact ⟨ht, hp'.symm.trans (hpEvol t htI),
      hq'.symm.trans (hqEvol (c - t) (hMaps htI))⟩
  · exact (((dualPair_integrable p.val.2 qᵣ.val.1).add
      (dualPair_integrable qᵣ.val.2 p.val.1)).neg).congr hBalance
  · let ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    let hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hPair := energy_integration_by_parts T a b hab p qᵣ a b ha hb hab.le
    rw [← hpTrace hb, ← hpTrace ha, ← hqTrace hb, ← hqTrace ha] at hPair
    change (∫ t in a..b, (p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t))) =
      ⟪h b, k (c - b)⟫_ℝ - ⟪h a, k (c - a)⟫_ℝ at hPair
    rw [hca, hcb, hpInit, hqInit, hpEvol b hb, hqEvol b hb,
      ← homogeneous_evolution_reflected_adjoint T A Arev hab hForm f g,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hPair
    rw [← integral_congr_ae hBalance, integral_neg]
    linarith only [hPair]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
