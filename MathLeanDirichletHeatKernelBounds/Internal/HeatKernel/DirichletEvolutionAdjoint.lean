/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension

/-! Endpoint adjoint identity for the original time-dependent Dirichlet form. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped ENNReal InnerProductSpace

/-- Integrating the two energy paths against each other gives the adjoint
of the forward evolution. The reflected form is the transpose at the
corresponding physical time. -/
theorem homogeneous_evolution_reflected_adjoint
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A B : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v)
    (f g : H) : ⟪evolution T A a b hab.le f, g⟫_ℝ =
      ⟪f, evolution T B a b hab.le g⟫_ℝ := by
  obtain ⟨p, h, hpEq, hpCont, hpAE, hpInit, hpEvol⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  obtain ⟨q, k, hqEq, hqCont, hqAE, hqInit, hqEvol⟩ :=
    parabolicSolve_open_homogeneous_path T B hab g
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
  have hCancel : (fun t => p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t))
      =ᵐ[volume.restrict (Ioo a b)] 0 := by
    filter_upwards [hpEq, hEqQ, hU, hR, hZ, hZRef] with t hp hq hU' hR' h0 h0'
    change qᵣ.val.1 t = q.val.1 (c - t) at hU'
    change qᵣ.val.2 t = -(q.val.2 (c - t)) at hR'
    change p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t) = 0
    rw [hU', hR', _root_.neg_apply]
    have hp' := hp (q.val.1 (c - t))
    have hq' := hq (p.val.1 t)
    rw [h0, _root_.zero_apply] at hp'
    change q.val.2 (c - t) (p.val.1 t) + B.form (c - t) (q.val.1 (c - t)) (p.val.1 t) =
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (c - t) (p.val.1 t) at hq'
    rw [h0', _root_.zero_apply,
      show c - t = a + b - t from rfl, hForm] at hq'
    have hSame := add_right_cancel (hp'.trans hq'.symm)
    rw [hSame, add_neg_cancel]
  have hInt : (∫ t in a..b, (p.val.2 t (qᵣ.val.1 t) + qᵣ.val.2 t (p.val.1 t))) = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact integral_eq_zero_of_ae hCancel
  let ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hPair := energy_integration_by_parts T a b hab p qᵣ a b ha hb hab.le
  rw [hInt, ← hpTrace hb, ← hpTrace ha, ← hqTrace hb, ← hqTrace ha] at hPair
  change 0 = ⟪h b, k (c - b)⟫_ℝ - ⟪h a, k (c - a)⟫_ℝ at hPair
  rw [hca, hcb, hpInit, hqInit, hpEvol b hb, hqEvol b hb] at hPair
  exact sub_eq_zero.mp hPair.symm

/-- The actual Dirichlet evolution for the time-reversed kernel is the
adjoint of the forward Dirichlet evolution on the original interval. -/
theorem dirichlet_evolution_adjoint
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    let T := energyTriple hd s hs hs₁ Ω hΩ
    let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    let B := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded
      (IsEllipticKernel.reverse hK a b) hlower hupper
    ⟪evolution T A a b hab.le f, g⟫_ℝ = ⟪f, evolution T B a b hab.le g⟫_ℝ := by
  intro T A B
  apply homogeneous_evolution_reflected_adjoint T A B hab _ f g
  intro t v w
  have hA := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper t w v
  have hB := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded
    (IsEllipticKernel.reverse hK a b) hlower hupper (a + b - t) v w
  have hReverse : reverseKernel a b K (a + b - t) = K t := by
    funext x y
    change K (a + b - (a + b - t)) x y = K t x y
    rw [show a + b - (a + b - t) = t by ring]
  calc
    B.form (a + b - t) v w = energyForm (reverseKernel a b K) (a + b - t)
      (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := hB
    _ = energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
      unfold energyForm
      rw [hReverse]
    _ = energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (v : Hs d s)) :=
      energyForm_symm K t _ _
    _ = A.form t w v := hA.symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
