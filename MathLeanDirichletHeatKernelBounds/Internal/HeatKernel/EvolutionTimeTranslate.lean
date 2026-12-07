/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension

/-! Time translation for the canonical homogeneous variational evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set
open Variational
open scoped ENNReal Topology ContDiff

private theorem homogeneous_evolution_eq_of_open_path
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (hNonneg : ∀ t (v : V), 0 ≤ A.form t v v)
    (f : H) (u : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (hForm : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V, g t v + A.form t (u t) v = 0)
    (h : ℝ → H) (hCont : ContinuousOn h (Icc a b))
    (hRep : h =ᵐ[volume.restrict (Ioo a b)] fun t => T.inclusion (u t))
    (hInit : h a = f) : h b = evolution T A a b hab.le f := by
  obtain ⟨q, k, hEq, hkCont, hkRep, hkInit, hkEvo⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let U : Lp V 2 μ := u - q.val.1
  let G : Lp (V →L[ℝ] ℝ) 2 μ := g - q.val.2
  have hW : HasEnergyTimeDerivative T (Ioo a b) U G := by
    have hQ : HasEnergyTimeDerivative T (Ioo a b) q.val.1 q.val.2 := q.property
    simpa only [U, G, sub_eq_add_neg, neg_one_smul] using
      (HasEnergyTimeDerivative.add T (Ioo a b) hw
        (HasEnergyTimeDerivative.smul T (Ioo a b) hQ (-1)))
  let p : energyTimeSubmodule T a b := ⟨(U, G), hW⟩
  let j (t : ℝ) := h t - k t
  have hJCont : ContinuousOn j (Icc a b) := hCont.sub hkCont
  have hU : (U : ℝ → V) =ᵐ[μ] (fun t => u t - q.val.1 t) := by
    filter_upwards [Lp.coeFn_sub u q.val.1] with t ht
    exact ht
  have hG : (G : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] (fun t => g t - q.val.2 t) := by
    filter_upwards [Lp.coeFn_sub g q.val.2] with t ht
    exact ht
  have hJRep : j =ᵐ[μ] (fun t => T.inclusion (p.val.1 t)) := by
    filter_upwards [hRep, hkRep, hU] with t ht hk hUt
    change h t - k t = T.inclusion (U t)
    rw [ht, hk, hUt, map_sub]
  have hTrace := energyTrace_unique T a b hab p.val.1 j (energyTraceRep T a b hab p)
    hJCont (energyTraceRep_spec T a b hab p).1 hJRep
    (energyTraceRep_spec T a b hab p).2
  have hNonpos : ∀ᵐ t ∂μ, G t (U t) ≤ 0 := by
    filter_upwards [hForm, hEq, hU, hG,
      Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ] with t ht htQ hUt hGt hZero
    have hz : (0 : Lp (V →L[ℝ] ℝ) 2 μ) t = 0 := by
      simpa only [Pi.zero_apply] using hZero
    have hq := htQ (U t)
    rw [hz, zero_apply] at hq
    have hp := ht (U t)
    have hB := hNonneg t (U t)
    have hFormSub : A.form t (U t) (U t) =
        A.form t (u t) (U t) - A.form t (q.val.1 t) (U t) := by
      calc
        _ = A.form t (u t - q.val.1 t) (U t) :=
          congrArg (fun v : V => A.form t v (U t)) hUt
        _ = _ := by rw [map_sub, sub_apply]
    rw [hFormSub] at hB
    rw [hGt, sub_apply]
    linarith only [hq, hp, hB]
  have hI : (∫ t in a..b, G t (U t)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact integral_nonpos_of_ae hNonpos
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hBudget := energy_identity T a b hab U G hW a b ha hb hab.le
  change (∫ t in a..b, G t (U t)) =
    (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p b‖ ^ 2 -
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p a‖ ^ 2 at hBudget
  rw [← hTrace hb, ← hTrace ha] at hBudget
  change (∫ t in a..b, G t (U t)) =
    (1 / 2 : ℝ) * ‖h b - k b‖ ^ 2 - (1 / 2 : ℝ) * ‖h a - k a‖ ^ 2 at hBudget
  rw [hInit, hkInit, sub_self, norm_zero] at hBudget
  have hNorm : ‖h b - k b‖ = 0 := by nlinarith only [hBudget, hI, norm_nonneg (h b - k b)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hNorm)).trans (hkEvo b hb)

private theorem energyTime_translate_measurePreserving (a b c : ℝ) :
    MeasurePreserving (fun t : ℝ => t - c)
      (volume.restrict (Ioo (a + c) (b + c))) (volume.restrict (Ioo a b)) := by
  have h₁ := energyTime_reflect_measurePreserving a b 0
  have h₂ := energyTime_reflect_measurePreserving (0 - b) (0 - a) c
  have hLeft : c - (0 - a) = a + c := by ring
  have hRight : c - (0 - b) = b + c := by ring
  rw [hLeft, hRight] at h₂
  have h := h₁.comp h₂
  have hEq : ((fun t : ℝ => 0 - t) ∘ (fun t => c - t)) = fun t => t - c := by
    funext t
    dsimp
    ring
  rw [hEq] at h
  exact h

private theorem energyTime_translate_open_path
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a ≤ b) (c : ℝ)
    (u : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u' : Lp V 2 (volume.restrict (Ioo (a + c) (b + c))))
      (g' : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo (a + c) (b + c)))),
      HasEnergyTimeDerivative T (Ioo (a + c) (b + c)) u' g' ∧
      (u' : ℝ → V) =ᵐ[volume.restrict (Ioo (a + c) (b + c))] (fun t => u (t - c)) ∧
      (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo (a + c) (b + c))] (fun t => g (t - c)) := by
  obtain ⟨u₁, g₁, hW₁, hU₁, hG₁, _, _⟩ := energyTime_reflect_W T a b 0 hab u g hw
  have hOrder : (0 : ℝ) - b ≤ 0 - a := sub_le_sub_left hab 0
  have hLeft : c - (0 - a) = a + c := by ring
  have hRight : c - (0 - b) = b + c := by ring
  have h₂ := energyTime_reflect_W T (0 - b) (0 - a) c hOrder u₁ g₁ hW₁
  rw [hLeft, hRight] at h₂
  obtain ⟨u₂, g₂, hW₂, hU₂, hG₂, _, _⟩ := h₂
  have hMP := energyTime_reflect_measurePreserving (0 - b) (0 - a) c
  rw [hLeft, hRight] at hMP
  refine ⟨u₂, g₂, hW₂, ?_, ?_⟩
  · filter_upwards [hU₂, hMP.quasiMeasurePreserving.ae_eq_comp hU₁] with t h₁ h₂
    change u₁ (c - t) = u (0 - (c - t)) at h₂
    rw [show (0 : ℝ) - (c - t) = t - c by ring] at h₂
    exact h₁.trans h₂
  · filter_upwards [hG₂, hMP.quasiMeasurePreserving.ae_eq_comp hG₁] with t h₁ h₂
    change g₁ (c - t) = -(g (0 - (c - t))) at h₂
    rw [show (0 : ℝ) - (c - t) = t - c by ring] at h₂
    change g₂ t = -(g₁ (c - t)) at h₁
    rw [h₂, neg_neg] at h₁
    exact h₁

/-- Translating both endpoints and the measurable form by the same amount
does not change the homogeneous evolution operator. -/
theorem evolution_time_translate
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A B : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b) (c : ℝ)
    (hForm : ∀ t v w, B.form (t + c) v w = A.form t v w)
    (hNonneg : ∀ t (v : V), 0 ≤ B.form t v v)
    (f : H) :
    evolution T B (a + c) (b + c) (by linarith) f =
      evolution T A a b hab.le f := by
  obtain ⟨p, h, hEquation, hCont, hRep, hInit, hEvo⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  obtain ⟨u, g, hW, hU, hG⟩ := energyTime_translate_open_path T hab.le c p.val.1 p.val.2 p.property
  have hMP := energyTime_translate_measurePreserving a b c
  have hEquation₀ : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
      p.val.2 t v + A.form t (p.val.1 t) v = 0 := by
    filter_upwards [hEquation, Lp.coeFn_zero (V →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b))] with t ht hz v
    have hz' : (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t = 0 := by
      simpa only [Pi.zero_apply] using hz
    have hv := ht v
    rw [hz', zero_apply] at hv
    exact hv
  have hShiftedEq : ∀ᵐ t ∂volume.restrict (Ioo (a + c) (b + c)), ∀ v : V,
      g t v + B.form t (u t) v = 0 := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hEquation₀, hU, hG] with t ht hu hg v
    have hTime : (t - c) + c = t := sub_add_cancel t c
    have hF := hForm (t - c) (p.val.1 (t - c)) v
    rw [hTime] at hF
    rw [hg, hu, hF]
    exact ht v
  let Hshift (t : ℝ) := h (t - c)
  have hShiftedCont : ContinuousOn Hshift (Icc (a + c) (b + c)) := by
    apply hCont.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    change t - c ∈ Icc a b
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hH : Hshift =ᵐ[volume.restrict (Ioo (a + c) (b + c))]
      fun t => T.inclusion (u t) := by
    filter_upwards [hMP.quasiMeasurePreserving.ae_eq_comp hRep, hU] with t ht hu
    exact ht.trans (congrArg T.inclusion hu.symm)
  have hInitial : Hshift (a + c) = f := by simpa only [Hshift, add_sub_cancel_right] using hInit
  have hab' : a + c < b + c := by linarith only [hab]
  have hTerminal := homogeneous_evolution_eq_of_open_path T B hab' hNonneg
    f u g hW hShiftedEq Hshift hShiftedCont hH hInitial
  calc
    _ = Hshift (b + c) := hTerminal.symm
    _ = h b := by dsimp [Hshift]; rw [add_sub_cancel_right]
    _ = evolution T A a b hab.le f := hEvo b ⟨hab.le, le_rfl⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
