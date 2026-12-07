/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfIndicatorForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExteriorBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The initial-scale energy bound for the actual Hopf indicator barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Interval

private theorem closed_zero_initial_energy_identity
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (W : Lp V 2 (volume.restrict (Ioo a b)))
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hG : HasEnergyTimeDerivative T (Ioo a b) W G)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b)) (ha : h a = 0)
    (ht : h =ᵐ[volume.restrict (Ioo a b)] fun τ => T.inclusion (W τ)) :
    ∀ e ∈ Icc a b, (∫ τ in Ioo a e, G τ (W τ)) = ‖h e‖ ^ 2 / 2 := by
  let P : energyTimeSubmodule T a b := ⟨(W, G), hG⟩
  let H₀ := energyTraceRep T a b hab P
  have hTrace : EqOn H₀ h (Icc a b) :=
    energyTrace_unique T a b hab W H₀ h (energyTraceRep_spec T a b hab P).1 hc
      (energyTraceRep_spec T a b hab P).2 ht
  intro e he
  have hEa : H₀ a = 0 := (hTrace ⟨le_rfl, hab.le⟩).trans ha
  have hEnd := energy_identity T a b hab W G hG a e ⟨le_rfl, hab.le⟩ he he.1
  change (∫ τ in a..e, G τ (W τ)) =
    (1 / 2 : ℝ) * ‖H₀ e‖ ^ 2 - (1 / 2 : ℝ) * ‖H₀ a‖ ^ 2 at hEnd
  rw [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo] at hEnd
  rw [hEnd, hTrace he, hEa]
  simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
  ring

private theorem bounded_source_endpoint {d : ℕ} {a b A : ℝ}
    (D : Set (Space d)) (hDb : Bornology.IsBounded D) (hA : 0 ≤ A)
    (P : SpaceTime d → ℝ) (Q J N : ℝ → ℝ)
    (hFW : Integrable P (volume.restrict (Ioo a b ×ˢ D)))
    (hProduct : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), P z ≤ A)
    (hQ : Integrable Q (volume.restrict (Ioo a b)))
    (hJ : Integrable J (volume.restrict (Ioo a b)))
    (hPair : ∀ᵐ t ∂volume.restrict (Ioo a b), Q t + J t = ∫ x in D, P (t, x))
    (hDerivative : ∀ e ∈ Icc a b, (∫ t in Ioo a e, Q t) = N e) :
    ∀ e ∈ Icc a b, N e + (∫ t in Ioo a e, J t) ≤ A * volume.real (Ioo a b ×ˢ D) := by
  let I := Ioo a b
  let L₀ := A * volume.real (I ×ˢ D)
  intro e he
  have hIe : Ioo a e ⊆ I := Ioo_subset_Ioo_right he.2
  have hR : (volume : Measure ℝ).restrict (Ioo a e) ≤ volume.restrict I :=
    Measure.restrict_mono hIe le_rfl
  have hSubset : Ioo a e ×ˢ D ⊆ I ×ˢ D := prod_mono hIe Subset.rfl
  have hRProd : (volume : Measure (SpaceTime d)).restrict (Ioo a e ×ˢ D) ≤
      volume.restrict (I ×ˢ D) := Measure.restrict_mono hSubset le_rfl
  have hEclosed := hDerivative e he
  have hTimeSpace :
      (∫ t in Ioo a e, Q t + J t) = ∫ z in Ioo a e ×ˢ D, P z := by
    have hp : Integrable (fun z => P z)
        ((volume.restrict (Ioo a e)).prod (volume.restrict D)) := by
      rw [← spacetime_restrict_eq_prod]
      exact hFW.mono_measure hRProd
    rw [spacetime_restrict_eq_prod, integral_prod _ hp]
    exact integral_congr_ae (hPair.filter_mono (ae_mono hR))
  rw [integral_add (hQ.mono_measure hR) (hJ.mono_measure hR),
    hEclosed] at hTimeSpace
  have hQfinite : volume (I ×ˢ D) ≠ ∞ := by
    rw [show (volume : Measure (SpaceTime d)) (I ×ˢ D) = volume I * volume D from
      Measure.prod_prod I D]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne hDb.measure_lt_top.ne
  have hConst : Integrable (fun _ : SpaceTime d => A)
      (volume.restrict (Ioo a e ×ˢ D)) :=
    integrableOn_const (ne_top_of_le_ne_top hQfinite (measure_mono hSubset))
  calc
    _ = ∫ z in Ioo a e ×ˢ D, P z := hTimeSpace
    _ ≤ ∫ _z in Ioo a e ×ˢ D, A :=
      integral_mono_ae (hFW.mono_measure hRProd) hConst (hProduct.filter_mono (ae_mono hRProd))
    _ = A * volume.real (Ioo a e ×ˢ D) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ L₀ := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hQfinite (measure_mono hSubset)) hA

/-- A bound on the actual product of solution and source controls the energy
and the trace of the original zero-data solution. The time derivative and
the endpoint identity are recovered from its public equation. -/
theorem zeroExterior_energy_le_of_bounded_source_product
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) {D : Set (Space d)}
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (w f : SpaceTime d → ℝ)
    (hw : IsWeakSolution s K (Ioo a b) D w f)
    (hwExt : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)))
    (H : ℝ → Lp ℝ 2 (volume.restrict D))
    (hH : ContinuousOn H (Icc a b)) (hH₀ : H a = 0)
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x))
    {A : ℝ} (hA : 0 ≤ A)
    (hProduct : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), f z * w z ≤ A) :
    let E := ∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => w (t, x))
    E < ∞ ∧ ∀ t ∈ Icc a b, ‖H t‖ ^ 2 + E.toReal ≤
      (2 + 2 / lower) * A * volume.real (Ioo a b ×ˢ D) := by
  let I := Ioo a b
  let V := HsZero d s D
  let T := energyTriple hd s hs hs₁ D hw.2.1
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let L : MeasurableEnergyForm T := kernelEnergyForm hd hs hs₁
    D hw.2.1 hw.2.2.1 hK hlower hupper
  have hL (t : ℝ) (v z : V) :
      L.formOperator t v z = energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) :=
    kernelEnergyForm_apply hd hs hs₁ D hw.2.1 hw.2.2.1 hK hlower hupper t v z
  have hDmeas := hw.2.1.measurableSet
  obtain ⟨F, hF⟩ := spacetimeL2_pivotForcing T hDmeas hf
  have hTest (v : V) :
      (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D] energyTestRep v := by
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))).trans
      (ae_restrict_of_ae (energyTestRep_spec hDmeas v).1.symm)
  have hF' : ∀ᵐ t ∂volume.restrict I, ∀ v : V,
      F t v = ∫ x in D, f (t, x) * energyTestRep v x := by
    filter_upwards [hF] with t ht v
    rw [ht v]
    exact integral_congr_ae ((hTest v).mono fun x hx => congrArg (fun r => f (t, x) * r) hx)
  obtain ⟨W, G, hW, hG, hEq⟩ :=
    publicZeroExterior_energyTimeDerivative hd hs hw hwExt T hT L hL F hF'
  have hHT : H =ᵐ[volume.restrict I] fun t => T.inclusion (W t) := by
    filter_upwards [hRep, hW] with t ht hWt
    have hDomain := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (W t : Hs d s))
    have hWD : (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume.restrict D]
        fun x => w (t, x) := ae_restrict_of_ae hWt
    exact Lp.ext (ht.trans (hWD.symm.trans hDomain.symm))
  obtain ⟨U, _, hU, _⟩ := ParabolicEnergy.exists_represented_of_continuous_trace hab hDmeas
    W H hH hHT
  have hUrep := ParabolicEnergy.represents_of_fst_eq U W hU w hw.2.2.2.1 hW
  let J := fun t => energyForm K t (fun x => w (t, x)) (fun x => w (t, x))
  obtain ⟨hJ, _, hE, _, _, _, _, _, hCoercive⟩ := parabolicEnergy_weighted_energy_data
    hd hs hs₁ hw.2.1 hw.2.2.1 hK hlower hupper U w hUrep (fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hJ₀ : ∀ᵐ t ∂volume.restrict I, 0 ≤ J t :=
    hCoercive.mono fun _ ht => (mul_nonneg (by positivity) ENNReal.toReal_nonneg).trans ht
  have hJE := parabolicEnergy_weighted_energy_coercivity
    hd hs hs₁ hw.2.1 hw.2.2.1 hK hlower hupper U w hUrep (fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  have hJE' : lower / 2 * (∫⁻ t in I,
      fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤ ∫ t in I, J t := by
    simpa only [ENNReal.ofReal_one, one_mul] using hJE
  have hWMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ D)) :=
    hw.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have hWMem := memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
    D hw.2.2.1.measure_lt_top w hWMeas hw.2.2.2.2.2.2.1
  have hFW : Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) :=
    memLp_one_iff_integrable.mp (hf.smul hWMem)
  have hPair : ∀ᵐ t ∂volume.restrict I,
      G t (W t) + J t = ∫ x in D, f (t, x) * w (t, x) := by
    filter_upwards [hEq, hW, hF'] with t ht hWt hFt
    have hwEq := (energyTestRep_spec hDmeas (W t)).1.trans hWt
    have hForm : energyForm K t (fun x => w (t, x)) (energyTestRep (W t)) = J t :=
      energyForm_congr_ae K t (EventuallyEq.rfl : (fun x => w (t, x)) =ᵐ[volume]
        fun x => w (t, x)) hwEq
    have hInt : (∫ x in D, f (t, x) * energyTestRep (W t) x) =
        ∫ x in D, f (t, x) * w (t, x) :=
      integral_congr_ae ((ae_restrict_of_ae hwEq).mono fun x hx =>
        congrArg (fun r => f (t, x) * r) hx)
    exact (congrArg (fun B => G t (W t) + B) hForm.symm).trans
      ((ht (W t)).trans ((hFt (W t)).trans hInt))
  let L₀ := A * volume.real (I ×ˢ D)
  have hDerivative := closed_zero_initial_energy_identity T hab W G hG H hH hH₀ hHT
  have hBound := bounded_source_endpoint D hw.2.2.1 hA (fun z => f z * w z)
    (fun t => G t (W t)) J (fun t => ‖H t‖ ^ 2 / 2) hFW hProduct
    (dualPair_integrable G W) hJ hPair hDerivative
  have hEUpper : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
      (2 / lower) * L₀ := by
    have h := hBound b ⟨hab.le, le_rfl⟩
    have hJEbd : (∫ t in I, J t) ≤ L₀ := by linarith only [h, sq_nonneg ‖H b‖]
    have hLowerDiv : 0 < lower / 2 := by positivity
    calc
      _ ≤ L₀ / (lower / 2) := by
        apply (le_div_iff₀ hLowerDiv).2
        rw [mul_comm _ (lower / 2)]
        exact hJE'.trans hJEbd
      _ = _ := by rw [div_div_eq_mul_div]; ring
  refine ⟨hE, fun t ht => ?_⟩
  have hIntegral : 0 ≤ ∫ r in Ioo a t, J r :=
    integral_nonneg_of_ae (hJ₀.filter_mono (ae_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)))
  have hTrace : ‖H t‖ ^ 2 ≤ 2 * L₀ := by linarith only [hBound t ht, hIntegral]
  calc
    _ ≤ 2 * L₀ + (2 / lower) * L₀ := add_le_add hTrace hEUpper
    _ = _ := by dsimp only [L₀]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
