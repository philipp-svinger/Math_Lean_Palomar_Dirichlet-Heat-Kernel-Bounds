/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional

/-! Subtract a physical supersolution tensor inequality from a physical
subsolution tensor inequality, retaining the literal kernel form. The required
interaction integrability is produced from the separate original data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

private theorem sourceDifference_energyForm_sub_left_of_integrable {d : ℕ} (K : Kernel d)
    (t : ℝ) (u v w : Space d → ℝ)
    (hu : Integrable (energyIntegrand K t u w)
      (volume : Measure (Space d × Space d)))
    (hv : Integrable (energyIntegrand K t v w)
      (volume : Measure (Space d × Space d))) :
    energyForm K t (fun x => u x - v x) w =
      energyForm K t u w - energyForm K t v w := by
  have hsub : energyIntegrand K t (fun x => u x - v x) w =
      (energyIntegrand K t u w) - (energyIntegrand K t v w) := by
    funext z
    simp only [energyIntegrand, Pi.sub_apply]
    ring
  have hi : Integrable (energyIntegrand K t (fun x => u x - v x) w)
      (volume : Measure (Space d × Space d)) := by
    rw [hsub]
    exact hu.sub hv
  have he (f : Space d → ℝ)
      (hf : Integrable (energyIntegrand K t f w)
        (volume : Measure (Space d × Space d))) :
      energyForm K t f w =
        (1 / 2 : ℝ) * ∫ z, energyIntegrand K t f w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hf]
    rfl
  rw [he _ hi, he _ hu, he _ hv, hsub]
  simp only [Pi.sub_apply]
  rw [integral_sub hu hv]
  ring

private theorem orderedSourceDifference_traceDerivative_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (h : ℝ → H)
    (hcont : ContinuousOn h (Icc a b)) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (w : V) :
    Integrable (fun τ => deriv η τ * (T.pivot (h τ)) w)
      (volume.restrict (Ioo a b)) := by
  have hηderiv : Continuous (deriv η) :=
    (contDiff_infty_iff_deriv.mp hη).2.continuous
  have hpair : ContinuousOn (fun τ => (T.pivot (h τ)) w) (Icc a b) := by
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn
      (T.pivotCLM.continuous.comp_continuousOn hcont)
  exact (hηderiv.continuousOn.mul hpair).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private theorem orderedSourceDifference_dualSource_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (w : V) : Integrable (fun τ => η τ * G τ w) (volume.restrict I) := by
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure
      Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hG₂ : MemLp (fun τ => G τ w) 2 (volume.restrict I) :=
    E.comp_memLp' (Lp.memLp G)
  change Integrable (η * fun τ => E (G τ)) (volume.restrict I)
  exact memLp_one_iff_integrable.mp (hη₂.mul hG₂)

private theorem orderedSourceDifference_pivotSource_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (w : H) :
    Integrable (fun τ => η τ * inner ℝ (k τ) w) (volume.restrict I) := by
  have hηtop : MemLp η ⊤ (volume.restrict I) :=
    hη.continuous.memLp_top_of_hasCompactSupport hc (volume.restrict I)
  let E : H →L[ℝ] ℝ := innerSL ℝ w
  have hkPair : Integrable (fun τ => E (k τ)) (volume.restrict I) :=
    E.integrable_comp hk
  have hkPair' : Integrable (fun τ => inner ℝ (k τ) w)
      (volume.restrict I) :=
    hkPair.congr (Filter.Eventually.of_forall fun τ =>
      (real_inner_comm w (k τ)).symm)
  exact memLp_one_iff_integrable.mp
    (hηtop.mul (memLp_one_iff_integrable.mpr hkPair'))

private theorem orderedSourceDifference_actionWeighted_integrable
    {d : ℕ} {s : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (A : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict I)) (u : SpaceTime d → ℝ)
    (hAchar : ∀ᵐ τ ∂volume.restrict I, ∀ w : HsZero d s D,
      A τ w = energyForm K τ (fun x => u (τ, x))
        (Hs.toL2 s (w : Hs d s)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (w : HsZero d s D) :
    Integrable (fun τ => η τ * energyForm K τ (fun x => u (τ, x))
      (energyTestRep w)) (volume.restrict I) := by
  have hAη : Integrable (fun τ => η τ * A τ w) (volume.restrict I) :=
    orderedSourceDifference_dualSource_integrable A η hη hc w
  have htest := energyTestRep_spec hD w
  have hAformAE : (fun τ => η τ * A τ w) =ᵐ[volume.restrict I]
      (fun τ => η τ * energyForm K τ (fun x => u (τ, x))
        (energyTestRep w)) := by
    filter_upwards [hAchar] with τ hτ
    calc
      η τ * A τ w = η τ * energyForm K τ (fun x => u (τ, x))
          (Hs.toL2 s (w : Hs d s)) := congrArg (fun z : ℝ => η τ * z) (hτ w)
      _ = η τ * energyForm K τ (fun x => u (τ, x)) (energyTestRep w) :=
        congrArg (fun z : ℝ => η τ * z)
          (energyForm_congr_ae K τ Filter.EventuallyEq.rfl htest.1.symm)
  exact hAη.congr hAformAE

private theorem orderedSourceDifference_sub_scalar
    (xᵤ xᵥ eᵤ eᵥ gᵤ gᵥ kᵤ kᵥ fᵤ fᵥ x e g k : ℝ)
    (hᵤ : -xᵤ + eᵤ ≤ gᵤ + kᵤ + fᵤ)
    (hᵥ : gᵥ + kᵥ + fᵥ ≤ -xᵥ + eᵥ)
    (hx : x = xᵤ - xᵥ) (he : e = eᵤ - eᵥ)
    (hg : g = gᵤ - gᵥ) (hk : k = kᵤ - kᵥ) :
    -x + e ≤ g + k + fᵤ - fᵥ := by
  rw [hx, he, hg, hk]
  linarith only [hᵤ, hᵥ]

/-- Subtracting the supersolution inequality from the subsolution inequality gives a
nonnegative-test inequality with separate dual, pivot, and scalar source differences. -/
theorem orderedDifference_upper_tensorInequality_with_sources
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (_hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    {K : Kernel d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))))
    (huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)))
    (hvL2 : MemLp v 2 (volume.restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hᵤcont : ContinuousOn hᵤ (Icc a b))
    (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (Gᵤ Gᵥ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (kᵤ kᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hkᵤ : Integrable kᵤ (volume.restrict (Ioo a b)))
    (hkᵥ : Integrable kᵥ (volume.restrict (Ioo a b)))
    (fᵤ fᵥ : SpaceTime d → ℝ)
    (hweakᵤ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) ≤
        (∫ τ in Ioo a b, η τ * Gᵤ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵤ τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ * ∫ x in D, fᵤ (τ, x) * energyTestRep w x))
    (hweakᵥ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵥ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => v (τ, x)) (energyTestRep w)) ≥
        (∫ τ in Ioo a b, η τ * Gᵥ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵥ τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ * ∫ x in D, fᵥ (τ, x) * energyTestRep w x)) :
    ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          ((energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ - hᵥ τ)) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x) - v (τ, x)) (energyTestRep w)) ≤
        (∫ τ in Ioo a b, η τ * (Gᵤ - Gᵥ) τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵤ τ - kᵥ τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ * ∫ x in D, fᵤ (τ, x) * energyTestRep w x) -
          (∫ τ in Ioo a b, η τ * ∫ x in D, fᵥ (τ, x) * energyTestRep w x) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let T := energyTriple hd s hs0 hs1 D hD
  obtain ⟨Aᵤ, _, _, _, hAu, _⟩ := interactionLift_timeFunctional_upper hΛ hKm hK
    I D hD.measurableSet u hu huL2 huEnergy
  obtain ⟨Aᵥ, _, _, _, hAv, _⟩ := interactionLift_timeFunctional_upper hΛ hKm hK
    I D hD.measurableSet v hv hvL2 hvEnergy
  have hAᵤcharCommon := hAu.mono (fun _ ht => ht.1)
  have hAᵥcharCommon := hAv.mono (fun _ ht => ht.1)
  intro η hη hc hηI hηnonneg w hw
  have hLeftᵤ := orderedSourceDifference_traceDerivative_integrable
    T a b hᵤ hᵤcont η hη w
  have hLeftᵥ := orderedSourceDifference_traceDerivative_integrable
    T a b hᵥ hᵥcont η hη w
  have hDualᵤ := orderedSourceDifference_dualSource_integrable Gᵤ η hη hc w
  have hDualᵥ := orderedSourceDifference_dualSource_integrable Gᵥ η hη hc w
  have hPivotᵤ := orderedSourceDifference_pivotSource_integrable kᵤ hkᵤ
    η hη hc (HsZero.toL2Domain s D w)
  have hPivotᵥ := orderedSourceDifference_pivotSource_integrable kᵥ hkᵥ
    η hη hc (HsZero.toL2Domain s D w)
  have hFormᵤ := orderedSourceDifference_actionWeighted_integrable
    hD.measurableSet Aᵤ u hAᵤcharCommon η hη hc w
  have hFormᵥ := orderedSourceDifference_actionWeighted_integrable
    hD.measurableSet Aᵥ v hAᵥcharCommon η hη hc w
  have htest := energyTestRep_spec hD.measurableSet w
  have hFormSubAE : ∀ᵐ τ ∂volume.restrict I,
      energyForm K τ (fun x => u (τ, x) - v (τ, x)) (energyTestRep w) =
        energyForm K τ (fun x => u (τ, x)) (energyTestRep w) -
          energyForm K τ (fun x => v (τ, x)) (energyTestRep w) := by
    filter_upwards [hAu, hAv] with τ hτu hτv
    have hsub := sourceDifference_energyForm_sub_left_of_integrable K τ
      (fun x => u (τ, x)) (fun x => v (τ, x))
      (Hs.toL2 s (w : Hs d s)) (hτu.2.1 w) (hτv.2.1 w)
    have huRep : energyForm K τ (fun x => u (τ, x))
        (Hs.toL2 s (w : Hs d s)) =
      energyForm K τ (fun x => u (τ, x)) (energyTestRep w) :=
      energyForm_congr_ae K τ Filter.EventuallyEq.rfl htest.1.symm
    have hvRep : energyForm K τ (fun x => v (τ, x))
        (Hs.toL2 s (w : Hs d s)) =
      energyForm K τ (fun x => v (τ, x)) (energyTestRep w) :=
      energyForm_congr_ae K τ Filter.EventuallyEq.rfl htest.1.symm
    have hdiffRep : energyForm K τ (fun x => u (τ, x) - v (τ, x))
        (Hs.toL2 s (w : Hs d s)) =
      energyForm K τ (fun x => u (τ, x) - v (τ, x)) (energyTestRep w) :=
      energyForm_congr_ae K τ Filter.EventuallyEq.rfl htest.1.symm
    calc
      _ = energyForm K τ (fun x => u (τ, x) - v (τ, x))
          (Hs.toL2 s (w : Hs d s)) := hdiffRep.symm
      _ = energyForm K τ (fun x => u (τ, x))
          (Hs.toL2 s (w : Hs d s)) -
            energyForm K τ (fun x => v (τ, x))
              (Hs.toL2 s (w : Hs d s)) := hsub
      _ = _ := by rw [huRep, hvRep]
  have hFormSubIntegral :
      (∫ τ in I, η τ * energyForm K τ
        (fun x => u (τ, x) - v (τ, x)) (energyTestRep w)) =
      (∫ τ in I, η τ * energyForm K τ
        (fun x => u (τ, x)) (energyTestRep w)) -
      (∫ τ in I, η τ * energyForm K τ
        (fun x => v (τ, x)) (energyTestRep w)) := by
    calc
      _ = ∫ τ in I, η τ * energyForm K τ
          (fun x => u (τ, x)) (energyTestRep w) -
            η τ * energyForm K τ (fun x => v (τ, x))
              (energyTestRep w) := by
        apply integral_congr_ae
        filter_upwards [hFormSubAE] with τ hτ
        rw [hτ]
        ring
      _ = _ := integral_sub hFormᵤ hFormᵥ
  have hLeftSub :
      (∫ τ in I, deriv η τ * (T.pivot (hᵤ τ - hᵥ τ)) w) =
        (∫ τ in I, deriv η τ * (T.pivot (hᵤ τ)) w) -
          (∫ τ in I, deriv η τ * (T.pivot (hᵥ τ)) w) := by
    calc
      _ = ∫ τ in I,
          (deriv η τ * (T.pivot (hᵤ τ)) w) -
            (deriv η τ * (T.pivot (hᵥ τ)) w) := by
        apply integral_congr_ae
        filter_upwards [] with τ
        have hmap := T.pivotCLM.map_sub (hᵤ τ) (hᵥ τ)
        have hEval := congrArg
          (fun q : HsZero d s D →L[ℝ] ℝ => q w) hmap
        simpa only [HilbertTriple.pivotCLM_apply, Pi.sub_apply,
          _root_.sub_apply, mul_sub] using
          congrArg (fun q : ℝ => deriv η τ * q) hEval
      _ = _ := integral_sub hLeftᵤ hLeftᵥ
  have hDualSub :
      (∫ τ in I, η τ * (Gᵤ - Gᵥ) τ w) =
        (∫ τ in I, η τ * Gᵤ τ w) - (∫ τ in I, η τ * Gᵥ τ w) := by
    calc
      _ = ∫ τ in I, (η τ * Gᵤ τ w) - (η τ * Gᵥ τ w) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub Gᵤ Gᵥ] with τ hτ
        have hEval := congrArg
          (fun q : HsZero d s D →L[ℝ] ℝ => q w) hτ
        simpa only [HilbertTriple.pivotCLM_apply, Pi.sub_apply,
          _root_.sub_apply, mul_sub] using
          congrArg (fun q : ℝ => η τ * q) hEval
      _ = _ := integral_sub hDualᵤ hDualᵥ
  have hPivotSub :
      (∫ τ in I, η τ * inner ℝ (kᵤ τ - kᵥ τ)
        (HsZero.toL2Domain s D w)) =
        (∫ τ in I, η τ * inner ℝ (kᵤ τ)
          (HsZero.toL2Domain s D w)) -
          (∫ τ in I, η τ * inner ℝ (kᵥ τ)
            (HsZero.toL2Domain s D w)) := by
    calc
      _ = ∫ τ in I,
          (η τ * inner ℝ (kᵤ τ) (HsZero.toL2Domain s D w)) -
            (η τ * inner ℝ (kᵥ τ) (HsZero.toL2Domain s D w)) := by
        apply integral_congr_ae
        filter_upwards [] with τ
        simp only [inner_sub_left, mul_sub]
      _ = _ := integral_sub hPivotᵤ hPivotᵥ
  exact orderedSourceDifference_sub_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hweakᵤ η hη hc hηI hηnonneg w hw) (hweakᵥ η hη hc hηI hηnonneg w hw)
    hLeftSub hFormSubIntegral hDualSub hPivotSub

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
