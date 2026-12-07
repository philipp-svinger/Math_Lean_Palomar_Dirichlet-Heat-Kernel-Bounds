/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedPositiveOrderTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedFormTimeTensor

/-! The upper-kernel form adapter for the physical ordered positive-part
inequality.

The interaction action is constructed from the actual jointly measurable kernel
using only its pointwise upper bound before it is subtracted from the dual source.
The positive-part inequality retains the actual full interaction energy term.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedUpperPositiveOrder_mul_sub (c g a : ℝ) :
    c * (g - a) = c * g - c * a := by
  ring

private theorem orderedUpperPositiveOrder_weak_subtract
    (x e g k f₁ f₂ a m : ℝ)
    (hweak : x + e ≤ g + k + f₁ - f₂)
    (he : e = a) (hm : m = g - a) :
    x ≤ m + k + f₁ - f₂ := by
  linarith only [hweak, he, hm]

private theorem orderedUpperPositiveOrder_add_operator
    (x m e g k f₁ f₂ : ℝ)
    (hbalance : x ≤ m + k + f₁ - f₂) (hoperator : m + e = g) :
    x + e ≤ g + k + f₁ - f₂ := by
  linarith only [hbalance, hoperator]

private theorem orderedUpperPositiveOrder_sub_add (g a e : ℝ) (he : a = e) :
    g - a + e = g := by
  linarith only [he]

private theorem orderedUpperPositiveOrder_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The upper-kernel form inequality for an ordered physical subsolution, on
every closed subinterval. The interaction operator is built from `u` using only
joint measurability and the pointwise upper bound; no symmetry, lower bound,
operator representation, or convergence premise is assumed. -/
theorem orderedTimeMollify_positivePart_upper_form_balance_le_all_endpoints
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hmix : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f₁ f₂ : SpaceTime d → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
    (hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < (∞ : ℝ≥0∞))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
    (hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < (∞ : ℝ≥0∞))
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep v)) ≤
        (∫ τ in Ioo a b, η τ * G τ v) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, f₂ (τ, x) * energyTestRep v x)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (positivePartL2 (h τ)))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun z => f₁ z * positivePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * positivePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        positivePartPotential (h t) - positivePartPotential (h r) +
          (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
            (fun x => positivePart (u (τ, x)))) ≤
          (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (h τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  obtain ⟨A, _, _, _, hApoint, _⟩ :=
    interactionLift_timeFunctional_upper hLambda hKm hK
      I D hD.measurableSet u hu hL2 hEnergy
  have hAchar := hApoint.mono (fun _ ht => ht.1)
  let Aminus : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := G - A
  have hweakMinus : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) ≤
        (∫ τ in I, η τ * Aminus τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) +
          (∫ τ in I, η τ *
            ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in I, η τ *
            ∫ x in D, f₂ (τ, x) * energyTestRep v x) := by
    intro η hη hc hηI hηnonneg v hv
    have hGη := EnergyIntersection.integrable_smoothTensor_dualPair Q I η hη.continuous hc v G
    have hAη := EnergyIntersection.integrable_smoothTensor_dualPair Q I η hη.continuous hc v A
    have htest := energyTestRep_spec hD.measurableSet v
    have hAformAE : (fun τ => η τ * A τ v) =ᵐ[volume.restrict I]
        (fun τ => η τ * energyForm K τ (fun x => u (τ, x))
          (energyTestRep v)) := by
      filter_upwards [hAchar] with τ hτ
      exact congrArg (η τ * ·) ((hτ v).trans
        (energyForm_congr_ae K τ Filter.EventuallyEq.rfl htest.1.symm))
    have hFormEq : (∫ τ in I, η τ * energyForm K τ
        (fun x => u (τ, x)) (energyTestRep v)) =
        ∫ τ in I, η τ * A τ v := integral_congr_ae hAformAE.symm
    have hAminusAE : (fun τ => η τ * Aminus τ v) =ᵐ[volume.restrict I]
        (fun τ => η τ * G τ v - η τ * A τ v) := by
      filter_upwards [Lp.coeFn_sub G A] with τ hτ
      have happly : Aminus τ v = G τ v - A τ v :=
        congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hτ
      exact (congrArg (fun x : ℝ => η τ * x) happly).trans
        (orderedUpperPositiveOrder_mul_sub (η τ) (G τ v) (A τ v))
    have hAminusInt : (∫ τ in I, η τ * Aminus τ v) =
        (∫ τ in I, η τ * G τ v) - (∫ τ in I, η τ * A τ v) := by
      calc
        _ = ∫ τ in I, (η τ * G τ v - η τ * A τ v) :=
          integral_congr_ae hAminusAE
        _ = _ := integral_sub hGη hAη
    exact orderedUpperPositiveOrder_weak_subtract _ _ _ _ _ _ _ _
      (hweak η hη hc hηI hηnonneg v hv) hFormEq hAminusInt
  obtain ⟨P, hPrep, hPdomain, hAminusInt, hPivInt, hF₁Int, hF₂Int, hbalance⟩ :=
    orderedTimeMollify_positivePart_physical_balance_le_all_endpoints
      hd s a b hs0 hs1 hab D hD u hu hL2 hEnergy hTail hExterior h hcont htrace
      hmix q₁ r₁ q₂ r₂ hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂ R hR t₀ x₀ hDB hIR
      f₁ f₂ hf₁ hN₁ hf₂ hN₂ Aminus k hk hweakMinus
  have hGInt : Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict I) :=
    dualPair_integrable G P.val.1
  have hAInt : Integrable (fun τ => A τ (P.val.1 τ)) (volume.restrict I) :=
    dualPair_integrable A P.val.1
  have hPenergyAE : (fun τ => A τ (P.val.1 τ)) =ᵐ[volume.restrict I]
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) := by
    filter_upwards [hAchar, hPrep.2] with τ hτ hrep
    calc
      A τ (P.val.1 τ) = energyForm K τ (fun x => u (τ, x))
          (Hs.toL2 s (P.val.1 τ : Hs d s)) := hτ (P.val.1 τ)
      _ = energyForm K τ (fun x => u (τ, x))
          (fun x => positivePart (u (τ, x))) :=
        energyForm_congr_ae K τ Filter.EventuallyEq.rfl hrep
  have hPenergyInt : Integrable (fun τ => energyForm K τ
      (fun x => u (τ, x)) (fun x => positivePart (u (τ, x))))
      (volume.restrict I) := hAInt.congr hPenergyAE
  refine ⟨P, hPrep, hPdomain, hGInt, hPivInt, hF₁Int, hF₂Int,
    hPenergyInt, ?_⟩
  intro r t har hrt htb
  have hsub : Ioo r t ⊆ I := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
  have hAminusInterval : IntervalIntegrable
      (fun τ => Aminus τ (P.val.1 τ)) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hAminusInt hsub)
  have hPenergyInterval : IntervalIntegrable
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hPenergyInt hsub)
  have hsumAE : (fun τ => Aminus τ (P.val.1 τ) +
      energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) =ᵐ[volume.restrict I]
      (fun τ => G τ (P.val.1 τ)) := by
    filter_upwards [Lp.coeFn_sub G A, hPenergyAE] with τ hsubτ henergyτ
    have happly : Aminus τ (P.val.1 τ) = G τ (P.val.1 τ) - A τ (P.val.1 τ) :=
      congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (P.val.1 τ)) hsubτ
    exact (congrArg (fun x : ℝ => x + energyForm K τ (fun x => u (τ, x))
      (fun x => positivePart (u (τ, x)))) happly).trans
      (orderedUpperPositiveOrder_sub_add _ _ _ henergyτ)
  have hsumOpen := ae_restrict_of_ae_restrict_of_subset hsub hsumAE
  have hsumInterval := orderedUpperPositiveOrder_intervalIntegral_congr hrt hsumOpen
  have hoperatorBalance :
      (∫ τ in r..t, Aminus τ (P.val.1 τ)) +
        (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
          (fun x => positivePart (u (τ, x)))) =
        ∫ τ in r..t, G τ (P.val.1 τ) := by
    calc
      _ = ∫ τ in r..t, Aminus τ (P.val.1 τ) +
          energyForm K τ (fun x => u (τ, x))
            (fun x => positivePart (u (τ, x))) :=
        (intervalIntegral.integral_add hAminusInterval hPenergyInterval).symm
      _ = _ := hsumInterval
  exact orderedUpperPositiveOrder_add_operator _ _ _ _ _ _ _
    (hbalance r t har hrt htb) hoperatorBalance

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
