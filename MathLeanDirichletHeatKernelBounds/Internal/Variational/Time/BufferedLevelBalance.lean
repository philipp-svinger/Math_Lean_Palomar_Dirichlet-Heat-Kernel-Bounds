/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BufferedPositiveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BufferedMixedPositiveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData

/-! Level balances for the original buffered solution, with its genuine trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

private theorem bufferedLevel_energyForm_sub_const_left {d : ℕ}
    (K : Kernel d) (t c : ℝ) (u w : Space d → ℝ) :
    energyForm K t (fun x => u x - c) w = energyForm K t u w := by
  unfold energyForm
  apply congrArg (fun q : ℝ => (1 / 2 : ℝ) * q)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  ring

private theorem bufferedLevel_interval_congr {r t : ℝ} (hrt : r ≤ t)
    {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The original buffered homogeneous balance at a nonnegative level.  The
shifted trace is the genuine L²(D) trace minus the bounded-domain constant;
the returned form integrability and balance use the original function. -/
theorem publicWeak_zero_buffered_levelPositivePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] (fun _ => κ))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x))))
        (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) +
          (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
            (fun x => levelPositivePart κ (u (τ, x)))) = 0 := by
  have hD : IsOpen D := hu.2.1
  have hDbounded : Bornology.IsBounded D := hu.2.2.1
  have hShifted := publicWeak_sub_const hd hs0 hs1 hab hu κ
  have hShiftExterior :
      (fun z => u z - κ) ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] (fun _ => 0) := by
    filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr hz
  have hshiftTrace := orderedLevelShift_trace hd hs0 hs1 hab D hD hDbounded
    κ hκ h hcont htrace
  let shiftedTrace : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hshiftTrace
  have hshiftTraceFacts := Classical.choose_spec hshiftTrace
  have hshiftTraceCont : ContinuousOn shiftedTrace (Icc a b) := hshiftTraceFacts.2.1
  have hshiftTraceRep : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (shiftedTrace τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x) - κ) := hshiftTraceFacts.2.2.1
  have hshiftPart : ∀ τ,
      positivePartL2 (shiftedTrace τ) = levelPositivePartL2 hκ (h τ) :=
    hshiftTraceFacts.2.2.2.1
  have hshiftPotential : ∀ τ,
      positivePartPotential (shiftedTrace τ) = levelPositivePartPotential hκ (h τ) :=
    hshiftTraceFacts.2.2.2.2.1
  have hpositive := publicWeak_zero_buffered_positivePart_balance_all_endpoints
    hd hs0 hs1 hab (D := D) (K := K) (u := fun z => u z - κ)
    hShifted hShiftExterior shiftedTrace hshiftTraceCont hshiftTraceRep
    hK hlambda hLambda
  let P : ParabolicEnergy d s D (Ioo a b) := Classical.choose hpositive
  have hpositiveFacts := Classical.choose_spec hpositive
  have hPrep : ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) :=
    hpositiveFacts.1
  have hPdomainShift : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (shiftedTrace τ) :=
    hpositiveFacts.2.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ) := by
    filter_upwards [hPdomainShift] with τ hτ
    exact hτ.trans (hshiftPart τ)
  have hshiftFormInt := hpositiveFacts.2.2.1
  have hshiftBalance := hpositiveFacts.2.2.2
  have hformPoint (τ : ℝ) :
      energyForm K τ (fun x => u (τ, x) - κ)
        (fun x => positivePart (u (τ, x) - κ)) =
      energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x))) := by
    simpa only [levelPositivePart, positivePart] using
      bufferedLevel_energyForm_sub_const_left K τ κ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x) - κ))
  have hformEq :
      (fun τ => energyForm K τ (fun x => u (τ, x) - κ)
        (fun x => positivePart (u (τ, x) - κ))) =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x)))) := by
    exact Filter.Eventually.of_forall hformPoint
  have hformInt : Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
      (fun x => levelPositivePart κ (u (τ, x)))) (volume.restrict (Ioo a b)) :=
    hshiftFormInt.congr hformEq
  refine ⟨P, hPrep, hPdomain, hformInt, ?_⟩
  intro r t har hrt htb
  have hrtSub : Ioo r t ⊆ Ioo a b := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
  have hformInterval :
      (∫ τ in r..t, energyForm K τ (fun x => u (τ, x) - κ)
        (fun x => positivePart (u (τ, x) - κ))) =
      (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x)))) :=
    bufferedLevel_interval_congr hrt
      (ae_restrict_of_ae_restrict_of_subset hrtSub hformEq)
  have hpotentialDiff :
      levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) =
        positivePartPotential (shiftedTrace t) - positivePartPotential (shiftedTrace r) :=
    (congrArg₂ (fun x y : ℝ => x - y) (hshiftPotential t) (hshiftPotential r)).symm
  have hsum :
      levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) +
        (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
          (fun x => levelPositivePart κ (u (τ, x)))) =
      positivePartPotential (shiftedTrace t) - positivePartPotential (shiftedTrace r) +
        (∫ τ in r..t, energyForm K τ (fun x => u (τ, x) - κ)
          (fun x => positivePart (u (τ, x) - κ))) :=
    congrArg₂ (fun x y : ℝ => x + y) hpotentialDiff hformInterval.symm
  exact hsum.trans (hshiftBalance r t har hrt htb)

/-- The original strict-mixed buffered balance at a nonnegative level.  It
retains the original strict gap, source norm and cylinder geometry, while its
form and source integrability conclusions concern the original function. -/
theorem publicWeak_mixed_buffered_levelPositivePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] (fun _ => κ))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hmix : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (hN : mixedLpNorm q r (Ioo a b) D f < (∞ : ℝ≥0∞)) :
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ)) ∧
      Integrable (fun z => f z * levelPositivePart κ (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x))))
        (volume.restrict (Ioo a b)) ∧
      ∀ r₀ t, a ≤ r₀ → r₀ ≤ t → t ≤ b →
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r₀) +
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x))
            (fun x => levelPositivePart κ (u (τ, x)))) =
          ∫ z in Ioo r₀ t ×ˢ D, f z * levelPositivePart κ (u z) := by
  have hD : IsOpen D := hu.2.1
  have hDbounded : Bornology.IsBounded D := hu.2.2.1
  have hShifted := publicWeak_sub_const hd hs0 hs1 hab hu κ
  have hShiftExterior :
      (fun z => u z - κ) ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] (fun _ => 0) := by
    filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr hz
  have hshiftTrace := orderedLevelShift_trace hd hs0 hs1 hab D hD hDbounded
    κ hκ h hcont htrace
  let shiftedTrace : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hshiftTrace
  have hshiftTraceFacts := Classical.choose_spec hshiftTrace
  have hshiftTraceCont : ContinuousOn shiftedTrace (Icc a b) := hshiftTraceFacts.2.1
  have hshiftTraceRep : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (shiftedTrace τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x) - κ) := hshiftTraceFacts.2.2.1
  have hshiftPart : ∀ τ,
      positivePartL2 (shiftedTrace τ) = levelPositivePartL2 hκ (h τ) :=
    hshiftTraceFacts.2.2.2.1
  have hshiftPotential : ∀ τ,
      positivePartPotential (shiftedTrace τ) = levelPositivePartPotential hκ (h τ) :=
    hshiftTraceFacts.2.2.2.2.1
  have hpositive := publicWeak_mixed_buffered_positivePart_balance_all_endpoints
    hd hs0 hs1 hab (D := D) (K := K) (u := fun z => u z - κ) (f := f)
    hShifted hShiftExterior shiftedTrace hshiftTraceCont hshiftTraceRep
    hK hlambda hLambda hmix q r hq hr hgap R hR t₀ x₀ hDB hIR hN
  let P : ParabolicEnergy d s D (Ioo a b) := Classical.choose hpositive
  have hpositiveFacts := Classical.choose_spec hpositive
  have hPrep : ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) :=
    hpositiveFacts.1
  have hPdomainShift : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (shiftedTrace τ) :=
    hpositiveFacts.2.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ) := by
    filter_upwards [hPdomainShift] with τ hτ
    exact hτ.trans (hshiftPart τ)
  have hsourceInt := hpositiveFacts.2.2.1
  have hshiftFormInt := hpositiveFacts.2.2.2.1
  have hshiftBalance := hpositiveFacts.2.2.2.2
  have hformPoint (τ : ℝ) :
      energyForm K τ (fun x => u (τ, x) - κ)
        (fun x => positivePart (u (τ, x) - κ)) =
      energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x))) := by
    simpa only [levelPositivePart, positivePart] using
      bufferedLevel_energyForm_sub_const_left K τ κ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x) - κ))
  have hformEq :
      (fun τ => energyForm K τ (fun x => u (τ, x) - κ)
        (fun x => positivePart (u (τ, x) - κ))) =ᵐ[volume.restrict (Ioo a b)]
      (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => levelPositivePart κ (u (τ, x)))) :=
    Filter.Eventually.of_forall hformPoint
  have hformInt : Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
      (fun x => levelPositivePart κ (u (τ, x)))) (volume.restrict (Ioo a b)) :=
    hshiftFormInt.congr hformEq
  refine ⟨P, hPrep, hPdomain, ?_, hformInt, ?_⟩
  · exact hsourceInt
  · intro r₀ t har hrt htb
    have hrtSub : Ioo r₀ t ⊆ Ioo a b := by
      intro τ hτ
      exact ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
    have hformInterval :
        (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x) - κ)
          (fun x => positivePart (u (τ, x) - κ))) =
        (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x))
          (fun x => levelPositivePart κ (u (τ, x)))) :=
      bufferedLevel_interval_congr hrt
        (ae_restrict_of_ae_restrict_of_subset hrtSub hformEq)
    have hpotentialDiff :
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r₀) =
          positivePartPotential (shiftedTrace t) - positivePartPotential (shiftedTrace r₀) :=
      (congrArg₂ (fun x y : ℝ => x - y) (hshiftPotential t) (hshiftPotential r₀)).symm
    have hsum :
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r₀) +
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x))
            (fun x => levelPositivePart κ (u (τ, x)))) =
        positivePartPotential (shiftedTrace t) - positivePartPotential (shiftedTrace r₀) +
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x) - κ)
            (fun x => positivePart (u (τ, x) - κ))) :=
      congrArg₂ (fun x y : ℝ => x + y) hpotentialDiff hformInterval.symm
    have hsourceEq (z : SpaceTime d) :
        f z * positivePart (u z - κ) = f z * levelPositivePart κ (u z) := rfl
    calc
      _ = positivePartPotential (shiftedTrace t) - positivePartPotential (shiftedTrace r₀) +
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x) - κ)
            (fun x => positivePart (u (τ, x) - κ))) := hsum
      _ = ∫ z in Ioo r₀ t ×ˢ D, f z * positivePart (u z - κ) :=
        hshiftBalance r₀ t har hrt htb
      _ = ∫ z in Ioo r₀ t ×ˢ D, f z * levelPositivePart κ (u z) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hsourceEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational
