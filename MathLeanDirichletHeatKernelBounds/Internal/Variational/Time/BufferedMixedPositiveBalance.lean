/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperPositiveForm
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder

/-! Positive-part balance for an original strict-mixed buffered public solution.
The full-interaction balance is applied only to its literal buffer cutoff; the
constructed far source cancels when returning to the original form. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem bufferedMixed_buffer {d : ℕ} {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) :
    ∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
      (∫⁻ τ in I, fractionalEnergy s D U (fun x => u (τ, x))) < (∞ : ℝ≥0∞) :=
  hu.2.2.2.2.2.2.2.1

private theorem bufferedMixed_interval_congr {r t : ℝ} (hrt : r ≤ t)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

private theorem bufferedMixed_source_congr {d : ℕ} {J : Set ℝ}
    {D : Set (Space d)} (f w u : SpaceTime d → ℝ)
    (hJ : MeasurableSet J) (hD : MeasurableSet D)
    (hwu : ∀ t x, x ∈ D → w (t, x) = u (t, x)) :
    (fun z => f z * positivePart (w z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (J ×ˢ D)]
      (fun z => f z * positivePart (u z)) := by
  filter_upwards [ae_restrict_mem (hJ.prod hD)] with z hz
  exact congrArg (fun y : ℝ => f z * positivePart y) (hwu z.1 z.2 hz.2)

private theorem bufferedMixed_sub_eq (w u k : ℝ) (h : w - u = k) :
    u = w - k := by
  linarith only [h]

private theorem bufferedMixed_tensor_convert (x y e g k f z : ℝ)
    (hpivot : x = y) (hG : g = 0) (hz : z = 0)
    (hraw : -y + e = k + f) :
    -x + e = g + k + f - z := by
  linarith only [hpivot, hG, hz, hraw]

private theorem bufferedMixed_cancel (p w k g f z original source : ℝ)
    (hbalance : p + w = g + k + f - z)
    (hG : g = 0) (hz : z = 0)
    (hform : original = w - k) (hsource : f = source) :
    p + original = source := by
  linarith only [hbalance, hG, hz, hform, hsource]

/-- An original strict-mixed public solution in its buffered energy class has
an actual positive-part energy representative and the original form balance on
every closed subinterval of its genuine continuous trace interval. -/
theorem publicWeak_mixed_buffered_positivePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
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
      ParabolicEnergy.Represents P (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ)) ∧
      Integrable (fun z => f z * positivePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) (volume.restrict (Ioo a b)) ∧
      ∀ r₀ t, a ≤ r₀ → r₀ ≤ t → t ≤ b →
        positivePartPotential (h t) - positivePartPotential (h r₀) +
          (∫ τ in r₀..t, energyForm K τ (fun x => u (τ, x))
            (fun x => positivePart (u (τ, x)))) =
          ∫ z in Ioo r₀ t ×ˢ D, f z * positivePart (u z) := by
  classical
  let I : Set ℝ := Ioo a b
  have hD : IsOpen D := hu.2.1
  obtain ⟨U, hU, hDU, hE⟩ := bufferedMixed_buffer hu
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hsub : D ⊆ U := subset_closure.trans hDU
  have hwD (τ : ℝ) (x : Space d) (hx : x ∈ D) : w (τ, x) = u (τ, x) := by
    simp only [w, Set.indicator_of_mem (show (τ, x) ∈ univ ×ˢ U from
      ⟨mem_univ τ, hsub hx⟩)]
  obtain ⟨hwm, hwL2, hwE, hwTail, k, hk, _, hform, hraw⟩ :=
    publicWeak_bufferCutoff_tensor_equation hd hs0 hu hU hDU hE hK hlambda hLambda
  have hwExterior : w ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    by_cases hzU : z ∈ univ ×ˢ U
    · simpa only [w, Set.indicator_of_mem hzU] using hz
    · simp only [w, Set.indicator_of_notMem hzU, Pi.zero_apply, le_refl]
  have hwtrace : ∀ᵐ τ ∂volume.restrict I,
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (τ, x)) := by
    filter_upwards [htrace] with τ hτ
    filter_upwards [hτ, ae_restrict_mem hD.measurableSet] with x hx hxD
    exact hx.trans (hwD τ x hxD).symm
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := 0
  have hGzero : (G : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[volume.restrict I] 0 :=
    Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict I)
  let fzero : SpaceTime d → ℝ := fun _ => 0
  have hfzero : AEStronglyMeasurable fzero
      (volume.restrict (Ioo a b ×ˢ D)) := aestronglyMeasurable_const
  have hNzero : mixedLpNorm ⊤ ⊤ (Ioo a b) D fzero < (∞ : ℝ≥0∞) := by
    simp [mixedLpNorm, fzero]
  have htop : 1 ≤ (⊤ : ℝ≥0∞) := by simp
  have hgapTop : 2 * s * invExponent (⊤ : ℝ≥0∞) +
      (d : ℝ) * invExponent (⊤ : ℝ≥0∞) < 2 * s := by
    simpa using (show (0 : ℝ) < 2 * s by nlinarith [hs0])
  have hweak : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ I → ∀ v : HsZero d s D,
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) +
          (∫ τ in I, η τ * energyForm K τ (fun x => w (τ, x))
            (energyTestRep v)) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) +
          (∫ τ in I, η τ * ∫ x in D, f (τ, x) * energyTestRep v x) -
          (∫ τ in I, η τ * ∫ x in D,
            fzero (τ, x) * energyTestRep v x) := by
    intro η hη hc hηI v
    have hpivot :
        (∫ τ in I, deriv η τ * (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) =
          ∫ τ in I, deriv η τ * ∫ x in D, w (τ, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [hwtrace] with τ hτ
      exact congrArg (fun z : ℝ => deriv η τ * z)
        (energyTest_pivot_eq_integral_of_ae hd hs0 hs1 hD
          (h τ) (fun x => w (τ, x)) hτ v)
    have hGint : (∫ τ in I, η τ * G τ v) = 0 := by
      rw [← integral_zero ℝ ℝ]
      apply integral_congr_ae
      filter_upwards [hGzero] with τ hτ
      simp [show G τ = 0 from hτ]
    have hfzeroInt :
        (∫ τ in I, η τ * ∫ x in D, fzero (τ, x) * energyTestRep v x) = 0 := by
      simp only [fzero, zero_mul, integral_zero, mul_zero]
    exact bufferedMixed_tensor_convert _ _ _ _ _ _ _ hpivot hGint hfzeroInt
      (hraw η hη hc hηI v)
  obtain ⟨P, hPrep, hPdomain, _, hkPositive, hwFInt, _, hwFormInt, hbalance⟩ :=
    orderedTimeMollify_positivePart_upper_form_balance_all_endpoints
      hd s a b hs0 hs1 hab D hD w hwm hwL2 hwE hwTail hwExterior h hcont hwtrace
      hmix q r ⊤ ⊤ hq hr htop htop hgap hgapTop R hR t₀ x₀ hDB hIR
      f fzero hu.2.2.2.2.1 hN hfzero hNzero
      (hlambda.le.trans hLambda) hK.1
      (fun τ x y hxy => (hK.2.2 τ x y hxy).2) G k hk hweak
  have hpzero : (fun z => positivePart (u z)) =ᵐ[
      volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact max_eq_right hz
  have hpSame : ∀ᵐ τ ∂volume.restrict I,
      (fun x => positivePart (w (τ, x))) =ᵐ[volume]
        (fun x => positivePart (u (τ, x))) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hpzero] with τ hτ
    have hz : ∀ᵐ x ∂volume, x ∈ Dᶜ → positivePart (u (τ, x)) = 0 :=
      (ae_restrict_iff' hD.measurableSet.compl).mp hτ
    filter_upwards [hz] with x hx
    by_cases hxU : x ∈ U
    · simp [w, hxU]
    · have hxD : x ∈ Dᶜ := fun hxD => hxU (hsub hxD)
      simp only [w, Set.indicator_of_notMem (show (τ, x) ∉ univ ×ˢ U from
        fun hz => hxU hz.2)]
      exact (show positivePart (0 : ℝ) = 0 from max_self 0).trans (hx hxD).symm
  have hOriginalRep : ParabolicEnergy.Represents P
      (fun z => positivePart (u z)) := by
    refine ⟨positivePart_lipschitz.continuous.comp_aestronglyMeasurable
      hu.2.2.2.1, ?_⟩
    filter_upwards [hPrep.2, hpSame] with τ hτ hpτ
    exact hτ.trans hpτ
  have hproduct := bufferedMixed_source_congr (J := Ioo a b) f w u
    measurableSet_Ioo hD.measurableSet hwD
  have huFInt : Integrable (fun z => f z * positivePart (u z))
      (volume.restrict (Ioo a b ×ˢ D)) := hwFInt.congr hproduct
  let Fw : ℝ → ℝ := fun τ => energyForm K τ (fun x => w (τ, x))
    (fun x => positivePart (w (τ, x)))
  let Fu : ℝ → ℝ := fun τ => energyForm K τ (fun x => u (τ, x))
    (fun x => positivePart (u (τ, x)))
  let J : ℝ → ℝ := fun τ => inner ℝ (k τ) (positivePartL2 (h τ))
  have htransfer : Fu =ᵐ[volume.restrict I] (fun τ => Fw τ - J τ) := by
    filter_upwards [hform, hPrep.2, hpSame, hPdomain] with τ hτ hrep hpτ hdomain
    let v : HsZero d s D := P.val.1 τ
    have hvw : energyTestRep v =ᵐ[volume]
        (fun x => positivePart (w (τ, x))) :=
      (energyTestRep_spec hD.measurableSet v).1.trans hrep
    have hvu : energyTestRep v =ᵐ[volume]
        (fun x => positivePart (u (τ, x))) := hvw.trans hpτ
    have hfw : energyForm K τ (fun x => w (τ, x)) (energyTestRep v) = Fw τ :=
      energyForm_congr_ae K τ Filter.EventuallyEq.rfl hvw
    have hfu : energyForm K τ (fun x => u (τ, x)) (energyTestRep v) = Fu τ :=
      energyForm_congr_ae K τ Filter.EventuallyEq.rfl hvu
    have heq : Fw τ - Fu τ = J τ := by
      calc
        _ = energyForm K τ (fun x => w (τ, x)) (energyTestRep v) -
            energyForm K τ (fun x => u (τ, x)) (energyTestRep v) :=
          congrArg₂ (fun x y : ℝ => x - y) hfw.symm hfu.symm
        _ = inner ℝ (k τ) (HsZero.toL2Domain s D v) := hτ v
        _ = J τ := congrArg
          (fun q : Lp ℝ 2 (volume.restrict D) => inner ℝ (k τ) q) hdomain
    exact bufferedMixed_sub_eq _ _ _ heq
  have huFormInt : Integrable Fu (volume.restrict I) :=
    (hwFormInt.sub hkPositive).congr htransfer.symm
  refine ⟨P, hOriginalRep, hPdomain, huFInt, huFormInt, ?_⟩
  intro r₀ t har hrt htb
  have hrtSub : Ioo r₀ t ⊆ Ioo a b := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
  have hFwInterval : IntervalIntegrable Fw volume r₀ t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hwFormInt hrtSub)
  have hJInterval : IntervalIntegrable J volume r₀ t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hkPositive hrtSub)
  have hformInterval : (∫ τ in r₀..t, Fu τ) =
      (∫ τ in r₀..t, Fw τ) - ∫ τ in r₀..t, J τ := by
    calc
      _ = ∫ τ in r₀..t, Fw τ - J τ :=
        bufferedMixed_interval_congr hrt
          (ae_restrict_of_ae_restrict_of_subset hrtSub htransfer)
      _ = _ := intervalIntegral.integral_sub hFwInterval hJInterval
  have hGpath : (fun τ => G τ (P.val.1 τ)) =ᵐ[volume.restrict I]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hGzero] with τ hτ
    exact congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F (P.val.1 τ)) hτ
  have hGInterval : (∫ τ in r₀..t, G τ (P.val.1 τ)) = 0 := by
    calc
      _ = ∫ τ in r₀..t, (0 : ℝ) :=
        bufferedMixed_interval_congr hrt
          (ae_restrict_of_ae_restrict_of_subset hrtSub hGpath)
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  have hsourceInterval :
      (∫ z in Ioo r₀ t ×ˢ D, f z * positivePart (w z)) =
        ∫ z in Ioo r₀ t ×ˢ D, f z * positivePart (u z) :=
    integral_congr_ae (bufferedMixed_source_congr f w u
      measurableSet_Ioo hD.measurableSet hwD)
  have hfzeroInterval :
      (∫ z in Ioo r₀ t ×ˢ D, fzero z * positivePart (w z)) = 0 := by
    simp [fzero]
  exact bufferedMixed_cancel _ _ _ _ _ _ _ _
    (hbalance r₀ t har hrt htb) hGInterval hfzeroInterval hformInterval
    hsourceInterval

end MathLeanDirichletHeatKernelBounds.Internal.Variational
