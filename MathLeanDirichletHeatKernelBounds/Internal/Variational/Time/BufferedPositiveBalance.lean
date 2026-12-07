/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperDualL1Form
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder

/-! Positive-part balance for an original homogeneous buffered public solution.
The full-interaction balance is applied only to its literal buffer cutoff;
the constructed far source cancels when returning to the original form. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem bufferedPositive_buffer {d : ℕ} {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) :
    ∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
      (∫⁻ τ in I, fractionalEnergy s D U (fun x => u (τ, x))) < (∞ : ℝ≥0∞) :=
  hu.2.2.2.2.2.2.2.1

private theorem bufferedPositive_interval_congr {r t : ℝ} (hrt : r ≤ t)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

private theorem bufferedPositive_sub_eq (w u k : ℝ) (h : w - u = k) :
    u = w - k := by
  linarith only [h]

private theorem bufferedPositive_tensor_convert (x y e g k f : ℝ)
    (hpivot : x = y) (hG : g = 0) (hf : f = 0) (hraw : -y + e = k + f) :
    -x + e = g + k := by
  linarith only [hpivot, hG, hf, hraw]

private theorem bufferedPositive_cancel (p w z k u : ℝ)
    (hbalance : p + w = z + k) (hzero : z = 0) (hform : u = w - k) : p + u = 0 := by
  linarith only [hbalance, hzero, hform]

/-- An original homogeneous public solution in its buffered energy class has
an actual positive-part energy representative and the original form balance on
every closed subinterval of its genuine continuous trace interval. -/
theorem publicWeak_zero_buffered_positivePart_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ)) ∧
      Integrable (fun τ => energyForm K τ (fun x => u (τ, x))
        (fun x => positivePart (u (τ, x)))) (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        positivePartPotential (h t) - positivePartPotential (h r) +
          (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
            (fun x => positivePart (u (τ, x)))) = 0 := by
  classical
  let I : Set ℝ := Ioo a b
  have hD : IsOpen D := hu.2.1
  have hbuffer := bufferedPositive_buffer hu
  let U : Set (Space d) := Classical.choose hbuffer
  have hU : IsOpen U := (Classical.choose_spec hbuffer).1
  have hDU : closure D ⊆ U := (Classical.choose_spec hbuffer).2.1
  have hE : (∫⁻ τ in Ioo a b, fractionalEnergy s D U (fun x => u (τ, x))) <
      (∞ : ℝ≥0∞) := (Classical.choose_spec hbuffer).2.2
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hsub : D ⊆ U := subset_closure.trans hDU
  have hwD (τ : ℝ) (x : Space d) (hx : x ∈ D) : w (τ, x) = u (τ, x) := by
    simp only [w, Set.indicator_of_mem (show (τ, x) ∈ univ ×ˢ U from
      ⟨mem_univ τ, hsub hx⟩)]
  have hcut :=
    publicWeak_bufferCutoff_tensor_equation hd hs0 hu hU hDU hE hK hlambda hLambda
  have hwm := hcut.1
  have hwL2 := hcut.2.1
  have hwE := hcut.2.2.1
  have hwTail := hcut.2.2.2.1
  have hsource := hcut.2.2.2.2
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hsource
  have hk := (Classical.choose_spec hsource).1
  have hform := (Classical.choose_spec hsource).2.2.1
  have hraw := (Classical.choose_spec hsource).2.2.2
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
  have hweak : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ I → ∀ v : HsZero d s D,
        -(∫ τ in I, deriv η τ * (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) +
          (∫ τ in I, η τ * energyForm K τ (fun x => w (τ, x)) (energyTestRep v)) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) := by
    intro η hη hc hηI v
    have hpivot :
        (∫ τ in I, deriv η τ * (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) =
          ∫ τ in I, deriv η τ * ∫ x in D, w (τ, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [hwtrace] with τ hτ
      exact congrArg (fun q : ℝ => deriv η τ * q)
        (energyTest_pivot_eq_integral_of_ae hd hs0 hs1 hD
          (h τ) (fun x => w (τ, x)) hτ v)
    have hGint : (∫ τ in I, η τ * G τ v) = 0 := by
      calc
        _ = ∫ τ in I, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hGzero] with τ hτ
          exact (congrArg (fun F : HsZero d s D →L[ℝ] ℝ => η τ * F v) hτ).trans
            (mul_zero _)
        _ = 0 := integral_zero ℝ ℝ
    have hfInt : (∫ τ in I, η τ * ∫ x in D, (0 : ℝ) * energyTestRep v x) = 0 := by
      simp only [zero_mul, integral_zero, mul_zero]
    exact bufferedPositive_tensor_convert _ _ _ _ _ _ hpivot hGint hfInt
      (hraw η hη hc hηI v)
  have hpositive :=
    orderedTimeMollify_positivePart_dualL1_upper_form_balance_all_endpoints
      hd s a b hs0 hs1 hab D hD w hwm hwL2 hwE hwTail hwExterior h hcont hwtrace
      (hlambda.le.trans hLambda) hK.1 (fun τ x y hxy => (hK.2.2 τ x y hxy).2)
      G k hk hweak
  let P : ParabolicEnergy d s D (Ioo a b) := Classical.choose hpositive
  have hPdata := Classical.choose_spec hpositive
  have hPrep := hPdata.1
  have hPdomain := hPdata.2.1
  have hkPositive := hPdata.2.2.2.1
  have hwFormInt := hPdata.2.2.2.2.1
  have hbalance := hPdata.2.2.2.2.2
  have hpzero : (fun z => positivePart (u z)) =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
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
  have hOriginalRep : ParabolicEnergy.Represents P (fun z => positivePart (u z)) := by
    refine ⟨positivePart_lipschitz.continuous.comp_aestronglyMeasurable hu.2.2.2.1, ?_⟩
    filter_upwards [hPrep.2, hpSame] with τ hτ hpτ
    exact hτ.trans hpτ
  let Fw : ℝ → ℝ := fun τ => energyForm K τ (fun x => w (τ, x))
    (fun x => positivePart (w (τ, x)))
  let Fu : ℝ → ℝ := fun τ => energyForm K τ (fun x => u (τ, x))
    (fun x => positivePart (u (τ, x)))
  let J : ℝ → ℝ := fun τ => inner ℝ (k τ) (positivePartL2 (h τ))
  have htransfer : Fu =ᵐ[volume.restrict I] (fun τ => Fw τ - J τ) := by
    filter_upwards [hform, hPrep.2, hpSame, hPdomain] with τ hτ hrep hpτ hdomain
    let v : HsZero d s D := P.val.1 τ
    have hvw : energyTestRep v =ᵐ[volume] (fun x => positivePart (w (τ, x))) :=
      (energyTestRep_spec hD.measurableSet v).1.trans hrep
    have hvu := hvw.trans hpτ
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
        _ = J τ := congrArg (fun q : Lp ℝ 2 (volume.restrict D) => inner ℝ (k τ) q) hdomain
    exact bufferedPositive_sub_eq _ _ _ heq
  have huFormInt : Integrable Fu (volume.restrict I) :=
    (hwFormInt.sub hkPositive).congr htransfer.symm
  have hGPzero : (fun τ => G τ (P.val.1 τ)) =ᵐ[volume.restrict I] (fun _ => (0 : ℝ)) := by
    filter_upwards [hGzero] with τ hτ
    exact congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F (P.val.1 τ)) hτ
  refine ⟨P, hOriginalRep, hPdomain, huFormInt, ?_⟩
  intro r t har hrt htb
  have hrtSub : Ioo r t ⊆ I := fun τ hτ =>
    ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
  have hwInterval : IntervalIntegrable Fw volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hwFormInt hrtSub)
  have hkInterval : IntervalIntegrable J volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set hkPositive hrtSub)
  have hformInterval : (∫ τ in r..t, Fu τ) =
      (∫ τ in r..t, Fw τ) - ∫ τ in r..t, J τ := by
    calc
      _ = ∫ τ in r..t, Fw τ - J τ :=
        bufferedPositive_interval_congr hrt
          (ae_restrict_of_ae_restrict_of_subset hrtSub htransfer)
      _ = _ := intervalIntegral.integral_sub hwInterval hkInterval
  have hGInterval : (∫ τ in r..t, G τ (P.val.1 τ)) = 0 := by
    calc
      _ = ∫ τ in r..t, (0 : ℝ) :=
        bufferedPositive_interval_congr hrt
          (ae_restrict_of_ae_restrict_of_subset hrtSub hGPzero)
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  have hb := hbalance r t har hrt htb
  exact bufferedPositive_cancel _ _ _ _ _ hb hGInterval hformInterval

end MathLeanDirichletHeatKernelBounds.Internal.Variational
