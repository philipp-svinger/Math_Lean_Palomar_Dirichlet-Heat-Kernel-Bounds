/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.TimeCutoffs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The L¹H part of the time-energy estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open Set
open scoped RealInnerProductSpace InnerProductSpace
open scoped ContDiff Interval

/-- The distributional derivative of the pivot path is the sum of an
L² dual forcing and an integrable Hilbert forcing. -/
def HasMixedEnergyTimeDerivative {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) : Prop :=
  ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ Ioo a b → ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) =
      ∫ t in Ioo a b, η t * (g t + T.pivot (k t)) v

/-- A compactly supported time test pairs integrably with mixed forcing. -/
private theorem mixedTimeTest_integrable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (v : V) :
    Integrable (fun t => η t * (g t + T.pivot (k t)) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure
      Measure.restrict_le_self
  have hηTop : MemLp η ⊤ μ :=
    hη.continuous.memLp_top_of_hasCompactSupport hηc μ
  have hg₂ : MemLp (fun t => E (g t)) 2 μ := E.comp_memLp' (Lp.memLp g)
  have hgI : Integrable (fun t => η t * g t v) μ := by
    change Integrable (η * fun t => E (g t)) μ
    exact memLp_one_iff_integrable.mp (hη₂.mul hg₂)
  have hkI : Integrable (fun t => η t * T.pivot (k t) v) μ := by
    have hp : Integrable (fun t => (E.comp T.pivotCLM) (k t)) μ :=
      (E.comp T.pivotCLM).integrable_comp hk
    change Integrable (η * fun t => (E.comp T.pivotCLM) (k t)) μ
    exact memLp_one_iff_integrable.mp (hηTop.mul
      (memLp_one_iff_integrable.mpr hp))
  convert hgI.add hkI using 1
  ext t
  simp [add_apply, mul_add]

private theorem mixedTimeWeakTest_integrable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (v : V) :
    Integrable (fun t => η t * T.pivot (T.inclusion (u t)) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure
      Measure.restrict_le_self
  have hL : MemLp (fun t => L (u t)) 2 μ := L.comp_memLp' (Lp.memLp u)
  change Integrable (η * fun t => L (u t)) μ
  exact memLp_one_iff_integrable.mp (hη₂.mul hL)

/-- Subtracting mixed weak paths with the same L² dual forcing leaves
only the difference of their L¹ Hilbert forcings. -/
theorem HasMixedEnergyTimeDerivative.sub_same_dual {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w g l) :
    HasMixedEnergyTimeDerivative T a b (u - w)
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (k - l) := by
  intro η hη hηc hηI v
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hui := mixedTimeWeakTest_integrable T a b (deriv η) hη' hηc.deriv u v
  have hwi := mixedTimeWeakTest_integrable T a b (deriv η) hη' hηc.deriv w v
  have hgi := mixedTimeTest_integrable T a b η hη hηc g k hk v
  have hfi := mixedTimeTest_integrable T a b η hη hηc g l hl v
  have hleft :
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion ((u - w) t)) v) =
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
        ∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v := by
    rw [← integral_sub hui hwi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u w] with t ht
    have ht' : (u - w) t = u t - w t := by simpa only [Pi.sub_apply] using ht
    rw [ht']
    simp [HilbertTriple.pivot, map_sub, mul_sub]
  have hright :
      (∫ t in Ioo a b, η t * (g t + T.pivot (k t)) v) -
        (∫ t in Ioo a b, η t * (g t + T.pivot (l t)) v) =
      ∫ t in Ioo a b, η t *
        (((0 : Lp (V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b))) t) +
          T.pivot ((k - l) t)) v := by
    rw [← integral_sub hgi hfi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero (V →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo a b))] with t ht
    simp only [ht, Pi.sub_apply]
    simp only [← T.pivotCLM_apply, map_sub, Pi.zero_apply, add_apply, sub_apply,
      zero_add, mul_sub]
    ring
  rw [hleft]
  calc
    -((∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
      ∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v) =
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
        -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v) := by ring
    _ = (∫ t in Ioo a b, η t * (g t + T.pivot (k t)) v) -
        ∫ t in Ioo a b, η t * (g t + T.pivot (l t)) v := by
      rw [hu η hη hηc hηI v, hw η hη hηc hηI v]
    _ = _ := hright

/-- Subtracting two actual mixed weak derivatives subtracts both the L²
dual and L¹ Hilbert forcings. -/
theorem HasMixedEnergyTimeDerivative.sub {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w f l) :
    HasMixedEnergyTimeDerivative T a b (u - w) (g - f) (k - l) := by
  intro η hη hηc hηI v
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hui := mixedTimeWeakTest_integrable T a b (deriv η) hη' hηc.deriv u v
  have hwi := mixedTimeWeakTest_integrable T a b (deriv η) hη' hηc.deriv w v
  have hgi := mixedTimeTest_integrable T a b η hη hηc g k hk v
  have hfi := mixedTimeTest_integrable T a b η hη hηc f l hl v
  have hleft :
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion ((u - w) t)) v) =
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
        ∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v := by
    rw [← integral_sub hui hwi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u w] with t ht
    have ht' : (u - w) t = u t - w t := by simpa only [Pi.sub_apply] using ht
    rw [ht']
    simp [HilbertTriple.pivot, map_sub, mul_sub]
  have hright :
      (∫ t in Ioo a b, η t * (g t + T.pivot (k t)) v) -
      (∫ t in Ioo a b, η t * (f t + T.pivot (l t)) v) =
      ∫ t in Ioo a b, η t * ((g - f) t + T.pivot ((k - l) t)) v := by
    rw [← integral_sub hgi hfi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub g f] with t ht
    have ht' : (g - f) t = g t - f t := by simpa only [Pi.sub_apply] using ht
    rw [ht']
    simp only [Pi.sub_apply, ← T.pivotCLM_apply, map_sub, add_apply, sub_apply]
    ring
  rw [hleft]
  calc
    -((∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
      ∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v) =
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
        -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v) := by ring
    _ = (∫ t in Ioo a b, η t * (g t + T.pivot (k t)) v) -
        ∫ t in Ioo a b, η t * (f t + T.pivot (l t)) v := by
      rw [hu η hη hηc hηI v, hw η hη hηc hηI v]
    _ = _ := hright

/-- The mixed distributional derivative has an absolutely continuous
dual-valued primitive with its exact L² plus L¹ increments. -/
theorem mixedEnergyTime_dual_representative {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      (fun t => T.pivot (T.inclusion (u t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
        F t - F r = ∫ τ in r..t, (g τ + T.pivot (k τ)) := by
  let : CompleteSpace V := T.completeV
  let : SecondCountableTopology V := T.separableV
  let L := T.pivotCLM.comp T.inclusion
  have hfLp : MemLp (fun t => L (u t)) 2
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    L.comp_memLp' (Lp.memLp u)
  have hf : IntegrableOn (fun t => T.pivot (T.inclusion (u t))) (Ioo a b) :=
    memLp_one_iff_integrable.mp (hfLp.mono_exponent (by norm_num))
  have hg : IntegrableOn (g : ℝ → V →L[ℝ] ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  have htotal : IntegrableOn (fun t => g t + T.pivot (k t)) (Ioo a b) := by
    have h := hg.add (T.pivotCLM.integrable_comp hk)
    convert h using 1
    ext t
    rfl
  exact dualPrimitive_eq_integral a b hab _ _ hf htotal hw

/-- The Hilbert forcing contributes an actual Hilbert-valued increment to the
dual primitive; the remaining increment is solely the L² dual forcing. -/
theorem mixedEnergyTime_dual_increment_split {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      (fun t => T.pivot (T.inclusion (u t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        F t - F r =
          (∫ τ in r..t, (g τ : V →L[ℝ] ℝ)) +
            T.pivot (∫ τ in r..t, k τ) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨F, hFcont, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_representative T a b hab.le u g k hk hw
  refine ⟨F, hFcont, hFae, ?_⟩
  intro r hr t ht hrt
  have hg : IntegrableOn (g : ℝ → V →L[ℝ] ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  have hgI : IntervalIntegrable (g : ℝ → V →L[ℝ] ℝ) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      (hg.mono_set (by intro x hx; exact ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩))
  have hkSub : IntegrableOn k (Ioo r t) :=
    (show IntegrableOn k (Ioo a b) volume from hk).mono_set
      (by intro x hx; exact ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩)
  have hkI : IntervalIntegrable k volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2 hkSub
  have hpkI : IntervalIntegrable (fun τ => T.pivotCLM (k τ)) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      (T.pivotCLM.integrable_comp hkSub)
  rw [hFinc r hr t ht]
  simp only [← T.pivotCLM_apply]
  rw [intervalIntegral.integral_add hgI hpkI]
  rw [← T.pivotCLM.intervalIntegral_comp_comm hkI]

/-- Removing the actual Hilbert primitive from a mixed dual trace leaves a
continuous dual path whose increments are exactly the L² dual forcing. -/
theorem mixedEnergyTime_dual_residual {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ R : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval R a b ∧
      (fun t => T.pivot (T.inclusion (u t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun t => R t + T.pivot (dualPrimitive a k t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        R t - R r = ∫ τ in r..t, (g τ : V →L[ℝ] ℝ) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨F, hFac, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_increment_split T a b hab u g k hk hw
  have hkI : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk
  let K := dualPrimitive a k
  let R : ℝ → V →L[ℝ] ℝ := fun t => F t - T.pivot (K t)
  have hKac : AbsolutelyContinuousOnInterval K a b :=
    dualPrimitive_absolutelyContinuousOnInterval a b k hkI
  refine ⟨R, ?_, ?_, ?_⟩
  · exact hFac.sub (T.pivotCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hKac)
  · filter_upwards [hFae] with t ht
    change T.pivot (T.inclusion (u t)) =
      (F t - T.pivot (K t)) + T.pivot (K t)
    rw [sub_add_cancel]
    exact ht
  · intro r hr t ht hrt
    have hKi := dualPrimitive_interval_sub a b k hkI hr ht
    have hFi := hFinc r hr t ht hrt
    change K t - K r = ∫ τ in r..t, k τ at hKi
    have hp : T.pivot (K t) - T.pivot (K r) =
        T.pivot (∫ τ in r..t, k τ) := by
      change T.pivotCLM (K t) - T.pivotCLM (K r) =
        T.pivotCLM (∫ τ in r..t, k τ)
      rw [← map_sub T.pivotCLM, hKi]
    change (F t - T.pivot (K t)) - (F r - T.pivot (K r)) =
      ∫ τ in r..t, (g τ : V →L[ℝ] ℝ)
    calc
      (F t - T.pivot (K t)) - (F r - T.pivot (K r)) =
          (F t - F r) - (T.pivot (K t) - T.pivot (K r)) := by abel
      _ = _ := by rw [hp, hFi]; abel

/-- A weak path with only an integrable Hilbert derivative has a continuous
Hilbert representative. This does not require the forcing to lie in L². -/
theorem pureL1H_energyTime_trace {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨F, _, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_increment_split T a b hab u 0 k hk hw
  have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Ioo, hab]
  have : NeZero ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨hμ⟩
  obtain ⟨c, hcF, hc⟩ := (hFae.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hcI : c ∈ Icc a b := Ioo_subset_Icc_self hc
  have hkI : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (show IntegrableOn k (Ioo a b) volume from hk)
  let K : ℝ → H := dualPrimitive a k
  let h : ℝ → H := fun t => T.inclusion (u c) - K c + K t
  have hcont : ContinuousOn h (Icc a b) := by
    exact continuousOn_const.sub continuousOn_const |>.add
      ((dualPrimitive_continuousOn a b k hkI).mono (by simp [uIcc_of_le hab.le]))
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      T.pivot (h t) = F t := by
    have hta := hFinc a ⟨le_rfl, hab.le⟩ t ht ht.1
    have hca := hFinc a ⟨le_rfl, hab.le⟩ c hcI hcI.1
    simp only [ZeroMemClass.coe_zero, AEEqFun.coeFn_zero_eq,
      intervalIntegral.integral_zero, zero_add] at hta hca
    have hFc : F c = T.pivot (T.inclusion (u c)) := hcF.symm
    rw [hFc] at hca
    change T.pivotCLM (T.inclusion (u c)) - F a =
      T.pivotCLM (∫ τ in a..c, k τ) at hca
    change F t - F a = T.pivotCLM (∫ τ in a..t, k τ) at hta
    calc
      T.pivot (h t) = T.pivot (T.inclusion (u c)) -
          T.pivot (K c) + T.pivot (K t) := by
            change T.pivotCLM (h t) = T.pivotCLM (T.inclusion (u c)) -
              T.pivotCLM (K c) + T.pivotCLM (K t)
            simp only [h, map_add, map_sub]
      _ = F t := by
        change T.pivotCLM (T.inclusion (u c)) -
          T.pivotCLM (∫ τ in a..c, k τ) +
          T.pivotCLM (∫ τ in a..t, k τ) = F t
        rw [← hca, ← hta]
        abel
  refine ⟨h, hcont, ?_⟩
  filter_upwards [hFae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  apply T.pivot_injective
  rw [hpoint t (Ioo_subset_Icc_self htI)]
  exact ht.symm

/-- The pure L¹H trace has exact Hilbert-valued increments at every pair of
closed-interval times. -/
theorem pureL1H_energyTime_trace_increment {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        h t - h r = ∫ τ in r..t, k τ := by
  obtain ⟨h, hh, hhae⟩ := pureL1H_energyTime_trace T a b hab u k hk hw
  obtain ⟨F, hFac, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_increment_split T a b hab u 0 k hk hw
  have heq : EqOn (fun t => T.pivot (h t)) F (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
      exact (hhae.fun_comp T.pivot).trans hFae
    · exact T.pivotCLM.continuous.comp_continuousOn hh
    · simpa only [uIcc_of_le hab.le] using hFac.continuousOn
  refine ⟨h, hh, hhae, ?_⟩
  intro r hr t ht hrt
  apply T.pivot_injective
  have hi := hFinc r hr t ht hrt
  have hz : (fun τ => ((0 : Lp (V →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V →L[ℝ] ℝ) τ)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo r t)] (fun _ => 0) :=
    ae_restrict_of_ae_restrict_of_subset
      (by intro x hx; exact ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩)
      (Lp.coeFn_zero (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo a b)))
  have hzero : (∫ τ in r..t,
      ((0 : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V →L[ℝ] ℝ) τ) = 0 := by
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    simpa using integral_congr_ae hz
  rw [hzero, zero_add] at hi
  change T.pivotCLM (h t - h r) = T.pivotCLM (∫ τ in r..t, k τ)
  have het : T.pivotCLM (h t) = F t := heq ht
  have her : T.pivotCLM (h r) = F r := heq hr
  rw [map_sub, het, her]
  exact hi

/-- A weak path driven by an integrable Hilbert forcing has the same
uniform Hilbert bound as its continuous primitive. -/
theorem pureL1H_energyTime_trace_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ t ∈ Icc a b,
        ‖h t‖ ≤ ‖h a‖ + ∫ τ in Ioo a b, ‖k τ‖ := by
  obtain ⟨h, hh, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab u k hk hw
  refine ⟨h, hh, hhae, ?_⟩
  intro t ht
  have hmove : ‖h t - h a‖ ≤ ∫ τ in a..t, ‖k τ‖ := by
    rw [hinc a ⟨le_refl a, hab.le⟩ t ht ht.1]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hwhole : IntervalIntegrable (fun τ => ‖k τ‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk.norm
  have hmono : (∫ τ in a..t, ‖k τ‖) ≤ ∫ τ in a..b, ‖k τ‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun τ => norm_nonneg (k τ))) hwhole
  calc
    ‖h t‖ ≤ ‖h a‖ + ‖h t - h a‖ := by
      have hi := norm_add_le (h t - h a) (h a)
      calc
        ‖h t‖ = ‖(h t - h a) + h a‖ := by congr 1; abel
        _ ≤ ‖h t - h a‖ + ‖h a‖ := hi
        _ = _ := by abel
    _ ≤ ‖h a‖ + ∫ τ in a..t, ‖k τ‖ := by
      simpa only [add_comm] using add_le_add_right hmove ‖h a‖
    _ ≤ ‖h a‖ + ∫ τ in a..b, ‖k τ‖ := by
      simpa only [add_comm] using add_le_add_right hmono ‖h a‖
    _ = ‖h a‖ + ∫ τ in Ioo a b, ‖k τ‖ := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- Weak paths with identical L² dual forcing have a continuous H-valued
difference, controlled by its initial value and the L¹H forcing difference. -/
theorem mixedEnergyTime_same_dual_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w g l) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t) - T.inclusion (w t)) ∧
      ∀ t ∈ Icc a b,
        ‖h t‖ ≤ ‖h a‖ + ∫ τ in Ioo a b, ‖k τ - l τ‖ := by
  have hdiff := HasMixedEnergyTimeDerivative.sub_same_dual
    T a b u w g k l hk hl hu hw
  obtain ⟨h, hh, hhae, hbound⟩ :=
    pureL1H_energyTime_trace_sup_bound T a b hab (u - w) (k - l)
      (hk.sub hl) hdiff
  refine ⟨h, hh, ?_, hbound⟩
  filter_upwards [hhae, Lp.coeFn_sub u w] with t ht hsub
  change h t = T.inclusion ((u - w) t) at ht
  simp only [hsub, Pi.sub_apply, map_sub] at ht
  exact ht

/-- Two weak paths driven by integrable Hilbert forcings are uniformly
stable in H with respect to initial data and the L¹ forcing difference. -/
theorem pureL1H_energyTime_trace_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k)
    (hw : HasMixedEnergyTimeDerivative T a b w
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) l) :
    ∃ h q : ℝ → H, ContinuousOn h (Icc a b) ∧
      ContinuousOn q (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (w t)) ∧
      ∀ t ∈ Icc a b,
        ‖h t - q t‖ ≤ ‖h a - q a‖ +
          ∫ τ in Ioo a b, ‖k τ - l τ‖ := by
  obtain ⟨h, hh, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab u k hk hu
  obtain ⟨q, hq, hqae, qinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab w l hl hw
  refine ⟨h, q, hh, hq, hhae, hqae, ?_⟩
  intro t ht
  have hki : IntervalIntegrable k volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      ((show IntegrableOn k (Ioo a b) volume from hk).mono_set
        (Ioo_subset_Ioo_right ht.2))
  have hli : IntervalIntegrable l volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      ((show IntegrableOn l (Ioo a b) volume from hl).mono_set
        (Ioo_subset_Ioo_right ht.2))
  have hmove : ‖(h t - q t) - (h a - q a)‖ ≤
      ∫ τ in a..t, ‖k τ - l τ‖ := by
    have hi : (h t - q t) - (h a - q a) =
        ∫ τ in a..t, (k τ - l τ) := by
      rw [intervalIntegral.integral_sub hki hli]
      have hht := hinc a ⟨le_refl a, hab.le⟩ t ht ht.1
      have hqt := qinc a ⟨le_refl a, hab.le⟩ t ht ht.1
      rw [← hht, ← hqt]
      abel
    rw [hi]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hwhole : IntervalIntegrable (fun τ => ‖k τ - l τ‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hk.sub hl).norm
  have hmono : (∫ τ in a..t, ‖k τ - l τ‖) ≤
      ∫ τ in a..b, ‖k τ - l τ‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun τ => norm_nonneg (k τ - l τ))) hwhole
  calc
    ‖h t - q t‖ ≤ ‖h a - q a‖ + ‖(h t - q t) - (h a - q a)‖ := by
      have hi := norm_add_le ((h t - q t) - (h a - q a)) (h a - q a)
      calc
        ‖h t - q t‖ = ‖((h t - q t) - (h a - q a)) + (h a - q a)‖ := by
          congr 1; abel
        _ ≤ ‖(h t - q t) - (h a - q a)‖ + ‖h a - q a‖ := hi
        _ = _ := by abel
    _ ≤ ‖h a - q a‖ + ∫ τ in a..t, ‖k τ - l τ‖ := by
      simpa only [add_comm] using add_le_add_right hmove ‖h a - q a‖
    _ ≤ ‖h a - q a‖ + ∫ τ in a..b, ‖k τ - l τ‖ := by
      simpa only [add_comm] using add_le_add_right hmono ‖h a - q a‖
    _ = ‖h a - q a‖ + ∫ τ in Ioo a b, ‖k τ - l τ‖ := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- When the Hilbert forcing also has L² time regularity, the mixed
derivative is a W derivative with the two forcings added in the dual. -/
theorem mixedEnergyTime_to_energyTime_of_L2 {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : MemLp k 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)),
      (G : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => g t + T.pivot (k t)) ∧
      HasEnergyTimeDerivative T (Ioo a b) u G := by
  let hkp : MemLp (fun t => T.pivotCLM (k t)) 2
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    T.pivotCLM.comp_memLp' hk
  let K := hkp.toLp (fun t => T.pivotCLM (k t))
  let G := g + K
  have hG : (G : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => g t + T.pivot (k t)) := by
    filter_upwards [Lp.coeFn_add g K, hkp.coeFn_toLp] with t h₁ h₂
    simp only [G, h₁, Pi.add_apply]
    rw [h₂]
    rfl
  refine ⟨G, hG, ?_⟩
  intro η hη hηc hηs v
  rw [hw η hη hηc hηs v]
  exact integral_congr_ae (hG.mono fun t ht => by rw [ht]) |>.symm

/-- The mixed derivative has the full endpoint energy identity when its
Hilbert component is L²; the general L¹ case requires a separate trace proof. -/
theorem mixedEnergyTime_energy_identity_of_L2 {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : MemLp k 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ (G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (hG : HasEnergyTimeDerivative T (Ioo a b) u G),
      (G : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => g t + T.pivot (k t)) ∧
      ∀ r t, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
        (∫ s in r..t, G s (u s)) =
          (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, G), hG⟩ t‖ ^ 2 -
          (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, G), hG⟩ r‖ ^ 2 := by
  obtain ⟨G, hGae, hG⟩ :=
    mixedEnergyTime_to_energyTime_of_L2 T a b u g k hk hw
  exact ⟨G, hG, hGae, fun r t hr ht hrt =>
    energy_identity T a b hab u G hG r t hr ht hrt⟩

/-- An integrable Hilbert-valued forcing pairs with a uniformly bounded
Hilbert path. The bound uses the L¹ norm of the forcing. -/
theorem energy_l1H_pairing_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k h : α → H) (hk : Integrable k μ)
    (hh : AEStronglyMeasurable h μ) (M : ℝ)
    (hM : ∀ᵐ s ∂μ, ‖h s‖ ≤ M) :
    Integrable (fun s => ⟪k s, h s⟫_ℝ) μ ∧
      |∫ s, ⟪k s, h s⟫_ℝ ∂μ| ≤ M * ∫ s, ‖k s‖ ∂μ := by
  have hpMeas : AEStronglyMeasurable (fun s => ⟪k s, h s⟫_ℝ) μ :=
    hk.aestronglyMeasurable.inner hh
  have hpBound : ∀ᵐ s ∂μ, ‖⟪k s, h s⟫_ℝ‖ ≤ M * ‖k s‖ := by
    filter_upwards [hM] with s hs
    calc
      ‖⟪k s, h s⟫_ℝ‖ ≤ ‖k s‖ * ‖h s‖ := norm_inner_le_norm (k s) (h s)
      _ ≤ M * ‖k s‖ := by nlinarith [norm_nonneg (k s)]
  have hp : Integrable (fun s => ⟪k s, h s⟫_ℝ) μ :=
    (hk.norm.const_mul M).mono' hpMeas (by simpa [mul_comm] using hpBound)
  refine ⟨hp, ?_⟩
  calc
    |∫ s, ⟪k s, h s⟫_ℝ ∂μ| = ‖∫ s, ⟪k s, h s⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ‖⟪k s, h s⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, M * ‖k s‖ ∂μ :=
      integral_mono_ae hp.norm (hk.norm.const_mul M) hpBound
    _ = M * ∫ s, ‖k s‖ ∂μ := integral_const_mul M _

/-- The L¹H energy pairing is stable when the forcing converges in L¹
and the Hilbert path converges uniformly. Both terms retain their own norms. -/
theorem energy_l1H_pairing_stability_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k₁ k₂ h₁ h₂ : α → H)
    (hk₁ : Integrable k₁ μ) (hk₂ : Integrable k₂ μ)
    (hh₁ : AEStronglyMeasurable h₁ μ) (hh₂ : AEStronglyMeasurable h₂ μ)
    (M N : ℝ) (hM : ∀ᵐ s ∂μ, ‖h₁ s‖ ≤ M)
    (hN : ∀ᵐ s ∂μ, ‖h₁ s - h₂ s‖ ≤ N) :
    |(∫ s, ⟪k₁ s, h₁ s⟫_ℝ ∂μ) -
      ∫ s, ⟪k₂ s, h₂ s⟫_ℝ ∂μ| ≤
      M * ∫ s, ‖k₁ s - k₂ s‖ ∂μ +
        N * ∫ s, ‖k₂ s‖ ∂μ := by
  have hi₁ := (energy_l1H_pairing_bound μ k₁ h₁ hk₁ hh₁ M hM).1
  have hM₂ : ∀ᵐ s ∂μ, ‖h₂ s‖ ≤ M + N := by
    filter_upwards [hM, hN] with s hs hd
    have heq : h₂ s = h₁ s + (h₂ s - h₁ s) := by abel
    calc
      ‖h₂ s‖ = ‖h₁ s + (h₂ s - h₁ s)‖ := congrArg norm heq
      _ ≤ ‖h₁ s‖ + ‖h₂ s - h₁ s‖ := norm_add_le _ _
      _ ≤ M + N := by rw [norm_sub_rev]; linarith
  have hi₂ := (energy_l1H_pairing_bound μ k₂ h₂ hk₂ hh₂ (M + N) hM₂).1
  have hleft := (energy_l1H_pairing_bound μ (k₁ - k₂) h₁
    (hk₁.sub hk₂) hh₁ M hM).2
  have hright := (energy_l1H_pairing_bound μ k₂ (h₁ - h₂)
    hk₂ (hh₁.sub hh₂) N hN).2
  have hip : Integrable (fun s => ⟪k₁ s - k₂ s, h₁ s⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ (k₁ - k₂) h₁
      (hk₁.sub hk₂) hh₁ M hM).1
  have hiq : Integrable (fun s => ⟪k₂ s, h₁ s - h₂ s⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ k₂ (h₁ - h₂)
      hk₂ (hh₁.sub hh₂) N hN).1
  have heq : (∫ s, ⟪k₁ s, h₁ s⟫_ℝ ∂μ) -
      ∫ s, ⟪k₂ s, h₂ s⟫_ℝ ∂μ =
      (∫ s, ⟪k₁ s - k₂ s, h₁ s⟫_ℝ ∂μ) +
        ∫ s, ⟪k₂ s, h₁ s - h₂ s⟫_ℝ ∂μ := by
    rw [← integral_sub hi₁ hi₂, ← integral_add hip hiq]
    congr 1
    ext s
    simp [inner_sub_left, inner_sub_right]
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hleft hright)

/-- The Hilbert forcing term passes to the limit under L¹ convergence of
the forcing and uniform convergence of uniformly bounded Hilbert paths.
This is the limit step needed after time regularization. -/
theorem energy_l1H_pairing_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (k : ℕ → α → H) (k₀ : α → H)
    (h : ℕ → α → H) (h₀ : α → H)
    (hk : ∀ n, Integrable (k n) μ) (hk₀ : Integrable k₀ μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ)
    (hh₀ : AEStronglyMeasurable h₀ μ)
    (M : ℝ) (hM : ∀ n, ∀ᵐ s ∂μ, ‖h n s‖ ≤ M)
    (N : ℕ → ℝ) (hN : ∀ n, ∀ᵐ s ∂μ, ‖h n s - h₀ s‖ ≤ N n)
    (hkconv : Filter.Tendsto (fun n => ∫ s, ‖k n s - k₀ s‖ ∂μ)
      Filter.atTop (nhds 0))
    (hNconv : Filter.Tendsto N Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ s, ⟪k n s, h n s⟫_ℝ ∂μ)
      Filter.atTop (nhds (∫ s, ⟪k₀ s, h₀ s⟫_ℝ ∂μ)) := by
  let C := ∫ s, ‖k₀ s‖ ∂μ
  have hupper : Filter.Tendsto
      (fun n => M * ∫ s, ‖k n s - k₀ s‖ ∂μ + N n * C)
      Filter.atTop (nhds 0) := by
    convert (hkconv.const_mul M).add (hNconv.mul_const C) using 1; simp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdist : (fun n => dist (∫ s, ⟪k n s, h n s⟫_ℝ ∂μ)
      (∫ s, ⟪k₀ s, h₀ s⟫_ℝ ∂μ)) =
      (fun n => |(∫ s, ⟪k n s, h n s⟫_ℝ ∂μ) -
        ∫ s, ⟪k₀ s, h₀ s⟫_ℝ ∂μ|) := by
    funext n
    exact Real.dist_eq _ _
  rw [hdist]
  apply squeeze_zero
  · intro n
    exact abs_nonneg _
  · intro n
    exact energy_l1H_pairing_stability_bound μ (k n) k₀ (h n) h₀
      (hk n) hk₀ (hh n) hh₀ M (N n) (hM n) (hN n)
  · exact hupper

/-- A dual L² forcing and an H-valued L¹ forcing jointly pair with
their corresponding energy and uniformly bounded Hilbert paths. -/
theorem energy_l2Dual_l1H_pairing_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (k h : α → H) (hk : Integrable k μ)
    (hh : AEStronglyMeasurable h μ) (M : ℝ)
    (hM : ∀ᵐ s ∂μ, ‖h s‖ ≤ M) :
    Integrable (fun s => g s (u s) + ⟪k s, h s⟫_ℝ) μ ∧
      |∫ s, (g s (u s) + ⟪k s, h s⟫_ℝ) ∂μ| ≤
        ‖g‖ * ‖u‖ + M * ∫ s, ‖k s‖ ∂μ := by
  have hg := dualPair_integrable g u
  obtain ⟨hkh, hkhBound⟩ := energy_l1H_pairing_bound μ k h hk hh M hM
  refine ⟨hg.add hkh, ?_⟩
  rw [integral_add hg hkh]
  exact (abs_add_le _ _).trans
    (add_le_add (dualPair_integral_bound g u) hkhBound)

/-- The absolute mixed pairing has an L¹ bound. Unlike a bound on the
signed integral, this also controls its integral over every subinterval. -/
theorem energy_l2Dual_l1H_pairing_abs_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (k h : α → H) (hk : Integrable k μ)
    (hh : AEStronglyMeasurable h μ) (M : ℝ)
    (hM : ∀ᵐ s ∂μ, ‖h s‖ ≤ M) :
    Integrable (fun s => g s (u s) + ⟪k s, h s⟫_ℝ) μ ∧
      (∫ s, |g s (u s) + ⟪k s, h s⟫_ℝ| ∂μ) ≤
        ‖g‖ * ‖u‖ + M * ∫ s, ‖k s‖ ∂μ := by
  have hdu := dualPair_integrable g u
  have hkh := (energy_l1H_pairing_bound μ k h hk hh M hM).1
  have hsum : Integrable (fun s => g s (u s) + ⟪k s, h s⟫_ℝ) μ := by
    convert hdu.add hkh using 1
  have hsumNorm : Integrable (fun s => |g s (u s) + ⟪k s, h s⟫_ℝ|) μ := by
    simpa only [Real.norm_eq_abs] using hsum.norm
  have hduNorm : Integrable (fun s => |g s (u s)|) μ := by
    simpa only [Real.norm_eq_abs] using hdu.norm
  have hkhNorm : Integrable (fun s => |⟪k s, h s⟫_ℝ|) μ := by
    simpa only [Real.norm_eq_abs] using hkh.norm
  have hpoint : ∀ᵐ s ∂μ,
      |⟪k s, h s⟫_ℝ| ≤ M * ‖k s‖ := by
    filter_upwards [hM] with s hs
    calc
      |⟪k s, h s⟫_ℝ| = ‖⟪k s, h s⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖k s‖ * ‖h s‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖k s‖ := by nlinarith [norm_nonneg (k s)]
  have hkhAbs : (∫ s, |⟪k s, h s⟫_ℝ| ∂μ) ≤
      M * ∫ s, ‖k s‖ ∂μ := by
    calc
      (∫ s, |⟪k s, h s⟫_ℝ| ∂μ) ≤
          ∫ s, M * ‖k s‖ ∂μ :=
        integral_mono_ae hkhNorm
          (hk.norm.const_mul M) hpoint
      _ = M * ∫ s, ‖k s‖ ∂μ := integral_const_mul M _
  refine ⟨hsum, ?_⟩
  calc
    (∫ s, |g s (u s) + ⟪k s, h s⟫_ℝ| ∂μ) ≤
        ∫ s, (|g s (u s)| + |⟪k s, h s⟫_ℝ|) ∂μ :=
      integral_mono_ae hsumNorm (by convert hduNorm.add hkhNorm using 1)
        (Filter.Eventually.of_forall fun s => abs_add_le _ _)
    _ = (∫ s, |g s (u s)| ∂μ) +
        ∫ s, |⟪k s, h s⟫_ℝ| ∂μ :=
      integral_add hduNorm hkhNorm
    _ ≤ ‖g‖ * ‖u‖ + M * ∫ s, ‖k s‖ ∂μ :=
      add_le_add (dualPair_integral_abs_bound g u) hkhAbs

/-- The L² plus L¹ estimate controls a mixed pairing on any closed
subinterval of the original time interval. -/
theorem energy_l2Dual_l1H_pairing_subinterval_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b r t : ℝ) (hab : a < b) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k h : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hh : AEStronglyMeasurable h ((volume : Measure ℝ).restrict (Ioo a b)))
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M) :
    |∫ s in r..t, (g s (u s) + ⟪k s, h s⟫_ℝ)| ≤
      ‖g‖ * ‖u‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let f : ℝ → ℝ := fun s => g s (u s) + ⟪k s, h s⟫_ℝ
  obtain ⟨hf₀, hb⟩ := energy_l2Dual_l1H_pairing_abs_bound
    ((volume : Measure ℝ).restrict (Ioo a b)) g u k h hk hh M hM
  have hf : Integrable f ((volume : Measure ℝ).restrict (Ioo a b)) := by
    convert hf₀ using 1
  have hfnorm : Integrable (fun s => |f s|)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hnorm : IntervalIntegrable (fun s => |f s|) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    exact hfnorm
  calc
    |∫ s in r..t, f s| = ‖∫ s in r..t, f s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in r..t, ‖f s‖ := intervalIntegral.norm_integral_le_integral_norm hrt
    _ = ∫ s in r..t, |f s| := by simp only [Real.norm_eq_abs]
    _ ≤ ∫ s in a..b, |f s| :=
      intervalIntegral.integral_mono_interval har hrt htb
        (Filter.Eventually.of_forall fun s => abs_nonneg (f s)) hnorm
    _ = ∫ s in Ioo a b, |f s| := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    _ ≤ ‖g‖ * ‖u‖ + M * ∫ s in Ioo a b, ‖k s‖ := hb

/-- The full mixed-forcing pairing is stable under L² changes in the dual
forcing and energy path, and L¹ changes in the Hilbert forcing together with
uniform changes in the Hilbert path. -/
theorem energy_l2Dual_l1H_pairing_stability_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g₁ g₂ : Lp (V →L[ℝ] ℝ) 2 μ) (u₁ u₂ : Lp V 2 μ)
    (k₁ k₂ h₁ h₂ : α → H)
    (hk₁ : Integrable k₁ μ) (hk₂ : Integrable k₂ μ)
    (hh₁ : AEStronglyMeasurable h₁ μ) (hh₂ : AEStronglyMeasurable h₂ μ)
    (M N : ℝ) (hM : ∀ᵐ s ∂μ, ‖h₁ s‖ ≤ M)
    (hN : ∀ᵐ s ∂μ, ‖h₁ s - h₂ s‖ ≤ N) :
    |(∫ s, (g₁ s (u₁ s) + ⟪k₁ s, h₁ s⟫_ℝ) ∂μ) -
      ∫ s, (g₂ s (u₂ s) + ⟪k₂ s, h₂ s⟫_ℝ) ∂μ| ≤
      ‖g₁ - g₂‖ * ‖u₁‖ + ‖g₂‖ * ‖u₁ - u₂‖ +
        M * ∫ s, ‖k₁ s - k₂ s‖ ∂μ +
          N * ∫ s, ‖k₂ s‖ ∂μ := by
  have hp₁ := (energy_l2Dual_l1H_pairing_bound μ g₁ u₁ k₁ h₁ hk₁ hh₁ M hM).1
  have hM₂ : ∀ᵐ s ∂μ, ‖h₂ s‖ ≤ M + N := by
    filter_upwards [hM, hN] with s hs hd
    calc
      ‖h₂ s‖ = ‖h₁ s + (h₂ s - h₁ s)‖ := by congr 1; abel
      _ ≤ ‖h₁ s‖ + ‖h₁ s - h₂ s‖ := by
        simpa only [norm_sub_rev] using (norm_add_le (h₁ s) (h₂ s - h₁ s))
      _ ≤ M + N := add_le_add hs hd
  have hp₂ := (energy_l2Dual_l1H_pairing_bound μ g₂ u₂ k₂ h₂ hk₂ hh₂
    (M + N) hM₂).1
  have hd := dualPair_integral_difference_bound g₁ g₂ u₁ u₂
  have hh := energy_l1H_pairing_stability_bound μ k₁ k₂ h₁ h₂
    hk₁ hk₂ hh₁ hh₂ M N hM hN
  rw [integral_add (dualPair_integrable g₁ u₁)
    (energy_l1H_pairing_bound μ k₁ h₁ hk₁ hh₁ M hM).1,
    integral_add (dualPair_integrable g₂ u₂)
      (energy_l1H_pairing_bound μ k₂ h₂ hk₂ hh₂ (M + N) hM₂).1]
  have htriangle := abs_add_le
    ((∫ s, g₁ s (u₁ s) ∂μ) - ∫ s, g₂ s (u₂ s) ∂μ)
    ((∫ s, ⟪k₁ s, h₁ s⟫_ℝ ∂μ) - ∫ s, ⟪k₂ s, h₂ s⟫_ℝ ∂μ)
  convert htriangle.trans (add_le_add hd hh) using 1 <;> ring_nf

/-- For a smooth path, an a.e. decomposition of its pivot derivative into
an L² dual term and an L¹ Hilbert term gives the exact mixed energy balance. -/
theorem smooth_energy_l1H_identity {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (_hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s)) :
    (∫ s in Ioo a b, (g s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ)) =
      (1 / 2 : ℝ) * ‖T.inclusion (u b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u a)‖ ^ 2 := by
  let L := T.pivotCLM.comp T.inclusion
  let d : ℝ → V →L[ℝ] ℝ := fun s => L (deriv u s)
  have hd (s : ℝ) :
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (d s) s := by
    exact L.hasFDerivAt.comp_hasDerivAt s
      ((hu.differentiable (by simp) s).hasDerivAt)
  have hi := (smooth_energy_identity T u d hu hd a b).2
  have heq : (fun s => d s (u s)) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => g s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ) := by
    filter_upwards [hderiv, hU] with s hs hsU
    change L (deriv u s) = g s + T.pivot (k s) at hs
    simp only [d, hs, add_apply, hsU, T.pivot_apply]
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hi
  exact (integral_congr_ae heq).symm.trans hi

/-- The smooth mixed-forcing energy identity holds on every closed
subinterval, including both outer endpoints. -/
theorem smooth_energy_l1H_subinterval_identity {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (_hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (_hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (g s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ)) =
      (1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2 := by
  let L := T.pivotCLM.comp T.inclusion
  let d : ℝ → V →L[ℝ] ℝ := fun s => L (deriv u s)
  have hd (s : ℝ) :
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (d s) s := by
    exact L.hasFDerivAt.comp_hasDerivAt s
      ((hu.differentiable (by simp) s).hasDerivAt)
  have hi := (smooth_energy_identity T u d hu hd r t).2
  have hsub' : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have heq : (fun s => d s (u s)) =ᵐ[(volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => g s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ) := by
    have hderiv' := ae_restrict_of_ae_restrict_of_subset hsub' hderiv
    have hU' := ae_restrict_of_ae_restrict_of_subset hsub' hU
    filter_upwards [hderiv', hU'] with s hs hsU
    change L (deriv u s) = g s + T.pivot (k s) at hs
    simp only [d, hs, add_apply, hsU, T.pivot_apply]
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] at hi
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae heq).symm.trans hi

/-- The L² dual and L¹ Hilbert terms bound the energy change on each
closed subinterval of a smooth mixed-derivative path. -/
theorem smooth_energy_l1H_subinterval_drift_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s)) :
    ∃ M : ℝ, (∀ s ∈ Icc a b, ‖T.inclusion (u s)‖ ≤ M) ∧
      ∀ r t, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
        |(1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2| ≤
          ‖g‖ * ‖U‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn h (Icc a b) :=
    (T.inclusion.continuous.comp hu.continuous).continuousOn
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMb : ∀ s ∈ Icc a b, ‖h s‖ ≤ M := by
    intro s hs
    exact hM (h s) ⟨s, hs, rfl⟩
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hMb s (Ioo_subset_Icc_self hs))
  refine ⟨M, hMb, ?_⟩
  intro r t hr ht hrt
  have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
    a b r t hab hr.1 hrt ht.2 g U k h hk hh M hMa
  have hi := smooth_energy_l1H_subinterval_identity
    T a b hab u hu U g k hk hU hderiv r t hr ht hrt
  simpa only [← hi, h] using hpair

/-- A smooth mixed-derivative path has an absorbed uniform Hilbert bound.
The L¹ forcing enters quadratically, without being treated as L² dual forcing. -/
theorem smooth_energy_l1H_absorbed_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ^ 2 ≤
        2 * ‖T.inclusion (u a)‖ ^ 2 +
          4 * ‖g‖ * ‖U‖ +
          4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    ((T.inclusion.continuous.comp hu.continuous).continuousOn.mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hcmax (Ioo_subset_Icc_self hs))
  have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
    a b a c hab le_rfl hcI.1 hcI.2 g U k h hk hh ‖h c‖ hMa
  have hi := smooth_energy_l1H_subinterval_identity
    T a b hab u hu U g k hk hU hderiv a c
      ⟨le_refl a, hab.le⟩ hcI hcI.1
  have henergy : (1 / 2 : ℝ) * ‖h c‖ ^ 2 -
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 ≤
        ‖g‖ * ‖U‖ + ‖h c‖ * ∫ s in Ioo a b, ‖k s‖ := by
    rw [← hi]
    exact le_trans (le_abs_self _) hpair
  have hbound : ‖h c‖ ^ 2 ≤
      2 * ‖h a‖ ^ 2 + 4 * ‖g‖ * ‖U‖ +
        4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith [sq_nonneg (‖h c‖ -
      2 * ∫ s in Ioo a b, ‖k s‖)]
  intro t ht
  have htc := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htc)
      (add_nonneg (norm_nonneg (h c)) (norm_nonneg (h t)))]
  exact le_trans htc2 hbound

/-- The smooth mixed derivative changes Hilbert energy by at most its L²
dual pairing and the L¹ Hilbert forcing times the path's uniform H bound. -/
theorem smooth_energy_l1H_drift_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s)) :
    ∃ M : ℝ, (∀ s ∈ Icc a b, ‖T.inclusion (u s)‖ ≤ M) ∧
      |(1 / 2 : ℝ) * ‖T.inclusion (u b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u a)‖ ^ 2| ≤
        ‖g‖ * ‖U‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn h (Icc a b) :=
    (T.inclusion.continuous.comp hu.continuous).continuousOn
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMb : ∀ s ∈ Icc a b, ‖h s‖ ≤ M := by
    intro s hs
    exact hM (h s) ⟨s, hs, rfl⟩
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hMb s (Ioo_subset_Icc_self hs))
  have hpair := (energy_l2Dual_l1H_pairing_bound _ g U k h hk hh M hMa).2
  have hid := smooth_energy_l1H_identity T a b hab u hu U g k hk hU hderiv
  exact ⟨M, hMb, by simpa only [← hid, h] using hpair⟩

/-- The smooth mixed-forcing energy drift is stable under simultaneous
L² dual and L¹ Hilbert forcing perturbations. -/
theorem smooth_energy_l1H_difference_drift_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s)) :
    ∃ M : ℝ, (∀ s ∈ Icc a b,
      ‖T.inclusion (u s) - T.inclusion (w s)‖ ≤ M) ∧
      |(1 / 2 : ℝ) * ‖T.inclusion (u b) - T.inclusion (w b)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2| ≤
        ‖g - f‖ * ‖U - W‖ + M * ∫ s in Ioo a b, ‖k s - l s‖ := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  obtain ⟨M, hM, hb⟩ := smooth_energy_l1H_drift_bound T a b hab
    (fun s => u s - w s) (hu.sub hw) (U - W) (g - f) (k - l)
    (hk.sub hl) hUW hdiff
  refine ⟨M, ?_, ?_⟩
  · intro s hs
    simpa only [map_sub] using hM s hs
  · simpa only [map_sub, Pi.sub_apply] using hb

/-- The absorbed smooth estimate is stable under differences of both
the L² dual and L¹ Hilbert forcings. -/
theorem smooth_energy_l1H_absorbed_stability_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
        2 * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
          4 * ‖g - f‖ * ‖U - W‖ +
          4 * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  have hbound := smooth_energy_l1H_absorbed_sup_bound T a b hab
    (fun s => u s - w s) (hu.sub hw) (U - W) (g - f) (k - l)
    (hk.sub hl) hUW hdiff
  intro t ht
  simpa only [map_sub, Pi.sub_apply] using hbound t ht

/-- With only an L¹ Hilbert derivative, a smooth energy path moves by at
most the L¹ norm of that forcing. This is the pure-H part of the mixed
energy estimate and does not require L² regularity of `k`. -/
theorem smooth_energy_pure_l1H_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = T.pivot (k s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ≤ ‖T.inclusion (u a)‖ +
        ∫ s in Ioo a b, ‖k s‖ := by
  intro t ht
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have hd : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo a b →
      T.inclusion (deriv u s) = k s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hderiv] with s hs hsb
    apply T.pivot_injective
    simpa only [ContinuousLinearMap.comp_apply, T.pivotCLM_apply] using hs hsb
  have hdk : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo a t →
      ‖deriv (fun x => T.inclusion (u x)) s‖ ≤ ‖k s‖ := by
    filter_upwards [hd] with s hs hst
    have hderivU : deriv (fun x => T.inclusion (u x)) s =
        T.inclusion (deriv u s) := by
      exact ((T.inclusion.hasFDerivAt.comp_hasDerivAt s
        ((hu.differentiable (by simp) s).hasDerivAt)).deriv)
    rw [hderivU, hs ⟨hst.1, lt_of_lt_of_le hst.2 htb⟩]
  have hki : IntervalIntegrable (fun s => ‖k s‖) volume a t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).2
    have hkn : IntegrableOn (fun s => ‖k s‖) (Ioo a b) volume := hk.norm
    exact hkn.mono_set (Ioo_subset_Ioo_right htb)
  have hmove : ‖T.inclusion (u t) - T.inclusion (u a)‖ ≤
      ∫ s in a..t, ‖k s‖ :=
    norm_sub_le_integral_of_norm_deriv_le_of_le hat
      ((T.inclusion.continuous.comp hu.continuous).continuousOn)
      ((T.inclusion.differentiable.comp (hu.differentiable (by simp))).differentiableOn)
      hdk hki
  have hwhole : IntervalIntegrable (fun s => ‖k s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk.norm
  have hmono : (∫ s in a..t, ‖k s‖) ≤ ∫ s in a..b, ‖k s‖ :=
    intervalIntegral.integral_mono_interval le_rfl hat htb
      (Filter.Eventually.of_forall (fun s => norm_nonneg (k s))) hwhole
  calc
    ‖T.inclusion (u t)‖ ≤ ‖T.inclusion (u a)‖ +
        ‖T.inclusion (u t) - T.inclusion (u a)‖ := by
      have := norm_add_le (T.inclusion (u t) - T.inclusion (u a))
        (T.inclusion (u a))
      calc
        ‖T.inclusion (u t)‖ = ‖(T.inclusion (u t) - T.inclusion (u a)) +
            T.inclusion (u a)‖ := by congr 1; abel
        _ ≤ _ := this
        _ = _ := by abel
    _ ≤ ‖T.inclusion (u a)‖ + ∫ s in a..t, ‖k s‖ :=
      by simpa only [add_comm] using add_le_add_right hmove ‖T.inclusion (u a)‖
    _ ≤ ‖T.inclusion (u a)‖ + ∫ s in a..b, ‖k s‖ :=
      by simpa only [add_comm] using add_le_add_right hmono ‖T.inclusion (u a)‖
    _ = ‖T.inclusion (u a)‖ + ∫ s in Ioo a b, ‖k s‖ := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- Two smooth paths whose pivot derivatives have only L¹ Hilbert
forcings differ by at most their initial H distance and the L¹ distance
between the forcings. -/
theorem smooth_energy_pure_l1H_stability_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = T.pivot (l s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t) - T.inclusion (w t)‖ ≤
        ‖T.inclusion (u a) - T.inclusion (w a)‖ +
          ∫ s in Ioo a b, ‖k s - l s‖ := by
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw] with s hs ht
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    exact (T.pivotCLM.map_sub (k s) (l s)).symm
  have hbound := smooth_energy_pure_l1H_sup_bound T a b hab
    (fun s => u s - w s) (hu.sub hw) (k - l) (hk.sub hl) hdiff
  intro t ht
  simpa only [map_sub, Pi.sub_apply] using hbound t ht

/-- Bounded truncation of an integrable Hilbert forcing. -/
def l1HTruncation {H : Type*} [NormedAddCommGroup H]
    (k : ℝ → H) (n : ℕ) (t : ℝ) : H :=
  if ‖k t‖ ≤ (n : ℝ) then k t else 0

/-- An L¹ Hilbert forcing admits L² bounded truncations converging in L¹.
This is the approximation step for mixed time derivatives. -/
theorem l1HTruncation_L2_tendsto_L1 {H : Type*} [NormedAddCommGroup H]
    (a b : ℝ) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    (∀ n : ℕ, MemLp (l1HTruncation k n) 2
      ((volume : Measure ℝ).restrict (Ioo a b))) ∧
    Filter.Tendsto
      (fun n : ℕ => ∫ t in Ioo a b, ‖l1HTruncation k n t - k t‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hm : AEStronglyMeasurable (fun t => ‖k t‖) μ :=
    hk.aestronglyMeasurable.norm
  have htr (n : ℕ) : AEStronglyMeasurable (l1HTruncation k n) μ := by
    change AEStronglyMeasurable
      ({t | ‖k t‖ ≤ (n : ℝ)}.indicator k) μ
    exact hk.aestronglyMeasurable.indicator₀
      (hm.nullMeasurableSet_le aestronglyMeasurable_const)
  constructor
  · intro n
    apply MemLp.of_bound (htr n) n
    filter_upwards [] with t
    by_cases ht : ‖k t‖ ≤ (n : ℝ)
    · simp [l1HTruncation, ht]
    · simp [l1HTruncation, ht]
  · change Filter.Tendsto
      (fun n : ℕ => ∫ t, ‖l1HTruncation k n t - k t‖ ∂μ)
      Filter.atTop (nhds (0 : ℝ))
    have hdc := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n t => ‖l1HTruncation k n t - k t‖)
      (f := fun _ => (0 : ℝ)) (fun t => ‖k t‖)
      (by intro n; exact ((htr n).sub hk.aestronglyMeasurable).norm)
      hk.norm (by
        intro n
        filter_upwards [] with t
        by_cases ht : ‖k t‖ ≤ (n : ℝ)
        · simp [l1HTruncation, ht]
        · simp [l1HTruncation, ht]) (by
        filter_upwards [] with t
        have he : ∀ᶠ n : ℕ in Filter.atTop, ‖k t‖ ≤ (n : ℝ) := by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖k t‖
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          exact hN.trans (by exact_mod_cast hn)
        apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (0 : ℝ)))
        filter_upwards [he] with n hn
        simp [l1HTruncation, hn])
    simpa only [integral_zero] using hdc

/-- The Hilbert primitives of the L² truncations converge with a bound
uniform over the whole closed time interval. -/
theorem l1HTruncation_primitive_uniform_bound {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (hab : a ≤ b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖dualPrimitive a (l1HTruncation k n) t - dualPrimitive a k t‖ ≤
      ∫ s in Ioo a b, ‖l1HTruncation k n s - k s‖ := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have htr : Integrable (l1HTruncation k n) μ :=
    memLp_one_iff_integrable.mp
      (((l1HTruncation_L2_tendsto_L1 a b k hk).1 n).mono_exponent (by norm_num))
  have hd : Integrable (fun s => l1HTruncation k n s - k s) μ := htr.sub hk
  have htrI : IntervalIntegrable (l1HTruncation k n) volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      ((show IntegrableOn (l1HTruncation k n) (Ioo a b) volume from htr).mono_set
        (by intro s hs; exact ⟨hs.1, hs.2.trans_le ht.2⟩))
  have hkI : IntervalIntegrable k volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
      ((show IntegrableOn k (Ioo a b) volume from hk).mono_set
        (by intro s hs; exact ⟨hs.1, hs.2.trans_le ht.2⟩))
  have hnorm : IntervalIntegrable (fun s => ‖l1HTruncation k n s - k s‖)
      volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hd.norm
  calc
    ‖dualPrimitive a (l1HTruncation k n) t - dualPrimitive a k t‖ =
        ‖∫ s in a..t, l1HTruncation k n s - k s‖ := by
          rw [intervalIntegral.integral_sub htrI hkI]
          rfl
    _ ≤ ∫ s in a..t, ‖l1HTruncation k n s - k s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in a..b, ‖l1HTruncation k n s - k s‖ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun s => norm_nonneg _) hnorm
    _ = ∫ s in Ioo a b, ‖l1HTruncation k n s - k s‖ := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The Hilbert primitives of the L² forcing truncations converge uniformly
on the closed time interval. -/
theorem l1HTruncation_primitive_uniform_convergence {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (hab : a ≤ b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ t ∈ Icc a b,
        ‖dualPrimitive a (l1HTruncation k n) t - dualPrimitive a k t‖ < ε := by
  intro ε hε
  have hconv := (l1HTruncation_L2_tendsto_L1 a b k hk).2
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ s in Ioo a b, ‖l1HTruncation k n s - k s‖) < ε :=
    hconv.eventually (Iio_mem_nhds hε)
  filter_upwards [hevent] with n hn t ht
  exact (l1HTruncation_primitive_uniform_bound a b hab k hk n t ht).trans_lt hn

/-- The Hilbert trace of a pure L¹ forcing obeys the energy norm bound on
each closed subinterval, with the forcing measured only on that subinterval. -/
theorem pureL1H_energyTime_trace_local_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        ‖h t‖ ≤ ‖h r‖ + ∫ τ in r..t, ‖k τ‖ := by
  obtain ⟨h, hh, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab u k hk hw
  refine ⟨h, hh, hhae, ?_⟩
  intro r hr t ht hrt
  have hmove : ‖h t - h r‖ ≤ ∫ τ in r..t, ‖k τ‖ := by
    rw [hinc r hr t ht hrt]
    exact intervalIntegral.norm_integral_le_integral_norm hrt
  calc
    ‖h t‖ = ‖(h t - h r) + h r‖ := by congr 1; abel
    _ ≤ ‖h t - h r‖ + ‖h r‖ := norm_add_le _ _
    _ ≤ ‖h r‖ + ∫ τ in r..t, ‖k τ‖ := by linarith

/-- If two mixed weak paths have the same dual forcing, their difference
has exact Hilbert increments and a local L¹ stability bound on every
closed subinterval. -/
theorem mixedEnergyTime_same_dual_local_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w g l) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t) - T.inclusion (w t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        h t - h r = ∫ τ in r..t, (k τ - l τ) ∧
        ‖h t‖ ≤ ‖h r‖ + ∫ τ in r..t, ‖k τ - l τ‖ := by
  have hdiff := HasMixedEnergyTimeDerivative.sub_same_dual
    T a b u w g k l hk hl hu hw
  obtain ⟨h, hh, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab (u - w) (k - l)
      (hk.sub hl) hdiff
  refine ⟨h, hh, ?_, ?_⟩
  · filter_upwards [hhae, Lp.coeFn_sub u w] with t ht hsub
    change h t = T.inclusion ((u - w) t) at ht
    simp only [hsub, Pi.sub_apply, map_sub] at ht
    exact ht
  · intro r hr t ht hrt
    have hmove : ‖h t - h r‖ ≤ ∫ τ in r..t, ‖k τ - l τ‖ := by
      rw [hinc r hr t ht hrt]
      exact intervalIntegral.norm_integral_le_integral_norm hrt
    refine ⟨hinc r hr t ht hrt, ?_⟩
    calc
      ‖h t‖ = ‖(h t - h r) + h r‖ := by congr 1; abel
      _ ≤ ‖h t - h r‖ + ‖h r‖ := norm_add_le _ _
      _ ≤ ‖h r‖ + ∫ τ in r..t, ‖k τ - l τ‖ := by linarith

/-- The continuous trace of a pure L¹ Hilbert derivative is absolutely
continuous, as follows from its exact increments and the Bochner primitive. -/
theorem pureL1H_energyTime_trace_absolutelyContinuous {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) k) :
    ∃ h : ℝ → H, AbsolutelyContinuousOnInterval h a b ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        h t - h r = ∫ τ in r..t, k τ := by
  obtain ⟨h, _, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab u k hk hw
  have hkI : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk
  have hprim : AbsolutelyContinuousOnInterval (dualPrimitive a k) a b :=
    dualPrimitive_absolutelyContinuousOnInterval a b k hkI
  have hshift : AbsolutelyContinuousOnInterval
      (fun t => h a + dualPrimitive a k t) a b := by
    unfold AbsolutelyContinuousOnInterval at hprim ⊢
    simpa only [dist_add_left] using hprim
  have heq : EqOn (fun t => h a + dualPrimitive a k t) h (Icc a b) := by
    intro t ht
    have hi := hinc a ⟨le_rfl, hab.le⟩ t ht ht.1
    change h t - h a = dualPrimitive a k t at hi
    change h a + dualPrimitive a k t = h t
    rw [← hi]
    abel
  exact ⟨h, hshift.congr (by simpa [uIcc_of_le hab.le] using heq),
    hhae, hinc⟩

/-- The energy balance of an actual smooth equation with both dual and
Hilbert forcing. The latter enters through its L¹ pairing. -/
theorem smooth_mixed_solution_energy_balance {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    (1 / 2 : ℝ) * ‖T.inclusion (u b)‖ ^ 2 +
      (∫ s in Ioo a b, E.form s (U s) (U s)) =
    (1 / 2 : ℝ) * ‖T.inclusion (u a)‖ ^ 2 +
      (∫ s in Ioo a b, (F s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let A := E.timeAction μ U
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn h (Icc a b) :=
    (T.inclusion.continuous.comp hu.continuous).continuousOn
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMb : ∀ s ∈ Icc a b, ‖h s‖ ≤ M := by
    intro s hs
    exact hM (h s) ⟨s, hs, rfl⟩
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hMb s (Ioo_subset_Icc_self hs))
  have hki : Integrable (fun s => ⟪k s, h s⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ k h hk hh M hMa).1
  have hgi : Integrable (fun s => g s (U s)) μ := dualPair_integrable g U
  have hAi : Integrable (fun s => A s (U s)) μ := dualPair_integrable A U
  have hFi : Integrable (fun s => F s (U s)) μ := dualPair_integrable F U
  have hform : (fun s => A s (U s)) =ᵐ[μ]
      (fun s => E.form s (U s) (U s)) := by
    filter_upwards [E.timeAction_apply_ae U] with s hs
    simpa only [A, MeasurableEnergyForm.formOperator] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs
  have heq : (fun s => g s (U s) + A s (U s)) =ᵐ[μ]
      (fun s => F s (U s)) := by
    have hs := Lp.coeFn_add g A
    rw [hsol] at hs
    filter_upwards [hs] with s hs
    simpa only [Pi.add_apply, add_apply] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs.symm
  have hbalance :
      (∫ s in Ioo a b, g s (U s)) +
        (∫ s in Ioo a b, E.form s (U s) (U s)) =
      ∫ s in Ioo a b, F s (U s) := by
    rw [← integral_congr_ae hform]
    rw [← integral_add hgi hAi]
    exact integral_congr_ae heq
  have hi := smooth_energy_l1H_identity T a b hab u hu U g k hk hU hderiv
  rw [integral_add hgi hki] at hi
  rw [integral_add hFi hki]
  linarith

/-- The form balance of a smooth mixed-forcing solution holds on every
closed subinterval of the equation's time interval. -/
theorem smooth_mixed_solution_subinterval_energy_balance {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 +
      (∫ s in r..t, E.form s (U s) (U s)) =
    (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2 +
      (∫ s in r..t, (F s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let A := E.timeAction μ U
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn h (Icc a b) :=
    (T.inclusion.continuous.comp hu.continuous).continuousOn
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  have hki : Integrable (fun s => ⟪k s, h s⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ k h hk hh M hMa).1
  have hgi := dualPair_integrable g U
  have hAi := dualPair_integrable A U
  have hFi := dualPair_integrable F U
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hform : (fun s => A s (U s)) =ᵐ[μ]
      (fun s => E.form s (U s) (U s)) := by
    filter_upwards [E.timeAction_apply_ae U] with s hs
    simpa only [A, MeasurableEnergyForm.formOperator] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs
  have heq : (fun s => g s (U s) + A s (U s)) =ᵐ[μ]
      (fun s => F s (U s)) := by
    have hs := Lp.coeFn_add g A
    rw [hsol] at hs
    filter_upwards [hs] with s hs
    simpa only [Pi.add_apply, add_apply] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs.symm
  have hgI : IntegrableOn (fun s => g s (U s)) (Ioo r t) :=
    (show IntegrableOn (fun s => g s (U s)) (Ioo a b) (volume : Measure ℝ)
      from hgi).mono_set hsub
  have hAI : IntegrableOn (fun s => A s (U s)) (Ioo r t) :=
    (show IntegrableOn (fun s => A s (U s)) (Ioo a b) (volume : Measure ℝ)
      from hAi).mono_set hsub
  have hkI : IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo r t) :=
    (show IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo a b)
      (volume : Measure ℝ) from hki).mono_set hsub
  have hsum : (∫ s in r..t, g s (U s)) +
      (∫ s in r..t, A s (U s)) = ∫ s in r..t, F s (U s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    rw [← integral_add hgI hAI]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub heq)
  have hformInt : (∫ s in r..t, A s (U s)) =
      ∫ s in r..t, E.form s (U s) (U s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hform)
  have henergy := smooth_energy_l1H_subinterval_identity
    T a b hab u hu U g k hk hU hderiv r t hr ht hrt
  have hsplit : (∫ s in r..t, g s (U s) + ⟪k s, h s⟫_ℝ) =
      (∫ s in r..t, g s (U s)) +
        (∫ s in r..t, ⟪k s, h s⟫_ℝ) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_add hgI hkI
  have hsplitF : (∫ s in r..t, F s (U s) + ⟪k s, h s⟫_ℝ) =
      (∫ s in r..t, F s (U s)) +
        (∫ s in r..t, ⟪k s, h s⟫_ℝ) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_add
      ((show IntegrableOn (fun s => F s (U s)) (Ioo a b)
        (volume : Measure ℝ) from hFi).mono_set hsub) hkI
  change (∫ s in r..t, g s (U s) + ⟪k s, h s⟫_ℝ) = _ at henergy
  rw [hsplit] at henergy
  rw [hsplitF]
  rw [hformInt] at hsum
  linarith

/-- The local energy inequality keeps the Gårding mass inside its time
integral, so it can be used on short subintervals before absorption. -/
theorem smooth_mixed_solution_local_garding_energy {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 +
      (∫ s in r..t, E.α * ‖U s‖ ^ 2 -
        E.ω * ‖T.inclusion (U s)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2 +
        (∫ s in r..t, (F s (U s) + ⟪k s, T.inclusion (u s)⟫_ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hV : Integrable (fun s => ‖U s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hH : Integrable (fun s => ‖T.inclusion (U s)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hleft : IntervalIntegrable
      (fun s => E.α * ‖U s‖ ^ 2 - E.ω * ‖T.inclusion (U s)‖ ^ 2)
      volume r t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
    have h := (hV.const_mul E.α).sub (hH.const_mul E.ω)
    exact (show IntegrableOn _ (Ioo a b) volume from h).mono_set hsub
  have hformGlobal : Integrable (fun s => E.form s (U s) (U s)) μ := by
    have hA := dualPair_integrable (E.timeAction μ U) U
    exact hA.congr (E.timeAction_apply_ae U |>.mono fun s hs => by
      simpa only [MeasurableEnergyForm.formOperator] using
        congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs)
  have hright : IntervalIntegrable (fun s => E.form s (U s) (U s))
      volume r t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
    exact (show IntegrableOn _ (Ioo a b) volume from hformGlobal).mono_set hsub
  have hgard : (∫ s in r..t, E.α * ‖U s‖ ^ 2 -
        E.ω * ‖T.inclusion (U s)‖ ^ 2) ≤
      ∫ s in r..t, E.form s (U s) (U s) :=
    intervalIntegral.integral_mono_on hrt hleft hright
      (fun s _ => E.garding s (U s))
  have hbal := smooth_mixed_solution_subinterval_energy_balance
    T E a b hab u hu U g F k hk hU hderiv hsol r t hr ht hrt
  linarith

/-- If the dual component of a mixed weak derivative is itself represented by
an integrable Hilbert forcing, the full mixed derivative has an H trace with
exact increments and a local L¹ bound. -/
theorem mixedEnergyTime_trace_of_pivot_forcing {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (q k : ℝ → H)
    (hq : Integrable q ((volume : Measure ℝ).restrict (Ioo a b)))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hg : (fun t => g t) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.pivot (q t)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        h t - h r = ∫ τ in r..t, (q τ + k τ) ∧
        ‖h t‖ ≤ ‖h r‖ + ∫ τ in r..t, ‖q τ + k τ‖ := by
  have hpure : HasMixedEnergyTimeDerivative T a b u
      (0 : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (q + k) := by
    intro η hη hηc hηI v
    rw [hw η hη hηc hηI v]
    apply integral_congr_ae
    filter_upwards [hg, Lp.coeFn_zero (V →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo a b))] with t hgt h0
    simp only [hgt, h0, Pi.zero_apply, zero_add, Pi.add_apply,
      ← T.pivotCLM_apply, map_add]
  obtain ⟨h, hh, hhae, hinc⟩ :=
    pureL1H_energyTime_trace_increment T a b hab u (q + k)
      (hq.add hk) hpure
  refine ⟨h, hh, hhae, ?_⟩
  intro r hr t ht hrt
  have hi := hinc r hr t ht hrt
  have hmove : ‖h t - h r‖ ≤ ∫ τ in r..t, ‖q τ + k τ‖ := by
    rw [hi]
    exact intervalIntegral.norm_integral_le_integral_norm hrt
  refine ⟨hi, ?_⟩
  calc
    ‖h t‖ = ‖(h t - h r) + h r‖ := by congr 1; abel
    _ ≤ ‖h t - h r‖ + ‖h r‖ := norm_add_le _ _
    _ ≤ ‖h r‖ + ∫ τ in r..t, ‖q τ + k τ‖ := by linarith

/-- The integrated Gårding inequality for a varying energy path.  This is
the coercive part needed when a mixed-forcing energy balance is used to
control the L² energy norm. -/
theorem mixedEnergyTime_integrated_garding {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (μ : Measure ℝ) (U : Lp V 2 μ) :
    E.α * ‖U‖ ^ 2 - E.ω *
        (∫ t, ‖T.inclusion (U t)‖ ^ 2 ∂μ) ≤
      E.integratedForm μ U U := by
  have hV : Integrable (fun t => ‖U t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hH : Integrable (fun t => ‖T.inclusion (U t)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hF : Integrable (fun t => E.form t (U t) (U t)) μ := by
    have hA := dualPair_integrable (E.timeAction μ U) U
    exact hA.congr (E.timeAction_apply_ae U |>.mono fun t ht => by
      simp only [ht, MeasurableEnergyForm.formOperator])
  have hle := integral_mono (hV.const_mul E.α |>.sub (hH.const_mul E.ω))
    hF (fun t => E.garding t (U t))
  change (∫ t, E.α * ‖U t‖ ^ 2 - E.ω *
      ‖T.inclusion (U t)‖ ^ 2 ∂μ) ≤
    (∫ t, E.form t (U t) (U t) ∂μ) at hle
  rw [integral_sub (hV.const_mul E.α) (hH.const_mul E.ω),
    integral_const_mul, integral_const_mul,
    ← E.integratedForm_apply, energyTrace_integral_sq_norm] at hle
  exact hle

/-- The L² energy norm in a smooth mixed-forcing equation is controlled by
the initial H energy, the L² dual source, and the L¹ Hilbert source. -/
theorem smooth_mixed_solution_L2V_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u t) = g t + T.pivot (k t))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖T.inclusion (u t)‖ ≤ M) :
    E.α * ‖U‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖T.inclusion (u a)‖ ^ 2 +
        ‖F‖ * ‖U‖ + M * (∫ t in Ioo a b, ‖k t‖) +
        E.ω * (∫ t in Ioo a b, ‖T.inclusion (U t)‖ ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let h : ℝ → H := fun t => T.inclusion (u t)
  have hh : AEStronglyMeasurable h μ :=
    ((T.inclusion.continuous.comp hu.continuous).continuousOn.mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ t ∂μ, ‖h t‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun t ht => hM t (Ioo_subset_Icc_self ht))
  have hp := energy_l1H_pairing_bound μ k h hk hh M hMa
  have hFi := dualPair_integrable F U
  have hbal := smooth_mixed_solution_energy_balance
    T E a b hab u hu U g F k hk hU hderiv hsol
  rw [integral_add hFi hp.1, ← E.integratedForm_apply] at hbal
  have hg := mixedEnergyTime_integrated_garding T E μ U
  have hFbound := dualPair_integral_bound F U
  have hFle : (∫ t in Ioo a b, F t (U t)) ≤ ‖F‖ * ‖U‖ :=
    (le_abs_self _).trans hFbound
  have hkle : (∫ t in Ioo a b, ⟪k t, h t⟫_ℝ) ≤
      M * (∫ t in Ioo a b, ‖k t‖) :=
    (le_abs_self _).trans hp.2
  dsimp [μ] at hg
  dsimp [h] at hbal hkle
  have hterm : 0 ≤ (1 / 2 : ℝ) * ‖T.inclusion (u b)‖ ^ 2 := by positivity
  linarith

/-- The L² energy estimate for the difference of two smooth mixed-forcing
solutions. Both the dual and Hilbert forcing may vary. -/
theorem smooth_mixed_solution_difference_L2V_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u t) = g t + T.pivot (k t))
    (hdw : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w t) = f t + T.pivot (l t))
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (M : ℝ) (hM : ∀ t ∈ Icc a b,
      ‖T.inclusion (u t) - T.inclusion (w t)‖ ≤ M) :
    E.α * ‖U - W‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
        ‖F - G‖ * ‖U - W‖ +
        M * (∫ t in Ioo a b, ‖k t - l t‖) +
        E.ω * (∫ t in Ioo a b,
          ‖T.inclusion ((U - W) t)‖ ^ 2) := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => u t - w t) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with t hsub hu' hw'
    simp only [hsub, Pi.sub_apply, hu', hw']
  have hdiff : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) t) =
        (g - f) t + T.pivot (k t - l t) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with t hdu' hdw' hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u t - deriv w t) t :=
      ((hu.differentiable (by simp) t).hasDerivAt).sub
        ((hw.differentiable (by simp) t).hasDerivAt)
    rw [hds.deriv, map_sub, hdu', hdw']
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  have hsol : (g - f) + E.timeAction
      ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) = F - G := by
    rw [map_sub]
    abel_nf at hsu hsw ⊢
    rw [← hsu, ← hsw]
    abel
  have hMd : ∀ t ∈ Icc a b,
      ‖T.inclusion (u t - w t)‖ ≤ M := by
    intro t ht
    simpa only [map_sub] using hM t ht
  simpa only [map_sub, Pi.sub_apply] using
    (smooth_mixed_solution_L2V_estimate T E a b hab
      (fun t => u t - w t) (hu.sub hw) (U - W) (g - f) (F - G)
      (k - l) (hk.sub hl) hUW hdiff hsol M hMd)

/-- An a priori uniform Hilbert bound turns the Gårding mass term in the
smooth mixed equation into an explicit interval-length contribution. -/
theorem smooth_mixed_solution_L2V_mass_controlled {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u t) = g t + T.pivot (k t))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖T.inclusion (u t)‖ ≤ M) :
    E.α * ‖U‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖T.inclusion (u a)‖ ^ 2 +
        ‖F‖ * ‖U‖ + M * (∫ t in Ioo a b, ‖k t‖) +
        E.ω * ((b - a) * M ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hInt : Integrable (fun t => ‖T.inclusion (U t)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_refl a, hab.le⟩)
  have hMass : (∫ t in Ioo a b, ‖T.inclusion (U t)‖ ^ 2) ≤
      (b - a) * M ^ 2 := by
    have hle : (∫ t, ‖T.inclusion (U t)‖ ^ 2 ∂μ) ≤
        ∫ _t, M ^ 2 ∂μ := by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with t htU ht
      rw [htU]
      nlinarith [hM t (Ioo_subset_Icc_self ht), norm_nonneg (T.inclusion (u t))]
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hle
  have hprev := smooth_mixed_solution_L2V_estimate
    T E a b hab u hu U g F k hk hU hderiv hsol M hM
  nlinarith [mul_nonneg E.ω_nonneg (sub_nonneg.mpr hMass)]

/-- The L²V distance of two smooth solutions with varying dual and Hilbert
forcing has no unabsorbed dual cross term. The supplied H bound controls the
Gårding mass contribution. -/
theorem smooth_mixed_solution_difference_L2V_absorbed {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u t) = g t + T.pivot (k t))
    (hdw : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w t) = f t + T.pivot (l t))
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (M : ℝ) (hM : ∀ t ∈ Icc a b,
      ‖T.inclusion (u t) - T.inclusion (w t)‖ ≤ M) :
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤
      E.α * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
        ‖F - G‖ ^ 2 +
        2 * E.α * M * (∫ t in Ioo a b, ‖k t - l t‖) +
        2 * E.α * E.ω * ((b - a) * M ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp (U - W))
  have hInt : Integrable (fun t => ‖T.inclusion ((U - W) t)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _)
    (hM a ⟨le_refl a, hab.le⟩)
  have hMass : (∫ t in Ioo a b, ‖T.inclusion ((U - W) t)‖ ^ 2) ≤
      (b - a) * M ^ 2 := by
    have hle : (∫ t, ‖T.inclusion ((U - W) t)‖ ^ 2 ∂μ) ≤
        ∫ _t, M ^ 2 ∂μ := by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards [Lp.coeFn_sub U W, hU, hW,
        ae_restrict_mem measurableSet_Ioo] with t htUW htU htW ht
      rw [htUW, Pi.sub_apply, htU, htW, map_sub]
      nlinarith [hM t (Ioo_subset_Icc_self ht),
        norm_nonneg (T.inclusion (u t) - T.inclusion (w t))]
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hle
  have hb := smooth_mixed_solution_difference_L2V_estimate T E a b hab
    u w hu hw U W g f F G k l hk hl hU hW hdu hdw hsu hsw M hM
  have hbase : E.α * ‖U - W‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
        ‖F - G‖ * ‖U - W‖ +
        M * (∫ t in Ioo a b, ‖k t - l t‖) +
        E.ω * ((b - a) * M ^ 2) := by
    nlinarith [mul_nonneg E.ω_nonneg (sub_nonneg.mpr hMass)]
  have hy := sq_nonneg (E.α * ‖U - W‖ - ‖F - G‖)
  have hscaled := mul_nonneg E.α_pos.le (sub_nonneg.mpr hbase)
  nlinarith

/-- For a coercive form, the smooth mixed equation controls its entire H path
by the initial H value, the L² dual source and the L¹ Hilbert source. -/
theorem smooth_mixed_solution_coercive_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (hω : E.ω = 0) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ^ 2 ≤
        2 * ‖T.inclusion (u a)‖ ^ 2 + 4 * ‖F‖ * ‖U‖ +
          4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    ((T.inclusion.continuous.comp hu.continuous).continuousOn.mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hcmax (Ioo_subset_Icc_self hs))
  have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
    a b a c hab le_rfl hcI.1 hcI.2 F U k h hk hh ‖h c‖ hMa
  have hform : 0 ≤ ∫ s in a..c, E.form s (U s) (U s) := by
    apply intervalIntegral.integral_nonneg hcI.1
    intro s hs
    have hg := E.garding s (U s)
    rw [hω] at hg
    nlinarith [mul_nonneg E.α_pos.le (sq_nonneg ‖U s‖)]
  have hbal := smooth_mixed_solution_subinterval_energy_balance
    T E a b hab u hu U g F k hk hU hderiv hsol a c
      ⟨le_refl a, hab.le⟩ hcI hcI.1
  have henergy : (1 / 2 : ℝ) * ‖h c‖ ^ 2 -
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 ≤
        ‖F‖ * ‖U‖ + ‖h c‖ * ∫ s in Ioo a b, ‖k s‖ := by
    change (1 / 2 : ℝ) * ‖h c‖ ^ 2 + _ =
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 + _ at hbal
    linarith [le_trans (le_abs_self _) hpair]
  have hbound : ‖h c‖ ^ 2 ≤
      2 * ‖h a‖ ^ 2 + 4 * ‖F‖ * ‖U‖ +
        4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith [sq_nonneg (‖h c‖ -
      2 * ∫ s in Ioo a b, ‖k s‖)]
  intro t ht
  have htc := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htc)
      (add_nonneg (norm_nonneg (h c)) (norm_nonneg (h t)))]
  exact le_trans htc2 hbound

/-- A smooth mixed-forcing equation with zero Gårding mass has joint H and
L²V bounds independent of any supplied H bound. -/
theorem smooth_mixed_solution_coercive_absorbed_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (hω : E.ω = 0) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    E.α ^ 2 * ‖U‖ ^ 2 ≤
        2 * E.α * ‖T.inclusion (u a)‖ ^ 2 + 4 * ‖F‖ ^ 2 +
          4 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 ∧
      ∀ t ∈ Icc a b,
        E.α * ‖T.inclusion (u t)‖ ^ 2 ≤
          4 * E.α * ‖T.inclusion (u a)‖ ^ 2 + 8 * ‖F‖ ^ 2 +
            8 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hsup := smooth_mixed_solution_coercive_sup_bound
    T E hω a b hab u hu U g F k hk hU hderiv hsol c hcI
  have hL2 := smooth_mixed_solution_L2V_estimate
    T E a b hab u hu U g F k hk hU hderiv hsol
      ‖h c‖ (fun t ht => hcmax ht)
  simp only [hω, zero_mul, add_zero] at hL2
  have hα := E.α_pos.le
  have hscaleSup := mul_nonneg hα (sub_nonneg.mpr hsup)
  have hscaleL2 := mul_nonneg hα (sub_nonneg.mpr hL2)
  have hyF := sq_nonneg (E.α * ‖U‖ - 2 * ‖F‖)
  have hyK := sq_nonneg (‖h c‖ - 2 * ∫ s in Ioo a b, ‖k s‖)
  have hUbound : E.α ^ 2 * ‖U‖ ^ 2 ≤
      2 * E.α * ‖h a‖ ^ 2 + 4 * ‖F‖ ^ 2 +
        4 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith
  refine ⟨hUbound, ?_⟩
  intro t ht
  have htc := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htc)
      (add_nonneg (norm_nonneg (h c)) (norm_nonneg (h t)))]
  have hscaled := mul_nonneg hα (sub_nonneg.mpr htc2)
  nlinarith

/-- Two smooth solutions of the same coercive form obey a joint stability
estimate under changes in both the L² dual source and the L¹ Hilbert source. -/
theorem smooth_mixed_solution_coercive_stability_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (hω : E.ω = 0) (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s))
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G) :
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤
        2 * E.α * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
          4 * ‖F - G‖ ^ 2 +
          4 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 ∧
      ∀ t ∈ Icc a b,
        E.α * ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
          4 * E.α * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
            8 * ‖F - G‖ ^ 2 +
            8 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  have hsol : (g - f) + E.timeAction
      ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) = F - G := by
    rw [map_sub]
    abel_nf at hsu hsw ⊢
    rw [← hsu, ← hsw]
    abel
  simpa only [map_sub, Pi.sub_apply] using
    (smooth_mixed_solution_coercive_absorbed_estimate T E hω a b hab
      (fun s => u s - w s) (hu.sub hw) (U - W) (g - f) (F - G)
      (k - l) (hk.sub hl) hUW hdiff hsol)

/-- On an interval whose Gårding mass is small, a smooth mixed equation
controls its H path from the initial value and the actual forcing. The bound
does not assume an H bound on the path. -/
theorem smooth_mixed_solution_short_garding_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b) (hshort : E.ω * (b - a) ≤ 1 / 8)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ^ 2 ≤
        2 * ‖T.inclusion (u a)‖ ^ 2 + 4 * ‖F‖ * ‖U‖ +
          8 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hInt : Integrable (fun s => ‖T.inclusion (U s)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hMassFull : (∫ s in a..b, ‖T.inclusion (U s)‖ ^ 2) ≤
      (b - a) * ‖h c‖ ^ 2 := by
    have hle : (∫ s, ‖T.inclusion (U s)‖ ^ 2 ∂μ) ≤
        ∫ _s, ‖h c‖ ^ 2 ∂μ := by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with s hsU hs
      rw [hsU]
      have hcs : ‖T.inclusion (u s)‖ ≤ ‖h c‖ :=
        hcmax (Ioo_subset_Icc_self hs)
      nlinarith [mul_nonneg (sub_nonneg.mpr hcs)
        (add_nonneg (norm_nonneg (h c)) (norm_nonneg (T.inclusion (u s))))]
    simpa only [μ, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hle
  have hHinterval : IntervalIntegrable
      (fun s => ‖T.inclusion (U s)‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hInt
  have hMassLocal : (∫ s in a..c, ‖T.inclusion (U s)‖ ^ 2) ≤
      (b - a) * ‖h c‖ ^ 2 := by
    exact (intervalIntegral.integral_mono_interval le_rfl hcI.1 hcI.2
      (Filter.Eventually.of_forall fun s => sq_nonneg _) hHinterval).trans hMassFull
  have hV : Integrable (fun s => ‖U s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hVinterval : IntervalIntegrable (fun s => E.α * ‖U s‖ ^ 2)
      volume a c := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hcI.1).2
    exact (show IntegrableOn _ (Ioo a b) volume from hV.const_mul E.α).mono_set (by
      intro s hs
      exact ⟨hs.1, lt_of_lt_of_le hs.2 hcI.2⟩)
  have hMassInterval : IntervalIntegrable
      (fun s => E.ω * ‖T.inclusion (U s)‖ ^ 2) volume a c := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hcI.1).2
    exact (show IntegrableOn _ (Ioo a b) volume from hInt.const_mul E.ω).mono_set (by
      intro s hs
      exact ⟨hs.1, lt_of_lt_of_le hs.2 hcI.2⟩)
  have hVnonneg : 0 ≤ ∫ s in a..c, E.α * ‖U s‖ ^ 2 := by
    apply intervalIntegral.integral_nonneg hcI.1
    intro s hs
    exact mul_nonneg E.α_pos.le (sq_nonneg _)
  have hh : AEStronglyMeasurable h μ :=
    ((T.inclusion.continuous.comp hu.continuous).continuousOn.mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hcmax (Ioo_subset_Icc_self hs))
  have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
    a b a c hab le_rfl hcI.1 hcI.2 F U k h hk hh ‖h c‖ hMa
  have hbal := smooth_mixed_solution_local_garding_energy
    T E a b hab u hu U g F k hk hU hderiv hsol a c
      ⟨le_refl a, hab.le⟩ hcI hcI.1
  rw [intervalIntegral.integral_sub hVinterval hMassInterval] at hbal
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbal
  rw [intervalIntegral.integral_const_mul] at hVnonneg
  have hωmass := mul_nonneg E.ω_nonneg (sub_nonneg.mpr hMassLocal)
  have hbase : (1 / 2 : ℝ) * ‖h c‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 + ‖F‖ * ‖U‖ +
        ‖h c‖ * (∫ s in Ioo a b, ‖k s‖) +
        E.ω * ((b - a) * ‖h c‖ ^ 2) := by
    dsimp [h] at hbal hpair ⊢
    linarith [le_trans (le_abs_self _) hpair]
  have hK : 0 ≤ ∫ s in Ioo a b, ‖k s‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hsmall := mul_nonneg (sub_nonneg.mpr hshort) (sq_nonneg ‖h c‖)
  have hbound : ‖h c‖ ^ 2 ≤
      2 * ‖h a‖ ^ 2 + 4 * ‖F‖ * ‖U‖ +
        8 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith [sq_nonneg (‖h c‖ - 4 * ∫ s in Ioo a b, ‖k s‖)]
  intro t ht
  have htc := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htc)
      (add_nonneg (norm_nonneg (h c)) (norm_nonneg (h t)))]
  exact le_trans htc2 hbound

/-- On a short interval, the Gårding mass is absorbed and both the H path
and L²V norm are controlled by the data of the actual smooth equation. -/
theorem smooth_mixed_solution_short_garding_absorbed_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b) (hshort : E.ω * (b - a) ≤ 1 / 8)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    E.α ^ 2 * ‖U‖ ^ 2 ≤
        2 * E.α * ‖T.inclusion (u a)‖ ^ 2 + 4 * ‖F‖ ^ 2 +
          8 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 ∧
      ∀ t ∈ Icc a b,
        E.α * ‖T.inclusion (u t)‖ ^ 2 ≤
          4 * E.α * ‖T.inclusion (u a)‖ ^ 2 + 8 * ‖F‖ ^ 2 +
            16 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hsup := smooth_mixed_solution_short_garding_sup_bound
    T E a b hab hshort u hu U g F k hk hU hderiv hsol c hcI
  have hL2 := smooth_mixed_solution_L2V_mass_controlled
    T E a b hab u hu U g F k hk hU hderiv hsol
      ‖h c‖ (fun t ht => hcmax ht)
  have hsmall := mul_nonneg (sub_nonneg.mpr hshort) (sq_nonneg ‖h c‖)
  have hKsq := sq_nonneg (‖h c‖ - 4 * ∫ s in Ioo a b, ‖k s‖)
  have hpre : E.α * ‖U‖ ^ 2 ≤
      ‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ +
        4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith
  have hα := E.α_pos.le
  have hscaled := mul_nonneg hα (sub_nonneg.mpr hpre)
  have hyF := sq_nonneg (E.α * ‖U‖ - 2 * ‖F‖)
  have hUbound : E.α ^ 2 * ‖U‖ ^ 2 ≤
      2 * E.α * ‖h a‖ ^ 2 + 4 * ‖F‖ ^ 2 +
        8 * E.α * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith
  refine ⟨hUbound, ?_⟩
  intro t ht
  have htc := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htc)
      (add_nonneg (norm_nonneg (h c)) (norm_nonneg (h t)))]
  have hscaledSup := mul_nonneg hα (sub_nonneg.mpr hsup)
  have hscaledC := mul_nonneg hα (sub_nonneg.mpr htc2)
  nlinarith

/-- On a short interval, two actual smooth equations for the same Gårding
form are stable under changes of both source terms. -/
theorem smooth_mixed_solution_short_garding_stability_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b) (hshort : E.ω * (b - a) ≤ 1 / 8)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s))
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G) :
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤
        2 * E.α * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
          4 * ‖F - G‖ ^ 2 +
          8 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 ∧
      ∀ t ∈ Icc a b,
        E.α * ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
          4 * E.α * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
            8 * ‖F - G‖ ^ 2 +
            16 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  have hsol : (g - f) + E.timeAction
      ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) = F - G := by
    rw [map_sub]
    abel_nf at hsu hsw ⊢
    rw [← hsu, ← hsw]
    abel
  simpa only [map_sub, Pi.sub_apply] using
    (smooth_mixed_solution_short_garding_absorbed_estimate T E a b hab hshort
      (fun s => u s - w s) (hu.sub hw) (U - W) (g - f) (F - G)
      (k - l) (hk.sub hl) hUW hdiff hsol)

/-- Subtraction preserves an actual mixed weak form equation, including its
distributional derivative and the two distinct forcing differences. -/
theorem mixedEnergyTime_solution_difference {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : HasMixedEnergyTimeDerivative T a b U g k)
    (hW : HasMixedEnergyTimeDerivative T a b W f l)
    (hsolU : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsolW : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G) :
    HasMixedEnergyTimeDerivative T a b (U - W) (g - f) (k - l) ∧
      (g - f) + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) =
        F - G := by
  refine ⟨HasMixedEnergyTimeDerivative.sub T a b U W g f k l hk hl hU hW, ?_⟩
  rw [map_sub]
  abel_nf at hsolU hsolW ⊢
  rw [← hsolU, ← hsolW]
  abel

/-- The forcing in the difference of two mixed weak form equations has
an L¹ energy pairing controlled by its L² dual and L¹ Hilbert gaps.
The H bound is the usual a.e. L∞ bound on the difference path. -/
theorem mixedEnergyTime_solution_difference_pairing_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : HasMixedEnergyTimeDerivative T a b U g k)
    (hW : HasMixedEnergyTimeDerivative T a b W f l)
    (hsolU : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsolW : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion ((U - W) s)‖ ≤ M) :
    HasMixedEnergyTimeDerivative T a b (U - W) (g - f) (k - l) ∧
      (g - f) + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) =
        F - G ∧
      Integrable (fun s => (F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      (∫ s in Ioo a b, |(F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ|) ≤
        ‖F - G‖ * ‖U - W‖ +
          M * ∫ s in Ioo a b, ‖k s - l s‖ := by
  obtain ⟨hderiv, hsol⟩ := mixedEnergyTime_solution_difference
    T E a b U W g f F G k l hk hl hU hW hsolU hsolW
  have hh : AEStronglyMeasurable
      (fun s => T.inclusion ((U - W) s))
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (T.inclusion.comp_memLp' (Lp.memLp (U - W))).aestronglyMeasurable
  obtain ⟨hi, hb⟩ := energy_l2Dual_l1H_pairing_abs_bound
    ((volume : Measure ℝ).restrict (Ioo a b)) (F - G) (U - W)
    (k - l) (fun s => T.inclusion ((U - W) s)) (hk.sub hl) hh M hM
  exact ⟨hderiv, hsol, hi, hb⟩

/-- The forcing difference of two actual mixed weak equations has a
uniform pairing bound on every closed time subinterval. This is the
localized estimate needed when an energy identity is tested between
arbitrary endpoint times. -/
theorem mixedEnergyTime_solution_difference_local_pairing_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : HasMixedEnergyTimeDerivative T a b U g k)
    (hW : HasMixedEnergyTimeDerivative T a b W f l)
    (hsolU : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsolW : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion ((U - W) s)‖ ≤ M)
    (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
    HasMixedEnergyTimeDerivative T a b (U - W) (g - f) (k - l) ∧
      (g - f) + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) =
        F - G ∧
      |∫ s in r..t, ((F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ)| ≤
        ‖F - G‖ * ‖U - W‖ +
          M * ∫ s in Ioo a b, ‖k s - l s‖ := by
  obtain ⟨hderiv, hsol⟩ := mixedEnergyTime_solution_difference
    T E a b U W g f F G k l hk hl hU hW hsolU hsolW
  have hh : AEStronglyMeasurable
      (fun s => T.inclusion ((U - W) s))
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (T.inclusion.comp_memLp' (Lp.memLp (U - W))).aestronglyMeasurable
  exact ⟨hderiv, hsol,
    energy_l2Dual_l1H_pairing_subinterval_bound a b r t hab har hrt htb
      (F - G) (U - W) (k - l)
      (fun s => T.inclusion ((U - W) s)) (hk.sub hl) hh M hM⟩

/-- When each dual source has an integrable Hilbert representative, the
difference of two mixed weak paths has a continuous H trace. Its increments
contain both source differences, even when the Hilbert sources are only L¹. -/
theorem mixedEnergyTime_pivot_forcing_difference_trace {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (q p k l : ℝ → H)
    (hq : Integrable q ((volume : Measure ℝ).restrict (Ioo a b)))
    (hp : Integrable p ((volume : Measure ℝ).restrict (Ioo a b)))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hg : (fun t => g t) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.pivot (q t)))
    (hf : (fun t => f t) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.pivot (p t)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w f l) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t) - T.inclusion (w t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        h t - h r = ∫ τ in r..t, ((q τ - p τ) + (k τ - l τ)) ∧
        ‖h t‖ ≤ ‖h r‖ +
          ∫ τ in r..t, ‖(q τ - p τ) + (k τ - l τ)‖ := by
  have hgf : (fun t => (g - f) t) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.pivot ((q - p) t)) := by
    filter_upwards [hg, hf, Lp.coeFn_sub g f] with t hgt hft hsub
    simp only [hsub, Pi.sub_apply, hgt, hft, ← T.pivotCLM_apply, map_sub]
  obtain ⟨h, hcont, hae, hinc⟩ := mixedEnergyTime_trace_of_pivot_forcing
    T a b hab (u - w) (g - f) (q - p) (k - l)
    (hq.sub hp) (hk.sub hl) hgf
    (HasMixedEnergyTimeDerivative.sub T a b u w g f k l hk hl hu hw)
  refine ⟨h, hcont, ?_, ?_⟩
  · filter_upwards [hae, Lp.coeFn_sub u w] with t ht hsub
    simpa only [hsub, Pi.sub_apply, map_sub] using ht
  · intro r hr t ht hrt
    simpa only [Pi.sub_apply] using hinc r hr t ht hrt

/-- When the dual part has a Hilbert representative, its contribution and
the L¹ Hilbert perturbation control the trace separately on every subinterval. -/
theorem mixedEnergyTime_pivot_forcing_split_trace_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (q k : ℝ → H)
    (hq : Integrable q ((volume : Measure ℝ).restrict (Ioo a b)))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hg : (fun t => g t) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.pivot (q t)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        ‖h t - h r‖ ≤
          (∫ s in r..t, ‖q s‖) + ∫ s in r..t, ‖k s‖ := by
  obtain ⟨h, hh, hhae, hinc⟩ :=
    mixedEnergyTime_trace_of_pivot_forcing T a b hab u g q k hq hk hg hw
  refine ⟨h, hh, hhae, ?_⟩
  intro r hr t ht hrt
  have hsubset : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hqi : IntervalIntegrable (fun s => ‖q s‖) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      ((show IntegrableOn (fun s => ‖q s‖) (Ioo a b) volume from hq.norm).mono_set hsubset)
  have hki : IntervalIntegrable (fun s => ‖k s‖) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      ((show IntegrableOn (fun s => ‖k s‖) (Ioo a b) volume from hk.norm).mono_set hsubset)
  have hsum : IntervalIntegrable (fun s => ‖q s‖ + ‖k s‖) volume r t :=
    hqi.add hki
  have hqki : IntervalIntegrable (fun s => ‖q s + k s‖) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
      ((show IntegrableOn (fun s => ‖q s + k s‖) (Ioo a b) volume from
        (hq.add hk).norm).mono_set hsubset)
  have hnorm : ‖h t - h r‖ ≤ ∫ s in r..t, ‖q s + k s‖ := by
    rw [(hinc r hr t ht hrt).1]
    exact intervalIntegral.norm_integral_le_integral_norm hrt
  calc
    ‖h t - h r‖ ≤ ∫ s in r..t, ‖q s + k s‖ := hnorm
    _ ≤ ∫ s in r..t, (‖q s‖ + ‖k s‖) :=
      intervalIntegral.integral_mono_on hrt hqki hsum
        (fun s _ => norm_add_le (q s) (k s))
    _ = (∫ s in r..t, ‖q s‖) + ∫ s in r..t, ‖k s‖ := by
      rw [intervalIntegral.integral_add hqi hki]

/-- Any continuous Hilbert representative of a mixed weak path has the
endpoint values prescribed by its dual primitive. In particular, the
L¹ Hilbert source contributes an actual pivot increment at every endpoint. -/
theorem mixedEnergyTime_candidate_trace_dual_increment {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hhu : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t))) :
    ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
      T.pivot (h t) - T.pivot (h r) =
        (∫ τ in r..t, (g τ : V →L[ℝ] ℝ)) +
          T.pivot (∫ τ in r..t, k τ) := by
  obtain ⟨F, hFac, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_increment_split T a b hab u g k hk hw
  have hEq : (fun t => T.pivot (h t))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F := by
    filter_upwards [hhu, hFae] with t ht hFt
    exact (congrArg T.pivot ht).trans hFt
  have hEqOn : EqOn (fun t => T.pivot (h t)) F (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hEq
    · exact T.pivotCLM.continuous.comp_continuousOn hh
    · simpa [uIcc_of_le hab.le] using hFac.continuousOn
  intro r hr t ht hrt
  have hrEq : T.pivot (h r) = F r := hEqOn hr
  have htEq : T.pivot (h t) = F t := hEqOn ht
  rw [hrEq, htEq]
  exact hFinc r hr t ht hrt

private theorem continuous_integral_gronwall
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    (a b C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc a b, f t ≤ C + K * ∫ s in a..t, f s) :
    ∀ t ∈ Icc a b, f t ≤ C * Real.exp (K * (t - a)) := by
  let P : ℝ → ℝ := fun t => C + K * ∫ s in a..t, f s
  have hd : ∀ t, HasDerivAt P (K * f t) t := by
    intro t
    exact ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul K).const_add C
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := P) (f' := fun t => K * f t) (δ := C) (K := K) (ε := 0) (a := a) (b := b)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [P, abs_of_nonneg hC])
    (by
      intro t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hf0 t)), add_zero]
      exact mul_le_mul_of_nonneg_left ((hbound t ⟨ht.1, ht.2.le⟩).trans
        (le_abs_self (P t))) hK)
  intro t ht
  exact (hbound t ht).trans ((le_abs_self (P t)).trans (by
    simpa only [Real.norm_eq_abs, gronwallBound_ε0] using hb t ht))

/-- The smooth mixed equation has an H bound on an arbitrary finite interval.
The L¹H term is absorbed after the Gårding mass is treated by Grönwall. -/
theorem smooth_mixed_solution_garding_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ^ 2 ≤
        2 * Real.exp (2 * E.ω * (b - a)) * ‖T.inclusion (u a)‖ ^ 2 +
        4 * Real.exp (2 * E.ω * (b - a)) * ‖F‖ * ‖U‖ +
        4 * Real.exp (2 * E.ω * (b - a)) ^ 2 *
          (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let h : ℝ → H := fun s => T.inclusion (u s)
  let K := ∫ s in Ioo a b, ‖k s‖
  let R := Real.exp (2 * E.ω * (b - a))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hK : 0 ≤ K := integral_nonneg (fun _ => norm_nonneg _)
  have hc : Continuous (fun s => ‖h s‖) :=
    (T.inclusion.continuous.comp hu.continuous).norm
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  have hh : AEStronglyMeasurable h μ :=
    (T.inclusion.continuous.comp hu.continuous).aestronglyMeasurable
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hcmax (Ioo_subset_Icc_self hs))
  have hV : Integrable (fun s => ‖U s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hH : Integrable (fun s => ‖T.inclusion (U s)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hpre : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤
      (‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K) +
        (2 * E.ω) * ∫ s in a..t, ‖h s‖ ^ 2 := by
    intro t ht
    have hsub : Ioo a t ⊆ Ioo a b := by
      intro s hs
      exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hVi : IntervalIntegrable (fun s => E.α * ‖U s‖ ^ 2) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((show IntegrableOn _ (Ioo a b) volume from hV.const_mul E.α).mono_set hsub)
    have hHi : IntervalIntegrable
        (fun s => E.ω * ‖T.inclusion (U s)‖ ^ 2) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((show IntegrableOn _ (Ioo a b) volume from hH.const_mul E.ω).mono_set hsub)
    have hMass : (∫ s in a..t, ‖T.inclusion (U s)‖ ^ 2) =
        ∫ s in a..t, ‖h s‖ ^ 2 := by
      simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset hsub hU).mono
        (fun s hs => by simp only [hs, h])
    have hpos : 0 ≤ ∫ s in a..t, E.α * ‖U s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ =>
        mul_nonneg E.α_pos.le (sq_nonneg _))
    have hbal := smooth_mixed_solution_local_garding_energy
      T E a b hab u hu U g F k hk hU hderiv hsol a t
        ⟨le_rfl, hab.le⟩ ht ht.1
    have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
      a b a t hab le_rfl ht.1 ht.2 F U k h hk hh ‖h c‖ hMa
    rw [intervalIntegral.integral_sub hVi hHi,
      intervalIntegral.integral_const_mul E.ω, hMass] at hbal
    change (1 / 2 : ℝ) * ‖h t‖ ^ 2 + _ ≤
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 + _ at hbal
    dsimp [K]
    linarith [le_trans (le_abs_self _) hpair]
  have hC : 0 ≤ ‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K := by positivity
  have hgr := continuous_integral_gronwall (fun s => ‖h s‖ ^ 2)
    (hc.pow 2) (fun _ => sq_nonneg _) a b _ (2 * E.ω) hC
    (mul_nonneg (by norm_num) E.ω_nonneg) hpre c hcI
  have hexp : Real.exp (2 * E.ω * (c - a)) ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcI.2 a)
      (mul_nonneg (by norm_num) E.ω_nonneg)
  have hmax : ‖h c‖ ^ 2 ≤
      R * (‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K) := by
    calc
      _ ≤ _ := hgr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hexp hC]
  have hbound : ‖h c‖ ^ 2 ≤
      2 * R * ‖h a‖ ^ 2 + 4 * R * ‖F‖ * ‖U‖ + 4 * R ^ 2 * K ^ 2 := by
    nlinarith [sq_nonneg (‖h c‖ - 2 * R * K)]
  intro t ht
  have htc : ‖h t‖ ≤ ‖h c‖ := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [norm_nonneg (h t), norm_nonneg (h c)]
  exact htc2.trans hbound

/-- On every finite interval, both energy norms of the smooth mixed equation
are bounded solely by initial data, the L² dual source, and the L¹H source. -/
theorem smooth_mixed_solution_garding_absorbed_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F) :
    let R := Real.exp (2 * E.ω * (b - a))
    let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
    let B := 2 * E.α * C * ‖T.inclusion (u a)‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 +
      2 * E.α * R * C * (∫ s in Ioo a b, ‖k s‖) ^ 2
    E.α ^ 2 * ‖U‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, E.α * ‖T.inclusion (u t)‖ ^ 2 ≤
        2 * E.α * R * ‖T.inclusion (u a)‖ ^ 2 + 2 * R * B +
          2 * R * ‖F‖ ^ 2 + 4 * E.α * R ^ 2 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  dsimp only
  let h : ℝ → H := fun s => T.inclusion (u s)
  let K := ∫ s in Ioo a b, ‖k s‖
  let R := Real.exp (2 * E.ω * (b - a))
  let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
  let B := 2 * E.α * C * ‖h a‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 + 2 * E.α * R * C * K ^ 2
  change E.α ^ 2 * ‖U‖ ^ 2 ≤ B ∧ ∀ t ∈ Icc a b,
    E.α * ‖h t‖ ^ 2 ≤ 2 * E.α * R * ‖h a‖ ^ 2 + 2 * R * B +
      2 * R * ‖F‖ ^ 2 + 4 * E.α * R ^ 2 * K ^ 2
  have hα := E.α_pos.le
  have hωL : 0 ≤ E.ω * (b - a) := mul_nonneg E.ω_nonneg (sub_nonneg.mpr hab.le)
  have hR1 : 1 ≤ R := Real.one_le_exp (by nlinarith)
  have hR : 0 ≤ R := le_trans (by norm_num) hR1
  have hC : 0 ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hωL hR]
  have hc : ContinuousOn (fun s => ‖h s‖) (Icc a b) :=
    ((T.inclusion.continuous.comp hu.continuous).norm).continuousOn
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hsup : ‖h c‖ ^ 2 ≤ 2 * R * ‖h a‖ ^ 2 +
      4 * R * ‖F‖ * ‖U‖ + 4 * R ^ 2 * K ^ 2 :=
    smooth_mixed_solution_garding_sup_bound T E a b hab u hu U g F k hk hU hderiv hsol c hcI
  have hL2 := smooth_mixed_solution_L2V_mass_controlled T E a b hab u hu U g F k
    hk hU hderiv hsol ‖h c‖ (fun t ht => hcmax ht)
  change E.α * ‖U‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖h a‖ ^ 2 +
    ‖F‖ * ‖U‖ + ‖h c‖ * K + E.ω * ((b - a) * ‖h c‖ ^ 2) at hL2
  have hscaled := mul_le_mul_of_nonneg_left hsup (by linarith : 0 ≤ (1 / 2 : ℝ) + E.ω * (b - a))
  have hpre : E.α * ‖U‖ ^ 2 ≤
      C * ‖h a‖ ^ 2 + C * ‖F‖ * ‖U‖ + R * C * K ^ 2 := by
    dsimp only [C]
    nlinarith [sq_nonneg (‖h c‖ - K),
      mul_nonneg (by nlinarith : 0 ≤ (1 / 2 : ℝ) + R + 2 * E.ω * (b - a) * R)
        (sq_nonneg ‖h a‖),
      mul_nonneg (by linarith : 0 ≤ R - (1 / 2 : ℝ)) (sq_nonneg K)]
  have hpreα := mul_le_mul_of_nonneg_left hpre hα
  have hUb : E.α ^ 2 * ‖U‖ ^ 2 ≤ B := by
    dsimp only [B]
    nlinarith [sq_nonneg (E.α * ‖U‖ - C * ‖F‖)]
  refine ⟨hUb, ?_⟩
  intro t ht
  have htSup := smooth_mixed_solution_garding_sup_bound
    T E a b hab u hu U g F k hk hU hderiv hsol t ht
  change ‖h t‖ ^ 2 ≤ 2 * R * ‖h a‖ ^ 2 + 4 * R * ‖F‖ * ‖U‖ +
    4 * R ^ 2 * K ^ 2 at htSup
  have htα := mul_le_mul_of_nonneg_left htSup hα
  have hYoung : 2 * E.α * ‖F‖ * ‖U‖ ≤ B + ‖F‖ ^ 2 := by
    nlinarith [sq_nonneg (E.α * ‖U‖ - ‖F‖)]
  have hYoungR := mul_le_mul_of_nonneg_left hYoung hR
  nlinarith

/-- Arbitrary-length stability for two actual smooth mixed equations, with
both forcing differences measured in their original L² dual and L¹H norms. -/
theorem smooth_mixed_solution_garding_stability_estimate {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s))
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G) :
    let R := Real.exp (2 * E.ω * (b - a))
    let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
    let B := 2 * E.α * C * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 +
      C ^ 2 * ‖F - G‖ ^ 2 + 2 * E.α * R * C * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, E.α * ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
        2 * E.α * R * ‖T.inclusion (u a) - T.inclusion (w a)‖ ^ 2 + 2 * R * B +
          2 * R * ‖F - G‖ ^ 2 +
          4 * E.α * R ^ 2 * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  have hsol : (g - f) + E.timeAction
      ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) = F - G := by
    rw [map_sub]
    abel_nf at hsu hsw ⊢
    rw [← hsu, ← hsw]
    abel
  simpa only [map_sub, Pi.sub_apply] using
    (smooth_mixed_solution_garding_absorbed_estimate T E a b hab
      (fun s => u s - w s) (hu.sub hw) (U - W) (g - f) (F - G)
      (k - l) (hk.sub hl) hUW hdiff hsol)


/-- The mixed graph norm controls every Hilbert value without prescribing an
endpoint value. An interval-average anchor avoids assuming the trace that the
smooth approximation argument is meant to construct. -/
theorem smooth_energy_l1H_graph_sup_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t)‖ ^ 2 ≤
        (2 * ‖T.inclusion‖ ^ 2 / (b - a) + 2) * ‖U‖ ^ 2 +
          2 * ‖g‖ ^ 2 + 4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  have huc : Continuous (fun s => ‖u s‖ ^ 2) := hu.continuous.norm.pow 2
  obtain ⟨c, hc, hmean⟩ := exists_eq_interval_average hab.ne huc.continuousOn
  have hc' : c ∈ Icc a b := Ioo_subset_Icc_self (by
    simpa [uIoo_of_le hab.le] using hc)
  have hUint : (∫ s in a..b, ‖u s‖ ^ 2) = ‖U‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ s in Ioo a b, ‖U s‖ ^ 2 :=
        integral_congr_ae (hU.mono fun s hs => by simp only [hs])
      _ = _ := energyTrace_integral_sq_norm U
  have hmean' : ‖u c‖ ^ 2 = ‖U‖ ^ 2 / (b - a) := by
    simpa only [interval_average_eq_div, hUint] using hmean
  have hanchor : ‖T.inclusion (u c)‖ ^ 2 ≤
      ‖T.inclusion‖ ^ 2 * (‖U‖ ^ 2 / (b - a)) := by
    rw [← hmean']
    nlinarith [T.inclusion.le_opNorm (u c), norm_nonneg (T.inclusion (u c)),
      mul_nonneg (norm_nonneg T.inclusion) (norm_nonneg (u c))]
  let h : ℝ → H := fun s => T.inclusion (u s)
  have hhc : Continuous h := T.inclusion.continuous.comp hu.continuous
  obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hhc.norm.continuousOn
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hhc.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ ‖h p‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hpmax (Ioo_subset_Icc_self hs))
  have henergy : (1 / 2 : ℝ) * ‖h p‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 ≤
      ‖g‖ * ‖U‖ + ‖h p‖ * ∫ s in Ioo a b, ‖k s‖ := by
    rcases le_total c p with hcp | hpc
    · have hi := smooth_energy_l1H_subinterval_identity T a b hab u hu U g k hk
        hU hderiv c p hc' hp hcp
      have hb := energy_l2Dual_l1H_pairing_subinterval_bound
        a b c p hab hc'.1 hcp hp.2 g U k h hk hh ‖h p‖ hM
      rw [hi] at hb
      exact (le_abs_self _).trans hb
    · have hi := smooth_energy_l1H_subinterval_identity T a b hab u hu U g k hk
        hU hderiv p c hp hc' hpc
      have hb := energy_l2Dual_l1H_pairing_subinterval_bound
        a b p c hab hp.1 hpc hc'.2 g U k h hk hh ‖h p‖ hM
      rw [hi] at hb
      dsimp [h] at *
      nlinarith [neg_le_abs ((1 / 2 : ℝ) * ‖T.inclusion (u c)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u p)‖ ^ 2)]
  have hpbound : ‖h p‖ ^ 2 ≤
      2 * ‖h c‖ ^ 2 + 4 * ‖g‖ * ‖U‖ +
        4 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
    nlinarith [sq_nonneg (‖h p‖ - 2 * ∫ s in Ioo a b, ‖k s‖)]
  intro t ht
  have htp : ‖h t‖ ^ 2 ≤ ‖h p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hpmax ht) 2
  have halgebra : 2 * (‖T.inclusion‖ ^ 2 * (‖U‖ ^ 2 / (b - a))) =
      (2 * ‖T.inclusion‖ ^ 2 / (b - a)) * ‖U‖ ^ 2 := by ring
  change ‖h t‖ ^ 2 ≤ _
  change ‖h c‖ ^ 2 ≤ _ at hanchor
  nlinarith [sq_nonneg (‖g‖ - ‖U‖)]

/-- Mixed graph differences control the uniform Hilbert distance, including
both endpoints, using L² dual and L¹ Hilbert differences separately. -/
theorem smooth_energy_l1H_graph_difference_bound {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hW : (W : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] w)
    (hdu : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u s) = g s + T.pivot (k s))
    (hdw : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv w s) = f s + T.pivot (l s)) :
    ∀ t ∈ Icc a b,
      ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
        (2 * ‖T.inclusion‖ ^ 2 / (b - a) + 2) * ‖U - W‖ ^ 2 +
          2 * ‖g - f‖ ^ 2 + 4 * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hUW : ((U - W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b))) : ℝ → V)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (fun s => u s - w s) := by
    filter_upwards [Lp.coeFn_sub U W, hU, hW] with s hs hsU hsW
    simp only [hs, Pi.sub_apply, hsU, hsW]
  have hdiff : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (fun x => u x - w x) s) =
        (g - f) s + T.pivot (k s - l s) := by
    filter_upwards [hdu, hdw, Lp.coeFn_sub g f] with s hs ht hgf
    have hds : HasDerivAt (fun x => u x - w x)
        (deriv u s - deriv w s) s :=
      ((hu.differentiable (by simp) s).hasDerivAt).sub
        ((hw.differentiable (by simp) s).hasDerivAt)
    rw [hds.deriv, map_sub, hs, ht]
    simp only [hgf, Pi.sub_apply, ← T.pivotCLM_apply, map_sub]
    abel
  simpa only [map_sub, Pi.sub_apply] using
    (smooth_energy_l1H_graph_sup_bound T a b hab (fun s => u s - w s)
      (hu.sub hw) (U - W) (g - f) (k - l) (hk.sub hl) hUW hdiff)

/-- Convergence of all three mixed graph components makes the smooth pivot
paths uniformly Cauchy on the closed interval. No convergence of initial
values or pre-existing continuous trace is assumed. -/
theorem mixedEnergyApprox_uniform_cauchy {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℕ → ℝ → V) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H)
    (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : ∀ n, (U n : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u n)
    (hd : ∀ n, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (u n) s) = g n s + T.pivot (k n s))
    (U₀ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k₀ : ℝ → H)
    (hk₀ : Integrable k₀ ((volume : Measure ℝ).restrict (Ioo a b)))
    (hUc : Filter.Tendsto U Filter.atTop (nhds U₀))
    (hgc : Filter.Tendsto g Filter.atTop (nhds g₀))
    (hkc : Filter.Tendsto (fun n => ∫ s in Ioo a b, ‖k n s - k₀ s‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      ∀ t ∈ Icc a b, ‖T.inclusion (u n t) - T.inclusion (u m t)‖ < ε := by
  let C : ℝ := 2 * ‖T.inclusion‖ ^ 2 / (b - a) + 2
  let K : ℕ → ℝ := fun n => ∫ s in Ioo a b, ‖k n s - k₀ s‖
  have hfst : Filter.Tendsto (Prod.fst : ℕ × ℕ → ℕ) Filter.atTop Filter.atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_fst
  have hsnd : Filter.Tendsto (Prod.snd : ℕ × ℕ → ℕ) Filter.atTop Filter.atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_snd
  have hUV : Filter.Tendsto (fun p : ℕ × ℕ => ‖U p.1 - U p.2‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using ((hUc.comp hfst).sub (hUc.comp hsnd)).norm
  have hgV : Filter.Tendsto (fun p : ℕ × ℕ => ‖g p.1 - g p.2‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using ((hgc.comp hfst).sub (hgc.comp hsnd)).norm
  have hKV : Filter.Tendsto (fun p : ℕ × ℕ => K p.1 + K p.2)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [K, Function.comp_apply, zero_add] using (hkc.comp hfst).add (hkc.comp hsnd)
  have hbound : Filter.Tendsto
      (fun p : ℕ × ℕ => C * ‖U p.1 - U p.2‖ ^ 2 +
        2 * ‖g p.1 - g p.2‖ ^ 2 + 4 * (K p.1 + K p.2) ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (((hUV.pow 2).const_mul C).add
      ((hgV.pow 2).const_mul 2)).add ((hKV.pow 2).const_mul 4)
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self.mp
    (hbound.eventually (eventually_lt_nhds (sq_pos_of_pos hε)))
  refine ⟨N, ?_⟩
  intro n m hn hm t ht
  have hKnm : (∫ s in Ioo a b, ‖k n s - k m s‖) ≤ K n + K m := by
    calc
      _ ≤ ∫ s in Ioo a b, (‖k n s - k₀ s‖ + ‖k m s - k₀ s‖) := by
        apply integral_mono ((hk n).sub (hk m)).norm
          (((hk n).sub hk₀).norm.add ((hk m).sub hk₀).norm)
        intro s
        calc
          ‖k n s - k m s‖ = ‖(k n s - k₀ s) - (k m s - k₀ s)‖ := by
            congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      _ = _ := integral_add ((hk n).sub hk₀).norm ((hk m).sub hk₀).norm
  have hKsq := pow_le_pow_left₀
    (integral_nonneg (fun s => norm_nonneg (k n s - k m s))) hKnm 2
  have hsup := smooth_energy_l1H_graph_difference_bound T a b hab
    (u n) (u m) (hu n) (hu m) (U n) (U m) (g n) (g m)
    (k n) (k m) (hk n) (hk m) (hU n) (hU m) (hd n) (hd m) t ht
  have hsmall := hN n m hn hm
  change _ < ε ^ 2 at hsmall
  dsimp only [C] at hsmall
  nlinarith [norm_nonneg (T.inclusion (u n t) - T.inclusion (u m t))]

/-- A convergent sequence of smooth mixed paths has a continuous Hilbert representative of its L²V
limit, with uniform convergence through both endpoints. -/
theorem mixedEnergyApprox_continuous_trace {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℕ → ℝ → V) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H)
    (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : ∀ n, (U n : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u n)
    (hd : ∀ n, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (u n) s) = g n s + T.pivot (k n s))
    (U₀ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k₀ : ℝ → H)
    (hk₀ : Integrable k₀ ((volume : Measure ℝ).restrict (Ioo a b)))
    (hUc : Filter.Tendsto U Filter.atTop (nhds U₀))
    (hgc : Filter.Tendsto g Filter.atTop (nhds g₀))
    (hkc : Filter.Tendsto (fun n => ∫ s in Ioo a b, ‖k n s - k₀ s‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (U₀ t)) ∧
      TendstoUniformlyOn (fun n t => T.inclusion (u n t)) h
        Filter.atTop (Icc a b) := by
  obtain ⟨h, hc, hlim⟩ := energyApprox_continuous_limit T a b u
    (fun n => (hu n).continuous)
    (mixedEnergyApprox_uniform_cauchy T a b hab u hu U g k hk hU hd
      U₀ g₀ k₀ hk₀ hUc hgc hkc)
  refine ⟨h, hc, ?_, hlim⟩
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hUc).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hU, ae_restrict_mem measurableSet_Ioo]
    with t ht htU htJ
  have hp := (hlim.tendsto_at (Ioo_subset_Icc_self htJ)).comp hns.tendsto_atTop
  have hp' := (T.inclusion.continuous.tendsto (U₀ t)).comp ht
  change Filter.Tendsto (fun n => T.inclusion (U (ns n) t))
    Filter.atTop (nhds (T.inclusion (U₀ t))) at hp'
  have heq : (fun n => T.inclusion (U (ns n) t)) =
      (fun n => T.inclusion (u (ns n) t)) := by
    funext n
    rw [htU (ns n)]
  rw [heq] at hp'
  exact tendsto_nhds_unique hp hp'


/-- Restricting a dual pairing to a measurable time set preserves strong
continuity in its two L² factors. -/
private theorem dualPair_setIntegral_tendsto
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (F : ℕ → Lp (V →L[ℝ] ℝ) 2 μ) (U : ℕ → Lp V 2 μ)
    (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (hF : Filter.Tendsto F Filter.atTop (nhds g))
    (hU : Filter.Tendsto U Filter.atTop (nhds u)) :
    Filter.Tendsto (fun n => ∫ x in S, F n x (U n x) ∂μ) Filter.atTop
      (nhds (∫ x in S, g x (u x) ∂μ)) := by
  have hbound (n : ℕ) :
      |(∫ x in S, F n x (U n x) ∂μ) - ∫ x in S, g x (u x) ∂μ| ≤
        ‖F n - g‖ * ‖U n‖ + ‖g‖ * ‖U n - u‖ := by
    have hp : (fun x => F n x (U n x) - g x (u x)) =ᵐ[μ]
        (fun x => (F n - g) x (U n x) + g x ((U n - u) x)) := by
      filter_upwards [Lp.coeFn_sub (F n) g, Lp.coeFn_sub (U n) u] with x hfg huu
      rw [hfg, huu]
      simp [sub_apply]
    have hnorm (f : α → ℝ) (hf : Integrable f μ) :
        |∫ x in S, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
      calc
        _ ≤ ∫ x in S, |f x| ∂μ := abs_integral_le_integral_abs
        _ ≤ _ := integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) hf.abs
    rw [← integral_sub (dualPair_integrable (F n) (U n)).restrict
      (dualPair_integrable g u).restrict,
      integral_congr_ae (ae_restrict_of_ae hp),
      integral_add (dualPair_integrable (F n - g) (U n)).restrict
        (dualPair_integrable g (U n - u)).restrict]
    exact (abs_add_le _ _).trans (add_le_add
      ((hnorm _ (dualPair_integrable (F n - g) (U n))).trans
        (dualPair_integral_abs_bound (F n - g) (U n)))
      ((hnorm _ (dualPair_integrable g (U n - u))).trans
        (dualPair_integral_abs_bound g (U n - u))))
  have hF0 : Filter.Tendsto (fun n => ‖F n - g‖) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (hF.sub_const g).norm
  have hU0 : Filter.Tendsto (fun n => ‖U n - u‖) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (hU.sub_const u).norm
  have hc : Filter.Tendsto
      (fun n => ‖F n - g‖ * ‖U n‖ + ‖g‖ * ‖U n - u‖)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (hF0.mul hU.norm).add (hU0.const_mul ‖g‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using
    squeeze_zero (fun n => abs_nonneg _) hbound hc

/-- L¹ forcing convergence and an eventually bounded pointwise H limit
suffice for convergence of the forcing pairing, on any measurable time set. -/
private theorem l1H_setIntegral_pairing_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (k : ℕ → α → H) (k₀ : α → H) (h : ℕ → α → H) (h₀ : α → H)
    (hk : ∀ n, Integrable (k n) μ) (hk₀ : Integrable k₀ μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ᶠ n in Filter.atTop, ∀ᵐ x ∂μ, ‖h n x‖ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => h n x) Filter.atTop (nhds (h₀ x)))
    (hkc : Filter.Tendsto (fun n => ∫ x, ‖k n x - k₀ x‖ ∂μ)
      Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun n => ∫ x in S, ⟪k n x, h n x⟫_ℝ ∂μ) Filter.atTop
      (nhds (∫ x in S, ⟪k₀ x, h₀ x⟫_ℝ ∂μ)) := by
  have hfixed : Filter.Tendsto (fun n => ∫ x in S, ⟪k₀ x, h n x⟫_ℝ ∂μ)
      Filter.atTop (nhds (∫ x in S, ⟪k₀ x, h₀ x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖k₀ x‖)
    · exact Filter.Eventually.of_forall fun n =>
        (hk₀.aestronglyMeasurable.inner (hh n)).restrict
    · filter_upwards [hM] with n hn
      filter_upwards [ae_restrict_of_ae hn] with x hx
      exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (k₀ x)])
    · exact (hk₀.norm.const_mul M).restrict
    · filter_upwards [ae_restrict_of_ae hlim] with x hx
      exact tendsto_const_nhds.inner hx
  have herr : Filter.Tendsto
      (fun n => ∫ x in S, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ)
      Filter.atTop (nhds (0 : ℝ)) := by
    have hsmall : Filter.Tendsto
        (fun n => |∫ x in S, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ|)
        Filter.atTop (nhds (0 : ℝ)) := by
      apply squeeze_zero' (Filter.Eventually.of_forall fun n => abs_nonneg _)
        (g := fun n => M * ∫ x, ‖k n x - k₀ x‖ ∂μ)
      · filter_upwards [hM] with n hn
        have hp := energy_l1H_pairing_bound (μ.restrict S) (k n - k₀) (h n)
          ((hk n).sub hk₀).restrict (hh n).restrict M (ae_restrict_of_ae hn)
        exact hp.2.trans (mul_le_mul_of_nonneg_left
          (integral_mono_measure Measure.restrict_le_self
            (Filter.Eventually.of_forall fun x => norm_nonneg (k n x - k₀ x))
            ((hk n).sub hk₀).norm) hM0)
      · simpa using hkc.const_mul M
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.norm_eq_abs] using hsmall
  have heq : (fun n => ∫ x in S, ⟪k n x, h n x⟫_ℝ ∂μ) =ᶠ[Filter.atTop]
      (fun n => (∫ x in S, ⟪k n x - k₀ x, h n x⟫_ℝ ∂μ) +
        ∫ x in S, ⟪k₀ x, h n x⟫_ℝ ∂μ) := by
    filter_upwards [hM] with n hn
    have hi := (energy_l1H_pairing_bound μ (k n - k₀) (h n)
      ((hk n).sub hk₀) (hh n) M hn).1
    have hj := (energy_l1H_pairing_bound μ k₀ (h n) hk₀ (hh n) M hn).1
    change Integrable (fun x => ⟪k n x - k₀ x, h n x⟫_ℝ) μ at hi
    rw [← integral_add (hi.restrict (s := S)) (hj.restrict (s := S))]
    congr 1
    ext x
    simp [inner_sub_left]
  have hc := herr.add hfixed
  simp only [zero_add] at hc
  exact hc.congr' heq.symm

/-- A convergent smooth mixed graph yields a continuous H representative and
the mixed energy identity on every closed subinterval. No endpoint values or
energy identity for the limit are assumed. -/
theorem mixedEnergyApprox_energy_identity {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : ℕ → ℝ → V) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H)
    (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : ∀ n, (U n : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u n)
    (hd : ∀ n, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv (u n) s) = g n s + T.pivot (k n s))
    (U₀ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k₀ : ℝ → H)
    (hk₀ : Integrable k₀ ((volume : Measure ℝ).restrict (Ioo a b)))
    (hUc : Filter.Tendsto U Filter.atTop (nhds U₀))
    (hgc : Filter.Tendsto g Filter.atTop (nhds g₀))
    (hkc : Filter.Tendsto (fun n => ∫ s in Ioo a b, ‖k n s - k₀ s‖)
      Filter.atTop (nhds (0 : ℝ))) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (U₀ t)) ∧
      TendstoUniformlyOn (fun n t => T.inclusion (u n t)) h
        Filter.atTop (Icc a b) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        (∫ s in r..t, (g₀ s (U₀ s) + ⟪k₀ s, h s⟫_ℝ)) =
          (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h r‖ ^ 2 := by
  obtain ⟨h, hc, hae, hlim⟩ := mixedEnergyApprox_continuous_trace T a b hab
    u hu U g k hk hU hd U₀ g₀ k₀ hk₀ hUc hgc hkc
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMb (s : ℝ) (hs : s ∈ Icc a b) : ‖h s‖ ≤ M := hM _ ⟨s, hs, rfl⟩
  have hevent : ∀ᶠ n in Filter.atTop, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u n s)‖ ≤ max M 0 + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := Ioo_subset_Icc_self hs
    have hd' := hn s hs'
    rw [dist_eq_norm] at hd'
    have htri : ‖T.inclusion (u n s)‖ ≤ ‖h s‖ + ‖h s - T.inclusion (u n s)‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (h s) (h s - T.inclusion (u n s))
    linarith [hMb s hs', le_max_left M 0]
  have hm (n : ℕ) : AEStronglyMeasurable (fun s => T.inclusion (u n s))
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (T.inclusion.continuous.comp (hu n).continuous).aestronglyMeasurable
  refine ⟨h, hc, hae, hlim, ?_⟩
  intro r hr t ht hrt
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hμ : μ.restrict (Ioo r t) = (volume : Measure ℝ).restrict (Ioo r t) := by
    change ((volume : Measure ℝ).restrict (Ioo a b)).restrict (Ioo r t) = _
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  have hdual := dualPair_setIntegral_tendsto μ (Ioo r t) g U g₀ U₀ hgc hUc
  have hhilbert := l1H_setIntegral_pairing_tendsto μ (Ioo r t) k k₀
    (fun n s => T.inclusion (u n s)) h hk hk₀ hm (max M 0 + 1)
    (by positivity) hevent
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      hlim.tendsto_at (Ioo_subset_Icc_self hs)) hkc
  rw [hμ] at hdual hhilbert
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hi₀ := (energy_l1H_pairing_bound μ k₀ h hk₀ hh M
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      hMb s (Ioo_subset_Icc_self hs))).1
  have hi₀' : IntegrableOn (fun s => ⟪k₀ s, h s⟫_ℝ) (Ioo r t) :=
    IntegrableOn.mono_set (t := Ioo a b) hi₀ hsub
  have hpair : Filter.Tendsto
      (fun n => ∫ s in r..t, (g n s (U n s) + ⟪k n s, T.inclusion (u n s)⟫_ℝ))
      Filter.atTop (nhds (∫ s in r..t, (g₀ s (U₀ s) + ⟪k₀ s, h s⟫_ℝ))) := by
    simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    rw [integral_add (IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable g₀ U₀) hsub) hi₀']
    apply (hdual.add hhilbert).congr'
    filter_upwards [hevent] with n hn
    have hi := (energy_l1H_pairing_bound μ (k n) (fun s => T.inclusion (u n s))
      (hk n) (hm n) (max M 0 + 1) hn).1
    exact (integral_add (IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable (g n) (U n))
      hsub)
      (IntegrableOn.mono_set (t := Ioo a b) hi hsub)).symm
  have hend := (((hlim.tendsto_at ht).norm.pow 2).const_mul (1 / 2 : ℝ)).sub
    (((hlim.tendsto_at hr).norm.pow 2).const_mul (1 / 2 : ℝ))
  have hid (n : ℕ) := smooth_energy_l1H_subinterval_identity T a b hab
    (u n) (hu n) (U n) (g n) (k n) (hk n) (hU n) (hd n) r t hr ht hrt
  exact tendsto_nhds_unique hpair (hend.congr fun n => (hid n).symm)

/-- An integrable split forcing with its actual dual primitive satisfies the
mixed distributional equation. This is a converse for the weak derivative,
without any H trace or energy identity as a hypothesis. -/
theorem mixedEnergyTime_of_dual_representative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (F : ℝ → V →L[ℝ] ℝ)
    (hF : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      F t - F s = ∫ τ in s..t, (g τ + T.pivot (k τ))) :
    HasMixedEnergyTimeDerivative T a b u g k := by
  let : CompleteSpace V := T.completeV
  let q : ℝ → V →L[ℝ] ℝ := fun t => g t + T.pivot (k t)
  have hq : IntegrableOn q (Ioo a b) :=
    (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))).add
      (T.pivotCLM.integrable_comp hk)
  have hg : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hq
  have hpoint : ∀ t ∈ Icc a b, F t = F a + dualPrimitive a q t := by
    intro t ht
    have hi := hinc a ⟨le_rfl, hab⟩ t ht
    simpa [dualPrimitive, add_comm] using (sub_eq_iff_eq_add.mp hi)
  intro η hη hηc hηI v
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro ha
    exact (hηI ha).1.ne rfl)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hb
    exact (hηI hb).2.ne rfl)
  have hp := dualPrimitive_eval_weak_derivative a b hab
    q hg η hη hηa hηb v
  have hderivη : IntervalIntegrable (deriv η) volume a b :=
    (hη.continuous_deriv (by norm_num)).intervalIntegrable a b
  have hzero : (∫ t in a..b, deriv η t * F a v) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hη.differentiable (by norm_num) x) hderivη]
    simp [hηa, hηb]
  have hcontP : ContinuousOn (fun t => dualPrimitive a q t v) (Icc a b) := by
    have hcont := dualPrimitive_continuousOn a b q hg
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, uIcc_of_le hab] using
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hcont
  have hcontη : ContinuousOn (deriv η) (Icc a b) :=
    (hη.continuous_deriv (by norm_num)).continuousOn
  have hconstInt : IntervalIntegrable (fun t => deriv η t * F a v) volume a b :=
    (hcontη.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hprimInt : IntervalIntegrable
      (fun t => deriv η t * dualPrimitive a q t v) volume a b :=
    (hcontη.mul hcontP).intervalIntegrable_of_Icc hab
  have hmain : -(∫ t in a..b,
      deriv η t * (F a v + dualPrimitive a q t v)) =
      ∫ t in a..b, η t * q t v := by
    have hsplit : (∫ t in a..b,
        deriv η t * (F a v + dualPrimitive a q t v)) =
        (∫ t in a..b, deriv η t * F a v) +
          (∫ t in a..b, deriv η t * dualPrimitive a q t v) := by
      convert intervalIntegral.integral_add hconstInt hprimInt using 1;
        congr 1; ext t; ring
    rw [hsplit, hzero, zero_add]
    exact hp
  have hpath : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      T.pivot (T.inclusion ((u : ℝ → V) t)) v =
        F a v + dualPrimitive a q t v := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, hpoint t ⟨hmem.1.le, hmem.2.le⟩]
    simp
  have hleft : (∫ t in Ioo a b,
      deriv η t * T.pivot (T.inclusion ((u : ℝ → V) t)) v) =
      ∫ t in Ioo a b, deriv η t * (F a v + dualPrimitive a q t v) := by
    apply integral_congr_ae
    filter_upwards [hpath] with t ht
    rw [ht]
  rw [hleft]
  convert hmain using 1 <;>
    simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, q]

/-- Reflection reverses both forcing components and preserves the two L²
norms. The proof reflects the dual primitive, without using an H trace. -/
theorem mixedEnergyTime_reflect
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))))
      (gr : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a)))),
      HasMixedEnergyTimeDerivative T (c - b) (c - a) ur gr (fun t => -k (c - t)) ∧
      Integrable (fun t => -k (c - t))
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) ∧
      (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => u (c - t)) ∧
      (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
        (fun t => -(g (c - t))) ∧
      eLpNorm (ur : ℝ → V) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      eLpNorm (gr : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) =
        eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) := by
  obtain ⟨hu, hunorm⟩ := energyTime_reflect_memLp a b c (u : ℝ → V) (Lp.memLp u)
  obtain ⟨hg, hgnorm⟩ := energyTime_reflect_memLp a b c
    (g : ℝ → V →L[ℝ] ℝ) (Lp.memLp g)
  let ur := hu.toLp (fun t => u (c - t))
  let gr := hg.neg.toLp (fun t => -(g (c - t)))
  have hur := hu.coeFn_toLp
  have hgr := hg.neg.coeFn_toLp
  have hkr : Integrable (fun t => -k (c - t))
      ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))) :=
    ((energyTime_reflect_measurePreserving a b c).integrable_comp_of_integrable hk).neg
  obtain ⟨F, _hAC, hae, hinc⟩ :=
    mixedEnergyTime_dual_representative T a b hab u g k hk hw
  have hFae : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => F (c - t)) := by
    have href := (energyTime_reflect_measurePreserving a b c).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hur, href] with t ht htF
    change ur t = u (c - t) at ht
    simpa only [ht, Function.comp_def] using htF
  have hgrIcc : (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Icc (c - b) (c - a))]
      (fun t => -(g (c - t))) := by
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo (c - b) (c - a) =ᵐ[(volume : Measure ℝ)]
        Icc (c - b) (c - a))) ▸ hgr
  have hincR : ∀ s ∈ Icc (c - b) (c - a), ∀ t ∈ Icc (c - b) (c - a),
      F (c - t) - F (c - s) = ∫ τ in s..t, (gr τ + T.pivot (-k (c - τ))) := by
    intro s hs t ht
    have hs' : c - s ∈ Icc a b := by
      simp only [mem_Icc] at hs ⊢
      constructor <;> linarith [hs.1, hs.2]
    have ht' : c - t ∈ Icc a b := by
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    calc
      F (c - t) - F (c - s) = ∫ τ in (c - s)..(c - t), (g τ + T.pivot (k τ)) :=
        hinc (c - s) hs' (c - t) ht'
      _ = ∫ τ in s..t, -(g (c - τ) + T.pivot (k (c - τ))) := by
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun τ => g τ + T.pivot (k τ))]
        exact intervalIntegral.integral_symm (c - t) (c - s)
      _ = ∫ τ in s..t, (gr τ + T.pivot (-k (c - τ))) := by
        apply intervalIntegral.integral_congr_ae_restrict
        have heq : (fun τ => -(g (c - τ) + T.pivot (k (c - τ)))) =ᵐ[
            (volume : Measure ℝ).restrict (Icc (c - b) (c - a))]
            (fun τ => gr τ + T.pivot (-k (c - τ))) := by
          filter_upwards [hgrIcc] with τ hτ
          simp only [hτ, ← T.pivotCLM_apply, map_neg, neg_add]
        apply ae_restrict_of_ae_restrict_of_subset _ heq
        intro x hx
        rcases (mem_uIoc).mp hx with hx | hx
        · exact ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩
        · exact ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩
  refine ⟨ur, gr, ?_, hkr, hur, hgr, ?_, ?_⟩
  · exact mixedEnergyTime_of_dual_representative T (c - b) (c - a)
      (by linarith) ur gr (fun t => -k (c - t)) hkr (fun t => F (c - t)) hFae hincR
  · exact (eLpNorm_congr_ae hur).trans hunorm
  · exact (eLpNorm_congr_ae hgr).trans ((eLpNorm_neg _ _ _).trans hgnorm)

/-- Reflected mixed paths match the original dual trace at both endpoints.
This uses only continuity of the dual primitives and their a.e. identities. -/
theorem mixedEnergyTime_reflect_dual_endpoints
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (c - b) (c - a))))
    (hur : (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => u (c - t)))
    (Fref Forig : ℝ → V →L[ℝ] ℝ)
    (hACref : AbsolutelyContinuousOnInterval Fref (c - b) (c - a))
    (hACorig : AbsolutelyContinuousOnInterval Forig a b)
    (haeref : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[(volume : Measure ℝ).restrict
      (Ioo (c - b) (c - a))] Fref)
    (haeorig : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[(volume : Measure ℝ).restrict
      (Ioo a b)] Forig) :
    Fref (c - b) = Forig b ∧ Fref (c - a) = Forig a := by
  obtain ⟨F, hAC, hae, _⟩ :=
    mixedEnergyTime_dual_representative T a b hab.le u g k hk hw
  have hForig : EqOn Forig F (Icc a b) :=
    dualTrace_unique a b hab Forig F hACorig hAC (haeorig.symm.trans hae)
  have hreflect : (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo (c - b) (c - a))]
      (fun t => F (c - t)) := by
    have href := (energyTime_reflect_measurePreserving a b c).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hur, href] with t ht htF
    simpa only [ht, Function.comp_def] using htF
  have hcont : ContinuousOn (fun t => F (c - t)) (Icc (c - b) (c - a)) := by
    have hmap : MapsTo (fun t : ℝ => c - t) (Icc (c - b) (c - a)) (Icc a b) := by
      intro t ht
      simp only [mem_Icc] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    have hFcont : ContinuousOn F (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hAC.continuousOn
    exact hFcont.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hFref : EqOn Fref (fun t => F (c - t)) (Icc (c - b) (c - a)) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) (by linarith : c - b ≠ c - a)
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
        (haeref.symm.trans hreflect)
    · simpa [uIcc_of_le (by linarith : c - b ≤ c - a)] using hACref.continuousOn
    · exact hcont
  constructor
  · rw [hFref ⟨le_rfl, by linarith⟩, hForig ⟨hab.le, le_rfl⟩]
    simp
  · rw [hFref ⟨by linarith, le_rfl⟩, hForig ⟨le_rfl, hab.le⟩]
    simp

/-- Mixed weak paths whose actual dual traces agree glue across the join.
The Hilbert forcing remains L¹, and both L² components retain their restrictions. -/
theorem HasMixedEnergyTimeDerivative.glue
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a r b : ℝ) (har : a < r) (hrb : r < b)
    (u₁ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (u₂ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (g₁ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (g₂ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (k₁ k₂ : ℝ → H)
    (hk₁ : Integrable k₁ ((volume : Measure ℝ).restrict (Ioo a r)))
    (hk₂ : Integrable k₂ ((volume : Measure ℝ).restrict (Ioo r b)))
    (hW₁ : HasMixedEnergyTimeDerivative T a r u₁ g₁ k₁)
    (hW₂ : HasMixedEnergyTimeDerivative T r b u₂ g₂ k₂)
    (htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((u₁ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F₁ →
      (fun t => T.pivot (T.inclusion ((u₂ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F₂ →
      AbsolutelyContinuousOnInterval F₁ a r →
      AbsolutelyContinuousOnInterval F₂ r b → F₁ r = F₂ r) :
    ∃ (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) (k : ℝ → H),
      HasMixedEnergyTimeDerivative T a b u g k ∧
      Integrable k ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] (u₁ : ℝ → V) ∧
      (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] (u₂ : ℝ → V) ∧
      (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)]
        (g₁ : ℝ → V →L[ℝ] ℝ) ∧
      (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)]
        (g₂ : ℝ → V →L[ℝ] ℝ) ∧
      k =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] k₁ ∧
      k =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] k₂ := by
  let k : ℝ → H := fun t => if t < r then k₁ t else k₂ t
  have hkL : k =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] k₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [k, ht.2]
  have hkR : k =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] k₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [k, not_lt.mpr ht.1.le]
  have hkiL : IntervalIntegrable k volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le har.le).2 (hk₁.congr hkL.symm)
  have hkiR : IntervalIntegrable k volume r b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrb.le).2 (hk₂.congr hkR.symm)
  have hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (har.le.trans hrb.le)).1
      (hkiL.trans hkiR)
  obtain ⟨u, hu₁, hu₂⟩ := adjacentLp_glue a r b har hrb u₁ u₂
  obtain ⟨g, hg₁, hg₂⟩ := adjacentLp_glue a r b har hrb g₁ g₂
  obtain ⟨F₁, hAC₁, hae₁, hinc₁⟩ :=
    mixedEnergyTime_dual_representative T a r har.le u₁ g₁ k₁ hk₁ hW₁
  obtain ⟨F₂, hAC₂, hae₂, hinc₂⟩ :=
    mixedEnergyTime_dual_representative T r b hrb.le u₂ g₂ k₂ hk₂ hW₂
  let q : ℝ → V →L[ℝ] ℝ := fun t => g t + T.pivot (k t)
  let q₁ : ℝ → V →L[ℝ] ℝ := fun t => g₁ t + T.pivot (k₁ t)
  let q₂ : ℝ → V →L[ℝ] ℝ := fun t => g₂ t + T.pivot (k₂ t)
  have hq₁ : q₁ =ᵐ[(volume : Measure ℝ).restrict (Icc a r)] q := by
    have h : q₁ =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] q := by
      filter_upwards [hg₁, hkL] with t hgt hkt
      simp only [q₁, q, hgt, hkt]
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo a r =ᵐ[(volume : Measure ℝ)] Icc a r)) ▸ h
  have hq₂ : q₂ =ᵐ[(volume : Measure ℝ).restrict (Icc r b)] q := by
    have h : q₂ =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] q := by
      filter_upwards [hg₂, hkR] with t hgt hkt
      simp only [q₂, q, hgt, hkt]
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo r b =ᵐ[(volume : Measure ℝ)] Icc r b)) ▸ h
  have hglobalInt : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (har.le.trans hrb.le)).2
      ((memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))).add
        (T.pivotCLM.integrable_comp hk))
  obtain ⟨F, _, hF₁, hF₂, hinc⟩ := energyDerivative_glue_ae
    a r b har.le hrb.le F₁ F₂ q₁ q₂ q hglobalInt hinc₁ hinc₂
      hq₁ hq₂ (htrace F₁ F₂ hae₁ hae₂ hAC₁ hAC₂)
  have hleft : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F := by
    filter_upwards [hu₁, hae₁, ae_restrict_mem measurableSet_Ioo]
      with t ht hu hmem
    rw [ht, hu, hF₁ ⟨hmem.1.le, hmem.2.le⟩]
  have hright : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F := by
    filter_upwards [hu₂, hae₂, ae_restrict_mem measurableSet_Ioo]
      with t ht hu hmem
    rw [ht, hu, hF₂ ⟨hmem.1.le, hmem.2.le⟩]
  have hglobal := adjacent_ae_glue a r b har hrb _ hleft hright
  exact ⟨u, g, k, mixedEnergyTime_of_dual_representative T a b
    (har.le.trans hrb.le) u g k hk F hglobal hinc, hk, hu₁, hu₂, hg₁, hg₂, hkL, hkR⟩

/-- A mixed weak path extends across the left endpoint by reflection, using
the matched dual primitive and retaining a genuinely L¹ Hilbert forcing. -/
theorem mixedEnergyTime_reflect_left_extension
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ (ul : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) b)))
      (gl : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) b)))
      (kl : ℝ → H),
      HasMixedEnergyTimeDerivative T (2*a-b) b ul gl kl ∧
      Integrable kl ((volume : Measure ℝ).restrict (Ioo (2*a-b) b)) ∧
      (ul : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (gl : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (ul : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (gl : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) ∧
      kl =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      kl =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -k (2*a-t)) := by
  have ha : 2*a-a = a := by ring
  have href : ∃ (ur : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)))
      (gr : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a))),
      HasMixedEnergyTimeDerivative T (2*a-b) a ur gr (fun t => -k (2*a-t)) ∧
      Integrable (fun t => -k (2*a-t))
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)) ∧
      (ur : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (gr : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) ∧
      eLpNorm (ur : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)) =
        eLpNorm (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      eLpNorm (gr : ℝ → V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) a)) =
        eLpNorm (g : ℝ → V →L[ℝ] ℝ) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) := by
    have h := mixedEnergyTime_reflect T a b (2*a) hab.le u g k hk hw
    rw [ha] at h
    exact h
  obtain ⟨ur, gr, hwR, hkR, hur, hgr, _, _⟩ := href
  have htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)] F₁ →
      (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] F₂ →
      AbsolutelyContinuousOnInterval F₁ (2*a-b) a →
      AbsolutelyContinuousOnInterval F₂ a b → F₁ a = F₂ a := by
    intro F₁ F₂ hae₁ hae₂ hAC₁ hAC₂
    have hendpoint := mixedEnergyTime_reflect_dual_endpoints T a b (2*a) hab u g k hk hw
    rw [ha] at hendpoint
    have h : F₁ (2*a-b) = F₂ b ∧ F₁ a = F₂ a :=
      hendpoint ur hur F₁ F₂ hAC₁ hAC₂ hae₁ hae₂
    simpa [ha] using h.2
  obtain ⟨ul, gl, kl, hW, hkl, huR, hu, hgR, hg, hklR, hklM⟩ :=
    HasMixedEnergyTimeDerivative.glue T (2*a-b) a b (by linarith) hab
      ur u gr g (fun t => -k (2*a-t)) k hkR hk hwR hw htrace
  refine ⟨ul, gl, kl, hW, hkl, hu, hg, ?_, ?_, hklM, hklR⟩
  · exact huR.trans hur
  · exact hgR.trans hgr

/-- A weak mixed graph extends across both endpoints with signed reflected
L² dual and L¹ Hilbert components. No H trace is used at either join. -/
theorem mixedEnergyTime_reflect_extension
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k) :
    ∃ (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))) (ke : ℝ → H),
      HasMixedEnergyTimeDerivative T (2*a-b) (2*b-a) ue ge ke ∧
      Integrable ke ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => u (2*a-t)) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (fun t => -(g (2*a-t))) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo b (2*b-a))]
        (fun t => u (2*b-t)) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo b (2*b-a))]
        (fun t => -(g (2*b-t))) ∧
      ke =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      ke =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)] (fun t => -k (2*a-t)) ∧
      ke =ᵐ[(volume : Measure ℝ).restrict (Ioo b (2*b-a))] (fun t => -k (2*b-t)) := by
  obtain ⟨ul, gl, kl, hWl, hkl, hu, hg, huL, hgL, hkM, hkL⟩ :=
    mixedEnergyTime_reflect_left_extension T a b hab u g k hk hw
  have hb : 2*b-b = b := by ring
  have href := mixedEnergyTime_reflect T a b (2*b) hab.le u g k hk hw
  rw [hb] at href
  obtain ⟨ur, gr, hWr, hkR, huR, hgR, _, _⟩ := href
  have htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((ul : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) b)] F₁ →
      (fun t => T.pivot (T.inclusion ((ur : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo b (2*b-a))] F₂ →
      AbsolutelyContinuousOnInterval F₁ (2*a-b) b →
      AbsolutelyContinuousOnInterval F₂ b (2*b-a) → F₁ b = F₂ b := by
    intro F₁ F₂ hae₁ hae₂ hAC₁ hAC₂
    obtain ⟨Forig, hACorig, haeorig, _⟩ :=
      mixedEnergyTime_dual_representative T a b hab.le u g k hk hw
    have hsub : Ioo a b ⊆ Ioo (2*a-b) b := by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hae₁' : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t))) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] F₁ := by
      have hlocal := ae_restrict_of_ae_restrict_of_subset hsub hae₁
      filter_upwards [hu.symm, hlocal] with t ht hF
      simpa only [ht] using hF
    have hsubcc : uIcc a b ⊆ uIcc (2*a-b) b := by
      simp only [uIcc_of_le hab.le, uIcc_of_le (by linarith : 2*a-b ≤ b)]
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hAC₁' : AbsolutelyContinuousOnInterval F₁ a b := hAC₁.mono hsubcc
    have hEq := dualTrace_unique a b hab F₁ Forig hAC₁' hACorig
      (hae₁'.symm.trans haeorig)
    have hendpoint := mixedEnergyTime_reflect_dual_endpoints T a b (2*b) hab u g k hk hw
    rw [hb] at hendpoint
    have hr : F₂ b = Forig b :=
      (hendpoint ur huR F₂ Forig hAC₂ hACorig hae₂ haeorig).1
    exact (hEq ⟨hab.le, le_rfl⟩).trans hr.symm
  obtain ⟨ue, ge, ke, hWe, hke, hueL, hueR, hgeL, hgeR, hkeL, hkeR⟩ :=
    HasMixedEnergyTimeDerivative.glue T (2*a-b) b (2*b-a)
      (by linarith) (by linarith) ul ur gl gr kl (fun t => -k (2*b-t))
      hkl hkR hWl hWr htrace
  have hmid : Ioo a b ⊆ Ioo (2*a-b) b := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hleft : Ioo (2*a-b) a ⊆ Ioo (2*a-b) b := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hab⟩
  refine ⟨ue, ge, ke, hWe, hke, ?_, ?_, ?_, ?_, hueR.trans huR, hgeR.trans hgR,
    ?_, ?_, hkeR⟩
  · have hloc : (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (ul : ℝ → V) := ae_restrict_of_ae_restrict_of_subset hmid hueL
    exact hloc.trans hu
  · have hloc : (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo a b)] (gl : ℝ → V →L[ℝ] ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hmid hgeL
    exact hloc.trans hg
  · have hloc : (ue : ℝ → V) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)] (ul : ℝ → V) :=
        ae_restrict_of_ae_restrict_of_subset hleft hueL
    exact hloc.trans huL
  · have hloc : (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (2*a-b) a)]
        (gl : ℝ → V →L[ℝ] ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hleft hgeL
    exact hloc.trans hgL
  · have hloc : ke =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] kl :=
      ae_restrict_of_ae_restrict_of_subset hmid hkeL
    exact hloc.trans hkM
  · have hloc : ke =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) a)] kl :=
      ae_restrict_of_ae_restrict_of_subset hleft hkeL
    exact hloc.trans hkL

/-- The reflected extension preserves the essential H bound and multiplies
the L¹ Hilbert forcing norm by exactly three. This supplies the quantitative
mixed-class extension needed for endpoint mollification. -/
theorem mixedEnergyTime_reflect_extension_bounded {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))) (ke : ℝ → H),
      HasMixedEnergyTimeDerivative T (2*a-b) (2*b-a) ue ge ke ∧
      Integrable ke ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      ke =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))),
        ‖T.inclusion (ue t)‖ ≤ M) ∧
      (∫ t in Ioo (2*a-b) (2*b-a), ‖ke t‖) = 3 * ∫ t in Ioo a b, ‖k t‖ := by
  obtain ⟨ue, ge, ke, hwe, hke, hu, hg, huL, hgL, huR, hgR, hkM, hkL, hkR⟩ :=
    mixedEnergyTime_reflect_extension T a b hab u g k hk hw
  have hML : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (2*a-b) a)),
      ‖T.inclusion (ue t)‖ ≤ M := by
    have href := (energyTime_reflect_measurePreserving a b (2*a)).quasiMeasurePreserving.ae hM
    rw [show 2*a-a = a by ring] at href
    filter_upwards [huL, href] with t ht hbnd
    simpa only [ht] using hbnd
  have hMR : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo b (2*b-a))),
      ‖T.inclusion (ue t)‖ ≤ M := by
    have href := (energyTime_reflect_measurePreserving a b (2*b)).quasiMeasurePreserving.ae hM
    rw [show 2*b-b = b by ring] at href
    filter_upwards [huR, href] with t ht hbnd
    simpa only [ht] using hbnd
  have hMM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (ue t)‖ ≤ M := by
    filter_upwards [hu, hM] with t ht hbnd
    simpa only [ht] using hbnd
  have hMe := adjacent_ae_glue (2*a-b) b (2*b-a) (by linarith) (by linarith) _
    (adjacent_ae_glue (2*a-b) a b (by linarith) hab _ hML hMM) hMR
  have normRef (c : ℝ) :
      (∫ t in Ioo (c-b) (c-a), ‖k (c-t)‖) = ∫ t in Ioo a b, ‖k t‖ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : c-b ≤ c-a),
      intervalIntegral.integral_comp_sub_left (fun t => ‖k t‖) c]
    simp only [sub_sub_cancel, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
  have hleft : (∫ t in Ioo (2*a-b) a, ‖ke t‖) = ∫ t in Ioo a b, ‖k t‖ := by
    have hn := normRef (2*a)
    rw [show 2*a-a = a by ring] at hn
    apply Eq.trans _ hn
    apply integral_congr_ae
    filter_upwards [hkL] with t ht
    simp only [ht, norm_neg]
  have hright : (∫ t in Ioo b (2*b-a), ‖ke t‖) = ∫ t in Ioo a b, ‖k t‖ := by
    have hn := normRef (2*b)
    rw [show 2*b-b = b by ring] at hn
    apply Eq.trans _ hn
    apply integral_congr_ae
    filter_upwards [hkR] with t ht
    simp only [ht, norm_neg]
  have hmid : (∫ t in Ioo a b, ‖ke t‖) = ∫ t in Ioo a b, ‖k t‖ := by
    apply integral_congr_ae
    filter_upwards [hkM] with t ht
    rw [ht]
  have hlocal (c d : ℝ) (hc : 2*a-b ≤ c) (hd : d ≤ 2*b-a) (hcd : c ≤ d) :
      IntervalIntegrable (fun t => ‖ke t‖) volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).2
      (IntegrableOn.mono_set (t := Ioo (2*a-b) (2*b-a)) hke.norm
        (by intro t ht; exact ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩))
  have hsum₁ := intervalIntegral.integral_add_adjacent_intervals
    (hlocal (2*a-b) a le_rfl (by linarith) (by linarith))
    (hlocal a b (by linarith) (by linarith) hab.le)
  have hsum₂ := intervalIntegral.integral_add_adjacent_intervals
    (hlocal (2*a-b) b le_rfl (by linarith) (by linarith))
    (hlocal b (2*b-a) (by linarith) le_rfl (by linarith))
  simp only [intervalIntegral.integral_of_le (show 2*a-b ≤ a by linarith),
    intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le (show 2*a-b ≤ b by linarith),
    integral_Ioc_eq_integral_Ioo] at hsum₁
  simp only [intervalIntegral.integral_of_le (show 2*a-b ≤ b by linarith),
    intervalIntegral.integral_of_le (show b ≤ 2*b-a by linarith),
    intervalIntegral.integral_of_le (show 2*a-b ≤ 2*b-a by linarith),
    integral_Ioc_eq_integral_Ioo] at hsum₂
  refine ⟨ue, ge, ke, hwe, hke, hu, hg, hkM, hMe, ?_⟩
  rw [hleft, hmid] at hsum₁
  rw [hright] at hsum₂
  linarith

/-- Zero extensions of the reflected mixed graph. The equation is retained
only on the larger open interval, while all three global representatives
agree with the original data and the forcing has exactly three times its L¹ norm. -/
theorem mixedEnergyTime_global_representatives {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)) (k₀ : ℝ → H)
      (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))) (ke : ℝ → H),
      HasMixedEnergyTimeDerivative T (2*a-b) (2*b-a) ue ge ke ∧
      Integrable ke ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ∧
      Integrable k₀ volume ∧
      (u₀ : ℝ → V) =ᵐ[volume] (Ioo (2*a-b) (2*b-a)).indicator (ue : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[volume]
        (Ioo (2*a-b) (2*b-a)).indicator (ge : ℝ → V →L[ℝ] ℝ) ∧
      k₀ = (Ioo (2*a-b) (2*b-a)).indicator ke ∧
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))]
        (ue : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict
        (Ioo (2*a-b) (2*b-a))] (ge : ℝ → V →L[ℝ] ℝ) ∧
      k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))] ke ∧
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))),
        ‖T.inclusion (u₀ t)‖ ≤ M) ∧
      (∫ t, ‖k₀ t‖) = 3 * ∫ t in Ioo a b, ‖k t‖ := by
  let J := Ioo (2*a-b) (2*b-a)
  obtain ⟨ue, ge, ke, hwe, hke, hue, hge, hkee, hMe, hnorm⟩ :=
    mixedEnergyTime_reflect_extension_bounded T a b hab u g k hk hw M hM
  have hu₀ : MemLp (J.indicator (ue : ℝ → V)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp ue)
  have hg₀ : MemLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp ge)
  let u₀ := hu₀.toLp (J.indicator (ue : ℝ → V))
  let g₀ := hg₀.toLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ))
  let k₀ := J.indicator ke
  have huJ : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict J] (ue : ℝ → V) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hu₀.coeFn_toLp)
      (indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet)
  have hgJ : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict J]
      (ge : ℝ → V →L[ℝ] ℝ) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hg₀.coeFn_toLp)
      (indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet)
  have hkJ : k₀ =ᵐ[(volume : Measure ℝ).restrict J] ke :=
    indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet
  have hsub : Ioo a b ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨u₀, g₀, k₀, ue, ge, ke, hwe, hke,
    (integrable_indicator_iff measurableSet_Ioo).2 hke, hu₀.coeFn_toLp, hg₀.coeFn_toLp,
    rfl, huJ, hgJ, hkJ,
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub huJ) hue,
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hgJ) hge,
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hkJ) hkee, ?_, ?_⟩
  · filter_upwards [huJ, hMe] with t ht hbound
    simpa only [ht] using hbound
  · simpa only [k₀, J, norm_indicator_eq_indicator_norm,
      integral_indicator measurableSet_Ioo] using hnorm

private theorem mixed_reflected_mollifier_test (ε : ℝ) (hε : 0 < ε) (t : ℝ) (J : Set ℝ)
    (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
    let η := fun x : ℝ => timeMollifier ε hε (t-x)
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ J ∧
    (∀ x : ℝ, deriv η x = -deriv (timeMollifier ε hε) (t-x)) := by
  dsimp
  let φ := Homeomorph.subLeft t
  have hφ : ContDiff ℝ ∞ (fun x : ℝ => t-x) := by fun_prop
  have hcont : Continuous (fun x : ℝ => t-x) := by fun_prop
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ => timeMollifier ε hε (t-x)) :=
    (timeMollifier_smooth ε hε).comp hφ
  have hcompact : HasCompactSupport (fun x : ℝ => timeMollifier ε hε (t-x)) := by
    simpa only [φ, Homeomorph.coe_subLeft, Function.comp_def] using
      (timeMollifier_compact ε hε).comp_homeomorph φ
  have hsup : tsupport (fun x : ℝ => timeMollifier ε hε (t-x)) ⊆ J := by
    intro x hx
    have hxρ : t-x ∈ tsupport (timeMollifier ε hε) :=
      tsupport_comp_subset_preimage (timeMollifier ε hε) hcont hx
    have hxnorm : ‖t-x‖ ≤ ε := by
      rw [timeMollifier_support ε hε] at hxρ
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxρ
    have := ht (t-x) hxnorm
    convert this using 1; ring
  refine ⟨hsmooth, hcompact, hsup, ?_⟩
  intro x
  have hρ : HasDerivAt (timeMollifier ε hε)
      (deriv (timeMollifier ε hε) (t-x)) (t-x) :=
    (timeMollifier_smooth ε hε).differentiable (by norm_num) |>.differentiableAt.hasDerivAt
  have hφx : HasDerivAt (fun x : ℝ => t-x) (-1) x := by
    convert (hasDerivAt_const x t).sub (hasDerivAt_id x) using 1
    · ext y; simp
    · ring
  have h := hρ.comp x hφx
  have h' : HasDerivAt (fun x : ℝ => timeMollifier ε hε (t-x))
      (-(deriv (timeMollifier ε hε) (t-x))) x := by
    simpa only [Function.comp_def, mul_neg_one] using h
  exact h'.deriv

private theorem mixed_integral_eq_setIntegral_of_scalar_support
    (J : Set ℝ) (hJ : MeasurableSet J) (f q : ℝ → ℝ)
    (hf : Function.support f ⊆ J) :
    (∫ x, f x * q x) = ∫ x in J, f x * q x := by
  rw [← integral_indicator hJ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · simp [Set.indicator_of_mem hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (hf hne)
    simp [Set.indicator_of_notMem hx, hfx]

/-- The differentiated kernel equals the two separately mollified mixed forcing terms. -/
theorem mollified_mixedEnergyDerivative_kernel_eq
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (_hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (u₀ : Lp V 2 (volume : Measure ℝ))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
    (hu : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V))
    (hg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ))
    (k₀ : ℝ → H) (hk₀ : Integrable k₀ volume)
    (hkk : k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    T.pivot (T.inclusion (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t)) =
      timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
      T.pivot (timeMollify ε hε k₀ t) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  let η : ℝ → ℝ := fun x => timeMollifier ε hε (t-x)
  obtain ⟨hηs, hηc, hηI, hηd⟩ := mixed_reflected_mollifier_test ε hε t (Ioo a b) ht
  have hηdI : Function.support (deriv η) ⊆ Ioo a b :=
    (support_deriv_subset).trans hηI
  have hηI' : Function.support η ⊆ Ioo a b :=
    (subset_tsupport η).trans hηI
  apply ContinuousLinearMap.ext
  intro v
  let L₁ : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  let L₂ : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let L₃ : H →L[ℝ] ℝ := L₂.comp T.pivotCLM
  have hmap₃ := timeMollify_map ε hε L₃ k₀ hk₀.locallyIntegrable t
  have hmap₁ := timeMollifyKernelDerivative_map_L2 ε hε L₁ u₀ t
  have hmap₂ := timeMollify_map_L2 ε hε L₂ g₀ t
  change L₁ (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t) =
    L₂ (timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t) +
      L₃ (timeMollify ε hε k₀ t)
  rw [← hmap₁, ← hmap₂, ← hmap₃]
  rw [timeMollifyKernelDerivative, convolution_lsmul_swap,
    timeMollify, convolution_lsmul_swap, timeMollify, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  have hleft : (∫ x, deriv (timeMollifier ε hε) (t-x) * L₁ (u₀ x)) =
      ∫ x in Ioo a b, deriv (timeMollifier ε hε) (t-x) *
        T.pivot (T.inclusion (u x)) v := by
    rw [mixed_integral_eq_setIntegral_of_scalar_support (Ioo a b) measurableSet_Ioo
      (fun x => deriv (timeMollifier ε hε) (t-x))]
    · apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp only [L₁, ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply,
        ContinuousLinearMap.apply_apply, hx]
    · intro x hx
      have hx' : deriv η x ≠ 0 := by
        intro hzero
        apply hx
        have hz := hzero
        rw [hηd x] at hz
        exact neg_eq_zero.mp hz
      exact hηdI hx'
  have hright : (∫ x, timeMollifier ε hε (t-x) * L₂ (g₀ x)) =
      ∫ x in Ioo a b, η x * g x v := by
    rw [mixed_integral_eq_setIntegral_of_scalar_support (Ioo a b) measurableSet_Ioo η]
    · apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp only [η, L₂, ContinuousLinearMap.apply_apply, hx]
    · exact hηI'
  have hforcing : (∫ x, timeMollifier ε hε (t-x) * L₃ (k₀ x)) =
      ∫ x in Ioo a b, η x * T.pivot (k x) v := by
    rw [mixed_integral_eq_setIntegral_of_scalar_support (Ioo a b) measurableSet_Ioo η]
    · apply integral_congr_ae
      filter_upwards [hkk] with x hx
      simp only [η, L₃, L₂, ContinuousLinearMap.comp_apply,
        HilbertTriple.pivotCLM_apply, ContinuousLinearMap.apply_apply, hx]
    · exact hηI'
  have hη₂ : MemLp η 2 ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hηs.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hηTop : MemLp η ⊤ ((volume : Measure ℝ).restrict (Ioo a b)) :=
    hηs.continuous.memLp_top_of_hasCompactSupport hηc _
  have hgi : Integrable (fun x => η x * g x v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mp (hη₂.mul (L₂.comp_memLp' (Lp.memLp g)))
  have hki : Integrable (fun x => η x * T.pivot (k x) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mp (hηTop.mul
      (memLp_one_iff_integrable.mpr (L₃.integrable_comp hk)))
  rw [hleft, hright, hforcing]
  have hweak := hw η hηs hηc hηI v
  calc
    (∫ x in Ioo a b, deriv (timeMollifier ε hε) (t-x) *
        T.pivot (T.inclusion (u x)) v) =
      -(∫ x in Ioo a b, deriv η x * T.pivot (T.inclusion (u x)) v) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with x
        rw [hηd x]
        ring
    _ = ∫ x in Ioo a b, η x * (g x + T.pivot (k x)) v := hweak
    _ = (∫ x in Ioo a b, η x * g x v) +
        ∫ x in Ioo a b, η x * T.pivot (k x) v := by
      simp_rw [add_apply, mul_add]
      exact integral_add hgi hki


/-- The split derivative of a mixed weak path after time convolution.
Only the kernel's radius neighborhood must lie inside the weak-equation interval;
the Hilbert forcing needs L¹ regularity, with no H trace assumption. -/
theorem mollified_mixedEnergyDerivative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (u₀ : Lp V 2 (volume : Measure ℝ))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
    (hu : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V))
    (hg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ))
    (k₀ : ℝ → H) (hk₀ : Integrable k₀ volume)
    (hkk : k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    HasDerivAt
      (fun τ => T.pivot (T.inclusion (timeMollify ε hε (u₀ : ℝ → V) τ)))
      (timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
        T.pivot (timeMollify ε hε k₀ t)) t := by
  rw [← mollified_mixedEnergyDerivative_kernel_eq T a b hab u g k hk hw
    u₀ g₀ hu hg k₀ hk₀ hkk ε hε t ht]
  simpa only [timeMollifyKernelDerivative] using
    mollified_pivot_hasDerivAt T ε hε u₀ t

/-- Applying the inclusion and pivot to the V-valued derivative of the
mollified path gives the split mollified forcing. -/
theorem mollified_mixedEnergyDerivative_eq
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (u₀ : Lp V 2 (volume : Measure ℝ))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
    (hu : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V))
    (hg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ))
    (k₀ : ℝ → H) (hk₀ : Integrable k₀ volume)
    (hkk : k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    T.pivot (T.inclusion (deriv (timeMollify ε hε (u₀ : ℝ → V)) t)) =
      timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
        T.pivot (timeMollify ε hε k₀ t) := by
  let : CompleteSpace V := T.completeV
  have hd := timeMollify_hasDerivAt ε hε (u₀ : ℝ → V)
    ((Lp.memLp u₀).locallyIntegrable (by norm_num)) t
  rw [hd.deriv]
  exact mollified_mixedEnergyDerivative_kernel_eq T a b hab u g k hk hw
    u₀ g₀ hu hg k₀ hk₀ hkk ε hε t ht

/-- Every weak mixed graph with the C2 essential H bound admits smooth
V-valued approximants in the L²V/L²V*/L¹H graph topology. Reflection uses the
dual primitive; a tail of the radii keeps the split derivative valid for every
index, without prescribing any endpoint trace. -/
theorem mixedEnergyTime_smooth_approximation {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (v : ℕ → ℝ → V)
      (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (G : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (K : ℕ → ℝ → H),
      (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, Integrable (K n) ((volume : Measure ℝ).restrict (Ioo a b))) ∧
      (∀ n, (U n : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] v n) ∧
      (∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
        (T.pivotCLM.comp T.inclusion) (deriv (v n) t) = G n t + T.pivot (K n t)) ∧
      Filter.Tendsto U Filter.atTop (nhds u) ∧
      Filter.Tendsto G Filter.atTop (nhds g) ∧
      Filter.Tendsto (fun n => ∫ t in Ioo a b, ‖K n t - k t‖)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨u₀, g₀, k₀, ue, ge, ke, hwe, hke, hk₀, _, _, _, huJ, hgJ, hkJ,
      hu₀, hg₀, hkk, _, _⟩ :=
    mixedEnergyTime_global_representatives T a b hab u g k hk hw M hM
  have hrad : Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hrad.eventually (eventually_lt_nhds (sub_pos.mpr hab)))
  let v : ℕ → ℝ → V := fun n =>
    timeMollify (timeMollifyRadius (n+N)) (timeMollifyRadius_pos (n+N)) u₀
  let f : ℕ → ℝ → V →L[ℝ] ℝ := fun n =>
    timeMollify (timeMollifyRadius (n+N)) (timeMollifyRadius_pos (n+N)) g₀
  let K : ℕ → ℝ → H := fun n =>
    timeMollify (timeMollifyRadius (n+N)) (timeMollifyRadius_pos (n+N)) k₀
  have hv (n : ℕ) : MemLp (v n) 2 ((volume : Measure ℝ).restrict (Ioo a b)) :=
    timeMollify_memLp_restrict _ _ u₀ a b
  have hf (n : ℕ) : MemLp (f n) 2 ((volume : Measure ℝ).restrict (Ioo a b)) :=
    timeMollify_memLp_restrict _ _ g₀ a b
  let U := fun n => (hv n).toLp (v n)
  let G := fun n => (hf n).toLp (f n)
  have hvc := timeMollify_restrict_L2_tendsto_congr_ae u₀ (Ioo a b) u hu₀
  have hgc := timeMollify_restrict_L2_tendsto_congr_ae g₀ (Ioo a b) g hg₀
  have hconv : Filter.Tendsto
      (fun n => (∫ t in Ioo a b, ‖v n t - u t‖ ^ 2) +
        (∫ t in Ioo a b, ‖f n t - g t‖ ^ 2))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [v, f, add_zero, Function.comp_def] using
      (hvc.add hgc).comp (Filter.tendsto_add_atTop_nat N)
  obtain ⟨hUc, hGc⟩ := energyApprox_graph_tendsto T a b u g v f hv hf hconv
  refine ⟨v, U, G, K, ?_, ?_, fun n => (hv n).coeFn_toLp, ?_, hUc, hGc, ?_⟩
  · intro n
    exact timeMollify_smooth _ _ u₀
      ((Lp.memLp u₀).locallyIntegrable (by norm_num))
  · intro n
    exact (timeMollify_integrable _ _ k₀ hk₀).restrict
  · intro n
    filter_upwards [(hf n).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htJ
    change T.pivot (T.inclusion (deriv (v n) t)) = G n t + T.pivot (K n t)
    rw [ht]
    apply mollified_mixedEnergyDerivative_eq T (2*a-b) (2*b-a) (by linarith)
      ue ge ke hke hwe u₀ g₀ huJ hgJ k₀ hk₀ hkJ
      (timeMollifyRadius (n+N)) (timeMollifyRadius_pos (n+N)) t
    intro z hz
    have hz' : -timeMollifyRadius (n+N) ≤ z ∧ z ≤ timeMollifyRadius (n+N) :=
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)
    have hmargin := hN (n+N) (Nat.le_add_left N n)
    exact ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
  · have hkc := (timeMollify_restrict_L1_tendsto k₀ hk₀ (Ioo a b)).comp
      (Filter.tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (∫ t in Ioo a b, ‖K n t - k t‖) =
        ∫ t in Ioo a b, ‖K n t - k₀ t‖ := by
      apply integral_congr_ae
      filter_upwards [hkk] with t ht
      rw [ht]
    simpa only [heq, K, Function.comp_def] using hkc

/-! General weak mixed traces. The approximants in the graph-limit theorems
are constructed from the weak derivative, rather than assumed as input. -/

/-- Every weak mixed path with the essential H bound has a unique continuous
H representative. Its pivot equals the absolutely continuous dual primitive
everywhere on the closed interval, including both endpoints. -/
theorem energy_timeTrace_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (h : ℝ → H) (F : ℝ → V →L[ℝ] ℝ),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      AbsolutelyContinuousOnInterval F a b ∧
      EqOn (fun t => T.pivot (h t)) F (Icc a b) ∧
      (∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
        F t - F r = ∫ s in r..t, (g s + T.pivot (k s))) ∧
      (∀ h' : ℝ → H, ContinuousOn h' (Icc a b) →
        h' =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun t => T.inclusion (u t)) → EqOn h h' (Icc a b)) := by
  obtain ⟨v, U, G, K, hv, hK, hU, hd, hUc, hGc, hKc⟩ :=
    mixedEnergyTime_smooth_approximation T a b hab u g k hk hw M hM
  obtain ⟨h, hc, hae, _⟩ := mixedEnergyApprox_continuous_trace
    T a b hab v hv U G K hK hU hd u g k hk hUc hGc hKc
  obtain ⟨F, hFac, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_representative T a b hab.le u g k hk hw
  refine ⟨h, F, hc, hae, hFac, ?_, hFinc, ?_⟩
  · apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
      filter_upwards [hae, hFae] with t ht hFt
      exact (congrArg T.pivot ht).trans hFt
    · exact T.pivotCLM.continuous.comp_continuousOn hc
    · simpa [uIcc_of_le hab.le] using hFac.continuousOn
  · intro h' hc' hae'
    exact energyTrace_unique T a b hab u h h' hc hc' hae hae'

/-- The energy identity for an arbitrary continuous representative of an
actual weak mixed path, on every ordered closed subinterval. -/
theorem energy_identity_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (g s (u s) + ⟪k s, h s⟫_ℝ)) =
      (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h r‖ ^ 2 := by
  obtain ⟨v, U, G, K, hv, hK, hU, hd, hUc, hGc, hKc⟩ :=
    mixedEnergyTime_smooth_approximation T a b hab u g k hk hw M hM
  obtain ⟨h₀, hc₀, hae₀, _, hi⟩ := mixedEnergyApprox_energy_identity
    T a b hab v hv U G K hK hU hd u g k hk hUc hGc hKc
  have heq := energyTrace_unique T a b hab u h₀ h hc₀ hc hae₀ hae
  have hpair : (∫ s in r..t, (g s (u s) + ⟪k s, h s⟫_ℝ)) =
      ∫ s in r..t, (g s (u s) + ⟪k s, h₀ s⟫_ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := by
      rw [uIcc_of_le hrt] at hs
      exact ⟨hr.1.trans hs.1, hs.2.trans ht.2⟩
    dsimp only
    rw [heq hs']
  rw [hpair, hi r hr t ht hrt, heq ht, heq hr]

/-- Restriction preserves the mixed derivative, the essential H bound, and
the continuous H trace at every time of the closed subinterval. -/
theorem energyTrace_l1H_restrict {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c d : ℝ) (hab : a < b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s))) :
    ∃ (u' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo c d)))
      (g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo c d))),
      HasMixedEnergyTimeDerivative T c d u' g' k ∧
      Integrable k ((volume : Measure ℝ).restrict (Ioo c d)) ∧
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo c d)),
        ‖T.inclusion (u' s)‖ ≤ M) ∧
      (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (u : ℝ → V) ∧
      (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      ∃ h' : ℝ → H, ContinuousOn h' (Icc c d) ∧
        h' =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
          (fun s => T.inclusion (u' s)) ∧ EqOn h h' (Icc c d) := by
  have hsub : Ioo c d ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hac hs.1, lt_of_lt_of_le hs.2 hdb⟩
  have hclosed : Icc c d ⊆ Icc a b := by
    intro s hs
    exact ⟨hac.trans hs.1, hs.2.trans hdb⟩
  have hμ := Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl
  let hu := (Lp.memLp u).mono_measure hμ
  let hg := (Lp.memLp g).mono_measure hμ
  let u' := hu.toLp (u : ℝ → V)
  let g' := hg.toLp (g : ℝ → V →L[ℝ] ℝ)
  have hua : (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
      (u : ℝ → V) := hu.coeFn_toLp
  have hga : (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo c d)] (g : ℝ → V →L[ℝ] ℝ) := hg.coeFn_toLp
  have hk' := hk.mono_measure hμ
  have hM' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo c d)),
      ‖T.inclusion (u' s)‖ ≤ M := by
    filter_upwards [hua, ae_restrict_of_ae_restrict_of_subset hsub hM] with s hs hMs
    simpa [hs] using hMs
  obtain ⟨F, _, hFae, hFinc⟩ :=
    mixedEnergyTime_dual_representative T a b hab.le u g k hk hw
  have hw' : HasMixedEnergyTimeDerivative T c d u' g' k := by
    apply mixedEnergyTime_of_dual_representative T c d hcd.le u' g' k hk' F
    · filter_upwards [hua, ae_restrict_of_ae_restrict_of_subset hsub hFae] with s hs hFs
      simpa [hs] using hFs
    · intro r hr t ht
      rw [hFinc r (hclosed hr) t (hclosed ht)]
      apply intervalIntegral.integral_congr_ae_restrict
      have hga' : (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[
          (volume : Measure ℝ).restrict (Icc c d)] (g : ℝ → V →L[ℝ] ℝ) :=
        ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hga
      have hrtSub' : uIoc r t ⊆ Icc c d := by
        apply uIoc_subset_uIcc.trans
        rw [← uIcc_of_le hcd.le] at hr ht ⊢
        exact uIcc_subset_uIcc hr ht
      have hgRT := ae_restrict_of_ae_restrict_of_subset hrtSub' hga'
      filter_upwards [hgRT] with s hs
      rw [hs]
  obtain ⟨h', _, hc', hae', _, _, _, _⟩ :=
    energy_timeTrace_l1H T c d hcd u' g' k hk' hw' M hM'
  refine ⟨u', g', hw', hk', hM', hua, hga, h', hc', hae', ?_⟩
  apply energyTrace_unique T c d hcd u' h h' (hc.mono hclosed) hc' _ hae'
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae, hua] with s hs hus
  exact hs.trans (congrArg T.inclusion hus.symm)

/-- Two arbitrary weak mixed paths satisfy integration by parts at every
ordered pair of closed-interval times. Difference polarization uses the
general energy identity and retains both L¹H cross pairings. -/
theorem energy_integration_by_parts_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasMixedEnergyTimeDerivative T a b u g k)
    (hw : HasMixedEnergyTimeDerivative T a b w f l)
    (M N : ℝ)
    (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖T.inclusion (u s)‖ ≤ M)
    (hN : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖T.inclusion (w s)‖ ≤ N)
    (h q : ℝ → H) (hc : ContinuousOn h (Icc a b)) (qc : ContinuousOn q (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (u s)))
    (qae : q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (w s)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (g s (w s) + f s (u s) + ⟪k s, q s⟫_ℝ + ⟪l s, h s⟫_ℝ)) =
      ⟪h t, q t⟫_ℝ - ⟪h r, q r⟫_ℝ := by
  have hd := hu.sub T a b u w g f k l hk hl hw
  have hMd : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion ((u - w) s)‖ ≤ M + N := by
    filter_upwards [Lp.coeFn_sub u w, hM, hN] with s hs hMs hNs
    simp only [Pi.sub_apply] at hs
    rw [hs, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hMs hNs)
  have hdae : (h - q) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion ((u - w) s)) := by
    filter_upwards [Lp.coeFn_sub u w, hae, qae] with s hs hhs hqs
    simp only [Pi.sub_apply] at hs ⊢
    rw [hs, map_sub, hhs, hqs]
  have hiu := energy_identity_l1H T a b hab u g k hk hu M hM h hc hae r t hr ht hrt
  have hiw := energy_identity_l1H T a b hab w f l hl hw N hN q qc qae r t hr ht hrt
  have hid := energy_identity_l1H T a b hab (u - w) (g - f) (k - l)
    (hk.sub hl) hd (M + N) hMd (h - q) (hc.sub qc) hdae r t hr ht hrt
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hhb : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M := by
    filter_upwards [hae, hM] with s hs hMs
    simpa [hs] using hMs
  have hqb : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖q s‖ ≤ N := by
    filter_upwards [qae, hN] with s hs hNs
    simpa [hs] using hNs
  have hm : AEStronglyMeasurable h ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have qm : AEStronglyMeasurable q ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (qc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hkh := IntegrableOn.mono_set (t := Ioo a b)
    (energy_l1H_pairing_bound _ k h hk hm M hhb).1 hsub
  have hlq := IntegrableOn.mono_set (t := Ioo a b)
    (energy_l1H_pairing_bound _ l q hl qm N hqb).1 hsub
  have hkq := IntegrableOn.mono_set (t := Ioo a b)
    (energy_l1H_pairing_bound _ k q hk qm N hqb).1 hsub
  have hlh := IntegrableOn.mono_set (t := Ioo a b)
    (energy_l1H_pairing_bound _ l h hl hm M hhb).1 hsub
  have hgu := IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable g u) hsub
  have hfw := IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable f w) hsub
  have hgw := IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable g w) hsub
  have hfu := IntegrableOn.mono_set (t := Ioo a b) (dualPair_integrable f u) hsub
  have hpoint :
      (fun s => (g - f) s ((u - w) s) + ⟪(k - l) s, (h - q) s⟫_ℝ)
        =ᵐ[(volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => (g s (u s) + ⟪k s, h s⟫_ℝ) +
        (f s (w s) + ⟪l s, q s⟫_ℝ) -
        (g s (w s) + f s (u s) + ⟪k s, q s⟫_ℝ + ⟪l s, h s⟫_ℝ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub u w),
      ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub g f)] with s hus hgs
    simp only [Pi.sub_apply] at hus hgs ⊢
    rw [hus, hgs]
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] at hiu hiw hid ⊢
  have hA : IntegrableOn (fun s => g s (u s) + ⟪k s, h s⟫_ℝ) (Ioo r t) :=
    hgu.add hkh
  have hB : IntegrableOn (fun s => f s (w s) + ⟪l s, q s⟫_ℝ) (Ioo r t) :=
    hfw.add hlq
  have hC : IntegrableOn
      (fun s => g s (w s) + f s (u s) + ⟪k s, q s⟫_ℝ + ⟪l s, h s⟫_ℝ)
      (Ioo r t) := ((hgw.add hfu).add hkq).add hlh
  have hAB : IntegrableOn
      (fun s => (g s (u s) + ⟪k s, h s⟫_ℝ) + (f s (w s) + ⟪l s, q s⟫_ℝ))
      (Ioo r t) := hA.add hB
  rw [integral_congr_ae hpoint, integral_sub hAB hC, integral_add hA hB, hiu, hiw] at hid
  simp only [Pi.sub_apply, norm_sub_sq_real] at hid
  linarith


/-! Weak mixed form-equation estimates. Only the proved weak energy identity
is used; no equation is imposed on time-mollified approximants. -/

private theorem weak_mixed_solution_balance {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖h t‖ ^ 2 +
      (∫ s in r..t, E.form s (U s) (U s)) =
    (1 / 2 : ℝ) * ‖h r‖ ^ 2 +
      (∫ s in r..t, (F s (U s) + ⟪k s, h s⟫_ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let A := E.timeAction μ U
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  have hki : Integrable (fun s => ⟪k s, h s⟫_ℝ) μ :=
    (energy_l1H_pairing_bound μ k h hk hh M hMa).1
  have hgi := dualPair_integrable g U
  have hAi := dualPair_integrable A U
  have hFi := dualPair_integrable F U
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hform : (fun s => A s (U s)) =ᵐ[μ]
      (fun s => E.form s (U s) (U s)) := by
    filter_upwards [E.timeAction_apply_ae U] with s hs
    simpa only [A, MeasurableEnergyForm.formOperator] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs
  have heq : (fun s => g s (U s) + A s (U s)) =ᵐ[μ]
      (fun s => F s (U s)) := by
    have hs := Lp.coeFn_add g A
    rw [hsol] at hs
    filter_upwards [hs] with s hs
    simpa only [Pi.add_apply, add_apply] using
      congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs.symm
  have hgI : IntegrableOn (fun s => g s (U s)) (Ioo r t) :=
    (show IntegrableOn (fun s => g s (U s)) (Ioo a b) (volume : Measure ℝ)
      from hgi).mono_set hsub
  have hAI : IntegrableOn (fun s => A s (U s)) (Ioo r t) :=
    (show IntegrableOn (fun s => A s (U s)) (Ioo a b) (volume : Measure ℝ)
      from hAi).mono_set hsub
  have hkI : IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo r t) :=
    (show IntegrableOn (fun s => ⟪k s, h s⟫_ℝ) (Ioo a b)
      (volume : Measure ℝ) from hki).mono_set hsub
  have hsum : (∫ s in r..t, g s (U s)) +
      (∫ s in r..t, A s (U s)) = ∫ s in r..t, F s (U s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    rw [← integral_add hgI hAI]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub heq)
  have hformInt : (∫ s in r..t, A s (U s)) =
      ∫ s in r..t, E.form s (U s) (U s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hform)
  have hMU : ∀ᵐ s ∂μ, ‖T.inclusion (U s)‖ ≤ M := by
    filter_upwards [hae, hMa] with s hs hMs
    simpa only [hs] using hMs
  have henergy := energy_identity_l1H
    T a b hab U g k hk hw M hMU h hc hae r t hr ht hrt
  have hsplit : (∫ s in r..t, g s (U s) + ⟪k s, h s⟫_ℝ) =
      (∫ s in r..t, g s (U s)) +
        (∫ s in r..t, ⟪k s, h s⟫_ℝ) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_add hgI hkI
  have hsplitF : (∫ s in r..t, F s (U s) + ⟪k s, h s⟫_ℝ) =
      (∫ s in r..t, F s (U s)) +
        (∫ s in r..t, ⟪k s, h s⟫_ℝ) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    exact integral_add
      ((show IntegrableOn (fun s => F s (U s)) (Ioo a b)
        (volume : Measure ℝ) from hFi).mono_set hsub) hkI
  change (∫ s in r..t, g s (U s) + ⟪k s, h s⟫_ℝ) = _ at henergy
  rw [hsplit] at henergy
  rw [hsplitF]
  rw [hformInt] at hsum
  linarith

private theorem weak_mixed_solution_garding {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖h t‖ ^ 2 +
      (∫ s in r..t, E.α * ‖U s‖ ^ 2 -
        E.ω * ‖T.inclusion (U s)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖h r‖ ^ 2 +
        (∫ s in r..t, (F s (U s) + ⟪k s, h s⟫_ℝ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hV : Integrable (fun s => ‖U s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hH : Integrable (fun s => ‖T.inclusion (U s)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hleft : IntervalIntegrable
      (fun s => E.α * ‖U s‖ ^ 2 - E.ω * ‖T.inclusion (U s)‖ ^ 2)
      volume r t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
    have h := (hV.const_mul E.α).sub (hH.const_mul E.ω)
    exact (show IntegrableOn _ (Ioo a b) volume from h).mono_set hsub
  have hformGlobal : Integrable (fun s => E.form s (U s) (U s)) μ := by
    have hA := dualPair_integrable (E.timeAction μ U) U
    exact hA.congr (E.timeAction_apply_ae U |>.mono fun s hs => by
      simpa only [MeasurableEnergyForm.formOperator] using
        congrArg (fun f : V →L[ℝ] ℝ => f (U s)) hs)
  have hright : IntervalIntegrable (fun s => E.form s (U s) (U s))
      volume r t := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2
    exact (show IntegrableOn _ (Ioo a b) volume from hformGlobal).mono_set hsub
  have hgard : (∫ s in r..t, E.α * ‖U s‖ ^ 2 -
        E.ω * ‖T.inclusion (U s)‖ ^ 2) ≤
      ∫ s in r..t, E.form s (U s) (U s) :=
    intervalIntegral.integral_mono_on hrt hleft hright
      (fun s _ => E.garding s (U s))
  have hbal := weak_mixed_solution_balance
    T E a b hab U g F k hk hw hsol h hc hae r t hr ht hrt
  linarith

private theorem weak_mixed_solution_sup {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s))) :
    ∀ t ∈ Icc a b,
      ‖h t‖ ^ 2 ≤
        2 * Real.exp (2 * E.ω * (b - a)) * ‖h a‖ ^ 2 +
        4 * Real.exp (2 * E.ω * (b - a)) * ‖F‖ * ‖U‖ +
        4 * Real.exp (2 * E.ω * (b - a)) ^ 2 *
          (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let K := ∫ s in Ioo a b, ‖k s‖
  let R := Real.exp (2 * E.ω * (b - a))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hK : 0 ≤ K := integral_nonneg (fun _ => norm_nonneg _)
  have hcn : ContinuousOn (fun s => ‖h s‖) (Icc a b) := hc.norm
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcn
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ ‖h c‖ :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hcmax (Ioo_subset_Icc_self hs))
  have hV : Integrable (fun s => ‖U s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).1
      (Lp.memLp U)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hH : Integrable (fun s => ‖T.inclusion (U s)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hpre : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤
      (‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K) +
        (2 * E.ω) * ∫ s in a..t, ‖h s‖ ^ 2 := by
    intro t ht
    have hsub : Ioo a t ⊆ Ioo a b := by
      intro s hs
      exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hVi : IntervalIntegrable (fun s => E.α * ‖U s‖ ^ 2) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((show IntegrableOn _ (Ioo a b) volume from hV.const_mul E.α).mono_set hsub)
    have hHi : IntervalIntegrable
        (fun s => E.ω * ‖T.inclusion (U s)‖ ^ 2) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((show IntegrableOn _ (Ioo a b) volume from hH.const_mul E.ω).mono_set hsub)
    have hMass : (∫ s in a..t, ‖T.inclusion (U s)‖ ^ 2) =
        ∫ s in a..t, ‖h s‖ ^ 2 := by
      simp only [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset hsub hae).mono
        (fun s hs => by simp only [← hs])
    have hpos : 0 ≤ ∫ s in a..t, E.α * ‖U s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ =>
        mul_nonneg E.α_pos.le (sq_nonneg _))
    have hbal := weak_mixed_solution_garding
      T E a b hab U g F k hk hw hsol h hc hae a t
        ⟨le_rfl, hab.le⟩ ht ht.1
    have hpair := energy_l2Dual_l1H_pairing_subinterval_bound
      a b a t hab le_rfl ht.1 ht.2 F U k h hk hh ‖h c‖ hMa
    rw [intervalIntegral.integral_sub hVi hHi,
      intervalIntegral.integral_const_mul E.ω, hMass] at hbal
    change (1 / 2 : ℝ) * ‖h t‖ ^ 2 + _ ≤
      (1 / 2 : ℝ) * ‖h a‖ ^ 2 + _ at hbal
    dsimp [K]
    linarith [le_trans (le_abs_self _) hpair]
  have hC : 0 ≤ ‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K := by positivity
  let f : ℝ → ℝ := fun s => ‖h (projIcc a b hab.le s)‖ ^ 2
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hc).norm.pow 2
    |>.comp continuous_projIcc
  have hfeq : ∀ s ∈ Icc a b, f s = ‖h s‖ ^ 2 := by
    intro s hs
    simp only [f, projIcc_of_mem hab.le hs]
  have hpre' : ∀ t ∈ Icc a b, f t ≤
      (‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K) +
        (2 * E.ω) * ∫ s in a..t, f s := by
    intro t ht
    rw [hfeq t ht]
    have hi : (∫ s in a..t, f s) = ∫ s in a..t, ‖h s‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hfeq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hi]
    exact hpre t ht
  have hgr := continuous_integral_gronwall f hf (fun _ => sq_nonneg _)
    a b _ (2 * E.ω) hC (mul_nonneg (by norm_num) E.ω_nonneg) hpre' c hcI
  rw [hfeq c hcI] at hgr
  have hexp : Real.exp (2 * E.ω * (c - a)) ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcI.2 a)
      (mul_nonneg (by norm_num) E.ω_nonneg)
  have hmax : ‖h c‖ ^ 2 ≤
      R * (‖h a‖ ^ 2 + 2 * ‖F‖ * ‖U‖ + 2 * ‖h c‖ * K) := by
    calc
      _ ≤ _ := hgr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hexp hC]
  have hbound : ‖h c‖ ^ 2 ≤
      2 * R * ‖h a‖ ^ 2 + 4 * R * ‖F‖ * ‖U‖ + 4 * R ^ 2 * K ^ 2 := by
    nlinarith [sq_nonneg (‖h c‖ - 2 * R * K)]
  intro t ht
  have htc : ‖h t‖ ≤ ‖h c‖ := hcmax ht
  have htc2 : ‖h t‖ ^ 2 ≤ ‖h c‖ ^ 2 := by
    nlinarith [norm_nonneg (h t), norm_nonneg (h c)]
  exact htc2.trans hbound

private theorem weak_mixed_solution_mass {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖h t‖ ≤ M) :
    E.α * ‖U‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖h a‖ ^ 2 +
      ‖F‖ * ‖U‖ + M * (∫ t in Ioo a b, ‖k t‖) +
      E.ω * ((b - a) * M ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hHlp := T.inclusion.comp_memLp' (Lp.memLp U)
  have hInt : Integrable (fun t => ‖T.inclusion (U t)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hHlp.aestronglyMeasurable).1 hHlp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  have hMass : (∫ t in Ioo a b, ‖T.inclusion (U t)‖ ^ 2) ≤ (b - a) * M ^ 2 := by
    have hle : (∫ t, ‖T.inclusion (U t)‖ ^ 2 ∂μ) ≤ ∫ _t, M ^ 2 ∂μ := by
      apply integral_mono_ae hInt (integrable_const _)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t htU ht
      rw [← htU]
      nlinarith [hM t (Ioo_subset_Icc_self ht), norm_nonneg (h t)]
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hle
  have hbal := weak_mixed_solution_balance T E a b hab U g F k hk hw hsol h hc hae
    a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hbal
  have hg := mixedEnergyTime_integrated_garding T E μ U
  rw [E.integratedForm_apply] at hg
  have hh : AEStronglyMeasurable h μ :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂μ, ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => hM s (Ioo_subset_Icc_self hs)
  have hp := energy_l2Dual_l1H_pairing_bound μ F U k h hk hh M hMa
  have hple := (le_abs_self _).trans hp.2
  dsimp only [μ] at hg hple
  nlinarith [sq_nonneg ‖h b‖, mul_nonneg E.ω_nonneg (sub_nonneg.mpr hMass)]


/-- An actual weak mixed form equation has absorbed L²V and sup-H bounds.
The constants precede, and depend only on, the form and interval data. -/
theorem energySolution_energy_bound_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s))) :
    let R := Real.exp (2 * E.ω * (b - a))
    let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
    let B := 2 * E.α * C * ‖h a‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 +
      2 * E.α * R * C * (∫ s in Ioo a b, ‖k s‖) ^ 2
    E.α ^ 2 * ‖U‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, E.α * ‖h t‖ ^ 2 ≤
        2 * E.α * R * ‖h a‖ ^ 2 + 2 * R * B +
          2 * R * ‖F‖ ^ 2 + 4 * E.α * R ^ 2 * (∫ s in Ioo a b, ‖k s‖) ^ 2 := by
  dsimp only
  let K := ∫ s in Ioo a b, ‖k s‖
  let R := Real.exp (2 * E.ω * (b - a))
  let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
  let B := 2 * E.α * C * ‖h a‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 + 2 * E.α * R * C * K ^ 2
  change E.α ^ 2 * ‖U‖ ^ 2 ≤ B ∧ ∀ t ∈ Icc a b,
    E.α * ‖h t‖ ^ 2 ≤ 2 * E.α * R * ‖h a‖ ^ 2 + 2 * R * B +
      2 * R * ‖F‖ ^ 2 + 4 * E.α * R ^ 2 * K ^ 2
  have hα := E.α_pos.le
  have hωL : 0 ≤ E.ω * (b - a) := mul_nonneg E.ω_nonneg (sub_nonneg.mpr hab.le)
  have hR1 : 1 ≤ R := Real.one_le_exp (by nlinarith)
  have hR : 0 ≤ R := le_trans (by norm_num) hR1
  have hC : 0 ≤ C := by
    dsimp only [C]
    nlinarith [mul_nonneg hωL hR]
  have hcn : ContinuousOn (fun s => ‖h s‖) (Icc a b) := hc.norm
  obtain ⟨c, hcI, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcn
  have hsup : ‖h c‖ ^ 2 ≤ 2 * R * ‖h a‖ ^ 2 +
      4 * R * ‖F‖ * ‖U‖ + 4 * R ^ 2 * K ^ 2 :=
    weak_mixed_solution_sup T E a b hab U g F k hk hw hsol h hc hae c hcI
  have hL2 := weak_mixed_solution_mass T E a b hab U g F k
    hk hw hsol h hc hae ‖h c‖ (fun t ht => hcmax ht)
  change E.α * ‖U‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖h a‖ ^ 2 +
    ‖F‖ * ‖U‖ + ‖h c‖ * K + E.ω * ((b - a) * ‖h c‖ ^ 2) at hL2
  have hscaled := mul_le_mul_of_nonneg_left hsup (by linarith : 0 ≤ (1 / 2 : ℝ) + E.ω * (b - a))
  have hpre : E.α * ‖U‖ ^ 2 ≤
      C * ‖h a‖ ^ 2 + C * ‖F‖ * ‖U‖ + R * C * K ^ 2 := by
    dsimp only [C]
    nlinarith [sq_nonneg (‖h c‖ - K),
      mul_nonneg (by nlinarith : 0 ≤ (1 / 2 : ℝ) + R + 2 * E.ω * (b - a) * R)
        (sq_nonneg ‖h a‖),
      mul_nonneg (by linarith : 0 ≤ R - (1 / 2 : ℝ)) (sq_nonneg K)]
  have hpreα := mul_le_mul_of_nonneg_left hpre hα
  have hUb : E.α ^ 2 * ‖U‖ ^ 2 ≤ B := by
    dsimp only [B]
    nlinarith [sq_nonneg (E.α * ‖U‖ - C * ‖F‖)]
  refine ⟨hUb, ?_⟩
  intro t ht
  have htSup := weak_mixed_solution_sup
    T E a b hab U g F k hk hw hsol h hc hae t ht
  change ‖h t‖ ^ 2 ≤ 2 * R * ‖h a‖ ^ 2 + 4 * R * ‖F‖ * ‖U‖ +
    4 * R ^ 2 * K ^ 2 at htSup
  have htα := mul_le_mul_of_nonneg_left htSup hα
  have hYoung : 2 * E.α * ‖F‖ * ‖U‖ ≤ B + ‖F‖ ^ 2 := by
    nlinarith [sq_nonneg (E.α * ‖U‖ - ‖F‖)]
  have hYoungR := mul_le_mul_of_nonneg_left hYoung hR
  nlinarith

/-- Stability for two actual weak mixed equations with both source differences. -/
theorem energySolution_stability_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hdu : HasMixedEnergyTimeDerivative T a b U g k)
    (hdw : HasMixedEnergyTimeDerivative T a b W f l)
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (h q : ℝ → H) (hc : ContinuousOn h (Icc a b)) (qc : ContinuousOn q (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (qae : q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (W s))) :
    let R := Real.exp (2 * E.ω * (b - a))
    let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
    let B := 2 * E.α * C * ‖h a - q a‖ ^ 2 +
      C ^ 2 * ‖F - G‖ ^ 2 + 2 * E.α * R * C * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, E.α * ‖h t - q t‖ ^ 2 ≤
        2 * E.α * R * ‖h a - q a‖ ^ 2 + 2 * R * B +
          2 * R * ‖F - G‖ ^ 2 +
          4 * E.α * R ^ 2 * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  obtain ⟨hd, heq⟩ := mixedEnergyTime_solution_difference
    T E a b U W g f F G k l hk hl hdu hdw hsu hsw
  have hae' : (h - q) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion ((U - W) s)) := by
    filter_upwards [hae, qae, Lp.coeFn_sub U W] with s hs hqs hUW
    simp only [Pi.sub_apply, hs, hqs, hUW, map_sub]
  simpa only [Pi.sub_apply] using energySolution_energy_bound_l1H
    T E a b hab (U - W) (g - f) (F - G) (k - l) (hk.sub hl)
    hd heq (h - q) (hc.sub qc) hae'

/-- Restrict an actual weak mixed equation and its continuous trace.
The form remains the original measurable form, and the source is the genuine
L² restriction. Applying the energy/stability estimates to these data gives
bounds on any finite positive closed subinterval. -/
theorem energySolution_restrict_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b U g k)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s))) :
    ∃ (U' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo c d)))
      (g' F' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo c d))),
      HasMixedEnergyTimeDerivative T c d U' g' k ∧
      g' + E.timeAction ((volume : Measure ℝ).restrict (Ioo c d)) U' = F' ∧
      Integrable k ((volume : Measure ℝ).restrict (Ioo c d)) ∧
      (U' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (U : ℝ → V) ∧
      (F' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (F : ℝ → V →L[ℝ] ℝ) ∧
      ContinuousOn h (Icc c d) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (fun s => T.inclusion (U' s)) := by
  have hsub : Ioo c d ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_le_of_lt hac hs.1, lt_of_lt_of_le hs.2 hdb⟩
  have hclosed : Icc c d ⊆ Icc a b := fun s hs => ⟨hac.trans hs.1, hs.2.trans hdb⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMU : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (U s)‖ ≤ M := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hsi
    rw [← hs]
    exact hM (h s) ⟨s, Ioo_subset_Icc_self hsi, rfl⟩
  obtain ⟨U', g', hd, hk', _, hUa, hga, _⟩ := energyTrace_l1H_restrict
    T a b c d hab hac hcd hdb U g k hk hw M hMU h hc hae
  let hF := (Lp.memLp F).mono_measure
    (Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl)
  let F' := hF.toLp (F : ℝ → V →L[ℝ] ℝ)
  have hFa : (F' : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo c d)] (F : ℝ → V →L[ℝ] ℝ) := hF.coeFn_toLp
  have heq : g' + E.timeAction ((volume : Measure ℝ).restrict (Ioo c d)) U' = F' := by
    apply Lp.ext
    have hadd := Lp.coeFn_add g (E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U)
    rw [hsol] at hadd
    filter_upwards [Lp.coeFn_add g' (E.timeAction ((volume : Measure ℝ).restrict (Ioo c d)) U'),
      E.timeAction_apply_ae U', hUa, hga, hFa,
      ae_restrict_of_ae_restrict_of_subset hsub hadd,
      ae_restrict_of_ae_restrict_of_subset hsub (E.timeAction_apply_ae U)]
      with s hs hsA hsU hsg hsF hsadd hsAold
    simp only [hs, Pi.add_apply, hsA, hsU, hsg, hsF]
    simpa only [Pi.add_apply, hsAold] using hsadd.symm
  refine ⟨U', g', F', hd, heq, hk', hUa, hFa, hc.mono hclosed, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae, hUa] with s hs hsU
  exact hs.trans (congrArg T.inclusion hsU.symm)


open Filter

private theorem l2_scalarTest_tendsto {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (L : V →L[ℝ] ℝ)
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : Tendsto U atTop (nhds u)) :
    Tendsto (fun n => ∫ t in Ioo a b, η t * L (U n t)) atTop
      (nhds (∫ t in Ioo a b, η t * L (u t))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hη₂ : MemLp η 2 μ :=
    (hη.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hW : MemLp (fun t => η t • L) 2 μ := hη₂.smul (memLp_top_const L)
  let W := hW.toLp (fun t => η t • L)
  have heq (v : Lp V 2 μ) : (∫ t, W t (v t) ∂μ) = ∫ t, η t * L (v t) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with t ht
    simp only [W, ht, smul_apply, smul_eq_mul]
  simpa only [heq] using dualPair_integral_tendsto (fun _ : ℕ => W) U W u
    tendsto_const_nhds hU

/-- Strong mixed graph limits preserve the distribution equation. -/
theorem HasMixedEnergyTimeDerivative.limit {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (l : ℝ → H) (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hd : ∀ n, HasMixedEnergyTimeDerivative T a b (U n) (g n) (k n))
    (hU : Tendsto U atTop (nhds u)) (hg : Tendsto g atTop (nhds f))
    (hkconv : Tendsto (fun n => ∫ t in Ioo a b, ‖k n t - l t‖) atTop (nhds (0 : ℝ))) :
    HasMixedEnergyTimeDerivative T a b u f l := by
  intro η hη hηc hηI v
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hleft := (l2_scalarTest_tendsto a b (deriv η)
    (contDiff_infty_iff_deriv.mp hη).2.continuous hηc.deriv L U u hU).neg
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hW : MemLp (fun t => η t • v) 2 μ := hη₂.smul (memLp_top_const v)
  let W := hW.toLp (fun t => η t • v)
  have heq (G : Lp (V →L[ℝ] ℝ) 2 μ) :
      (∫ t, G t (W t) ∂μ) = ∫ t, η t * G t v ∂μ := by
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with t ht
    simp [W, ht]
  have hdual : Tendsto (fun n => ∫ t, η t * g n t v ∂μ) atTop
      (nhds (∫ t, η t * f t v ∂μ)) := by
    have ht := dualPair_integral_tendsto g (fun _ : ℕ => W) f W hg tendsto_const_nhds
    change Tendsto (fun n => ∫ t, g n t (W t) ∂μ) atTop (nhds (∫ t, f t (W t) ∂μ)) at ht
    simpa only [heq] using ht
  let q : ℝ → H := fun t => η t • T.inclusion v
  obtain ⟨M, hM⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hq : AEStronglyMeasurable q μ :=
    (hη.continuous.smul continuous_const).aestronglyMeasurable
  have hqb : ∀ᵐ t ∂μ, ‖q t‖ ≤ max M 0 * ‖T.inclusion v‖ := by
    apply Eventually.of_forall
    intro t
    simp only [q, norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM t).trans (le_max_left _ _)) (norm_nonneg _)
  have hhilbert := energy_l1H_pairing_limit μ k l (fun _ => q) q hk hl
    (fun _ => hq) hq (max M 0 * ‖T.inclusion v‖) (fun _ => hqb)
    (fun _ => 0) (fun _ => Eventually.of_forall fun _ => by simp) hkconv tendsto_const_nhds
  have hpair (K : ℝ → H) : (fun t => ⟪K t, q t⟫_ℝ) =
      (fun t => η t * T.pivot (K t) v) := by
    funext t
    simp [q, HilbertTriple.pivot_apply, inner_smul_right]
  simp only [hpair] at hhilbert
  have hright := hdual.add hhilbert
  have hsum (G : Lp (V →L[ℝ] ℝ) 2 μ) (K : ℝ → H) (hK : Integrable K μ) :
      (∫ t, η t * G t v ∂μ) + (∫ t, η t * T.pivot (K t) v ∂μ) =
      ∫ t, η t * (G t + T.pivot (K t)) v ∂μ := by
    have hi : Integrable (fun t => η t * G t v) μ := by
      have hi := dualPair_integrable G W
      exact hi.congr (hW.coeFn_toLp.mono fun t ht => by simp [W, ht])
    have hj := (energy_l1H_pairing_bound μ K q hK hq _ hqb).1
    rw [hpair K] at hj
    rw [← integral_add hi hj]
    congr 1
    funext t
    simp [mul_add]
  simp only [hsum _ _ (hk _), hsum _ _ hl] at hright
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (hd n η hη hηc hηI v).symm))


/-- Completeness of the extended energy solution class for a fixed measurable
form. Both limits are constructed, and the initial value and equation survive. -/
theorem energySolution_limit_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H) (h : ℕ → ℝ → H)
    (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hd : ∀ n, HasMixedEnergyTimeDerivative T a b (U n) (g n) (k n))
    (he : ∀ n, g n + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U n) = F n)
    (hc : ∀ n, ContinuousOn (h n) (Icc a b))
    (hae : ∀ n, h n =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (U n t)))
    (hUc : CauchySeq U) (hhc : UniformCauchySeqOn h atTop (Icc a b))
    (F₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k₀ : ℝ → H) (hk₀ : Integrable k₀ ((volume : Measure ℝ).restrict (Ioo a b)))
    (h₀ : H) (hFc : Tendsto F atTop (nhds F₀))
    (hkc : Tendsto (fun n => ∫ t in Ioo a b, ‖k n t - k₀ t‖) atTop (nhds (0 : ℝ)))
    (hic : Tendsto (fun n => h n a) atTop (nhds h₀)) :
    ∃ (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (q : ℝ → H),
      Tendsto U atTop (nhds u) ∧ Tendsto g atTop (nhds f) ∧
      TendstoUniformlyOn h q atTop (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (fun t => T.inclusion (u t)) ∧
      q a = h₀ ∧ HasMixedEnergyTimeDerivative T a b u f k₀ ∧
      f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) u = F₀ ∧
      (∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        (∫ s in r..t, (f s (u s) + ⟪k₀ s, q s⟫_ℝ)) =
          (1 / 2 : ℝ) * ‖q t‖ ^ 2 - (1 / 2 : ℝ) * ‖q r‖ ^ 2) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hUc
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ y : H, Tendsto (fun n => h n t) atTop (nhds y) :=
    cauchySeq_tendsto_of_complete (hhc.cauchySeq ht)
  choose q hq using hpoint
  let q' : ℝ → H := fun t => if ht : t ∈ Icc a b then q t ht else 0
  have hlim : ∀ t ∈ Icc a b, Tendsto (fun n => h n t) atTop (nhds (q' t)) := by
    intro t ht
    simpa only [q', dite_eq_left ht] using hq t ht
  have hunif := hhc.tendstoUniformlyOn_of_tendsto hlim
  have hcont : ContinuousOn q' (Icc a b) :=
    hunif.continuousOn (Frequently.of_forall hc)
  have hqa : q' =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t)) := by
    obtain ⟨ns, hns, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
    filter_upwards [hpt, ae_all_iff.mpr hae, ae_restrict_mem measurableSet_Ioo]
      with t ht htn htJ
    have hp := (hlim t (Ioo_subset_Icc_self htJ)).comp hns.tendsto_atTop
    have hp' := (T.inclusion.continuous.tendsto (u t)).comp ht
    have heq : (fun n => T.inclusion (U (ns n) t)) = (fun n => h (ns n) t) :=
      funext fun n => (htn (ns n)).symm
    change Tendsto (fun n => T.inclusion (U (ns n) t)) atTop (nhds (T.inclusion (u t))) at hp'
    rw [heq] at hp'
    exact tendsto_nhds_unique hp hp'
  let f := F₀ - E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) u
  have hgeq : g = fun n => F n - E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U n) :=
    funext fun n => eq_sub_of_add_eq (he n)
  have hgf : Tendsto g atTop (nhds f) := by
    rw [hgeq]
    exact hFc.sub ((E.timeAction _).continuous.tendsto u |>.comp hu)
  have hweak := HasMixedEnergyTimeDerivative.limit T a b U g k u f k₀ hk hk₀ hd hu hgf hkc
  have hini : q' a = h₀ := tendsto_nhds_unique (hlim a ⟨le_rfl, hab.le⟩) hic
  obtain ⟨c, hcI, hcmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hcont.norm
  have hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖T.inclusion (u s)‖ ≤ ‖q' c‖ := by
    filter_upwards [hqa, ae_restrict_mem measurableSet_Ioo] with s hs hsJ
    rw [← hs]
    exact hcmax (Ioo_subset_Icc_self hsJ)
  refine ⟨u, f, q', hu, hgf, hunif, hcont, hqa, hini, hweak, ?_, ?_⟩
  · dsimp only [f]
    abel
  · intro r hr t ht hrt
    exact energy_identity_l1H T a b hab u f k₀ hk₀ hweak ‖q' c‖ hM q' hcont hqa
      r t hr ht hrt



/-- Convergent source and initial data make mixed solutions Cauchy in L²V and uniformly in H by
the stability estimate for differences of solutions. -/
theorem energySolution_cauchy_l1H {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℕ → ℝ → H) (h : ℕ → ℝ → H)
    (hk : ∀ n, Integrable (k n) ((volume : Measure ℝ).restrict (Ioo a b)))
    (hd : ∀ n, HasMixedEnergyTimeDerivative T a b (U n) (g n) (k n))
    (he : ∀ n, g n + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U n) = F n)
    (hc : ∀ n, ContinuousOn (h n) (Icc a b))
    (hae : ∀ n, h n =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (U n t)))
    (F₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k₀ : ℝ → H) (hk₀ : Integrable k₀ ((volume : Measure ℝ).restrict (Ioo a b)))
    (h₀ : H) (hFc : Tendsto F atTop (nhds F₀))
    (hkc : Tendsto (fun n => ∫ t in Ioo a b, ‖k n t - k₀ t‖) atTop (nhds (0 : ℝ)))
    (hic : Tendsto (fun n => h n a) atTop (nhds h₀)) :
    CauchySeq U ∧ UniformCauchySeqOn h atTop (Icc a b) := by
  let R := Real.exp (2 * E.ω * (b - a))
  let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
  let K : ℕ → ℝ := fun n => ∫ t in Ioo a b, ‖k n t - k₀ t‖
  let B : ℕ × ℕ → ℝ := fun p => 2 * E.α * C * ‖h p.1 a - h p.2 a‖ ^ 2 +
    C ^ 2 * ‖F p.1 - F p.2‖ ^ 2 + 2 * E.α * R * C * (K p.1 + K p.2) ^ 2
  let S : ℕ × ℕ → ℝ := fun p => 2 * E.α * R * ‖h p.1 a - h p.2 a‖ ^ 2 +
    2 * R * B p + 2 * R * ‖F p.1 - F p.2‖ ^ 2 +
    4 * E.α * R ^ 2 * (K p.1 + K p.2) ^ 2
  have hα : 0 ≤ E.α := E.α_pos.le
  have hω : 0 ≤ E.ω := E.ω_nonneg
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hi : Tendsto (fun p : ℕ × ℕ => ‖h p.1 a - h p.2 a‖) atTop (nhds (0 : ℝ)) := by
    simpa using ((hic.comp hfst).sub (hic.comp hsnd)).norm
  have hF : Tendsto (fun p : ℕ × ℕ => ‖F p.1 - F p.2‖) atTop (nhds (0 : ℝ)) := by
    simpa using ((hFc.comp hfst).sub (hFc.comp hsnd)).norm
  have hK : Tendsto (fun p : ℕ × ℕ => K p.1 + K p.2) atTop (nhds (0 : ℝ)) := by
    simpa only [K, Function.comp_apply, zero_add] using (hkc.comp hfst).add (hkc.comp hsnd)
  have hB : Tendsto B atTop (nhds (0 : ℝ)) := by
    simpa only [B, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using
      (((hi.pow 2).const_mul (2 * E.α * C)).add ((hF.pow 2).const_mul (C ^ 2))).add
        ((hK.pow 2).const_mul (2 * E.α * R * C))
  have hS : Tendsto S atTop (nhds (0 : ℝ)) := by
    simpa only [S, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using
      ((((hi.pow 2).const_mul (2 * E.α * R)).add (hB.const_mul (2 * R))).add
        ((hF.pow 2).const_mul (2 * R))).add ((hK.pow 2).const_mul (4 * E.α * R ^ 2))
  have hbounds (n m : ℕ) : E.α ^ 2 * ‖U n - U m‖ ^ 2 ≤ B (n, m) ∧
      ∀ t ∈ Icc a b, E.α * ‖h n t - h m t‖ ^ 2 ≤ S (n, m) := by
    have hKnm : (∫ t in Ioo a b, ‖k n t - k m t‖) ≤ K n + K m := by
      calc
        _ ≤ ∫ t in Ioo a b, (‖k n t - k₀ t‖ + ‖k m t - k₀ t‖) := by
          apply integral_mono ((hk n).sub (hk m)).norm
            (((hk n).sub hk₀).norm.add ((hk m).sub hk₀).norm)
          intro t
          calc
            ‖k n t - k m t‖ = ‖(k n t - k₀ t) - (k m t - k₀ t)‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        _ = _ := integral_add ((hk n).sub hk₀).norm ((hk m).sub hk₀).norm
    have hKsq := pow_le_pow_left₀
      (integral_nonneg (fun t => norm_nonneg (k n t - k m t))) hKnm 2
    have hb := energySolution_stability_l1H T E a b hab (U n) (U m) (g n) (g m)
      (F n) (F m) (k n) (k m) (hk n) (hk m) (hd n) (hd m) (he n) (he m)
      (h n) (h m) (hc n) (hc m) (hae n) (hae m)
    dsimp only at hb
    have hBB : 2 * E.α * C * ‖h n a - h m a‖ ^ 2 + C ^ 2 * ‖F n - F m‖ ^ 2 +
        2 * E.α * R * C * (∫ t in Ioo a b, ‖k n t - k m t‖) ^ 2 ≤ B (n, m) := by
      dsimp only [B]
      have hcoef : 0 ≤ 2 * E.α * R * C := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) hR)
        hC
      exact add_le_add_right (mul_le_mul_of_nonneg_left hKsq hcoef) _
    refine ⟨hb.1.trans hBB, ?_⟩
    intro t ht
    apply (hb.2 t ht).trans
    change 2 * E.α * R * ‖h n a - h m a‖ ^ 2 +
      2 * R * (2 * E.α * C * ‖h n a - h m a‖ ^ 2 + C ^ 2 * ‖F n - F m‖ ^ 2 +
      2 * E.α * R * C * (∫ t in Ioo a b, ‖k n t - k m t‖) ^ 2) +
      2 * R * ‖F n - F m‖ ^ 2 + 4 * E.α * R ^ 2 * (∫ t in Ioo a b, ‖k n t - k m t‖) ^ 2 ≤ S (n, m)
    dsimp only [S]
    gcongr
  constructor
  · apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      (hB.eventually (eventually_lt_nhds (mul_pos (sq_pos_of_pos E.α_pos) (sq_pos_of_pos hε))))
    refine ⟨N, ?_⟩
    intro n hn m hm
    rw [dist_eq_norm]
    have hb := (hbounds n m).1
    have hs := hN n m hn hm
    have hsmall : ‖U n - U m‖ ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos E.α_pos]
    nlinarith [norm_nonneg (U n - U m)]
  · apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      (hS.eventually (eventually_lt_nhds (mul_pos E.α_pos (sq_pos_of_pos hε))))
    refine ⟨N, ?_⟩
    intro n hn m hm t ht
    rw [dist_eq_norm]
    have hb := (hbounds n m).2 t ht
    have hs := hN n m hn hm
    have hsmall : ‖h n t - h m t‖ ^ 2 < ε ^ 2 := by nlinarith [E.α_pos]
    nlinarith [norm_nonneg (h n t - h m t)]


end MathLeanDirichletHeatKernelBounds.Internal.Variational
