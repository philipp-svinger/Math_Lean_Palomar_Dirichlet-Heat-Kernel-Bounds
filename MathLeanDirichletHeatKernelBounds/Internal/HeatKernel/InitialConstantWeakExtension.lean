/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Primitive
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPublicSolutionOfTensor
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedRawFormTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

/-! Endpoint integration by parts for the scalar representatives used when
gluing a homogeneous weak solution to its continuous initial trace. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Filter AbsolutelyContinuousOnInterval
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Interval ContDiff ENNReal InnerProductSpace Topology

private theorem weightedTailNorm_le_one_of_ae_unit_range
    {d : ℕ} {s : ℝ} {v : Space d → ℝ}
    (hv : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x ∧ v x ≤ 1) :
    weightedTailNorm s v ≤ weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
  unfold weightedTailNorm
  apply lintegral_mono_ae
  filter_upwards [hv] with x hx
  have habs : |v x| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : -(1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  apply ENNReal.ofReal_le_ofReal
  rw [abs_one]
  exact div_le_div_of_nonneg_right habs (by positivity)

/-- Integration by parts on a closed time interval, retaining the left
endpoint term when the test vanishes only at the right endpoint. -/
private theorem absolutelyContinuous_interval_integral_by_parts_left_endpoint
    {a b : ℝ} (hab : a ≤ b) (F g : ℝ → ℝ)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hderiv : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      HasDerivAt F (g t) t)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηb : η b = 0) :
    -(∫ t in a..b, deriv η t * F t) =
      (∫ t in a..b, η t * g t) + η a * F a := by
  have hηC1 : ContDiffOn ℝ 1 η (uIcc a b) :=
    hη.contDiffOn.of_le (by simp)
  have hηAC : AbsolutelyContinuousOnInterval η a b :=
    hηC1.absolutelyContinuousOnInterval
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hηAC
  have hderivInt :
      ∫ t in a..b, deriv F t * η t = ∫ t in a..b, g t * η t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hderiv, Measure.ae_ne volume b]
      with t ht htb hmem
    have hmem' : t ∈ Ioc a b := by
      simpa [uIoc_of_le hab] using hmem
    have htIoo : t ∈ Ioo a b :=
      ⟨hmem'.1, lt_of_le_of_ne hmem'.2 htb⟩
    rw [(ht htIoo).deriv]
  rw [hderivInt] at hparts
  have hleft :
      (∫ t in a..b, F t * deriv η t) =
        ∫ t in a..b, deriv η t * F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hright :
      (∫ t in a..b, g t * η t) = ∫ t in a..b, η t * g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [hleft, hright, hηb, mul_comm (F a) (η a)] at hparts
  simp only [mul_zero, zero_sub] at hparts
  have hsum :
      (∫ t in a..b, deriv η t * F t) +
          (∫ t in a..b, η t * g t) = -(η a * F a) := by
    linarith only [hparts]
  linarith only [hsum]

private theorem absolutelyContinuousOnInterval_of_scalar_weak_derivative
    {a b : ℝ} (hab : a < b) (G g : ℝ → ℝ)
    (hG : ContinuousOn G (Icc a b)) (hg : IntegrableOn g (Ioo a b))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      -(∫ t in Ioo a b, deriv η t * G t) = ∫ t in Ioo a b, η t * g t) :
    AbsolutelyContinuousOnInterval G a b ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), HasDerivAt G (g t) t := by
  let P := dualPrimitive a g
  have hgI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg
  have hP := dualPrimitive_absolutelyContinuousOnInterval a b g hgI
  have hPd := dualPrimitive_ae_hasDerivAt a b hab.le g hgI
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hP.continuousOn
  have hdiff := hG.sub hPc
  have hweak (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
      (hηI : tsupport η ⊆ Ioo a b) :
      (∫ t in Ioo a b, deriv η t * (G t - P t)) = 0 := by
    have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha => (lt_irrefl a) (hηI ha).1)
    have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb => (lt_irrefl b) (hηI hb).2)
    have hp := absolutelyContinuous_interval_integral_by_parts_left_endpoint
      hab.le P g hP hPd η hη hηb
    simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      hηa, zero_mul, add_zero] at hp
    have hηd : ContinuousOn (deriv η) (Icc a b) :=
      (hη.continuous_deriv (by norm_num)).continuousOn
    have hIG : IntegrableOn (fun t => deriv η t * G t) (Icc a b) volume :=
      (hηd.mul hG).integrableOn_compact isCompact_Icc
    have hIP : IntegrableOn (fun t => deriv η t * P t) (Icc a b) volume :=
      (hηd.mul hPc).integrableOn_compact isCompact_Icc
    simp_rw [mul_sub]
    rw [integral_sub (hIG.mono_set Ioo_subset_Icc_self) (hIP.mono_set Ioo_subset_Icc_self)]
    linarith only [hp, hw η hη hc hηI]
  obtain ⟨c, hc⟩ := weakZero_ae_const a b hab (fun t => G t - P t)
    ((hdiff.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hweak
  have heq : EqOn (fun t => G t - P t) (fun _ => c) (Icc a b) :=
    Measure.eqOn_Icc_of_ae_eq volume hab.ne
      (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hc) hdiff continuousOn_const
  have hGP : EqOn G (fun t => P t + c) (Icc a b) := by
    intro t ht
    have hct := heq ht
    change G t - P t = c at hct
    linarith only [hct]
  have hcAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
    ContDiffOn.absolutelyContinuousOnInterval
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc a b))
  refine ⟨(hP.add hcAC).congr ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    change P t + c = G t
    exact (hGP ht').symm
  · filter_upwards [hPd, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hnear : G =ᶠ[𝓝 t] fun r => P r + c := by
      filter_upwards [show ∀ᶠ r in 𝓝 t, r ∈ Ioo a b from isOpen_Ioo.mem_nhds htI] with r hr
      exact hGP (Ioo_subset_Icc_self hr)
    exact (ht.add_const c).congr_of_eventuallyEq hnear

private theorem integral_split_at_initial {A a b : ℝ} (hA : A < a) (hab : a < b)
    (F L R : ℝ → ℝ) (hL : IntervalIntegrable L volume A a)
    (hR : IntervalIntegrable R volume a b)
    (hFL : EqOn F L (Ioo A a)) (hFR : EqOn F R (Ioo a b)) :
    (∫ t in Ioo A b, F t) = (∫ t in A..a, L t) + ∫ t in a..b, R t := by
  have hFL' : EqOn F L (uIoo A a) := by simpa only [uIoo_of_le hA.le] using hFL
  have hFR' : EqOn F R (uIoo a b) := by simpa only [uIoo_of_le hab.le] using hFR
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hA.trans hab).le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hL.congr_uIoo hFL'.symm) (hR.congr_uIoo hFR'.symm),
    intervalIntegral.integral_congr_Ioo_of_le hA.le hFL,
    intervalIntegral.integral_congr_Ioo_of_le hab.le hFR]

private theorem domainL2_inner_eq_public_spatial_integral
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (k : Lp ℝ 2 (volume.restrict D)) (v : Space d → ℝ)
    (hk : (k : Space d → ℝ) =ᵐ[volume.restrict D] v) (p : HsZero d s D) :
    inner ℝ k (HsZero.toL2Domain s D p) =
      ∫ x in D, v x * Hs.toL2 s (p : Hs d s) x := by
  rw [(domainL2_energyTest_pairing hD k v hk p).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := (volume : Measure (Space d)))
    (energyTestRep_spec hD p).1] with x hx
  rw [hx]

/-- A homogeneous solution with constant-one initial trace extends to earlier
times by the spatial constant one, with the same kernel. -/
theorem isWeakSolution_extend_constant_initial
    {d : ℕ} (hd : 0 < d) {s lower upper A a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : A < a) (hab : a < b) (D : Set (Space d))
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (hRange : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z ∧ u z ≤ 1)
    (hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict D))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hCont : ContinuousOn h (Icc a b))
    (hInit : h a = hOne.toLp (fun _ => 1))
    (hSection : ∀ t ∈ Ioo a b, (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) :
    IsWeakSolution s K (Ioo A b) D (fun z => if z.1 ≤ a then 1 else u z) 0 := by
  classical
  let W : SpaceTime d → ℝ := fun z => if z.1 ≤ a then 1 else u z
  have hD : IsOpen D := hu.2.1
  have hDb : Bornology.IsBounded D := hu.2.2.1
  have huM : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) := hu.2.2.2.1
  obtain ⟨U, hU, hDU, huE⟩ := hu.2.2.2.2.2.2.2.1
  have hLeft (t : ℝ) (ht : t ≤ a) : (fun x => W (t, x)) = fun _ => 1 := by
    funext x
    exact ite_eq_left ht
  have hRight (t : ℝ) (ht : a < t) : (fun x => W (t, x)) = fun x => u (t, x) := by
    funext x
    exact ite_eq_right ht.not_ge
  have hRightEq : W =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u :=
    ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ)
      (fun z hz => congrFun (hRight z.1 hz.1.1) z.2)
  have hLeftEq : (fun _ : SpaceTime d => (1 : ℝ)) =ᵐ[volume.restrict (Ioc A a ×ˢ univ)] W :=
    ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ)
      (fun z hz => (congrFun (hLeft z.1 hz.1.2) z.2).symm)
  have hSplit : Ioc A a ∪ Ioo a b = Ioo A b := Ioc_union_Ioo_eq_Ioo hA.le hab
  have hWM : AEStronglyMeasurable W (volume.restrict (Ioo A b ×ˢ univ)) := by
    rw [← hSplit, union_prod, aestronglyMeasurable_union_iff]
    exact ⟨aestronglyMeasurable_const.congr hLeftEq, huM.congr hRightEq.symm⟩
  have hWRange : ∀ᵐ z ∂volume.restrict (Ioo A b ×ˢ univ), 0 ≤ W z ∧ W z ≤ 1 := by
    rw [← hSplit, union_prod, ae_restrict_union_iff]
    constructor
    · filter_upwards [hLeftEq] with z hz
      rw [← hz]
      exact ⟨zero_le_one, le_rfl⟩
    · filter_upwards [hRightEq, hRange] with z hz hr
      rwa [hz]
  have hSub (I : Set ℝ) :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) ≤ volume.restrict (I ×ˢ univ) :=
    Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo A b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Ioo A b ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hWAbs : ∀ᵐ z ∂volume.restrict (Ioo A b ×ˢ D), |W z| ≤ 1 :=
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ D)) hWRange).mono
      fun _ hz => (abs_of_nonneg hz.1).trans_le hz.2
  have hWL2 : MemLp W 2 (volume.restrict (Ioo A b ×ˢ D)) :=
    MemLp.of_bound (hWM.mono_measure (hSub _)) 1 (by simpa only [Real.norm_eq_abs] using hWAbs)
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    MemLp.of_bound (huM.mono_measure (hSub _)) 1 <|
      (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ D)) hRange).mono
        fun z hz => by simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2
  have hWMixed (q : ℝ≥0∞) : mixedLpNorm q 2 (Ioo A b) D W < ⊤ := by
    apply (mixedLpNorm_le_const_of_ae_bound q 2 (Ioo A b) D
      (hWM.mono_measure (hSub _)) 1 hWAbs).trans_lt
    exact (memLp_const_eNorm (p := q) (μ := volume.restrict (Ioo A b))
      (c := eLpNorm (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict D))
      (by simpa only [eNorm_eq_self] using hOne.eLpNorm_lt_top.ne)).eLpNorm_lt_top
  have hWE : (∫⁻ t in Ioo A b, fractionalEnergy s D U (fun x => W (t, x))) < ⊤ := by
    have hEeq : (fun t => fractionalEnergy s D U (fun x => W (t, x))) =ᵐ[
        volume.restrict (Ioo A b)]
        (Ioo a b).indicator (fun t => fractionalEnergy s D U (fun x => u (t, x))) := by
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro t ht
      change fractionalEnergy s D U (fun x => W (t, x)) =
        (Ioo a b).indicator (fun r => fractionalEnergy s D U (fun x => u (r, x))) t
      by_cases hat : a < t
      · rw [hRight t hat, indicator_of_mem (show t ∈ Ioo a b from ⟨hat, ht.2⟩)]
      · have ht' : t ∉ Ioo a b := fun hmem => hat hmem.1
        rw [hLeft t (le_of_not_gt hat), indicator_of_notMem ht']
        simp [fractionalEnergy]
    rw [lintegral_congr_ae hEeq, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hA.le)]
    exact huE
  let M := weightedTailNorm s (fun _ : Space d => (1 : ℝ))
  have hM : M < ⊤ := weightedTailNorm_one_lt_top hd hs
  have hWeightRight : ∀ᵐ t ∂volume.restrict (Ioo a b),
      weightedTailNorm s (fun x => u (t, x)) ≤ M := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hRange] with t ht
    exact weightedTailNorm_le_one_of_ae_unit_range (by simpa only [Measure.restrict_univ] using ht)
  have hWeight : ∀ᵐ t ∂volume.restrict (Ioo A b), weightedTailNorm s (fun x => W (t, x)) ≤ M := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hWRange] with t ht
    exact weightedTailNorm_le_one_of_ae_unit_range (by simpa only [Measure.restrict_univ] using ht)
  have hWTail : (∫⁻ t in Ioo A b, weightedTailNorm s (fun x => W (t, x))) < ⊤ := by
    apply (lintegral_mono_ae hWeight).trans_lt
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hM measure_Ioo_lt_top
  obtain ⟨B, hB⟩ := buffered_raw_energyForm_l2_dual_exists hd hs hs₁ hlower hupper
    (Ioo a b) measure_Ioo_lt_top D U hD hDb hU hDU K hK u huM huL2 huE M hM hWeightRight
  apply buffered_isWeakSolution_of_tensor hd hs hs₁ hlower hupper (hA.trans hab)
    D U hD hDb hU hDU K hK W hWM hWL2 (hWMixed ∞) (hWMixed 2) hWE hWTail M hM hWeight
  intro η hη hηc hηI p
  let Q : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let G (t : ℝ) := inner ℝ (h t) (HsZero.toL2Domain s D p)
  let E (t : ℝ) := energyForm K t (fun x => u (t, x)) Q
  have hGc : ContinuousOn G (Icc a b) := hCont.inner continuousOn_const
  have hEqRight (t : ℝ) (ht : t ∈ Ioo a b) : G t = ∫ x in D, u (t, x) * Q x :=
    domainL2_inner_eq_public_spatial_integral hD.measurableSet (h t) _ (hSection t ht) p
  have hEqLeft : G a = ∫ x in D, (1 : ℝ) * Q x := by
    change inner ℝ (h a) (HsZero.toL2Domain s D p) = _
    rw [hInit]
    exact domainL2_inner_eq_public_spatial_integral hD.measurableSet _ _ hOne.coeFn_toLp p
  have hEi : IntegrableOn E (Ioo a b) := by
    have hBi : Integrable (B : ℝ → HsZero d s D →L[ℝ] ℝ) (volume.restrict (Ioo a b)) :=
      memLp_one_iff_integrable.mp ((Lp.memLp B).mono_exponent (by norm_num))
    exact (hBi.apply_continuousLinearMap p).congr (hB.mono fun t ht => ht p)
  have hWeak (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφI : tsupport φ ⊆ Ioo a b) :
      -(∫ t in Ioo a b, deriv φ t * G t) = ∫ t in Ioo a b, φ t * (-E t) := by
    have hPublic := publicWeak_tensor_identity hu p φ hφ hφc hφI
    have hTestRep := (energyTestRep_spec hD.measurableSet p).1
    have hTime :
        (∫ t in Ioo a b, deriv φ t * ∫ x in D, u (t, x) * energyTestRep p x) =
          ∫ t in Ioo a b, deriv φ t * G t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact congrArg (fun r : ℝ => deriv φ t * r)
        (domainL2_energyTest_pairing hD.measurableSet (h t) _ (hSection t ht) p).2.symm
    have hForm :
        (∫ t in Ioo a b, φ t * energyForm K t (fun x => u (t, x)) (energyTestRep p)) =
          ∫ t in Ioo a b, φ t * E t := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact congrArg (fun r : ℝ => φ t * r) (energyForm_congr_ae K t
        (EventuallyEq.rfl (f := fun x => u (t, x))) hTestRep)
    rw [hTime, hForm] at hPublic
    simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero] at hPublic
    simp only [mul_neg, integral_neg]
    linarith only [hPublic]
  obtain ⟨hGac, hGd⟩ :=
    absolutelyContinuousOnInterval_of_scalar_weak_derivative hab G (fun t => -E t) hGc hEi.neg hWeak
  have hηA : η A = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl A) (hηI h).1)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hηI h).2)
  have hIBP := absolutelyContinuous_interval_integral_by_parts_left_endpoint hab.le
    G (fun t => -E t) hGac hGd η hη hηb
  simp only [mul_neg, intervalIntegral.integral_neg] at hIBP
  have hηd := hη.continuous_deriv (by norm_num)
  have hηC1 : ContDiffOn ℝ 1 η (uIcc A a) := hη.contDiffOn.of_le (by simp)
  have hηAC := hηC1.absolutelyContinuousOnInterval
  have hPast : (∫ t in A..a, deriv η t * G a) = η a * G a := by
    rw [intervalIntegral.integral_mul_const, hηAC.integral_deriv_eq_sub, hηA, sub_zero]
  have hTime := integral_split_at_initial hA hab
    (fun t => deriv η t * ∫ x in D, W (t, x) * Q x)
    (fun t => deriv η t * G a) (fun t => deriv η t * G t)
    ((hηd.mul continuous_const).intervalIntegrable A a)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (((hηd.continuousOn.mul hGc).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self))
    (by
      intro t ht
      change deriv η t * (∫ x in D, W (t, x) * Q x) = deriv η t * G a
      simp only [W, ite_eq_left ht.2.le, hEqLeft])
    (by
      intro t ht
      change deriv η t * (∫ x in D, W (t, x) * Q x) = deriv η t * G t
      simp only [W, ite_eq_right ht.1.not_ge, hEqRight t ht])
  have hForm := integral_split_at_initial hA hab
    (fun t => η t * energyForm K t (fun x => W (t, x)) Q)
    (fun _ => 0) (fun t => η t * E t)
    (continuous_const.intervalIntegrable A a)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn hEi isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self))
    (by
      intro t ht
      change η t * energyForm K t (fun x => W (t, x)) Q = 0
      rw [hLeft t ht.2.le]
      simp [energyForm])
    (by
      intro t ht
      change η t * energyForm K t (fun x => W (t, x)) Q = η t * E t
      rw [hRight t ht.1])
  change -(∫ t in Ioo A b, deriv η t * ∫ x in D, W (t, x) * Q x) +
    (∫ t in Ioo A b, η t * energyForm K t (fun x => W (t, x)) Q) = 0
  rw [hTime, hForm, hPast, intervalIntegral.integral_zero, zero_add]
  linarith only [hIBP]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
