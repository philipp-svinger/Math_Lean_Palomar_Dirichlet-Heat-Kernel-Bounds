/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TimePrimitivePublicSolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-! A scalar L² source envelope bounds an actual zero-data public solution.
The barrier is the literal scalar time primitive on every spatial section.
Only its bounded-domain trace is put in L²; no global L² constant is used. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- Actual buffered public comparison with the primitive of a nonnegative
scalar source envelope. The first conclusion concerns the given continuous
trace, the second the original interior function, and the last the original
whole-space representative with its zero exterior values. -/
theorem publicWeak_zeroData_source_bound {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (u f : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (hinitial : h a = 0)
    (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hg0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ g t)
    (hf : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), |f z| ≤ g z.1) :
    (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D,
      |(h t : Space d → ℝ) x| ≤ ∫ τ in a..t, g τ) ∧
    (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D),
      |u z| ≤ ∫ τ in a..z.1, g τ) ∧
    eLpNorm u ∞ (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ≤
      ENNReal.ofReal (∫ t in Ioo a b, g t) := by
  let I : Set ℝ := Ioo a b
  let B : ℝ → ℝ := fun t => ∫ τ in a..t, g τ
  let v : SpaceTime d → ℝ := fun z => B z.1
  let fB : SpaceTime d → ℝ := fun z => g z.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hgInt : Integrable g (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
  have hB0 (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ B t := by
    have hsub : Ioo a t ⊆ I := Ioo_subset_Ioo le_rfl ht.2
    have hnonneg : ∀ᵐ τ ∂volume.restrict (Ioo a t), 0 ≤ g τ :=
      ae_restrict_of_ae_restrict_of_subset hsub hg0
    change 0 ≤ ∫ τ in a..t, g τ
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae hnonneg
  have hBupper (t : ℝ) (ht : t ∈ Icc a b) : B t ≤ ∫ τ in I, g τ := by
    change (∫ τ in a..t, g τ) ≤ ∫ τ in I, g τ
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hgInt hg0 (Ioo_subset_Ioo le_rfl ht.2).eventuallySubset
  have htotal0 : 0 ≤ ∫ τ in I, g τ := integral_nonneg_of_ae hg0
  have hBcont : ContinuousOn B (Icc a b) := (timePrimitive_continuousOn_zero hab g hg).1
  have hBweak : IsWeakSolution s K I D v fB :=
    publicWeak_timePrimitive_spatial_const hd hs0 hs1 hab D hD hbD g hg K
  let e : Lp ℝ 2 (volume.restrict D) := boundedDomainConstantL2 D hbD 1
  let hB : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => B t • e
  have he : (e : Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => (1 : ℝ)) :=
    boundedDomainConstantL2_ae D hbD 1
  have hBrep (t : ℝ) : (hB t : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun _ => B t) := by
    filter_upwards [Lp.coeFn_smul (B t) e, he] with x hx hxe
    simpa only [Pi.smul_apply, smul_eq_mul, hxe, mul_one] using hx
  have hBcontH : ContinuousOn hB (Icc a b) := hBcont.smul continuousOn_const
  have hBinitial : hB a = 0 := by
    change (∫ τ in a..a, g τ) • e = 0
    rw [intervalIntegral.integral_same, zero_smul]
  have hBtrace : ∀ᵐ t ∂volume.restrict I,
      (hB t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x)) :=
    Eventually.of_forall hBrep
  have hinitOrder : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hB a : Space d → ℝ) := by
    rw [hinitial, hBinitial]
  have hfUpper : f ≤ᵐ[volume.restrict (I ×ˢ D)] fB := by
    filter_upwards [hf] with z hz
    exact (le_abs_self (f z)).trans hz
  have hExtUpper : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v := by
    filter_upwards [hzero, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz hzI
    change u z ≤ B z.1
    rw [hz]
    exact hB0 z.1 (Ioo_subset_Icc_self hzI.1)
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hupper := weakSubSup_buffered_comparison hd s a b hs0 hs1 hab D u v f fB
    (weakSolution_isWeakSubsolution hu) (weakSolution_isWeakSupersolution hBweak)
    hfUpper hExtUpper h hB hcont hBcontH htrace hBtrace hinitOrder
    hLambda0 hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
  have huNeg : IsWeakSolution s K I D (fun z => -u z) (fun z => -f z) :=
    publicWeak_neg s K I D u f hu
  have hNegTrace : ∀ᵐ t ∂volume.restrict I,
      ((-h t : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => -u (t, x)) := by
    filter_upwards [htrace] with t ht
    filter_upwards [Lp.coeFn_neg (h t), ht] with x hx hxt
    simpa only [Pi.neg_apply, hxt] using hx
  have hNegInit : ((-h a : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hB a : Space d → ℝ) := by
    rw [hinitial, hBinitial, neg_zero]
  have hfLower : (fun z => -f z) ≤ᵐ[volume.restrict (I ×ˢ D)] fB := by
    filter_upwards [hf] with z hz
    exact (neg_le_abs (f z)).trans hz
  have hExtLower : (fun z => -u z) ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v := by
    filter_upwards [hzero, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz hzI
    change -u z ≤ B z.1
    simpa only [hz, Pi.zero_apply, neg_zero] using hB0 z.1 (Ioo_subset_Icc_self hzI.1)
  have hlower := weakSubSup_buffered_comparison hd s a b hs0 hs1 hab D
    (fun z => -u z) v (fun z => -f z) fB
    (weakSolution_isWeakSubsolution huNeg) (weakSolution_isWeakSupersolution hBweak)
    hfLower hExtLower (fun t => -h t) hB hcont.neg hBcontH hNegTrace hBtrace hNegInit
    hLambda0 hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
  have htraceBound : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D,
      |(h t : Space d → ℝ) x| ≤ B t := by
    intro t ht
    filter_upwards [hupper.1 t ht, hlower.1 t ht, Lp.coeFn_neg (h t), hBrep t]
      with x hxUpper hxLower hxNeg hxB
    have hUp : (h t : Space d → ℝ) x ≤ B t := hxUpper.trans_eq hxB
    have hNegValue : ((-h t : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) x =
        -(h t : Space d → ℝ) x := by
      simpa only [Pi.neg_apply] using hxNeg
    have hLo : -(h t : Space d → ℝ) x ≤ B t :=
      (hNegValue.symm.le.trans hxLower).trans_eq hxB
    exact abs_le.mpr ⟨by simpa only [neg_neg] using neg_le_neg hLo, hUp⟩
  have hbound : ∀ᵐ z ∂volume.restrict (I ×ˢ D), |u z| ≤ B z.1 := by
    filter_upwards [hupper.2, hlower.2] with z hzUpper hzLower
    exact abs_le.mpr ⟨by simpa only [neg_neg] using neg_le_neg hzLower, hzUpper⟩
  have hinsideTotal : ∀ᵐ z ∂volume.restrict (I ×ˢ D), |u z| ≤ ∫ τ in I, g τ := by
    filter_upwards [hbound, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet)]
      with z hz hzI
    exact hz.trans (hBupper z.1 (Ioo_subset_Icc_self hzI.1))
  have houtsideTotal : ∀ᵐ z ∂volume.restrict (I ×ˢ Dᶜ), |u z| ≤ ∫ τ in I, g τ := by
    filter_upwards [hzero] with z hz
    simpa only [hz, Pi.zero_apply, abs_zero] using htotal0
  have hcover : (I ×ˢ D) ∪ (I ×ˢ Dᶜ) = I ×ˢ (univ : Set (Space d)) := by
    rw [← Set.prod_union, union_compl_self]
  have hglobalTotal : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))),
      |u z| ≤ ∫ τ in I, g τ := by
    rw [← hcover]
    exact (ae_restrict_union_iff _ _ _).2 ⟨hinsideTotal, houtsideTotal⟩
  refine ⟨htraceBound, hbound, ?_⟩
  rw [eLpNorm_exponent_top hu.2.2.2.1]
  exact eLpNormEssSup_le_of_ae_bound
    (hglobalTotal.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
