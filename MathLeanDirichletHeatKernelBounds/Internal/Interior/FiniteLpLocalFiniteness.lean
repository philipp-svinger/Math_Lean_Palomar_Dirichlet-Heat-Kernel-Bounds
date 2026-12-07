/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL2LocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IndicatorLpSourceBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SharpCutoffMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.L2TimeTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Qualitative local boundedness with an actual finite-Lᵖ ordinary tail.
The residual after the original-kernel sharp cutoff has a global mixed
L∞ₜL²ₓ class, hence a bounded ordinary tail; no original supremum is supplied. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal Topology

private theorem finiteLpFiniteness_source_cancel {α : Type*} (f F : α → ℝ) :
    (fun z => (f z + F z) - F z) = f := by
  funext z
  ring

/-- Use the extended-valued essential-supremum bound directly, rather than a
real-valued Lᵖ API, for the actual ordinary-tail function. -/
private theorem finiteLpFiniteness_enorm_height (μ : Measure ℝ) (g : ℝ → ℝ≥0∞)
    (hg : eLpNorm g ∞ μ < ∞) :
    ∀ᵐ t ∂μ, g t ≤ ENNReal.ofReal (eLpNorm g ∞ μ).toReal := by
  have hm : MemLp g ∞ μ := (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2 hg
  have hbound : ∀ᵐ t ∂μ, g t ≤ eLpNorm g ∞ μ := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    simpa only [eNorm_eq_self] using eNorm_ae_le_eLpNormEssSup g μ
  rw [ENNReal.ofReal_toReal hg.ne]
  exact hbound

/-- Actual essential boundedness of the original public representative on
Q(0,0,1/3), assuming a finite temporal Lᵖ ordinary tail, p ≥ 2. This is
qualitative finiteness, not a quantitative L¹ estimate or Hölder conclusion. -/
theorem publicWeak_finiteLp_tail_unit_third_finite
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0)
    (hf : mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞)
    (htail : tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞) :
    eLpNorm u ∞ (volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3 : ℝ))) < ∞ := by
  let R : ℝ := 6 / 9
  let a : ℝ := -(R ^ (2 * s))
  let I : Set ℝ := Ioo a 0
  let Iunit : Set ℝ := Ioo (-1) 0
  let B1 : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let BR : Set (Space d) := Metric.ball 0 R
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let D1 : Set (Space d) := Ω ∩ B1
  let E : Set (Space d) := Ω ∩ BR
  let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
  let F1 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let Q : Set (SpaceTime d) := centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3)
  have hR : 0 < R := by norm_num [R]
  have hRhalf : R / 2 = (1 / 3 : ℝ) := by norm_num [R]
  have hpow : R ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one hR.le (by norm_num [R]) (by positivity)
  have ha : a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hR _)
  have hlength : 0 - a ≤ 1 := by simpa only [a, sub_neg_eq_add, zero_add] using hpow
  have hIunit : I ⊆ Iunit := by
    intro t ht
    exact ⟨(neg_le_neg hpow).trans_lt ht.1, ht.2⟩
  have hIeq : backwardInterval s 0 R = I := by
    simp only [backwardInterval, zero_sub, I, a]
  have hBRmeas : MeasurableSet BR := Metric.isOpen_ball.measurableSet
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ D1 := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by norm_num [R]) hx.2⟩
  have huI : IsWeakSolution s K I D1 u f :=
    IsWeakSolution.restrict_time s K Iunit I D1 u f hu isOpen_Ioo hIunit
  have htailI : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞ := by
    apply lt_of_le_of_lt _ htail
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hIunit le_rfl)
  have hfI : mixedLpNorm q r I D1 f < ∞ :=
    (mixedLpNorm_mono_time q r hIunit D1 f).trans_lt hf
  have hfRestrict := mixedLpNorm_spatial_mul_restrict_le q r I hEopen.measurableSet
    hED (fun _ : Space d => (1 : ℝ)) measurable_const
    (fun _ _ => by norm_num) f huI.2.2.2.2.1
  have hfE : mixedLpNorm q r I E f < ∞ := by
    have hle : mixedLpNorm q r I E f ≤ mixedLpNorm q r I D1 f := by
      simpa only [one_mul] using hfRestrict.2
    exact hle.trans_lt hfI
  have hzeroI : u =ᵐ[volume.restrict (I ×ˢ (B1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIunit Subset.rfl) hzero
  have hUbadSubset : I ×ˢ (U \ Ω) ⊆ I ×ˢ (B1 \ Ω) := by
    apply Set.prod_mono (subset_rfl : I ⊆ I)
    intro x hx
    exact ⟨Metric.ball_subset_ball (by norm_num : (7 / 9 : ℝ) ≤ 1) hx.1, hx.2⟩
  have hzeroU : u =ᵐ[volume.restrict (I ×ˢ (U \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hUbadSubset hzeroI
  have hu7 : IsWeakSolution s K I (Ω ∩ U) u f :=
    IsWeakSolution.restrict_space s K I D1 (Ω ∩ U) u f huI
      (hΩ.inter Metric.isOpen_ball) (fun x hx =>
        ⟨hx.1, Metric.ball_subset_ball (by norm_num : (7 / 9 : ℝ) ≤ 1) hx.2⟩)
  have hCutMixed : mixedLpNorm ∞ 2 I (univ : Set (Space d)) uCut < ∞ := by
    rw [mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior I Ω hΩ.measurableSet
      (7 / 9 : ℝ) 0 u hzeroU]
    exact hu7.2.2.2.2.2.1
  have hcutWeak : IsWeakSolution s K I E uCut (fun z => f z + F1 z) :=
    IsWeakSolution.exteriorCutoff_indicator_equation hd hs0 hs1 hK hlambda hLambda
      p hp I measure_Ioo_lt_top Ω hΩ u f huI htailI
  have auxiliary := indicatorCutoffSource_zeroData_mixedLp_bound hd hs0 hs1
    hlambda hLambda hlambda
  refine auxiliary.elim ?_
  intro Cenergy hCenergy
  have solve := hCenergy.2 p hp Ω hΩ a 0 ha hlength K hK Lambda hLambda K hK
    u f huI htailI
  refine solve.elim ?_
  intro w hwExists
  refine hwExists.elim ?_
  intro h data
  have hw := data.1
  have hwPointZero := data.2.1
  have hwSup : eLpNorm w ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) < ∞ :=
    (data.2.2.2.2.2.2.2.2.2.2.2).trans_lt ENNReal.ofReal_lt_top
  have hwZero : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    have hmem : ∀ᵐ z ∂volume.restrict (I ×ˢ Eᶜ), z ∈ I ×ˢ Eᶜ :=
      ae_restrict_mem (measurableSet_Ioo.prod hEopen.measurableSet.compl)
    filter_upwards [hmem] with z hz
    exact hwPointZero z.1 z.2 hz.2
  have hwMixed : mixedLpNorm ∞ 2 I (univ : Set (Space d)) w < ∞ := by
    rw [mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I E hEopen.measurableSet w hwZero]
    exact hw.2.2.2.2.2.1
  let v : SpaceTime d → ℝ := fun z => uCut z - w z
  have hsub := publicWeakSolution_sub_sources hcutWeak hw
  have hsourceEq := finiteLpFiniteness_source_cancel f F1
  have hv : IsWeakSolution s K I E v f :=
    Eq.mp (congrArg (fun q : SpaceTime d → ℝ => IsWeakSolution s K I E v q) hsourceEq) hsub
  have hvMixed : mixedLpNorm ∞ 2 I (univ : Set (Space d)) v < ∞ :=
    mixedLpNorm_sub_lt_top ∞ 2 le_top (by norm_num) I univ
      hcutWeak.2.2.2.1 hw.2.2.2.1 hCutMixed hwMixed
  have hvZero : v =ᵐ[volume.restrict (I ×ˢ (BR \ Ω))] 0 := by
    have hBRbadSubset : I ×ˢ (BR \ Ω) ⊆ I ×ˢ (B1 \ Ω) := by
      apply Set.prod_mono (subset_rfl : I ⊆ I)
      intro x hx
      exact ⟨Metric.ball_subset_ball (by norm_num [R]) hx.1, hx.2⟩
    have huZeroSmall : u =ᵐ[volume.restrict (I ×ˢ (BR \ Ω))] 0 :=
      ae_restrict_of_ae_restrict_of_subset hBRbadSubset hzeroI
    have hmemSmall : ∀ᵐ z ∂volume.restrict (I ×ˢ (BR \ Ω)), z ∈ I ×ˢ (BR \ Ω) :=
      ae_restrict_mem (measurableSet_Ioo.prod (hBRmeas.diff hΩ.measurableSet))
    filter_upwards [huZeroSmall, hmemSmall] with z hz hmem
    have hxU : z.2 ∈ U := Metric.ball_subset_ball (by norm_num [R]) hmem.2.1
    have hxE : z.2 ∉ E := fun hx => hmem.2.2 hx.1
    change U.indicator (fun x => u (z.1, x)) z.2 - w z = 0
    simp only [Set.indicator_of_mem hxU, hz, hwPointZero z.1 z.2 hxE,
      Pi.zero_apply, sub_self]
  have hRegionSubset : I ×ˢ (BR \ E) ⊆ I ×ˢ (BR \ Ω) := by
    apply Set.prod_mono (subset_rfl : I ⊆ I)
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have hvRegionZero : v =ᵐ[volume.restrict (I ×ˢ (BR \ E))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hRegionSubset hvZero
  have hvRegional := publicWeak_localZero_regionalData hd hs0 a 0 K E BR v f hv
    hBRmeas hvRegionZero
  have _hvL2 : MemLp v 2 (volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 0 R)) := by
    simpa only [centeredCylinder, hIeq, Set.univ_inter] using hvRegional.1
  have htailFactory := ordinaryTailTimeNorm_top_le_global_mixed_top_two
    hd hs0 (show 0 < R / 2 by positivity) (0 : Space d)
  refine htailFactory.elim ?_
  intro Ctail hCtail
  have hvTailBound := hCtail.2 I v hv.2.2.2.1 hvMixed
  have hvTailFinite : tailTimeNorm ∞ I s (R / 2) 0 v < ∞ := hvTailBound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvMixed)
  let T : ℝ := (tailTimeNorm ∞ I s (R / 2) 0 v).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hvHeight : ∀ᵐ t ∂volume.restrict I, tail s (R / 2) 0 v t ≤ ENNReal.ofReal T :=
    finiteLpFiniteness_enorm_height (volume.restrict I) (fun t => tail s (R / 2) 0 v t) hvTailFinite
  have physical := publicWeak_physical_signed_L2_local_bound hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine physical.elim ?_
  intro C hC
  have hbound := hC.2 Ω hΩ K hK 0 0 R hR v f
    (by rw [hIeq]; exact hv) (by rw [hIeq]; exact hvZero) T hT
    (by rw [hIeq]; exact hfE) (by rw [hIeq]; exact hvHeight)
  let BV : ℝ := C * (R ^ (-(d : ℝ) / 2 - s) *
      (eLpNorm v 2 (volume.restrict
        (centeredCylinder s (univ : Set (Space d)) 0 0 R))).toReal + T +
    R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) *
      (mixedLpNorm q r I E f).toReal)
  have hvBound : ∀ᵐ z ∂volume.restrict Q, |v z| ≤ BV := by
    simpa only [hIeq, hRhalf] using hbound
  have hQmeas : MeasurableSet Q := by
    dsimp [Q, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQinR : Q ⊆ centeredCylinder s (univ : Set (Space d)) 0 0 R :=
    centeredCylinder_mono hs0 (by norm_num) (by norm_num [R])
  have hRinGlobal : centeredCylinder s (univ : Set (Space d)) 0 0 R ⊆
      I ×ˢ (univ : Set (Space d)) := by
    rw [centeredCylinder, hIeq]
    exact Set.prod_mono Subset.rfl (subset_univ _)
  have hQglobal := hQinR.trans hRinGlobal
  have hvQmeas : AEStronglyMeasurable v (volume.restrict Q) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono hQglobal le_rfl)
  have hvSup : MemLp v ∞ (volume.restrict Q) := memLp_top_of_bound hvQmeas BV
    (hvBound.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
  have hwSupGlobal : MemLp w ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
      (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 hwSup
  have hwSupQ : MemLp w ∞ (volume.restrict Q) :=
    hwSupGlobal.mono_measure (Measure.restrict_mono hQglobal le_rfl)
  have hsum : MemLp (fun z => v z + w z) ∞ (volume.restrict Q) := hvSup.add hwSupQ
  have hsumEq : (fun z => v z + w z) =ᵐ[volume.restrict Q] u := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hxThird : z.2 ∈ Metric.ball (0 : Space d) (1 / 3 : ℝ) := hz.2.2
    have hxU : z.2 ∈ U := Metric.ball_subset_ball (by norm_num) hxThird
    change uCut z - w z + w z = u z
    rw [sub_add_cancel]
    exact Set.indicator_of_mem hxU _
  exact (MemLp.ae_eq hsumEq hsum).eLpNorm_lt_top

end MathLeanDirichletHeatKernelBounds.Internal.Interior
