/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TimePrimitivePublicSolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal exterior-tail primitive for the modified positive levels in
Kassmann2024-v2-main.tex, lines 736–794. The source is constructed from the
original extended tail. The resulting globally shifted function may be signed.
No pointwise time trace of the original weak representative is asserted.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- A scalar L² function, lifted constantly in space, has finite mixed 2,∞
norm on any spatial set. A zero spatial measure is handled explicitly. -/
private theorem primitiveShift_mixed_two_top_const {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict I)) :
    mixedLpNorm 2 ∞ I D (fun z => g z.1) < ∞ := by
  let ν : Measure (Space d) := volume.restrict D
  by_cases hν : ν = 0
  · simp only [mixedLpNorm]
    change eLpNorm (fun t => eLpNorm (fun _ : Space d => g t) ∞ ν)
      2 (volume.restrict I) < ∞
    simp only [hν, eLpNorm_measure_zero, eLpNorm_fun_zero]
    exact ENNReal.zero_lt_top
  · have hslice (t : ℝ) : eLpNorm (fun _ : Space d => g t) ∞ ν = ‖g t‖ₑ := by
      rw [eLpNorm_const (g t) (by simp) hν]
      simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
    change eLpNorm (fun t => eLpNorm (fun _ : Space d => g t) ∞ ν)
      2 (volume.restrict I) < ∞
    simp_rw [hslice]
    rw [eLpNorm_eNorm g hg.aestronglyMeasurable]
    exact hg.eLpNorm_lt_top

/-- Bounded time-dependent constant shifts preserve the actual real-tail L²
class. Extended-tail finiteness is proved before any use of `toReal`.
The hypotheses are analytic data, all discharged by the public producer below. -/
private theorem primitiveShift_tail_two {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (I : Set ℝ)
    (hIfin : (volume : Measure ℝ) I < ∞)
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (H : ℝ → ℝ) (hHm : AEStronglyMeasurable H (volume.restrict I))
    (A : ℝ) (hA : 0 ≤ A)
    (hH : ∀ᵐ t ∂volume.restrict I, |H t| ≤ A)
    (x₀ : Space d) (r : ℝ) (hr : 0 < r)
    (hfin : ∀ᵐ t ∂volume.restrict I, tail s r x₀ u t < ∞)
    (hL2 : MemLp (fun t => (tail s r x₀ u t).toReal) 2 (volume.restrict I)) :
    (∀ᵐ t ∂volume.restrict I, tail s r x₀ (fun z => u z - H z.1) t < ∞) ∧
      MemLp (fun t => (tail s r x₀ (fun z => u z - H z.1) t).toReal)
        2 (volume.restrict I) := by
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hIfin.ne
  let κ : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball 0 1) / (2 * s)
  have hκ : 0 ≤ κ := (tail_radial_coefficient_pos hd hs).le
  let C : ℝ := A * κ
  have hC : 0 ≤ C := mul_nonneg hA hκ
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have hb : ∀ᵐ t ∂volume.restrict I,
      tail s r x₀ u t < ∞ ∧
      tail s r x₀ (fun z => u z - H z.1) t < ∞ ∧
      tail s r x₀ (fun z => u z - H z.1) t ≤
        tail s r x₀ u t + ENNReal.ofReal C := by
    filter_upwards [hslices, hfin, hH] with t ht hft hHt
    have hslice : AEMeasurable (fun x => u (t, x)) volume :=
      ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
    have hconst : tail s r x₀ (fun _ : SpaceTime d => -H t) t ≤
        ENNReal.ofReal C := by
      rw [tail_const_eq hd hs r hr x₀ (-H t) t, abs_neg]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHt hκ)
    have htri : tail s r x₀ (fun z => u z - H z.1) t ≤
        tail s r x₀ u t + tail s r x₀ (fun _ : SpaceTime d => -H t) t := by
      simpa only [sub_eq_add_neg, tail] using
        tail_add_le_ae s r x₀ (u := u) (v := fun z => -H z.1)
          t hslice (show AEMeasurable (fun _ : Space d => -H t) volume from aemeasurable_const)
    have hbound := htri.trans (add_le_add le_rfl hconst)
    exact ⟨hft, hbound.trans_lt
      (ENNReal.add_lt_top.mpr ⟨hft, ENNReal.ofReal_lt_top⟩), hbound⟩
  -- Choose a measurable scalar model only inside this proof. The literal
  -- shifted function and its tail are recovered by AE slice congruence.
  let J : ℝ → ℝ := hHm.mk H
  have hJ : Measurable J := hHm.measurable_mk
  have hV : Measurable (fun z : SpaceTime d => U z - J z.1) :=
    hU.sub (hJ.comp measurable_fst)
  have hSm : AEStronglyMeasurable
      (fun t => (tail s r x₀ (fun z => u z - H z.1) t).toReal)
      (volume.restrict I) := by
    apply ((measurable_tail_time s r x₀ hV).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hslices, hHm.ae_eq_mk] with t ht hHt
    have heq : (fun x => u (t, x) - H t) =ᵐ[volume]
        (fun x => U (t, x) - J t) := by
      filter_upwards [ht] with x hx
      rw [hx, hHt]
    exact congrArg ENNReal.toReal (tail_congr_ae s r x₀ t heq).symm
  have hmajor : MemLp (fun t => (tail s r x₀ u t).toReal + C)
      2 (volume.restrict I) := hL2.add (memLp_const C)
  refine ⟨hb.mono (fun _ ht => ht.2.1), hmajor.mono' hSm ?_⟩
  filter_upwards [hb] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_lt_top.mpr ⟨ht.1, ENNReal.ofReal_lt_top⟩).ne ht.2.2
  rw [ENNReal.toReal_add ht.1.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hC] at hreal
  exact hreal

/-- The actual exterior-tail primitive and all weak/source/tail data required
for subsequent positive weighted testing. The arbitrary coefficient `c` is
fixed before the solution; no shifted equation, forcing bound, or shifted
finite-tail premise is supplied. The original extended p-tail may have p=∞.
Global AE nonnegativity is retained as the source setting, although this
construction itself also works for signed original weak solutions. -/
theorem publicWeak_original_tailPrimitive_shift_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) (hc : 0 ≤ c) (K : Kernel d) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1) 0)
      (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0))
    (_hu0 : ∀ᵐ z ∂volume.restrict
      ((Ioo (-1) 0) ×ˢ (univ : Set (Space d))), 0 ≤ u z)
    (pTail : ℝ≥0∞) (hpTail : 2 ≤ pTail)
    (htail : tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞) :
    let I : Set ℝ := Ioo (-1) 0
    let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
    let H : ℝ → ℝ := fun t => c * ∫ τ in (-1 : ℝ)..t, T τ
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    (∀ᵐ t ∂volume.restrict I, tail s 1 0 u t < ∞) ∧
    MemLp T 2 (volume.restrict I) ∧
    ContinuousOn H (Icc (-1) 0) ∧
    H (-1) = 0 ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t ∧ H t ≤ c * ∫ τ in I, T τ) ∧
    IsWeakSolution s K I (Metric.ball 0 (16 / 7)) v (fun z => -c * T z.1) ∧
    IsWeakSolution s K I (Metric.ball 0 1) v (fun z => -c * T z.1) ∧
    mixedLpNorm 2 ∞ I (Metric.ball (0 : Space d) 1) (fun z : SpaceTime d => -c * T z.1) < ∞ ∧
    (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) 0 v t < ∞) ∧
    MemLp (fun t => (tail s (1 / 2) 0 v t).toReal) 2 (volume.restrict I) := by
  let I : Set ℝ := Ioo (-1) 0
  let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
  let H : ℝ → ℝ := fun t => c * ∫ τ in (-1 : ℝ)..t, T τ
  let v : SpaceTime d → ℝ := fun z => u z - H z.1
  change (∀ᵐ t ∂volume.restrict I, tail s 1 0 u t < ∞) ∧ _
  have hab : (-1 : ℝ) < 0 := by norm_num
  have horiginal := publicWeak_physical_ordinaryTail_memLp_two hd hs0
    (-1) 0 (0 : Space d) (16 / 7) (by norm_num) K u (fun _ => 0) hu
    pTail hpTail (by
      simpa only [show ((16 / 7 : ℝ) / 2) = (8 / 7 : ℝ) by norm_num] using htail)
  obtain ⟨hTfin, hT2⟩ := horiginal 0 1 (by norm_num)
  obtain ⟨hhalfFin, hhalf2⟩ := horiginal 0 (1 / 2) (by norm_num)
  change MemLp T 2 (volume.restrict I) at hT2
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hTint : IntegrableOn T I :=
    memLp_one_iff_integrable.mp (hT2.mono_exponent (by norm_num))
  have hTI : IntervalIntegrable T volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hTint
  have hTnonneg (t : ℝ) : 0 ≤ T t := ENNReal.toReal_nonneg
  have hHcont : ContinuousOn H (Icc (-1) 0) :=
    continuousOn_const.mul (timePrimitive_continuousOn_zero hab T hT2).1
  have hHbounds (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      0 ≤ H t ∧ H t ≤ c * ∫ τ in I, T τ := by
    have hlo : 0 ≤ ∫ τ in (-1 : ℝ)..t, T τ :=
      intervalIntegral.integral_nonneg_of_forall ht.1 hTnonneg
    have hhi : (∫ τ in (-1 : ℝ)..t, T τ) ≤ ∫ τ in (-1 : ℝ)..0, T τ :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall hTnonneg) hTI
    have htotal : (∫ τ in (-1 : ℝ)..0, T τ) = ∫ τ in I, T τ := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact ⟨mul_nonneg hc hlo,
      mul_le_mul_of_nonneg_left (hhi.trans_eq htotal) hc⟩
  have hg2 : MemLp (fun t => c * T t) 2 (volume.restrict I) := hT2.const_mul c
  have hprimitive := publicWeak_timePrimitive_spatial_const hd hs0 hs1 hab
    (Metric.ball (0 : Space d) (16 / 7)) Metric.isOpen_ball Metric.isBounded_ball
    (fun t => c * T t) hg2 K
  have hprimitive' : IsWeakSolution s K I (Metric.ball 0 (16 / 7))
      (fun z => H z.1) (fun z => c * T z.1) := by
    simpa only [intervalIntegral.integral_const_mul] using hprimitive
  have hv : IsWeakSolution s K I (Metric.ball 0 (16 / 7)) v
      (fun z => -c * T z.1) := by
    simpa only [zero_sub, neg_mul] using publicWeakSolution_sub_sources hu hprimitive'
  have hv1 : IsWeakSolution s K I (Metric.ball 0 1) v
      (fun z => -c * T z.1) :=
    IsWeakSolution.restrict_space s K I (Metric.ball 0 (16 / 7))
      (Metric.ball 0 1) v (fun z => -c * T z.1) hv Metric.isOpen_ball
      (Metric.ball_subset_ball (by norm_num))
  have hf : mixedLpNorm 2 ∞ I (Metric.ball (0 : Space d) 1)
      (fun z => -c * T z.1) < ∞ :=
    primitiveShift_mixed_two_top_const I (Metric.ball 0 1)
      (fun t => -c * T t) (hT2.const_mul (-c))
  let A : ℝ := c * ∫ τ in I, T τ
  have hA : 0 ≤ A := mul_nonneg hc (integral_nonneg hTnonneg)
  have hHm : AEStronglyMeasurable H (volume.restrict I) :=
    hHcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hHbound : ∀ᵐ t ∂volume.restrict I, |H t| ≤ A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := hHbounds t (Ioo_subset_Icc_self ht)
    exact (abs_of_nonneg hb.1).trans_le hb.2
  have hvtail := primitiveShift_tail_two hd hs0 I measure_Ioo_lt_top u
    hu.2.2.2.1 H hHm A hA hHbound (0 : Space d) (1 / 2)
    (by norm_num) hhalfFin hhalf2
  exact ⟨hTfin, hT2, hHcont, by simp only [intervalIntegral.integral_same, mul_zero],
    hHbounds, hv, hv1, hf, hvtail.1, hvtail.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
