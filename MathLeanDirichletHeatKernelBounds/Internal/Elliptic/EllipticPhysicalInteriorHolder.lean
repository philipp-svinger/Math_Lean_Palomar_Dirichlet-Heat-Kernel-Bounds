/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A physical-scale spatial interior Holder estimate for stationary solutions. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal

private theorem elliptic_physical_stationary_tail_eq
    {d : ℕ} {a b s R : ℝ} (hab : a < b) (x₀ : Space d)
    (f : Space d → ℝ) :
    tailTimeNorm ∞ (Ioo a b) s R x₀ (fun z => f z.2) =
      tail s R x₀ (fun z => f z.2) 0 := by
  have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr hab))
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s R x₀ (fun z => f z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  simp

/-- Transfer a spatially normalized Holder bound from a continuous spacetime
representative to one spatial representative on a genuine time slice. -/
private theorem exists_stationary_spatial_holder_slice_normalized
    {d : ℕ} {a b R A gamma scale : ℝ} (hab : a < b) (x₀ : Space d)
    (f : Space d → ℝ)
    (v : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ R} → ℝ)
    (hv : Continuous v)
    (hae : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ R}
      ∂(volume : Measure (SpaceTime d)).comap Subtype.val, f z.val.2 = v z)
    (hbound : ∀ t (ht : t ∈ Ioc a b),
      ∀ x (hx : x ∈ Metric.ball x₀ R), ∀ y (hy : y ∈ Metric.ball x₀ R),
      |v ⟨(t, x), ht, hx⟩ - v ⟨(t, y), ht, hy⟩| ≤ A * (‖x - y‖ / scale) ^ gamma) :
    ∃ w : {x : Space d // x ∈ Metric.ball x₀ R} → ℝ,
      Continuous w ∧
      (∀ᵐ x : {x : Space d // x ∈ Metric.ball x₀ R}
        ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
      ∀ x y, |w x - w y| ≤ A * (‖x.val-y.val‖ / scale) ^ gamma := by
  have hmeas : MeasurableSet (Ioc a b ×ˢ Metric.ball x₀ R) :=
    measurableSet_Ioc.prod measurableSet_ball
  have hamb : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioc a b ×ˢ Metric.ball x₀ R),
      ∀ hz : z ∈ Ioc a b ×ˢ Metric.ball x₀ R, f z.2 = v ⟨z,hz⟩ := by
    apply (ae_restrict_iff_subtype hmeas).mpr
    filter_upwards [hae] with z hz
    intro hmem
    exact hz
  have hslices := ae_slices_of_ae_spacetime_restrict hamb
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b),
      t ∈ Ioc a b ∧ ∀ᵐ x ∂(volume : Measure (Space d)).restrict (Metric.ball x₀ R),
        ∀ hz : (t,x) ∈ Ioc a b ×ˢ Metric.ball x₀ R, f x = v ⟨(t,x),hz⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hslices] with t ht hs
    exact ⟨ht, hs⟩
  have hnonzero : (volume : Measure ℝ).restrict (Ioc a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioc, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr hab))
  let : NeZero ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨hnonzero⟩
  obtain ⟨t, ht, hslice⟩ := Filter.Eventually.exists hgood
  let w : {x : Space d // x ∈ Metric.ball x₀ R} → ℝ :=
    fun x => v ⟨(t,x.val),ht,x.property⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · exact hv.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk
      (fun x => ⟨ht,x.property⟩))
  · have hwambient : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (Metric.ball x₀ R),
        ∀ hx : x ∈ Metric.ball x₀ R, f x = w ⟨x,hx⟩ := by
      filter_upwards [hslice] with x hx
      intro hmem
      exact hx ⟨ht,hmem⟩
    have hwsub := (ae_restrict_iff_subtype measurableSet_ball).mp hwambient
    filter_upwards [hwsub] with x hx
    exact hx x.property
  · intro x y
    exact hbound t ht x.val x.property y.val y.property

/-- A stationary translation-invariant interaction lift on `B(x₀,2R)` has a
continuous C^s representative on `B(x₀,ρR)`, with the estimate at physical
scale. The constants are selected before the kernel, center, radius, lift,
and amplitude. -/
theorem elliptic_physical_interior_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ f : Variational.InteractionLift d s (ball x₀ (2 * R)),
      (∀ p : HsZero d s (ball x₀ (2 * R)),
        energyForm (fun _ => K0) 0 f (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * R)), |f x| ≤ M) →
      ∃ w : {x : Space d // x ∈ ball x₀ (rho * R)} → ℝ,
        Continuous w ∧
        (∀ᵐ x : {x : Space d // x ∈ ball x₀ (rho * R)}
          ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
        ∀ x y, |w x - w y| ≤
          C * (M + (tail s R x₀ (fun z => f z.2) 0).toReal) *
            (‖x.val-y.val‖ / R) ^ s := by
  obtain ⟨tau,rho,C,htau,_,hrho,hrho1,hC,hHigher⟩ :=
    Interior.publicWeak_physical_higher_parabolic_holder_closedTop_exists hd hs hs1
      hlower hupper s hs (lt_min (by linarith only [hs]) hs1)
  refine ⟨rho,C,hrho,hrho1,hC,?_⟩
  intro K0 hK htrans x₀ R hR f hform M hM hlocal
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR (2 * s)
  have hfullTime : (0 : ℝ) - R ^ (2 * s) < 0 := by
    linarith only [hRpow]
  have hf0 : MemLp (0 : Space d → ℝ) 2 (volume.restrict (ball x₀ (2 * R))) :=
    MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0)
      (Ioo (0 - R ^ (2 * s)) 0) (ball x₀ (2 * R))
      (fun z => f z.2) 0 := by
    apply Variational.stationary_isWeakSolution_of_energyForm_eq hd hs hs1
      hfullTime _ isOpen_ball (isBounded_ball) K0 hK hlower hupper 0 hf0 f
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (Variational.energyTriple hd s hs hs1 (ball x₀ (2 * R)) isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      rw [hz]
      simp only [Variational.HilbertTriple.pivot_apply, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hlocalST : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (0 - R ^ (2 * s)) 0 ×ˢ ball x₀ (2 * R)), |f z.2| ≤ M := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hlocal
  have htailEq : tailTimeNorm ∞ (Ioo (0 - R ^ (2 * s)) 0) s R x₀
      (fun z => f z.2) = tail s R x₀ (fun z => f z.2) 0 :=
    elliptic_physical_stationary_tail_eq hfullTime x₀ f
  have htail : tailTimeNorm ∞ (Ioo (0 - R ^ (2 * s)) 0) s R x₀
      (fun z => f z.2) < ∞ := by
    rw [htailEq]
    exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs f.tail x₀ R hR
  have hscaled := hHigher 0 x₀ R hR (fun _ => K0) hK
    (fun z => f z.2) (by simpa using hweak)
    (fun _ x y a => htrans x y a) M hM
    (by simpa using hlocalST) (by simpa using htail)
  obtain ⟨v,hv,hae,hbound⟩ := hscaled
  have htime : (0 : ℝ) - tau * R ^ (2 * s) < 0 := by
    exact sub_neg.mpr (mul_pos htau hRpow)
  have hnormalizedBound : ∀ t (ht : t ∈ Ioc (0 - tau * R ^ (2 * s)) 0),
      ∀ x (hx : x ∈ ball x₀ (rho * R)),
      ∀ y (hy : y ∈ ball x₀ (rho * R)),
      |v ⟨(t,x),ht,hx⟩ - v ⟨(t,y),ht,hy⟩| ≤
        C * (M + (tail s R x₀ (fun z => f z.2) 0).toReal) * (‖x-y‖ / R) ^ s := by
    intro t ht x hx y hy
    have h := hbound ⟨(t,x),ht,hx⟩ ⟨(t,y),ht,hy⟩
    rw [htailEq] at h
    simpa only [sub_self, abs_zero, zero_div,
      Real.zero_rpow (div_pos hs (mul_pos (by norm_num : (0 : ℝ) < 2) hs)).ne',
      add_zero] using h
  have hslice := exists_stationary_spatial_holder_slice_normalized
    (R := rho * R) (scale := R) (A := C * (M + (tail s R x₀ (fun z => f z.2) 0).toReal))
    (gamma := s) htime x₀ f v hv hae hnormalizedBound
  exact hslice

end MathLeanDirichletHeatKernelBounds.Internal
