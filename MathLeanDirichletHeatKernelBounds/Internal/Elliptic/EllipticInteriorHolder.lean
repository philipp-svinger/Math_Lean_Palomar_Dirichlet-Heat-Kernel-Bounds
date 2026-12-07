/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySpatialHolderSlice
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A spatial interior C^s estimate for stationary translation-invariant equations.
The parabolic higher regularity estimate supplies the estimate; an actual good
time slice supplies the spatial representative. -/
@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal

private theorem ellipticHolder_stationary_tail_eq {d : ℕ} (s : ℝ)
    (f : Space d → ℝ) :
    tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 (fun z => f z.2) =
      tail s 1 0 (fun z => f z.2) 0 := by
  have hμ : (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    norm_num
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s 1 0 (fun z => f z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  simp

/-- Actual harmonic interaction lifts for a spatially translation-invariant
kernel have a continuous C^s representative on a universal smaller ball.
The local bound and original extended tail appear linearly. All constants
precede the kernel, unknown and its amplitude; no time endpoint is selected
from an almost-everywhere equality. -/
theorem elliptic_harmonic_interior_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ f : Variational.InteractionLift d s (ball (0 : Space d) 2),
      (∀ p : HsZero d s (ball (0 : Space d) 2),
        energyForm (fun _ => K0) 0 f (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2), |f x| ≤ M) →
      ∃ w : {x : Space d // x ∈ ball 0 rho} → ℝ,
        Continuous w ∧
        (∀ᵐ x : {x : Space d // x ∈ ball 0 rho}
          ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
        ∀ x y, |w x - w y| ≤
          C * (M + (tail s 1 0 (fun z => f z.2) 0).toReal) * ‖x.val-y.val‖ ^ s := by
  obtain ⟨tau,rho,C,htau,htau1,hrho,hrho1,hC,hHigher⟩ :=
    Interior.publicWeak_physical_higher_parabolic_holder_closedTop_exists hd hs hs1
      hlower hupper s hs (lt_min (by linarith only [hs]) hs1)
  refine ⟨rho,C,hrho,hrho1,hC,?_⟩
  intro K0 hK htrans f hform M hM hlocal
  have hf0 : MemLp (0 : Space d → ℝ) 2 (volume.restrict (ball (0 : Space d) 2)) :=
    MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0) (Ioo (-1 : ℝ) 0)
      (ball (0 : Space d) 2) (fun z => f z.2) 0 := by
    apply Variational.stationary_isWeakSolution_of_energyForm_eq hd hs hs1
      (by norm_num : (-1 : ℝ) < 0) _ isOpen_ball (isBounded_ball)
      K0 hK hlower hupper 0 hf0 f
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot : (Variational.energyTriple hd s hs hs1 (ball (0 : Space d) 2) isOpen_ball).pivot
        (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      rw [hz]
      simp only [Variational.HilbertTriple.pivot_apply, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hlocalST : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |f z.2| ≤ M := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hlocal
  have htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 (fun z => f z.2) < ∞ := by
    rw [ellipticHolder_stationary_tail_eq]
    exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs f.tail 0 1 (by norm_num)
  have hscaled := hHigher 0 0 1 (by norm_num) (fun _ => K0) hK
    (fun z => f z.2) (by simpa using hweak)
    (fun _ x y a => htrans x y a) M hM (by simpa using hlocalST)
    (by simpa using htail)
  simp only [Real.one_rpow, zero_sub] at hscaled
  have hdomain : rho * (1 : ℝ) = rho := mul_one rho
  obtain ⟨v,hv,hae,hbound⟩ := hscaled
  have htime : (0 : ℝ) - tau * 1 ^ (2*s) < 0 := by
    simpa only [Real.one_rpow, mul_one, zero_sub] using neg_neg_of_pos htau
  have hslice := exists_stationary_spatial_holder_slice
    (A := C * (M + (tail s 1 0 (fun z => f z.2) 0).toReal)) (gamma := s)
    htime 0 f v hv hae
  suffices hsliceBound : ∀ t (ht : t ∈ Ioc (0 - tau * 1 ^ (2*s)) 0),
      ∀ x (hx : x ∈ ball (0 : Space d) (rho*1)),
      ∀ y (hy : y ∈ ball (0 : Space d) (rho*1)),
      |v ⟨(t,x),ht,hx⟩ - v ⟨(t,y),ht,hy⟩| ≤
        C * (M + (tail s 1 0 (fun z => f z.2) 0).toReal) * ‖x-y‖ ^ s by
    rw [← mul_one rho]
    exact hslice hsliceBound
  intro t ht x hx y hy
  have h := hbound ⟨(t,x),ht,hx⟩ ⟨(t,y),ht,hy⟩
  simpa only [sub_self, abs_zero, zero_div, Real.zero_rpow (div_pos hs (mul_pos
    (by norm_num : (0 : ℝ) < 2) hs)).ne', add_zero, div_one,
    ellipticHolder_stationary_tail_eq] using h

end MathLeanDirichletHeatKernelBounds.Internal
