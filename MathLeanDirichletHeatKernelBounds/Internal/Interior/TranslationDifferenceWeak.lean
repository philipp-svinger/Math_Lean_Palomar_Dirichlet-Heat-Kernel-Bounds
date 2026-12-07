/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity

/-! Actual spatial-translation transport for the public weak equation with a
spatially translation-invariant kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal

/-- A simultaneous spatial translation leaves the full public weak solution
class invariant on every ball buffered inside the original ball. The second
conclusion is the genuine finite difference, and the last conclusion records
its genuine real scalar multiples. -/
theorem publicWeak_spatialTranslation_difference
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    {K : Kernel d} {I : Set ℝ} {x₀ : Space d} {R : ℝ} (_hR : 0 < R)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I (Metric.ball x₀ R) u (fun _ => 0))
    (htrans : ∀ (t : ℝ) (x y a : Space d),
      K t (x + a) (y + a) = K t x y)
    (h : Space d) {r : ℝ} (_hr : 0 < r) (hbuffer : r + ‖h‖ ≤ R) :
    IsWeakSolution s K I (Metric.ball x₀ r)
        (fun z => u (z.1, z.2 + h)) (fun _ => 0) ∧
      IsWeakSolution s K I (Metric.ball x₀ r)
        (fun z => u (z.1, z.2 + h) - u z) (fun _ => 0) ∧
      ∀ c : ℝ, IsWeakSolution s K I (Metric.ball x₀ r)
        (fun z => c * (u (z.1, z.2 + h) - u z)) (fun _ => 0) := by
  let hOne : (0 : ℝ) < 1 := zero_lt_one
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine 0 1 s hOne
  let S : Space d ≃ₜ Space d := spatialAffine h 1 hOne O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine 0 h 1 s hOne O
  let Dshift : Set (Space d) := S ⁻¹' Metric.ball x₀ R
  let uShift : SpaceTime d → ℝ := fun z => u (P z)
  have htime : T ⁻¹' I = I := by
    ext t
    simp [T, timeAffine_apply, Real.one_rpow]
  have hkernel : energyFormScaledKernel K s 0 h 1 hOne O = K := by
    funext t x y
    simp only [energyFormScaledKernel, timeAffine_apply, spatialAffine_apply]
    simp only [O, LinearIsometryEquiv.coe_refl, id_eq, Real.one_rpow, ENNReal.ofReal_one,
      one_mul, zero_add, one_smul]
    rw [add_comm h x, add_comm h y]
    exact htrans t x y h
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I
    (Metric.ball x₀ R) u (fun _ => 0) hu 0 h 1 1 hOne hOne O
  have huShift : IsWeakSolution s K I Dshift uShift (fun _ => 0) := by
    change IsWeakSolution s (energyFormScaledKernel K s 0 h 1 hOne O)
      (T ⁻¹' I) (S ⁻¹' Metric.ball x₀ R)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (1 ^ (2 * s) / 1) * (fun _ => (0 : ℝ)) (P z)) at hrescaled
    rw [hkernel, htime] at hrescaled
    simpa only [uShift, inv_one, one_mul, Real.one_rpow, div_one,
      Pi.zero_apply, mul_zero] using hrescaled
  have hP (t : ℝ) (x : Space d) : P (t, x) = (t, x + h) := by
    simp [P, spacetimeAffine, timeAffine_apply, spatialAffine_apply,
      O, Real.one_rpow, add_comm]
  have huShift_eq : uShift = (fun z => u (z.1, z.2 + h)) := by
    funext z
    rcases z with ⟨t, x⟩
    change u (P (t, x)) = u (t, x + h)
    rw [hP]
  have hshiftSubset : Metric.ball x₀ r ⊆ Dshift := by
    intro x hx
    change S x ∈ Metric.ball x₀ R
    have hxnorm : ‖x - x₀‖ < r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hSx : S x = h + x := by
      simp [S, spatialAffine_apply, O]
    have hnorm : ‖S x - x₀‖ ≤ ‖x - x₀‖ + ‖h‖ := by
      rw [hSx]
      calc
        ‖(h + x) - x₀‖ = ‖h + (x - x₀)‖ := by
          congr 1
          simp only [sub_eq_add_neg, add_assoc]
        _ = ‖(x - x₀) + h‖ := congrArg norm (add_comm h (x - x₀))
        _ ≤ ‖x - x₀‖ + ‖h‖ := norm_add_le _ _
    have hsmall : ‖S x - x₀‖ < R := by
      calc
        ‖S x - x₀‖ ≤ ‖x - x₀‖ + ‖h‖ := hnorm
        _ < r + ‖h‖ := by linarith only [hxnorm]
        _ ≤ R := hbuffer
    simpa only [Metric.mem_ball, dist_eq_norm] using hsmall
  have hrR : r ≤ R :=
    le_trans (le_add_of_nonneg_right (norm_nonneg h)) hbuffer
  have huShiftInner := IsWeakSolution.restrict s K I I Dshift
    (Metric.ball x₀ r) uShift (fun _ => 0) huShift hu.1 Subset.rfl
    isOpen_ball hshiftSubset
  rw [huShift_eq] at huShiftInner
  have huInner := IsWeakSolution.restrict s K I I (Metric.ball x₀ R)
    (Metric.ball x₀ r) u (fun _ => 0) hu hu.1 Subset.rfl
    isOpen_ball (Metric.ball_subset_ball hrR)
  have hdiff := publicWeakSolution_sub_sources huShiftInner huInner
  have hdiff0 : IsWeakSolution s K I (Metric.ball x₀ r)
      (fun z => u (z.1, z.2 + h) - u z) (fun _ => 0) := by
    simpa only [sub_self] using hdiff
  refine ⟨huShiftInner, hdiff0, ?_⟩
  intro c
  simpa only [Pi.zero_apply, mul_zero] using
    publicWeakSolution_const_mul_sources hdiff0 c

/-- The frozen kernel is invariant under common spatial shifts, so its weak solutions inherit the
spatial translation and finite-difference equations. -/
theorem publicWeak_frozenKernel_spatialTranslation_difference
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (t₀ : ℝ) (x₀ : Space d) {I : Set ℝ}
    {x₁ : Space d} {R : ℝ} (hR : 0 < R) {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s (frozenKernel K t₀ x₀) I
      (Metric.ball x₁ R) u (fun _ => 0))
    (h : Space d) {r : ℝ} (hr : 0 < r) (hbuffer : r + ‖h‖ ≤ R) :
    IsWeakSolution s (frozenKernel K t₀ x₀) I (Metric.ball x₁ r)
      (fun z => u (z.1, z.2 + h) - u z) (fun _ => 0) := by
  have htrans : ∀ (t : ℝ) (x y a : Space d),
      frozenKernel K t₀ x₀ t (x + a) (y + a) = frozenKernel K t₀ x₀ t x y := by
    intro t x y a
    exact frozenKernel_translation_invariant K t₀ x₀ t a x y
  exact (publicWeak_spatialTranslation_difference hd hs0 hs1 hR hu htrans
    h hr hbuffer).2.1

end MathLeanDirichletHeatKernelBounds.Internal.Interior
