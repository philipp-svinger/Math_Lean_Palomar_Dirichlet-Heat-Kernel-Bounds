/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySupersolutionZeroTail
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedInteractionCutoff

/-! The compactness limit has regional energy and is zero outside its buffer.
Those actual data produce full interaction energy, so the nonnegative-forcing
strong minimum principle applies without a full-interaction input hypothesis. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open Variational
open scoped ENNReal

private theorem memLocalEnergy_univ_of_buffered_ae_support
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D U : Set (Space d)} (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : D ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hlocal : MemLocalEnergy s D U u)
    (hout : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Uᶜ, u x = 0) :
    MemLocalEnergy s D univ u := by
  classical
  let w : Space d → ℝ := U.indicator u
  have houtGlobal := (ae_restrict_iff' hU.compl).mp hout
  have heq : w =ᵐ[volume] u := by
    filter_upwards [houtGlobal] with x hx
    by_cases hxU : x ∈ U
    · simp only [w, indicator_of_mem hxU]
    · simpa only [w, indicator_of_notMem hxU] using (hx hxU).symm
  have hwLp : MemLp w 2 (volume.restrict D) :=
    (memLp_congr_ae (ae_restrict_of_ae heq)).mpr hlocal.2.1
  have hwLocal : fractionalEnergy s D U w < ∞ := by
    rw [fractionalEnergy_congr_ae s D U heq]
    exact hlocal.2.2
  have hwMass : (∫⁻ x in D, ENNReal.ofReal (w x ^ 2)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwLp.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (w x))]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C, _hC, hbound⟩ := bufferSupported_interactionEnergy_bound
    hd hs hD hU hDU hδ hsep
  have hwFull : fractionalEnergy s D univ w < ∞ :=
    (hbound w hwLp (by intro x hx; exact indicator_of_notMem hx u)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hwLocal,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwMass⟩)
  refine ⟨?_, hlocal.2.1, ?_⟩
  · simpa only [Measure.restrict_univ] using hu
  · rw [← fractionalEnergy_congr_ae s D univ heq]
    exact hwFull

/-- Strong minimum for a continuous, nonnegative buffered limit with its
actual nonnegative L² source. The buffer support and regional energy produce
the full interaction carrier inside the proof. -/
theorem stationary_buffered_forced_solution_eq_zero_of_zero
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (U : Set (Space d)) (hU : IsOpen U) (hDU : closure (ball x₀ R) ⊆ U)
    (u : Space d → ℝ) (humeas : AEMeasurable u volume)
    (hlocal : MemLocalEnergy s (ball x₀ R) U u)
    (htail : weightedTailNorm s u < ∞)
    (hout : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Uᶜ, u x = 0)
    (hu : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (hcont : ContinuousOn u (ball x₀ R)) (hzero : u x₀ = 0)
    (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict (ball x₀ R)))
    (hf : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R), 0 ≤ f x)
    (hform : ∀ p : HsZero d s (ball x₀ R),
      4 * energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
        2 * ∫ x in ball x₀ R, f x * (Hs.toL2 s (p : Hs d s)) x) :
    (∀ x ∈ ball x₀ R, u x = 0) ∧ ∀ᵐ x ∂(volume : Measure (Space d)), u x = 0 := by
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation isBounded_ball hU hDU
  have hfull := memLocalEnergy_univ_of_buffered_ae_support hd hs0
    isOpen_ball.measurableSet hU.measurableSet (subset_closure.trans hDU)
    hδ hsep u humeas hlocal hout
  let v : InteractionLift d s (ball x₀ R) := ⟨u, hfull, htail⟩
  exact stationary_forced_solution_eq_zero_of_zero hd hs0 hs1 hlambda hLambda
    K0 hK x₀ R hR v hu hcont hzero f hf hform

end MathLeanDirichletHeatKernelBounds.Internal
