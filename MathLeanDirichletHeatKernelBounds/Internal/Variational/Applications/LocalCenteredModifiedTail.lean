/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedCenteredModifiedTail
import Mathlib.MeasureTheory.Integral.Prod

/-! A bound only on the outer ball suffices for its centered modified tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- A local spacetime bound on B₁ controls the actual centered modified tail
on B₁, with the actual mean over the smaller ball. The geometric premise
records that the smaller ball lies inside the region where the bound is known.
The constant is chosen before the interval, center, radius, bound, and function.
-/
theorem local_centeredModifiedTail_time_memLp_two
    (hd : 0 < d) {s alpha : ℝ} (hs : 0 < s)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ), a < b →
        ∀ (x₀ : Space d) (R M : ℝ),
          0 < R → 0 ≤ M →
          ball x₀ R ⊆ ball (0 : Space d) 1 →
          ∀ (u : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo a b ×ˢ (Set.univ : Set (Space d)))) →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo a b ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
              modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t ≤
              ENNReal.ofReal (C * M)) ∧
            (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
              modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t < ∞) ∧
            MemLp
              (fun t : ℝ =>
                (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                  (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal)
              2 ((volume : Measure ℝ).restrict (Ioo a b)) := by
  rcases bounded_centeredModifiedTail_time_memLp_two hd hs halpha halpha2s with
    ⟨C, hC, hCmain⟩
  refine ⟨C, hC, ?_⟩
  intro a b hab x₀ R M hR hM hball u hu hlocal
  let S : Set (SpaceTime d) := Set.univ ×ˢ ball (0 : Space d) 1
  let v : SpaceTime d → ℝ := S.indicator u
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_ball
  have hvMeas : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := by
    dsimp [v]
    exact hu.indicator hS
  -- Move the restricted almost-everywhere bound to an ambient conditional AE
  -- statement, then restrict that statement to the old theorem's cylinder.
  have hlocalCond : ∀ᵐ z ∂(volume : Measure (SpaceTime d)),
      z ∈ Ioo a b ×ˢ ball (0 : Space d) 1 → |u z| ≤ M :=
    (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball)).mp hlocal
  have hvBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ (Set.univ : Set (Space d))), |v z| ≤ M := by
    apply (ae_restrict_iff'
      (measurableSet_Ioo.prod MeasurableSet.univ)).2
    filter_upwards [hlocalCond] with z hzlocal
    intro hzCylinder
    by_cases hx : z.2 ∈ ball (0 : Space d) 1
    · have hzLocalCylinder : z ∈ Ioo a b ×ˢ ball (0 : Space d) 1 :=
        ⟨hzCylinder.1, hx⟩
      simpa [v, S, hx] using hzlocal hzLocalCylinder
    · simp [v, S, hx, hM]
  let meanU : ℝ → ℝ := fun t => ⨍ y in ball x₀ R, u (t, y) ∂volume
  let meanV : ℝ → ℝ := fun t => ⨍ y in ball x₀ R, v (t, y) ∂volume
  let centeredU : SpaceTime d → ℝ := fun z => u z - meanU z.1
  let centeredV : SpaceTime d → ℝ := fun z => v z - meanV z.1
  have huEqOnInner : ∀ t y, y ∈ ball x₀ R → u (t, y) = v (t, y) := by
    intro t y hy
    have hyOuter : y ∈ ball (0 : Space d) 1 := hball hy
    simp [v, S, hyOuter]
  have hmean : ∀ t, meanU t = meanV t := by
    intro t
    dsimp [meanU, meanV]
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact huEqOnInner t y hy
  have hvEqOnOuter : ∀ t y, y ∈ ball (0 : Space d) 1 →
      centeredU (t, y) = centeredV (t, y) := by
    intro t y hy
    change u (t, y) - meanU t = v (t, y) - meanV t
    rw [hmean t]
    simp [v, S, hy]
  have htailEq : ∀ t,
      modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredU t =
        modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredV t := by
    intro t
    unfold modifiedTail
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_ball.diff measurableSet_ball)] with y hy
    exact congrArg
      (fun q : ℝ => ENNReal.ofReal
        (|q| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + alpha)))
      (hvEqOnOuter t y hy.1)
  rcases hCmain a b hab (ball (0 : Space d) 1) x₀ R M hR hM v hvMeas hvBound with
    ⟨hTailVBound, hTailVFinite, hTailVMemLp⟩
  have hTailVBound' : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredV t ≤
        ENNReal.ofReal (C * M) := by
    simpa only [modifiedTail, centeredV, meanV] using hTailVBound
  have hTailVFinite' : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredV t < ∞ := by
    simpa only [modifiedTail, centeredV, meanV] using hTailVFinite
  have hTailVMemLp' : MemLp
      (fun t : ℝ =>
        (modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredV t).toReal)
      2 ((volume : Measure ℝ).restrict (Ioo a b)) := by
    simpa only [modifiedTail, centeredV, meanV] using hTailVMemLp
  refine ⟨?_, ?_, ?_⟩
  · change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredU t ≤
        ENNReal.ofReal (C * M)
    filter_upwards [hTailVBound'] with t ht
    rw [htailEq t]
    exact ht
  · change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredU t < ∞
    filter_upwards [hTailVFinite'] with t ht
    rw [htailEq t]
    exact ht
  · change MemLp
      (fun t : ℝ =>
        (modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredU t).toReal)
      2 ((volume : Measure ℝ).restrict (Ioo a b))
    have hrealEq :
        (fun t : ℝ =>
          (modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredU t).toReal) =
        (fun t : ℝ =>
          (modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centeredV t).toReal) := by
      funext t
      exact congrArg ENNReal.toReal (htailEq t)
    rw [hrealEq]
    exact hTailVMemLp'
end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
