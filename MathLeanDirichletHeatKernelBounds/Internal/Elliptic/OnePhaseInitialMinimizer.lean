/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialProfile
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionMinimizer
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEulerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticBounds

/-! The initial one-phase minimizer on the literal interval `(-1, 0)`, with
the clipped profile as exterior data. This is only the first minimization
step in the barrier construction; it does not assert the later free-boundary,
positivity, nondegeneracy, or half-space conclusions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The Euler inequality of a genuine interaction-lift minimizer implies an
upper constant bound when the exterior data obeys the same bound. -/
theorem onePhase_interactionLift_minimizer_le_const
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t c : ℝ)
    (u : Variational.InteractionLift d s D)
    (hExterior : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ c)
    (hEuler : ∀ p : HsZero d s D,
      (∀ᵐ x ∂volume,
        0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      energyForm K t u (Hs.toL2 s (p : Hs d s)) ≤ 0) :
    (u : Space d → ℝ) ≤ᵐ[volume] (fun _ => c) := by
  apply Variational.orderedElliptic_le_const
    hd hs D hD hb hK hlower hupper t c (u : Space d → ℝ) u.localEnergy
    hExterior (0 : HsZero d s D →L[ℝ] ℝ)
  · intro p _
    simp
  · intro p hp
    calc
      energyForm K t (u : Space d → ℝ) (Variational.energyTestRep p) =
          energyForm K t (u : Space d → ℝ)
            (Hs.toL2 s (p : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl
          (Variational.energyTestRep_spec hD.measurableSet p).1
      _ ≤ 0 := hEuler p hp

/-- A one-phase minimizer on `(-1, 0)` with exterior data zero to the left and one to the right.
The comparison is against all interaction lifts with the same exterior data. -/
theorem exists_one_phase_initial_interval_minimizer
    {s lower upper : ℝ} {K : Kernel 1}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∃ g u : Variational.InteractionLift 1 s D,
      (∀ x, g x = clip 0 1 (x 0 + 1)) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x 0 ≤ -1 → g x = 0) ∧
      (∀ x, 0 ≤ x 0 → g x = 1) ∧
      (∀ᵐ x ∂volume.restrict Dᶜ, u x = g x) ∧
      (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x ≤ 1) ∧
      (∀ p : HsZero 1 s D,
        (∀ᵐ x ∂volume,
          0 ≤ (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) x) →
        energyForm K t u (Hs.toL2 s (p : Hs 1 s)) ≤ 0) ∧
      (∀ v : Variational.InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
            M * (volume (D ∩ {x | 0 < v x})).toReal) := by
  classical
  dsimp only
  let D : Set (Space 1) :=
    {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hd : 0 < 1 := Nat.zero_lt_succ 0
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hb : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  obtain ⟨g, hgFormula, hgRange, hgLeft, hgRight⟩ :=
    exists_one_phase_initial_profile hs0 hs1 D hD.measurableSet hb
  obtain ⟨w, huExterior, hlocal, htail, hminimumFromProfile⟩ :=
    exists_interactionLift_onePhase_minimizer
      (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
      hd hs0 hs1 D hD hb hK hlower hupper t M hM g
  let u : Variational.InteractionLift 1 s D :=
    ⟨(fun x => g x + Hs.toL2 s (w : Hs 1 s) x), hlocal, htail⟩
  have hminimum :
      ∀ v : Variational.InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
            M * (volume (D ∩ {x | 0 < v x})).toReal := by
    intro v hv
    exact hminimumFromProfile v (hv.trans huExterior)
  have hEuler :
      ∀ p : HsZero 1 s D,
        (∀ᵐ x ∂volume,
          0 ≤ (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) x) →
        energyForm K t u (Hs.toL2 s (p : Hs 1 s)) ≤ 0 :=
    onePhase_interactionLift_minimizer_subsolution
      (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
      hd hs0 hs1 hK hlower hupper t D hD hb M hM u hminimum
  have hExteriorNonneg : ∀ᵐ x ∂volume.restrict Dᶜ, 0 ≤ u x := by
    filter_upwards [huExterior] with x hx
    change u x = g x at hx
    rw [hx]
    exact (hgRange x).1
  have hNonneg : ∀ᵐ x ∂volume, 0 ≤ u x :=
    onePhase_interactionLift_minimizer_nonnegative
      (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
      hd hs0 hs1 hK hlower hupper t D hD hb M hM u hExteriorNonneg hminimum
  have hExteriorOne : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ 1 := by
    filter_upwards [huExterior] with x hx
    change u x = g x at hx
    rw [hx]
    exact (hgRange x).2
  have hUpper : ∀ᵐ x ∂volume, u x ≤ 1 :=
    onePhase_interactionLift_minimizer_le_const
      (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
      hd hs0 D hD hb hK hlower hupper t 1 u hExteriorOne hEuler
  refine ⟨g, u, hgFormula, hgRange, hgLeft, hgRight, huExterior,
    hNonneg, hUpper, hEuler, hminimum⟩

end MathLeanDirichletHeatKernelBounds.Internal
