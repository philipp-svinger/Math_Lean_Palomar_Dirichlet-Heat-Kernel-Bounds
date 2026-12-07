/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHomogeneousLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.StationarySpacetimeNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A local upper bound for stationary elliptic interaction lifts. The parabolic estimate reduces
to a spatial bound by computing the norm of the time-independent lift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

/-- A stationary interaction lift satisfying the actual homogeneous elliptic
energy equation has a finite ordinary tail and an almost-everywhere local
upper bound at every physical scale. The structural constant precedes all
geometry and data. No sign, translation invariance, global L², or `d > 2s`
assumption is required. -/
theorem elliptic_stationary_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : InteractionLift d s (ball x₀ R)),
      (∀ p : HsZero d s (ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (R / 2)),
        u x ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R))).toReal +
            (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) := by
  obtain ⟨C, hC, hphysical⟩ :=
    publicWeak_physical_homogeneous_positive_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro K0 hK x₀ R hR u hform
  have hhalf : 0 < R / 2 := div_pos hR (by norm_num)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hfullTime : (0 : ℝ) - R ^ (2 * s) < 0 := sub_neg.mpr hRpow
  have hf0 : MemLp (0 : Space d → ℝ) 2
      (volume.restrict (ball x₀ R)) := MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0) (backwardInterval s 0 R)
      (ball x₀ R) (fun z : SpaceTime d => u z.2) (fun _ => 0) := by
    change IsWeakSolution s (fun _ => K0) (Ioo (0 - R ^ (2 * s)) 0)
      (ball x₀ R) (fun z : SpaceTime d => u z.2) (fun _ => 0)
    apply stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1 hfullTime
      (ball x₀ R) isOpen_ball isBounded_ball K0 hK hlambda hLambda
      (0 : Space d → ℝ) hf0 u
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (energyTriple hd s hs0 hs1 (ball x₀ R) isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      rw [hz]
      simp only [Variational.HilbertTriple.pivot_apply, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have htail : tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ (R / 2) hhalf
  let H : ℝ := (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have htailHeight : ∀ᵐ t ∂volume.restrict (backwardInterval s 0 R),
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) t ≤ ENNReal.ofReal H := by
    apply Filter.Eventually.of_forall
    intro t
    change tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 ≤
      ENNReal.ofReal
        (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal
    rw [ENNReal.ofReal_toReal htail.ne]
  have hweakUniv : IsWeakSolution s (fun _ => K0) (backwardInterval s 0 R)
      ((univ : Set (Space d)) ∩ ball x₀ R)
      (fun z : SpaceTime d => u z.2) (fun _ => 0) := by
    simpa only [univ_inter] using hweak
  have hzero : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict
      (backwardInterval s 0 R ×ˢ (ball x₀ R \ (univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hbound := hphysical univ isOpen_univ (fun _ => K0) hK 0 x₀ R hR
    (fun z : SpaceTime d => u z.2) hweakUniv hzero H hH htailHeight
  change ∀ᵐ z ∂volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 x₀ (R / 2)),
      u z.2 ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
        (eLpNorm (fun z : SpaceTime d => u z.2) 2
          (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H)
    at hbound
  have huL2 : MemLp (u : Space d → ℝ) 2
      (volume.restrict (ball x₀ R)) := u.localEnergy.2.1
  have hnorm : (eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal =
        R ^ s * (eLpNorm (u : Space d → ℝ) 2
          (volume.restrict (ball x₀ R))).toReal := by
    simpa only [centeredCylinder, univ_inter] using
      eLpNorm_stationary_two_backwardInterval_toReal s 0 R hR (ball x₀ R)
        (u : Space d → ℝ) huL2.aestronglyMeasurable
  have hfactor : R ^ (-(d : ℝ) / 2 - s) * R ^ s =
      R ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hboundProd : ∀ᵐ z ∂volume.restrict
      (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
      u z.2 ≤ C *
        (R ^ (-(d : ℝ) / 2) *
          (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R))).toReal + H) := by
    have hb : ∀ᵐ z ∂volume.restrict
        (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
        u z.2 ≤ C *
          (R ^ (-(d : ℝ) / 2 - s) *
            (eLpNorm (fun z : SpaceTime d => u z.2) 2
              (volume.restrict
                (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H) := by
      simpa only [centeredCylinder, univ_inter] using hbound
    filter_upwards [hb] with z hz
    rw [hnorm, ← mul_assoc, hfactor] at hz
    exact hz
  have htimeNe : (volume : Measure ℝ).restrict (backwardInterval s 0 (R / 2)) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, backwardInterval, Real.volume_Ioo]
    rw [show (0 : ℝ) - (0 - (R / 2) ^ (2 * s)) = (R / 2) ^ (2 * s) by ring]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hhalf _)).ne'
  let : NeZero ((volume : Measure ℝ).restrict (backwardInterval s 0 (R / 2))) :=
    ⟨htimeNe⟩
  obtain ⟨_, hslice⟩ :=
    Filter.Eventually.exists (ae_slices_of_ae_spacetime_restrict hboundProd)
  exact ⟨htail, hslice⟩

/-- The same bound holds at every point of the inner ball for a representative
continuous there. Continuity is required only on that inner open ball. -/
theorem elliptic_stationary_local_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : InteractionLift d s (ball x₀ R)),
      (∀ p : HsZero d s (ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ContinuousOn (u : Space d → ℝ) (ball x₀ (R / 2)) →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ x ∈ ball x₀ (R / 2),
        u x ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R))).toReal +
            (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) := by
  obtain ⟨C, hC, hbound⟩ :=
    elliptic_stationary_local_bound_exists hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro K0 hK x₀ R hR u hform hc
  obtain ⟨hfinite, hae⟩ := hbound K0 hK x₀ R hR u hform
  let A : ℝ := C *
    (R ^ (-(d : ℝ) / 2) *
      (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R))).toReal +
      (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal)
  have heq : (fun x => max (u x) A) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x₀ (R / 2))] (fun _ => A) := by
    filter_upwards [hae] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (hc.sup continuousOn_const) continuousOn_const
  refine ⟨hfinite, ?_⟩
  intro x hx
  exact max_eq_right_iff.mp (hevery hx)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
