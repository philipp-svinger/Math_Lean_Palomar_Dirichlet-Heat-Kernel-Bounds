/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHomogeneousLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.StationarySpacetimeNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Homogeneous Dirichlet local upper bounds for continuous stationary
profiles with regional energy and a finite linear weighted tail. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

/-- The actual homogeneous Dirichlet equation on the natural carrier gives
a pointwise local upper estimate in every order. The constant precedes the
open set, kernel, physical geometry and raw profile. -/
theorem elliptic_natural_stationary_dirichlet_local_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      (∀ p : HsZero d s (Ω ∩ ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R \ Ω)] 0 →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ x ∈ ball x₀ (R / 2),
        u x ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal +
            (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) := by
  obtain ⟨C, hC, hphysical⟩ :=
    publicWeak_physical_homogeneous_positive_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK x₀ R hR u hucont huLocal hutail hform hzeroSpace
  have hhalf : 0 < R / 2 := div_pos hR (by norm_num)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hfullTime : (0 : ℝ) - R ^ (2 * s) < 0 := sub_neg.mpr hRpow
  have hDopen : IsOpen (Ω ∩ ball x₀ R) := hΩ.inter isOpen_ball
  have hDbounded : Bornology.IsBounded (Ω ∩ ball x₀ R) :=
    isBounded_ball.subset inter_subset_right
  have hweak : IsWeakSolution s (fun _ => K0) (backwardInterval s 0 R)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun _ => 0) := by
    change IsWeakSolution s (fun _ => K0) (Ioo (0 - R ^ (2 * s)) 0)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun _ => 0)
    exact natural_stationary_isWeakSolution_of_energyForm_eq_zero
      hd hs0 hs1 hlambda hLambda K0 hK u hucont huLocal hutail
      (Ω ∩ ball x₀ R) hDopen hDbounded hform (0 - R ^ (2 * s)) 0 hfullTime
  have hzero : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict
      (backwardInterval s 0 R ×ˢ (ball x₀ R \ Ω))] 0 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict (backwardInterval s 0 R))
      (ν := (volume : Measure (Space d)).restrict (ball x₀ R \ Ω))).ae hzeroSpace
  have htail : tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hutail x₀ (R / 2) hhalf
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
  have hbound := hphysical Ω hΩ (fun _ => K0) hK 0 x₀ R hR
    (fun z : SpaceTime d => u z.2) hweak hzero H hH htailHeight
  change ∀ᵐ z ∂volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 x₀ (R / 2)),
      u z.2 ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
        (eLpNorm (fun z : SpaceTime d => u z.2) 2
          (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H)
    at hbound
  obtain ⟨L, hL, hballL⟩ :=
    (isBounded_ball : Bornology.IsBounded (ball x₀ R)).subset_ball_lt
      (0 : ℝ) (0 : Space d)
  have huL2 : MemLp u 2 (volume.restrict (ball x₀ R)) :=
    (huLocal L hL).2.1.mono_measure (Measure.restrict_mono_set volume hballL)
  have hnorm : (eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal =
        R ^ s * (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal := by
    simpa only [centeredCylinder, univ_inter] using
      eLpNorm_stationary_two_backwardInterval_toReal s 0 R hR (ball x₀ R)
        u huL2.aestronglyMeasurable
  have hfactor : R ^ (-(d : ℝ) / 2 - s) * R ^ s =
      R ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hboundProd : ∀ᵐ z ∂volume.restrict
      (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
      u z.2 ≤ C * (R ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal + H) := by
    have hb : ∀ᵐ z ∂volume.restrict
        (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
        u z.2 ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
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
  let A : ℝ := C * (R ^ (-(d : ℝ) / 2) *
    (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal + H)
  have heq : (fun x => max (u x) A) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x₀ (R / 2))] (fun _ => A) := by
    filter_upwards [hslice] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (hucont.continuousOn.sup continuousOn_const) continuousOn_const
  refine ⟨htail, ?_⟩
  intro x hx
  exact max_eq_right_iff.mp (hevery hx)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
