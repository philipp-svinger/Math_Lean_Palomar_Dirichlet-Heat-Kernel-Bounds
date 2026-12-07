/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughHalflineHeight
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedEquationRestriction
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughPhysicalInteriorRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughHalflineBoundaryPower
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughStationaryL1Height
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScalarBoundaryRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local continuous representatives for rough forced half-line profiles. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric Variational
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Every positive point in the unit ball has a local continuous representative
for the original rough stationary profile. The patch is fitted inside both the
positive half-line and the unit ball, so this includes points arbitrarily close
to the spherical boundary. -/
theorem raw_forced_halfline_positive_local_representatives_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
      ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space 1 → ℝ), AEMeasurable u volume →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3))
          (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        u =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 →
        ∀ (f : Space 1 → ℝ),
          MemLp f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
          (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
            energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
              ∫ y in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1), f y *
                (Hs.toL2 s (p : Hs 1 s)) y) →
          ∀ x ∈ ball (0 : Space 1) 1, 0 < x 0 →
            ∃ r : ℝ, ∃ w : Space 1 → ℝ, 0 < r ∧
              ContinuousOn w (ball x r) ∧
              u =ᵐ[volume.restrict (ball x r)] w := by
  obtain ⟨Cheight, hCheight, hHeight⟩ :=
    stationary_forced_dirichlet_ae_local_bound_exists
      (d := 1) (by norm_num) hs hs₁ hlower hupper
  have hαmax : s < min (2 * s) 1 :=
    lt_min (by linarith) hs₁
  obtain ⟨ρ, Cphysical, hρ, hρsmall, hCphysical, hPhysical⟩ :=
    stationary_publicWeak_forced_physical_interior_holder_representative_exists
      (d := 1) (by norm_num) hs hs₁ hlower hupper s hs hαmax
  intro K₀ hK htrans u hu huEnergy huTail huZero f hf hForm x hxball hxpositive
  let H : Set (Space 1) := {x : Space 1 | 0 < x 0}
  let E : Set (Space 1) := ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)
  let U : Set (Space 1) := ball (0 : Space 1) (4 / 3)
  have hHopen : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hEopen : IsOpen E := hHopen.inter isOpen_ball
  have hxE : x ∈ E := ⟨hxpositive, hxball⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp hEopen x hxE
  let r : ℝ := ε / 8
  have hr : 0 < r := div_pos hε (by norm_num)
  have hR : 0 < 4 * r := by dsimp only [r]; positivity
  have h4rε : 4 * r < ε := by dsimp only [r]; nlinarith
  have h2rε : 2 * r < ε := by dsimp only [r]; nlinarith
  let B4 : Set (Space 1) := ball x (4 * r)
  let B2 : Set (Space 1) := ball x (2 * r)
  have hB4ε : B4 ⊆ ball x ε := by
    exact ball_subset_ball h4rε.le
  have hB2ε : B2 ⊆ ball x ε := by
    exact ball_subset_ball h2rε.le
  have hB4E : B4 ⊆ E := hB4ε.trans hεball
  have hB2E : B2 ⊆ E := hB2ε.trans hεball
  have hclosure4E : closure B4 ⊆ E := by
    calc
      closure B4 ⊆ closedBall x (4 * r) := closure_ball_subset_closedBall
      _ ⊆ ball x ε := closedBall_subset_ball h4rε
      _ ⊆ E := hεball
  have hclosure2E : closure B2 ⊆ E := by
    calc
      closure B2 ⊆ closedBall x (2 * r) := closure_ball_subset_closedBall
      _ ⊆ ball x ε := closedBall_subset_ball h2rε
      _ ⊆ E := hεball
  have hB4B1 : B4 ⊆ ball (0 : Space 1) 1 := fun y hy => (hB4E hy).2
  have hB2B1 : B2 ⊆ ball (0 : Space 1) 1 := fun y hy => (hB2E hy).2
  have hclosure4B1 : closure B4 ⊆ ball (0 : Space 1) 1 :=
    fun y hy => (hclosure4E hy).2
  have hclosure2B1 : closure B2 ⊆ ball (0 : Space 1) 1 :=
    fun y hy => (hclosure2E hy).2
  have hB4U : B4 ⊆ U :=
    hB4B1.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
  have hB2U : B2 ⊆ U :=
    hB2B1.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
  have hclosure4U : closure B4 ⊆ U :=
    hclosure4B1.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
  have hclosure2U : closure B2 ⊆ U :=
    hclosure2B1.trans (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))
  have huEnergy4 : MemLocalEnergy s B4 U u := by
    refine ⟨huEnergy.1,
      huEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hB4U), ?_⟩
    exact (fractionalEnergy_mono s u hB4U Subset.rfl).trans_lt huEnergy.2.2
  have huEnergy2 : MemLocalEnergy s B2 U u := by
    refine ⟨huEnergy.1,
      huEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hB2U), ?_⟩
    exact (fractionalEnergy_mono s u hB2U Subset.rfl).trans_lt huEnergy.2.2
  have hForm4 : ∀ p : HsZero 1 s B4,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
        ∫ y in B4, f y * (Hs.toL2 s (p : Hs 1 s)) y := by
    intro p
    exact forced_energyForm_eq_source_on_subset hEopen.measurableSet
      isOpen_ball.measurableSet hB4E K₀ u f hForm p
  have hForm2 : ∀ p : HsZero 1 s B2,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
        ∫ y in B2, f y * (Hs.toL2 s (p : Hs 1 s)) y := by
    intro p
    exact forced_energyForm_eq_source_on_subset hEopen.measurableSet
      isOpen_ball.measurableSet hB2E K₀ u f hForm p
  have hf4 : MemLp f ⊤ (volume.restrict B4) :=
    hf.mono_measure (Measure.restrict_mono_set volume hB4E)
  have hf2 : MemLp f ⊤ (volume.restrict B2) :=
    hf.mono_measure (Measure.restrict_mono_set volume hB2E)
  have hHball4 : H ∩ B4 = B4 :=
    Set.inter_eq_right.mpr (fun y hy => (hB4E hy).1)
  have hfH4 : MemLp f ⊤ (volume.restrict (H ∩ B4)) := by
    simpa only [hHball4] using hf4
  have hFormH4 : ∀ p : HsZero 1 s (H ∩ B4),
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
        ∫ y in H ∩ B4, f y * (Hs.toL2 s (p : Hs 1 s)) y := by
    rw [hHball4]
    exact hForm4
  have hzero4 : u =ᵐ[volume.restrict (B4 \ H)] 0 := by
    refine ae_restrict_of_ae_restrict_of_subset ?_ huZero
    intro y hy
    exact le_of_not_gt (show ¬ 0 < y 0 from hy.2)
  rcases hHeight H hHopen K₀ hK x (4 * r) hR U isOpen_ball hclosure4U
      u hu huEnergy4 huTail f hfH4 hFormH4 hzero4 with
    ⟨htail4, hheight4⟩
  let M : ℝ := Cheight *
    ((4 * r) ^ (-(1 : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict B4)).toReal +
      (tail s ((4 * r) / 2) x (fun z : SpaceTime 1 => u z.2) 0).toReal +
      (4 * r) ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (H ∩ B4))).toReal)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hrad : (4 * r) / 2 = 2 * r := by ring
  have hheight2 : ∀ᵐ y ∂volume.restrict B2, |u y| ≤ M := by
    simpa only [M, B4, B2, hrad, Nat.cast_one] using hheight4
  have hweak : ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) B2
        (fun z : SpaceTime 1 => u z.2) (fun z : SpaceTime 1 => f z.2) :=
    stationary_isWeakSolution_of_buffered_energyForm_eq_source
      (d := 1) (by norm_num) hs hs₁ hlower hupper K₀ hK
      B2 U isOpen_ball isBounded_ball isOpen_ball hclosure2U
      u hu huEnergy2 huTail f hf2 hForm2
  rcases hPhysical K₀ hK htrans x r hr u f hu hf2 hweak M hM hheight2 with
    ⟨_, ⟨w, _, huw, hw, _⟩⟩
  refine ⟨ρ * r, w, mul_pos hρ hr, hw, ?_⟩
  · exact ae_restrict_of_ae huw

/-- A single continuous representative exists on the whole unit ball, agrees
with the rough profile almost everywhere, and vanishes pointwise on the closed
nonpositive side. -/
theorem raw_forced_halfline_continuous_representative_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
    ∀ (u : Space 1 → ℝ), AEMeasurable u volume →
      MemLocalEnergy s (ball (0 : Space 1) (4 / 3))
        (ball (0 : Space 1) (4 / 3)) u →
      weightedTailNorm s u < ⊤ →
      u =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 →
      ∀ (f : Space 1 → ℝ),
        MemLp f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
        (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
            ∫ y in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1), f y *
              (Hs.toL2 s (p : Hs 1 s)) y) →
        ∃ W : Space 1 → ℝ,
          ContinuousOn W (ball (0 : Space 1) 1) ∧
          u =ᵐ[volume.restrict (ball (0 : Space 1) 1)] W ∧
          ∀ x, x 0 ≤ 0 → W x = 0 := by
  obtain ⟨Cpower, _, power⟩ := raw_halfline_weighted_boundary_power_ae_exists hs hs₁ hlower hupper
  intro K₀ hK htrans u hu huEnergy huTail huZero f hf hForm
  let H := {x : Space 1 | 0 < x 0}
  let E := H ∩ ball (0 : Space 1) 1
  have hPowerCap := power K₀ hK htrans u hu huEnergy huTail huZero f hf hForm
  let J : Set (Space 1) := {x : Space 1 | 0 < x 0 ∧ x 0 < (1 / 8 : ℝ)}
  have hJsub : J ⊆ H ∩ ball (0 : Space 1) (1 / 8) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, one_dimensional_norm_eq_abs_coordinate x, abs_of_pos hx.1]
    exact hx.2
  let P : ℝ := Cpower *
    ((weightedTailNorm s u).toReal +
      (eLpNorm f ⊤ (volume.restrict E)).toReal)
  have hPowerInterval : ∀ᵐ x ∂volume.restrict J,
      |u x| ≤ P * (x 0) ^ s := by
    simpa only [P] using
      (ae_restrict_of_ae_restrict_of_subset hJsub hPowerCap)
  have hLocal : ∀ x ∈ ball (0 : Space 1) 1, 0 < x 0 →
      ∃ r : ℝ, ∃ w : Space 1 → ℝ, 0 < r ∧
        ContinuousOn w (ball x r) ∧
        u =ᵐ[volume.restrict (ball x r)] w :=
    raw_forced_halfline_positive_local_representatives_exists hs hs₁ hlower hupper K₀ hK htrans u
      hu huEnergy huTail huZero f hf hForm
  exact spaceOne_halfline_boundary_representative hs hs₁
    (by norm_num : (0 : ℝ) < 1 / 8) hu huZero hPowerInterval hLocal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
