/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySupersolutionZeroTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BoundedRegionalFullInteraction
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A globally bounded continuous regional solution attaining its upper bound
has the full interaction carrier needed for the global strong principle. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set
open Variational
open scoped ENNReal

/-- A continuous solution in [0,1] attaining one at an interior center is
identically one, with full interaction energy constructed from regional data. -/
theorem stationary_bounded_regional_maximum
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (hv : Continuous v)
    (hrange : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (hcenter : v x₀ = 1)
    (hlocal : MemLocalEnergy s (ball x₀ R) (ball x₀ (2 * R)) v)
    (hform : ∀ p : HsZero d s (ball x₀ R),
      energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ x, v x = 1 := by
  let h : Space d → ℝ := fun x => 1 - v x
  have hhcont : Continuous h := continuous_const.sub hv
  have hhrange (x : Space d) : 0 ≤ h x ∧ h x ≤ 1 := by
    dsimp [h]
    constructor <;> linarith [(hrange x).1, (hrange x).2]
  have hhbound (x : Space d) : |h x| ≤ 1 := by
    rw [abs_of_nonneg (hhrange x).1]
    exact (hhrange x).2
  have hsep : ∀ x ∈ ball x₀ R, ∀ y ∈ (ball x₀ (2 * R))ᶜ,
      R ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < R := hx
    have hy' : 2 * R ≤ dist y x₀ := le_of_not_gt hy
    have htri := dist_triangle y x x₀
    rw [dist_comm y x] at htri
    rw [← dist_eq_norm]
    linarith
  let μ : Measure (Space d) := volume.restrict (ball x₀ R)
  let : IsFiniteMeasure μ := (isFiniteMeasure_restrict).2 measure_ball_lt_top.ne
  have hhL2 : MemLp h 2 μ :=
    (memLp_const (1 : ℝ)).mono' hhcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hhbound x)
  have heq : fractionalEnergy s (ball x₀ R) (ball x₀ (2 * R)) h =
      fractionalEnergy s (ball x₀ R) (ball x₀ (2 * R)) v := by
    unfold fractionalEnergy
    apply lintegral_congr
    intro z
    congr 2
    dsimp [h]
    ring
  have hhlocal : MemLocalEnergy s (ball x₀ R) (ball x₀ (2 * R)) h :=
    ⟨hhcont.aemeasurable, hhL2, heq ▸ hlocal.2.2⟩
  have hhfull := boundedRegional_memLocalEnergy_full hd hs isBounded_ball
    isOpen_ball.measurableSet isOpen_ball.measurableSet
    (ball_subset_ball (by linarith : R ≤ 2 * R)) hR hsep
    1 zero_le_one h hhcont.aemeasurable hhbound hhlocal
  have hhtail : weightedTailNorm s h < ⊤ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs
      le_rfl (by linarith) zero_le_one hhcont.aemeasurable
    exact Filter.Eventually.of_forall fun x => by simpa using hhbound x
  let u : InteractionLift d s (ball x₀ R) := ⟨h, hhfull, hhtail⟩
  have hhform (p : Space d → ℝ) :
      energyForm (fun _ : ℝ => K) 0 h p =
        -energyForm (fun _ : ℝ => K) 0 v p := by
    have hi (x y : Space d) :
        (h x - h y) * (p x - p y) * (K x y).toReal =
          -((v x - v y) * (p x - p y) * (K x y).toReal) := by
      dsimp [h]
      ring
    unfold energyForm
    simp_rw [hi, integral_neg]
    ring
  have hzero : u x₀ = 0 := by change 1 - v x₀ = 0; rw [hcenter]; ring
  have hsuper : ∀ p : HsZero d s (ball x₀ R),
      (∀ᵐ x ∂(volume : Measure (Space d)),
        0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      0 ≤ energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) := by
    intro p _
    change 0 ≤ energyForm (fun _ : ℝ => K) 0 h _
    rw [hhform, hform, neg_zero]
  obtain ⟨_, hall⟩ := stationary_supersolution_eq_zero_of_zero hd hs hs1
    hlower hupper K hK x₀ R hR u
      (Filter.Eventually.of_forall fun x => (hhrange x).1)
      hhcont.continuousOn hzero hsuper
  have hae : h =ᵐ[volume.restrict (univ : Set (Space d))] (fun _ => 0) := by
    change ∀ᵐ x ∂(volume : Measure (Space d)), h x = 0 at hall
    exact ae_restrict_of_ae hall
  have hevery := Measure.eqOn_open_of_ae_eq hae isOpen_univ
    hhcont.continuousOn continuousOn_const
  intro x
  have hx := hevery (mem_univ x)
  dsimp [h] at hx
  linarith

end MathLeanDirichletHeatKernelBounds.Internal
