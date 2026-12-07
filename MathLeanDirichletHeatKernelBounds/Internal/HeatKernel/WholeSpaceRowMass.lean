/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceShiftDensity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionL1
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Pointwise subunit row mass for the actual canonical whole-space density.

The general lemma converts uniform bounds on centered-ball integrals of a
continuous nonnegative density into row integrability and a bound on its total
mass. The specialization gets those ball bounds by testing the actual full
evolution on ball indicators, applying its Markov bound almost everywhere,
and using continuity of the signed-load evaluation to obtain the bound at
every evaluation point.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped Topology

/-- A continuous function that is bounded above almost everywhere for
Lebesgue measure on Euclidean space is bounded above everywhere. The proof
uses positivity of the measure of every nonempty open ball. -/
theorem continuous_le_const_of_ae_le_const
    {d : ℕ} {g : Space d → ℝ} {c : ℝ}
    (hg : Continuous g) (hae : g ≤ᵐ[volume] fun _ => c) (x : Space d) :
    g x ≤ c := by
  by_contra hx
  have hx' : c < g x := lt_of_not_ge hx
  have hopen : IsOpen (g ⁻¹' Ioi c) := hg.isOpen_preimage _ isOpen_Ioi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx'
  have hbad : volume {z | ¬ g z ≤ c} = 0 := ae_iff.mp hae
  have hsub : ball x r ⊆ {z | ¬ g z ≤ c} := by
    intro z hz
    exact not_le_of_gt (hball hz)
  have hnull : volume (ball x r) = 0 := measure_mono_null hsub hbad
  exact (measure_ball_pos volume x hr).ne' hnull

/-- If a continuous nonnegative density has mass at most one on every centered
ball, then each row is integrable and its total mass is at most one. The
growing balls form an `AECover`; its integral limit and bounded-integral
criterion supply the monotone-convergence step. -/
theorem continuous_nonnegative_row_mass_of_centered_ball_integrals_le_one
    {d : ℕ} {p : Space d × Space d → ℝ}
    (hp : Continuous p)
    (hp_nonneg : ∀ x y, 0 ≤ p (x, y))
    (hball : ∀ x : Space d, ∀ R : ℝ, 0 < R →
      (∫ y in ball (0 : Space d) R, p (x, y) ∂(volume : Measure (Space d))) ≤ 1) :
    ∀ x : Space d,
      Integrable (fun y => p (x, y)) volume ∧
        (∫ y, p (x, y) ∂(volume : Measure (Space d))) ≤ 1 := by
  intro x
  let φ : ℕ → Set (Space d) := fun n => ball (0 : Space d) ((n : ℝ) + 1)
  have hradius : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover : AECover (volume : Measure (Space d)) atTop φ := by
    dsimp only [φ]
    exact aecover_ball (μ := volume) (x := (0 : Space d)) hradius
  have hcont : Continuous (fun y : Space d => p (x, y)) :=
    hp.comp (continuous_const.prodMk continuous_id)
  have hlocal : ∀ n : ℕ,
      IntegrableOn (fun y : Space d => p (x, y)) (φ n) (volume : Measure (Space d)) := by
    intro n
    have hcompact :
        IntegrableOn (fun y : Space d => p (x, y))
          (closedBall (0 : Space d) ((n : ℝ) + 1)) (volume : Measure (Space d)) :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact hcompact.mono_set ball_subset_closedBall
  have hnonneg : 0 ≤ᵐ[volume] fun y : Space d => p (x, y) :=
    ae_of_all _ (hp_nonneg x)
  have hbounded : ∀ᶠ n : ℕ in atTop,
      (∫ y in φ n, p (x, y) ∂(volume : Measure (Space d))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) + 1 := by
      have hnR' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    simpa only [φ] using hball x ((n : ℝ) + 1) hnR
  have hintegrable : Integrable (fun y : Space d => p (x, y)) volume :=
    hcover.integrable_of_integral_bounded_of_nonneg_ae 1 hlocal hnonneg hbounded
  have hlim : Tendsto
      (fun n : ℕ => ∫ y in φ n, p (x, y) ∂(volume : Measure (Space d)))
      atTop (𝓝 (∫ y, p (x, y) ∂(volume : Measure (Space d)))) :=
    hcover.integral_tendsto_of_countably_generated hintegrable
  exact ⟨hintegrable, le_of_tendsto hlim hbounded⟩

/-- The canonical whole-space endpoint density has pointwise subunit row mass.

For each input ball indicator, the full-evolution Markov estimate bounds its
evolved load almost everywhere. The endpoint density represents every signed
`L²` load by a continuous function of the evaluation point, so the same bound
holds at every point. The general growing-ball lemma then gives integrability
of each row and total row mass at most one. -/
theorem wholeSpace_endpoint_density_pointwise_subunit_row_mass
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (hab : a < b)
    (ρ : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le)) :
    ∀ x : Space d, Integrable (fun y => ρ.density (x, y)) volume ∧
      (∫ y, ρ.density (x, y) ∂(volume : Measure (Space d))) ≤ 1 := by
  obtain ⟨p, hp, hrow, _, _, hsol⟩ :=
    wholeSpace_endpoint_density_exists hd hs hs₁ hlower hupper hK hab
  have hp_nonneg : ∀ x y, 0 ≤ p (x, y) := by
    intro x y
    exact wholeSpace_endpoint_density_nonnegative hd hs hs₁ hlower hupper hK hab hp
      (fun f => (hsol f).2) x y
  have hball (x : Space d) (R : ℝ) (hR : 0 < R) :
      (∫ y in ball (0 : Space d) R, p (x, y) ∂(volume : Measure (Space d))) ≤ 1 := by
    let f := wholeSpaceBallIndicator (0 : Space d) R
    have hf_le_one : (f : Space d → ℝ) ≤ᵐ[volume] fun _ => 1 := by
      filter_upwards [wholeSpaceBallIndicator_ae_eq (0 : Space d) R] with y hy
      rw [hy]
      by_cases hyball : y ∈ ball (0 : Space d) R <;> simp [hyball]
    have hmarkov := wholeSpace_full_evolution_le_one hd hs hs₁ hK hlower hupper
      hab.le f hf_le_one
    have hload_ae : ∀ᵐ z ∂volume, (∫ y, p (z, y) * f y) ≤ 1 := by
      filter_upwards [(hsol f).2, hmarkov] with z hrep hle
      rw [← hrep]
      exact hle
    have hload := continuous_le_const_of_ae_le_const (hsol f).1 hload_ae x
    rw [← integral_mul_wholeSpaceBallIndicator
      (fun y : Space d => p (x, y)) (0 : Space d) R]
    simpa [f] using hload
  let q : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le) :=
    ⟨p, hp, hp_nonneg, hrow, fun f => (hsol f).2⟩
  intro x
  have heq : (fun y => ρ.density (x, y)) = fun y => p (x, y) :=
    funext fun y => wholeSpace_density_eq_of_same_operator ρ q x y
  rw [heq]
  exact continuous_nonnegative_row_mass_of_centered_ball_integrals_le_one hp hp_nonneg hball x

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
