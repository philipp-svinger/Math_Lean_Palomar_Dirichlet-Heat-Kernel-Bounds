/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFixedDomainCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialMinimumEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FiniteDomainBoundedMinimumLimit
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialProfile
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import Mathlib.Tactic.NormNum

/-! A restricted initial one-dimensional family limit theorem, assembled from
actual fixed-domain compactness, the clipped-ramp energy budget, and the
finite-domain relative-comparison passage. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- Actual bounded initial-interval minima have a subsequence and one common
translation-invariant elliptic kernel whose locally uniform limit retains the
same-exterior data and every supported interior relative comparison. This is
the restricted one-dimensional family statement; its hypotheses contain no
preselected candidate limit or regional-energy budget. -/
theorem onePhase_initial_interval_family_relative_minimum_limit
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
    ∀ (Kn : ℕ → Space 1 → Space 1 → ℝ≥0∞),
      (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n)) →
      (∀ n, ∀ x y a : Space 1, Kn n (x + a) (y + a) = Kn n x y) →
      ∀ u : ℕ → InteractionLift 1 s D,
        (∀ n, ∀ z : InteractionLift 1 s D,
          (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ]
            (u n : Space 1 → ℝ) →
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => Kn n) 0 (u n) (u n) q) +
              M * (volume (D ∩ {x | 0 < u n x})).toReal ≤
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => Kn n) 0 z z q) +
              M * (volume (D ∩ {x | 0 < z x})).toReal) →
        (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
        (∀ n, ContinuousOn (u n : Space 1 → ℝ) D) →
        (∀ n, (u n : Space 1 → ℝ) =ᵐ[
          (volume : Measure (Space 1)).restrict Dᶜ] g0) →
        ∃ (σ : ℕ → ℕ) (Kinf : Space 1 → Space 1 → ℝ≥0∞)
          (v : Space 1 → ℝ),
          StrictMono σ ∧
          IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
          (∀ x y a : Space 1, Kinf (x + a) (y + a) = Kinf x y) ∧
          AEMeasurable v (volume : Measure (Space 1)) ∧
          ContinuousOn v D ∧
          (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
          (∀ x, x ∉ D → v x = g0 x) ∧
          TendstoLocallyUniformlyOn (fun n x => u (σ n) x) v atTop D ∧
          weightedTailNorm s v < ⊤ ∧
          Tendsto
            (fun n => weightedTailNorm s (fun x => u (σ n) x - v x))
            atTop (𝓝 0) ∧
          ∀ (x₀ : Space 1) (r : ℝ), 0 < r →
            closedBall x₀ (4 * r) ⊆ D →
            MemLocalEnergy s (ball x₀ r) (ball x₀ (2 * r)) v ∧
            ∀ w : Space 1 → ℝ, MemHs s w →
              (∀ᵐ x ∂(volume : Measure (Space 1)).restrict (ball x₀ r)ᶜ,
                w x = 0) → ∀ c : ℝ,
              Integrable
                (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                    (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                  energyIntegrand (fun _ : ℝ => Kinf) 0 v v z)
                (volume : Measure (Space 1 × Space 1)) ∧
              Integrable
                (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                    (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                  energyIntegrand (fun _ : ℝ => Kinf) 0 v v z)
                ((volume : Measure (Space 1 × Space 1)).restrict
                  (((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ)) ∧
              0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => Kinf) 0
                    (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                  energyIntegrand (fun _ : ℝ => Kinf) 0 v v z) +
                M * ((volume (ball x₀ r ∩ {x | 0 < v x + c * w x})).toReal -
                  (volume (ball x₀ r ∩ {x | 0 < v x})).toReal) := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
  intro Kn hK htrans u hminimum hrange hcontinuous huext
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hDbounded : Bornology.IsBounded D :=
    onePhase_initialInterval_geometry.2.1
  obtain ⟨profile, hprofile, hprofileRange, _, _⟩ :=
    exists_one_phase_initial_profile hs0 hs1 D hD.measurableSet hDbounded
  have hprofileEq : (profile : Space 1 → ℝ) = g0 := by
    funext x
    change profile x = clip 0 1 (x 0 + 1)
    exact hprofile x
  have hprofileMeas : AEMeasurable (profile : Space 1 → ℝ)
      (volume : Measure (Space 1)) := by
    simpa only [Measure.restrict_univ] using profile.localEnergy.1
  have hg0Meas : AEMeasurable g0 (volume : Measure (Space 1)) := by
    apply hprofileMeas.congr
    exact Filter.Eventually.of_forall fun x => congrFun hprofileEq x
  have hg0Range : ∀ x, 0 ≤ g0 x ∧ g0 x ≤ 1 := by
    intro x
    rw [← hprofileEq]
    exact hprofileRange x
  obtain ⟨C, _hC, henergyBound⟩ :=
    onePhase_initial_interval_minimum_energy_bound_exists
      hs0 hs1 hlower hupper M hM
  let B : ℝ≥0∞ := ENNReal.ofReal (C / lower)
  have hBtop : B < ⊤ := by
    dsimp [B]
    exact ENNReal.ofReal_lt_top
  have hglobalEnergy : ∀ n,
      fractionalEnergy s D D (u n : Space 1 → ℝ) ≤ B := by
    intro n
    exact (henergyBound (fun _ : ℝ => Kn n) (hK n) (0 : ℝ) (u n)
      (huext n) (hminimum n)).2
  obtain ⟨τ, hτ, v, hv, hvcontinuous, hvrange, hvexterior, hlocal⟩ :=
    onePhase_bounded_minimizer_fixed_domain_subsequence_exists
      (by norm_num : 0 < 1) hs0 hs1 hlower hupper D hD hDbounded M hM
      Kn hK htrans u hminimum hrange hcontinuous g0 hg0Range huext
  let Knτ : ℕ → Space 1 → Space 1 → ℝ≥0∞ := fun n x y => Kn (τ n) x y
  have hKτ : ∀ n, IsEllipticKernel s lower upper
      (fun _ : ℝ => Knτ n) := by
    intro n
    simpa only [Knτ] using hK (τ n)
  have htransτ : ∀ n, ∀ x y a : Space 1,
      Knτ n (x + a) (y + a) = Knτ n x y := by
    intro n x y a
    simpa only [Knτ] using htrans (τ n) x y a
  let uτ : ℕ → InteractionLift 1 s D := fun n => u (τ n)
  have hminimumτ : ∀ n, ∀ z : InteractionLift 1 s D,
      (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ]
        (uτ n : Space 1 → ℝ) →
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Knτ n) 0 (uτ n) (uτ n) q) +
          M * (volume (D ∩ {x | 0 < uτ n x})).toReal ≤
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Knτ n) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal := by
    intro n z hz
    simpa only [Knτ, uτ] using hminimum (τ n) z hz
  have hrangeτ : ∀ n x, 0 ≤ uτ n x ∧ uτ n x ≤ 1 := by
    intro n x
    exact hrange (τ n) x
  have huextτ : ∀ n,
      (uτ n : Space 1 → ℝ) =ᵐ[
        (volume : Measure (Space 1)).restrict Dᶜ] g0 := by
    intro n
    simpa only [uτ] using huext (τ n)
  have hregional : ∀ (x₀ : Space 1) (r : ℝ), 0 < r →
      closedBall x₀ (4 * r) ⊆ D →
      ∃ B' : ℝ≥0∞, B' < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball x₀ (4 * r)) (ball x₀ (4 * r))
          (uτ n : Space 1 → ℝ) ≤ B' := by
    intro x₀ r hr hclosed
    have hball : ball x₀ (4 * r) ⊆ D := by
      intro x hx
      exact hclosed (Metric.ball_subset_closedBall hx)
    refine ⟨B, hBtop, Filter.Eventually.of_forall ?_⟩
    intro n
    exact (fractionalEnergy_mono s (uτ n : Space 1 → ℝ) hball hball).trans
      (hglobalEnergy (τ n))
  have hvexteriorAE :
      (v =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ] g0) := by
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hx
    exact hvexterior x hx
  obtain ⟨ρ, Kinf, hρ, hKinf, htransInf, hlimitFactory⟩ :=
    exists_ellipticKernel_finite_domain_bounded_minimum_limit
      (by norm_num : 0 < 1) hs0 hs1 hlower hupper Knτ hKτ htransτ
  have hlimit := hlimitFactory D hD hDbounded g0 hg0Meas hg0Range M hM
    uτ hminimumτ hrangeτ huextτ v hv hlocal hvexteriorAE hregional
  rcases hlimit with ⟨hvTail, hweighted, hcomparisons⟩
  let σ : ℕ → ℕ := fun n => τ (ρ n)
  have hσ : StrictMono σ := by
    intro m n hmn
    exact hτ (hρ hmn)
  have hlocalσ :
      TendstoLocallyUniformlyOn (fun n x => u (σ n) x) v atTop D := by
    intro U hU x hx
    obtain ⟨t, ht, hEventually⟩ := hlocal U hU x hx
    refine ⟨t, ht, ?_⟩
    exact hρ.tendsto_atTop.eventually hEventually
  have hweightedσ :
      Tendsto
        (fun n => weightedTailNorm s (fun x => u (σ n) x - v x))
        atTop (𝓝 0) := by
    simpa only [σ, uτ, Function.comp_def] using hweighted.comp hρ.tendsto_atTop
  exact ⟨σ, Kinf, v, hσ, hKinf, htransInf, hv, hvcontinuous, hvrange,
    hvexterior, hlocalσ, hvTail, hweightedσ, hcomparisons⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
