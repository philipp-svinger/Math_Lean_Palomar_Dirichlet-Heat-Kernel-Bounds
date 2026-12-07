/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OpenDomainRelativeComparisonLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RelativeEnergyIncrementConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.NegativePlateauPhaseRecovery
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative one-phase comparisons under local uniform and weighted convergence.
The larger comparison domain permits a negative plateau around an arbitrary
supported Hˢ perturbation. Every energy below is an integral of a difference.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- One kernel subsequence, chosen before all analytic data and phase
coefficients, preserves every actual supported relative comparison on balls.
Prelimit comparisons are required eventually on every ball, allowing the
negative plateau test to be used on a larger ball than the target comparison.
The limit's local energy, tail, and difference integrability are produced.
-/
theorem exists_ellipticKernel_locally_uniform_relative_one_phase_comparison_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
        (∀ n, AEMeasurable (un n) (volume : Measure (Space d))) →
        AEMeasurable u (volume : Measure (Space d)) →
        TendstoLocallyUniformly un u atTop →
        Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
          atTop (𝓝 0) →
        (∀ r : ℝ, 0 < r → ∃ B L T : ℝ≥0∞,
          B < ⊤ ∧ L < ⊤ ∧ T < ⊤ ∧
          ∀ᶠ n : ℕ in atTop,
            fractionalEnergy s (ball 0 r) (ball 0 (2 * r)) (un n) ≤ B ∧
              eLpNorm (un n) 2
                ((volume : Measure (Space d)).restrict (ball 0 r)) ≤ L ∧
              weightedTailNorm s (un n) ≤ T) →
        ∀ (Mn : ℕ → ℝ) (Mlim : ℝ), (∀ n, 0 ≤ Mn n) →
          Tendsto Mn atTop (𝓝 Mlim) →
          (∀ r : ℝ, 0 < r → ∀ w : Space d → ℝ, MemHs s w →
            (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 r)ᶜ, w x = 0) →
            ∀ c : ℝ, ∀ᶠ n : ℕ in atTop,
              0 ≤ (∫ z in ((ball (0 : Space d) r)ᶜ ×ˢ (ball 0 r)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => Kn n) 0
                    (fun x => un n x + c * w x) (fun x => un n x + c * w x) z -
                  energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) +
                Mn n *
                  (((volume : Measure (Space d))
                    (ball 0 r ∩ {x | 0 < un n x + c * w x})).toReal -
                   ((volume : Measure (Space d))
                    (ball 0 r ∩ {x | 0 < un n x})).toReal)) →
          weightedTailNorm s u < ⊤ ∧
            ∀ r : ℝ, 0 < r →
              MemLocalEnergy s (ball 0 r) (ball 0 (2 * r)) u ∧
              ∀ w : Space d → ℝ, MemHs s w →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 r)ᶜ,
                  w x = 0) → ∀ c : ℝ,
                Integrable
                  (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                  (volume : Measure (Space d × Space d)) ∧
                Integrable
                  (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                  ((volume : Measure (Space d × Space d)).restrict
                    (((ball (0 : Space d) r)ᶜ ×ˢ (ball 0 r)ᶜ)ᶜ)) ∧
                0 ≤ (∫ z in ((ball (0 : Space d) r)ᶜ ×ˢ (ball 0 r)ᶜ)ᶜ,
                  energyIntegrand (fun _ : ℝ => Kinf) 0
                      (fun x => u x + c * w x) (fun x => u x + c * w x) z -
                    energyIntegrand (fun _ : ℝ => Kinf) 0 u u z) +
                  Mlim *
                    (((volume : Measure (Space d))
                      (ball 0 r ∩ {x | 0 < u x + c * w x})).toReal -
                     ((volume : Measure (Space d))
                      (ball 0 r ∩ {x | 0 < u x})).toReal) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hdata⟩ :=
    exists_ellipticKernel_fixed_supported_relative_increment_convergence
      hd hs0 hs1 hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro un u hmeasn hmeasu hlocal hweighted hbudgets Mn Mlim hMn hM hcomparison
  choose B L T hB hL hT hbudget using hbudgets
  have hballs (R : ℝ) (hR : 0 < R) :=
    hdata (1 / 2) (ball 0 R) (ball 0 (2 * R))
      (isC1AlphaDomain_ball hd (1 / 2) (by norm_num) (by norm_num) 0 R hR)
      (by norm_num) isBounded_ball isOpen_ball.measurableSet
      (open_domain_relative_comparison_buffered_ball_geometry 0 R hR).1 R hR
      (open_domain_relative_comparison_buffered_ball_geometry 0 R hR).2
      un u hmeasn hmeasu hweighted (B R hR) (L R hR) (T R hR)
      (hB R hR) (hL R hR) (hT R hR) (hbudget R hR)
  refine ⟨(hballs 1 zero_lt_one).2.1, ?_⟩
  intro r hr
  obtain ⟨hlocalr, htailr, _⟩ := hballs r hr
  refine ⟨hlocalr, ?_⟩
  intro w hw hwsupport c
  have h2r : 0 < 2 * r := mul_pos (by norm_num) hr
  let A : Set (Space d) := ball 0 r
  let D : Set (Space d) := ball 0 (2 * r)
  let U : Set (Space d) := ball 0 (2 * (2 * r))
  let v : Space d → ℝ := fun x => c * w x
  let χ : Space d → ℝ := ballCutoff 0 (2 * r) h2r
  let q : ℝ → Space d → ℝ := fun δ x => v x - δ * χ x
  let F : (Space d → ℝ) → Space d × Space d → ℝ := fun p z =>
    energyIntegrand (fun _ : ℝ => Kinf) 0
        (fun x => u x + p x) (fun x => u x + p x) z -
      energyIntegrand (fun _ : ℝ => Kinf) 0 u u z
  let J : (Space d → ℝ) → ℝ := fun p => ∫ z, F p z
  let P : ℝ :=
    ((volume : Measure (Space d)) (A ∩ {x | 0 < u x + v x})).toReal -
      ((volume : Measure (Space d)) (A ∩ {x | 0 < u x})).toReal
  have hAmeas : MeasurableSet A := isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D := isOpen_ball.measurableSet
  have hAfinite : (volume : Measure (Space d)) A ≠ ⊤ := measure_ball_ne_top
  have hDfinite : (volume : Measure (Space d)) D ≠ ⊤ := measure_ball_ne_top
  have hAD : A ⊆ D := ball_subset_ball (by linarith only [hr])
  obtain ⟨hv, hvzeroA, hvzeroD, hχ, hχnonneg, hχone, hχzeroD, hq, hqzero⟩ :=
    ball_cutoff_plateau_perturbations hd hs0 hs1 0 (c := c) hr h2r hw hwsupport
  obtain ⟨hlocalD, htailD, houterTests⟩ := hballs (2 * r) h2r
  obtain ⟨hclosureD, hsepD⟩ := open_domain_relative_comparison_buffered_ball_geometry 0 (2 * r) h2r
  have hvariation (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :=
    localEnergy_relative_increment hd hs0 hKinf hlower hupper 0 D U
      isBounded_ball hDmeas isOpen_ball.measurableSet hclosureD
      (2 * r) h2r hsepD u p hlocalD
      (hmeasu.restrict (s := Uᶜ)) htailD hp hpzero 1
  have hF (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :
      Integrable (F p) (volume : Measure (Space d × Space d)) := by
    simpa only [F, one_mul] using (hvariation p hp hpzero).1
  have hactive (p : Space d → ℝ) (hp : MemHs s p)
      (hpzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, p x = 0) :
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F p z) = J p := by
    simpa only [F, J, one_mul] using (hvariation p hp hpzero).2.2.2
  have hbuffered (δ : ℝ) (hδ : 0 < δ) : 0 ≤ J (q δ) + Mlim * P := by
    let En : ℕ → ℝ := fun n =>
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
            (fun x => un (σ n) x + q δ x) (fun x => un (σ n) x + q δ x) z -
          energyIntegrand (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) (un (σ n)) z
    have hEn : Tendsto En atTop (𝓝 (J (q δ))) := by
      rw [← hactive (q δ) (hq δ) (hqzero δ)]
      simpa only [En, F, one_mul] using
        (houterTests (q δ) (hq δ) (hqzero δ) 1).2.2.2.2
    have hcompσ : ∀ᶠ n : ℕ in atTop,
        0 ≤ En n + Mn (σ n) *
          (((volume : Measure (Space d))
            (D ∩ {x | 0 < un (σ n) x + q δ x})).toReal -
           ((volume : Measure (Space d))
            (D ∩ {x | 0 < un (σ n) x})).toReal) := by
      simpa only [En, D, one_mul] using
        hσ.tendsto_atTop.eventually
          (hcomparison (2 * r) h2r (q δ) (hq δ) (hqzero δ) 1)
    have huniform : TendstoUniformlyOn un u atTop (closedBall (0 : Space d) r) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall (0 : Space d) r)).mp hlocal.tendstoLocallyUniformlyOn
    have herr : ∀ᶠ n : ℕ in atTop,
        ∀ x ∈ A, |un (σ n) x - u x| ≤ δ / 2 := by
      have he := Metric.tendstoUniformlyOn_iff.mp huniform (δ / 2) (half_pos hδ)
      filter_upwards [hσ.tendsto_atTop.eventually he] with n hn x hx
      have hx' : x ∈ closedBall (0 : Space d) r := ball_subset_closedBall hx
      have hb : |un (σ n) x - u x| < δ / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hn x hx'
      exact hb.le
    refine buffered_phase_comparison_of_eventual hAmeas hAfinite hDfinite hAD
      (fun n => (hmeasn (σ n)).restrict) hmeasu.restrict
      (fun x _ => ((hlocal.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)).comp
        hσ.tendsto_atTop) hvzeroA hχnonneg hχone hδ herr
      (fun n => hMn (σ n)) (hM.comp hσ.tendsto_atTop) hEn ?_
    simpa only [q, add_sub_assoc] using hcompσ
  have hvχ : MemHs s (fun x => v x + χ x) := hv.add s hχ
  have hvχzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      v x + χ x = 0 := by
    filter_upwards [hvzeroD, hχzeroD] with x hxv hxχ
    rw [show v x = 0 from hxv, show χ x = 0 from hxχ, add_zero]
  have hnegχ : MemHs s (fun x => -χ x) := by
    have heq : (fun x => -χ x) = (-1 : ℝ) • χ := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [heq]
    exact hχ.smul s (-1)
  have hnegχzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      -χ x = 0 := by
    filter_upwards [hχzeroD] with x hx
    rw [show χ x = 0 from hx, neg_zero]
  have hFv := hF v hv hvzeroD
  have hFvχ := hF (fun x => v x + χ x) hvχ hvχzero
  have hFχ := hF χ hχ hχzeroD
  have hFnegχ := hF (fun x => -χ x) hnegχ hnegχzero
  have hfinal : 0 ≤ J v + Mlim * P :=
    relative_increment_remove_plateau hFv hFvχ hFχ hFnegχ hbuffered
  obtain ⟨hclosurer, hsepr⟩ := open_domain_relative_comparison_buffered_ball_geometry 0 r hr
  have horiginal := localEnergy_relative_increment hd hs0 hKinf hlower hupper
    0 (ball 0 r) (ball 0 (2 * r)) isBounded_ball isOpen_ball.measurableSet
    isOpen_ball.measurableSet hclosurer r hr hsepr u w hlocalr
    (hmeasu.restrict (s := (ball 0 (2 * r))ᶜ)) htailr hw hwsupport c
  have hsmallActive :
      (∫ z in ((ball (0 : Space d) r)ᶜ ×ˢ (ball 0 r)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kinf) 0
            (fun x => u x + c * w x) (fun x => u x + c * w x) z -
          energyIntegrand (fun _ : ℝ => Kinf) 0 u u z) = J v := by
    simpa only [J, F, v] using horiginal.2.2.2
  refine ⟨horiginal.1, horiginal.2.1, ?_⟩
  rw [hsmallActive]
  simpa only [P, A, v] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal

end
