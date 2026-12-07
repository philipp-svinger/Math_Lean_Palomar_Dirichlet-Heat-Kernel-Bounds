/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedLowerDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedZeroDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.PositiveZeroVolumeFractions
import Mathlib.Tactic.Linarith

/-! Two-sided positive-phase density for bounded one-phase minima. -/

@[expose] public section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Both phases occupy a fixed fraction of every sufficiently small ball
at the original free-boundary point. The same constant is chosen before all
kernel, domain, minimum and scale data. -/
theorem onePhase_bounded_positive_phase_density_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D → u 0 = 0 →
            (0 : Space d) ∈ closure {q | 0 < u q} →
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
              C ≤ (volume : Measure (Space d)).real
                (ball (0 : Space d) r ∩ {q | 0 < u q}) /
                (volume : Measure (Space d)).real (ball (0 : Space d) r) ∧
              (volume : Measure (Space d)).real
                (ball (0 : Space d) r ∩ {q | 0 < u q}) /
                (volume : Measure (Space d)).real (ball (0 : Space d) r) ≤ 1 - C := by
  obtain ⟨Cp, hCp, hpositive⟩ :=
    onePhase_bounded_positive_phase_lower_density_exists hd hs hs1 hlower hupper M hM
  obtain ⟨Cz, hCz, hzeroDensity⟩ :=
    onePhase_bounded_zero_phase_lower_density_exists hd hs hs1 hlower hupper M hM
  refine ⟨min Cp Cz, lt_min hCp hCz, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure r hr hrsmall
  have hpositiveBound := hpositive K0 hK htrans D hDopen hDbounded hDunit
    u hminimum hrange hcontinuous hzero hclosure r hr hrsmall
  have hzeroBound := hzeroDensity K0 hK htrans D hDopen hDbounded hDunit
    u hminimum hrange hcontinuous hzero hclosure r hr hrsmall
  have hballD : ball (0 : Space d) r ⊆ D := by
    intro x hx
    apply hDunit
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_ball.mp hx).le.trans (by linarith only [hrsmall])
  have hsum := positive_zero_volume_fractions_add (0 : Space d) hr
    (u : Space d → ℝ) (hcontinuous.mono hballD) (fun x _ => (hrange x).1)
  refine ⟨(min_le_left Cp Cz).trans hpositiveBound, ?_⟩
  have hmin : min Cp Cz ≤ Cz := min_le_right Cp Cz
  linarith only [hzeroBound, hsum, hmin]

end MathLeanDirichletHeatKernelBounds.Internal
