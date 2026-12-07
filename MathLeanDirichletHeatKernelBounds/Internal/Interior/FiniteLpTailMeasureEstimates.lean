/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CubicMeasurePersistence
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedMeasureShrinking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual measure estimates under finite extended time-Lp ordinary-tail data.
Both applications derive the preliminary real-tail L² class from the original
public weak solution. The constants are selected before p, so no dependence on
p or on the size of the finite positive-tail norm is introduced. The specified
negative-tail height assumptions remain explicit. These are linear unforced
weak-solution applications, not an expansion of positivity or a global-tail
comparison theorem. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal

/-- Cubic buffered persistence with a natural finite extended Lp tail, p>=2.
The common original continuous trace is selected before every nonnegative
height; all closed-time and actual AE-time high-set conclusions are retained. -/
theorem publicWeak_finiteLp_tail_cubic_measure_persistence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) :
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ p : ℝ≥0∞, 2 ≤ p →
        ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
        ∀ (R : ℝ) (x₀ : Space d), 0 < R →
          ∀ (a b : ℝ), a < b → b - a ≤ (c * alpha ^ 3) * R ^ (2 * s) →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ u : SpaceTime d → ℝ,
                IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (3 * R / 2)) u
                  (fun _ => 0) →
                tailTimeNorm p (Ioo a b) s ((3 * R / 2) / 2) x₀ u < ∞ →
                (∀ᵐ z ∂volume.restrict
                  (Ioo a b ×ˢ Metric.ball x₀ (3 * R / 2)), 0 ≤ u z) →
                ∃ H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ R)),
                  ContinuousOn H (Icc a b) ∧
                  (∀ᵐ t ∂volume.restrict (Ioo a b),
                    (H t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ R)]
                      (fun x => u (t, x))) ∧
                  (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R),
                    0 ≤ (H t : Space d → ℝ) x) ∧
                  ∀ M : ℝ, 0 ≤ M →
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      tail s ((3 * R / 2) / 2) x₀
                        (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
                    alpha * (volume : Measure (Space d)).real
                        (Metric.ball x₀ R) ≤
                      ((volume.restrict (Metric.ball x₀ R))
                        {x | M ≤ (H a : Space d → ℝ) x}).toReal →
                    (∀ t ∈ Icc a b,
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) ∧
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ u (t, x)}).toReal) := by
  have persistence := publicWeak_cubic_buffered_negative_measure_persistence_exists
    hd hs0 hs1 lambda Lambda hlambda hlambdaLambda
  refine persistence.elim ?_
  intro c cData
  refine ⟨c, cData.1, cData.2.1, ?_⟩
  intro p hp alpha halpha halpha1 R x₀ hR a b hab htime K hK u hu htail hnonneg
  have hParent : 0 < 3 * R / 2 := by positivity
  have hTail₂ : MemLp (fun t => (tail s ((3 * R / 2) / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)) :=
    (publicWeak_physical_ordinaryTail_memLp_two hd hs0 a b x₀ (3 * R / 2) hParent
      K u (fun _ => 0) hu p hp htail x₀ ((3 * R / 2) / 2) (half_pos hParent)).2
  exact cData.2.2 alpha halpha halpha1 R x₀ hR a b hab htime K hK u hu hTail₂ hnonneg

/-- The full sigma*H shrinking threshold and cylinder-fraction bound under
finite extended time-Lp ordinary-tail data, with p>=2 including infinity.
The data-only constant precedes p and all geometric and solution data. -/
theorem publicWeak_finiteLp_tail_negative_measure_shrinking
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (alpha sigma H : ℝ), 0 < alpha → alpha ≤ 1 →
        0 < sigma → sigma ≤ 1 / 2 → 0 < H →
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
      ∀ (a b : ℝ), a < b → delta * R ^ (2 * s) ≤ b - a →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
        tailTimeNorm p (Ioo a b) s R x₀ u < ∞ →
        (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ (2 * R)), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal (sigma * H)) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          alpha * (volume : Measure (Space d)).real (Metric.ball x₀ R) ≤
            (volume : Measure (Space d)).real
              (Metric.ball x₀ R ∩ {x | H ≤ u (t, x)})) →
        (volume : Measure (SpaceTime d)).real
            ({z | u z ≤ sigma * H} ∩ (Ioo a b ×ˢ Metric.ball x₀ R)) ≤
          (C * sigma / (delta * alpha)) *
            (volume : Measure (SpaceTime d)).real (Ioo a b ×ˢ Metric.ball x₀ R) := by
  have shrinking := publicWeak_negative_measure_shrinking_full_level
    hd hs0 hs1 lambda Lambda hlambda hLambda
  refine shrinking.elim ?_
  intro C cData
  refine ⟨C, cData.1, ?_⟩
  intro p hp delta hdelta hdelta1 alpha sigma H halpha halpha1 hsigma hsigma1 hH
    R x₀ hR a b hab htime K hK u hu htail hnonneg htailMinus hhigh
  have hParent : 0 < 2 * R := by positivity
  have hhalf : (2 * R) / 2 = R := by ring
  have htailParent : tailTimeNorm p (Ioo a b) s ((2 * R) / 2) x₀ u < ∞ := by
    simpa only [hhalf] using htail
  have hTail₂ : MemLp (fun t => (tail s R x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)) :=
    (publicWeak_physical_ordinaryTail_memLp_two hd hs0 a b x₀ (2 * R) hParent
      K u (fun _ => 0) hu p hp htailParent x₀ R hR).2
  exact cData.2 delta hdelta hdelta1 alpha sigma H halpha halpha1 hsigma hsigma1 hH
    R x₀ hR a b hab htime K hK u hu hTail₂ hnonneg htailMinus hhigh

end MathLeanDirichletHeatKernelBounds.Internal.Interior
