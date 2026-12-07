/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.Tactic.Linarith

/-! The signed local bound follows by applying the positive bound to both signs. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- A uniform signed bound on the half cylinder, obtained from the positive
unit bound for the solution and its negation. -/
theorem publicWeak_unit_signed_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let Ihalf : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
    let Dhalf : Set (Space d) := Metric.ball 0 (1 / 2)
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1) 0)
            (Ω ∩ Metric.ball (0 : Space d) 1) u f →
          u =ᵐ[volume.restrict
            (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
          ∀ H : ℝ, 0 ≤ H →
            mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤
              ENNReal.ofReal H →
            (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
              tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
            let A : ℝ := (eLpNorm u 2
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal
            ∀ᵐ z ∂volume.restrict (Ihalf ×ˢ Dhalf),
              |u z| ≤ C * (A + H) := by
  let Ihalf : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  let Dhalf : Set (Space d) := Metric.ball 0 (1 / 2)
  obtain ⟨C, hC, hpositive⟩ :=
    publicWeak_unit_positive_local_bound hd hs0 hs1 hds q r qprime rprime
      hq hr hgap lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u f hweak hzero H hH hf htail
  let I : Set ℝ := Ioo (-1) 0
  let D : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) 1
  let μunit : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)
  let A : ℝ := (eLpNorm u 2 μunit).toReal
  have hpositiveU := hpositive Ω hΩ K hK u f hweak hzero H hH hf htail
  have hweakNeg := publicWeak_neg s K I D u f hweak
  have hzeroNeg : (fun z => -u z) =ᵐ[
      volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 := by
    filter_upwards [hzero] with z hz
    simp [hz]
  have hfNeg : mixedLpNorm q r I D (fun z => -f z) ≤ ENNReal.ofReal H := by
    simpa only [mixedLpNorm_neg] using hf
  have htailNeg : ∀ᵐ t ∂volume.restrict I,
      tail s (1 / 2) (0 : Space d) (fun z => -u z) t ≤ ENNReal.ofReal H := by
    simpa only [tail_neg] using htail
  have hpositiveNeg := hpositive Ω hΩ K hK
    (fun z => -u z) (fun z => -f z) hweakNeg hzeroNeg H hH hfNeg htailNeg
  have hboundU : u ≤ᵐ[volume.restrict (Ihalf ×ˢ Dhalf)]
      fun _ => C * (A + H) := hpositiveU
  have hAneg : (eLpNorm (fun z => -u z) 2 μunit).toReal = A := by
    change (eLpNorm (-u) 2 μunit).toReal = (eLpNorm u 2 μunit).toReal
    rw [eLpNorm_neg]
  have hboundNeg : (fun z => -u z) ≤ᵐ[volume.restrict (Ihalf ×ˢ Dhalf)]
      fun _ => C * (A + H) := by
    change (fun z => -u z) ≤ᵐ[volume.restrict (Ihalf ×ˢ Dhalf)]
      fun _ => C * ((eLpNorm (fun z => -u z) 2 μunit).toReal + H) at hpositiveNeg
    rw [hAneg] at hpositiveNeg
    exact hpositiveNeg
  filter_upwards [hboundU, hboundNeg] with z hupper hlower
  apply abs_le.mpr
  constructor
  · linarith
  · exact hupper

end MathLeanDirichletHeatKernelBounds.Internal.Interior
