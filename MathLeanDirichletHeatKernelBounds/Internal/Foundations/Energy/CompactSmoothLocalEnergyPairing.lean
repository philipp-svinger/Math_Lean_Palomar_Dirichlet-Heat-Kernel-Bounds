/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A smooth compact test pairs integrably with a locally finite-energy function
having finite weighted tail. The local-energy buffer is chosen from the test's
compact support inside the proof. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A smooth compactly supported test has an integrable energy pairing with a
continuous function of locally finite energy and finite weighted tail. The
local-energy and exterior-separation regions are constructed from the test. -/
theorem compact_smooth_local_energy_pairing_integrable
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (u φ : Space d → ℝ)
    (hucont : Continuous u)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball 0 R) (Metric.ball 0 R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφcompact : HasCompactSupport φ) :
    Integrable (energyIntegrand K t u φ)
      (volume : Measure (Space d × Space d)) := by
  have htsupportCompact : IsCompact (tsupport φ) := hφcompact
  obtain ⟨r₀, hr₀, htsupportBall⟩ :=
    htsupportCompact.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
  let R : ℝ := r₀ + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hr₀R : r₀ ≤ R := by dsimp [R]; linarith
  have htsupportD : tsupport φ ⊆ Metric.ball (0 : Space d) R :=
    htsupportBall.trans (Metric.ball_subset_ball hr₀R)
  let D : Set (Space d) := Metric.ball (0 : Space d) R
  let U : Set (Space d) := Metric.ball (0 : Space d) (R + 1)
  have hDsubsetBig : D ⊆ Metric.ball (0 : Space d) (R + 1) := by
    exact Metric.ball_subset_ball (by linarith)
  have hclosureDU : closure D ⊆ U := by
    intro x hx
    have hxclosed : x ∈ Metric.closedBall (0 : Space d) R :=
      Metric.closure_ball_subset_closedBall hx
    have hdist : dist x (0 : Space d) ≤ R := Metric.mem_closedBall.mp hxclosed
    change x ∈ Metric.ball (0 : Space d) (R + 1)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist (by linarith))
  have hDbounded : Bornology.IsBounded D := by
    dsimp only [D]
    exact Metric.isBounded_ball
  have hDmeas : MeasurableSet D := by
    dsimp only [D]
    exact measurableSet_ball
  have hUmeas : MeasurableSet U := by
    dsimp only [U]
    exact measurableSet_ball
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < R := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hx)
    have hynorm : R + 1 ≤ ‖y‖ := by
      apply le_of_not_gt
      intro hylt
      apply hy
      change y ∈ Metric.ball (0 : Space d) (R + 1)
      exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hylt)
    have htriangle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      have h := norm_add_le (y - x) x
      simpa only [sub_add_cancel, norm_sub_rev y x] using h
    linarith
  have hlocalBig : MemLocalEnergy s U U u := by
    simpa only [U] using huLocal (R + 1) (by linarith)
  have hlocal : MemLocalEnergy s D U u := by
    refine ⟨hlocalBig.1, ?_, ?_⟩
    · exact hlocalBig.2.1.mono_measure
        (Measure.restrict_mono_set volume hDsubsetBig)
    · exact lt_of_le_of_lt
        (fractionalEnergy_mono s u hDsubsetBig (Subset.rfl)) hlocalBig.2.2
  have hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) :=
    hucont.measurable.aemeasurable.restrict
  have hφHs : MemHs s φ := memHs_of_contDiff_compact hd hs0 hs1 φ hφ hφcompact
  have hφsupport : Function.support φ ⊆ D :=
    (subset_tsupport φ).trans htsupportD
  have hφzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, φ x = 0 := by
    apply ae_restrict_of_forall_mem hDmeas.compl
    intro x hx
    have hxnot : x ∉ Function.support φ := fun h => hx (hφsupport h)
    exact Function.notMem_support.mp hxnot
  exact localEnergy_testPair_integrable hd hs0 hK hlower hupper t D U
    hDbounded hDmeas hUmeas hclosureDU 1 (by norm_num) hsep u φ hlocal hext
    hutail hφHs hφzero

end MathLeanDirichletHeatKernelBounds.Internal
