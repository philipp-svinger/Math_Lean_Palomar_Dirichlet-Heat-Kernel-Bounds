/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseNormalizedBlowupSequence
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseNormalizedSequenceContradiction
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! The free-boundary local bound for the finite-interaction minimum class,
by the actual normalized blow-up contradiction from Ros-Oton--Weidner. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- A continuous nonnegative finite-interaction minimum vanishing at the
origin is uniformly bounded on the eighth-radius ball. The constant precedes
the domain, kernel, minimizer and evaluation point; it may depend on `M`. -/
theorem onePhase_freeBoundary_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (Space d)) (_hDopen : IsOpen D)
        (_hDbounded : Bornology.IsBounded D)
        (_hunit : Metric.closedBall (0 : Space d) 1 ⊆ D)
        (K0 : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
        (_htrans : ∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y)
        (u : Variational.InteractionLift d s D)
        (_hminimum : ∀ w : Variational.InteractionLift d s D,
          (w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K0) 0
              (u : Space d → ℝ) (u : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (u : Space d → ℝ) x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (w : Space d → ℝ) (w : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (w : Space d → ℝ) x})).toReal)
        (_hu_cont : ContinuousOn (u : Space d → ℝ)
          (Metric.closedBall (0 : Space d) 1))
        (_hu_nonneg : ∀ q : Space d, 0 ≤ (u : Space d → ℝ) q)
        (_hu_zero : (u : Space d → ℝ) 0 = 0)
        (p : Space d) (_hp : p ∈ Metric.ball 0 (1 / 8 : ℝ)),
        (u : Space d → ℝ) p ≤ C := by
  classical
  by_contra! hbad
  have hcounter (n : ℕ) := hbad ((n : ℝ)+1) (by positivity)
  choose D hD hbD hunit K0 hK htrans u hminimum huCont huNonneg huZero p hp hheight
    using hcounter
  have hpositive (n : ℕ) : 0 < (u n : Space d → ℝ) (p n) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [hheight n, hn]
  have hdiverge : Tendsto (fun n => (u n : Space d → ℝ) (p n)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    calc
      b ≤ (N : ℝ) := hN.le
      _ ≤ (n : ℝ) := by exact_mod_cast hn
      _ ≤ (n : ℝ)+1 := le_add_of_nonneg_right zero_le_one
      _ ≤ (u n : Space d → ℝ) (p n) := (hheight n).le
  obtain ⟨H, hH, hnormalize⟩ :=
    exists_onePhase_normalized_blowup_sequence hd hs hs1 hlambda hLambda
  obtain ⟨Kn, Mn, vn, zeta, hKn, hKnTrans, hMn, hMnLimit,
      hMin, hCont, hNonneg, hBound, hValues⟩ :=
    hnormalize D hD hbD hunit M hM K0 hK htrans u hminimum huCont huNonneg huZero
      p hp hpositive hdiverge
  refine onePhase_normalized_minimum_sequence_impossible hd hs hs1 hlambda hLambda
    Kn hKn hKnTrans vn hNonneg Mn (fun n => (hMn n).1) (fun n => (hMn n).2)
    hMnLimit hMin H hH.le ?_
    (fun n => (hCont n).mono ball_subset_closedBall)
    (fun n => (hValues n).1) zeta (fun n => (hValues n).2.1)
    (fun n => (hValues n).2.2)
  intro n x hx
  rw [abs_of_nonneg (hNonneg n x)]
  exact hBound n x hx

end MathLeanDirichletHeatKernelBounds.Internal
