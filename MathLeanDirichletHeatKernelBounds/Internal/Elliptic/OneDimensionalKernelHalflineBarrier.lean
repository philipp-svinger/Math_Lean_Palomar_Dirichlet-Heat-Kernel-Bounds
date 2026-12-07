/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFixedKernelBlowupHarmonic
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFixedKernelMinimumFamily
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMonotoneBlowupBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Ordinary existence of a one-dimensional kernel-adapted half-line barrier.
The fixed-kernel family and the single compactness extraction are consumed
directly. This module defines no canonical barrier or uniqueness predicate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- Structural constants control a continuous, nonnegative, monotone
half-line barrier for every actual elliptic translation-invariant kernel.
The barrier has finite weighted tail and actual regional energy on all
centered balls, and is harmonic against every positive-half-line ball's
HsZero tests. No global Hs/L2 or full-interaction lift of the barrier is asserted. -/
theorem exists_one_dimensional_kernel_halfline_barrier
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
        ∃ b : Space 1 → ℝ,
          Continuous b ∧
          (∀ x, 0 ≤ b x) ∧
          (∀ x, x 0 ≤ 0 → b x = 0) ∧
          (∀ x y, x 0 ≤ y 0 → b x ≤ b y) ∧
          (∀ x y, |b x - b y| ≤ C * (dist x y) ^ s) ∧
          (∀ x, 0 < x 0 → c * (x 0) ^ s ≤ b x ∧ b x ≤ C * (x 0) ^ s) ∧
          weightedTailNorm s b < ⊤ ∧
          (∀ L : ℝ, 0 < L →
            MemLocalEnergy s (ball (0 : Space 1) L) (ball (0 : Space 1) L) b) ∧
          ∀ (a : Space 1) (r : ℝ), 0 < r →
            (∀ x ∈ ball a r, 0 < x 0) → ∀ p : HsZero 1 s (ball a r),
              energyForm (fun _ : ℝ => K0) 0 b (Hs.toL2 s (p : Hs 1 s)) = 0 := by
  classical
  obtain ⟨Mhat, hMhat, hfamily⟩ :=
    exists_onePhase_fixed_kernel_blowup_minimum_family hs0 hs1 hlower hupper
  obtain ⟨A, _hA, hharmonicFactory⟩ :=
    onePhase_bounded_minimizer_blowup_fixed_kernel_harmonic_subsequence_exists
      hs0 hs1 hlower hupper Mhat hMhat.le
  obtain ⟨c, C, hc, hC, hboundsFactory⟩ :=
    onePhase_bounded_monotone_blowup_limit_bounds_exists hs0 hs1 hlower hupper Mhat hMhat
  refine ⟨c, C, hc, hC, ?_⟩
  intro K0 hK0 htrans0
  let R : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hR : ∀ n, 0 < R n := by
    intro n
    dsimp only [R]
    positivity
  have hRzero : Tendsto R atTop (𝓝 0) := by
    simpa only [R, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨K, D, u, hKdata, hDdata, hminimum, hprofiles, hkernel⟩ :=
    hfamily K0 hK0 htrans0 R hR
  have hK (n : ℕ) : IsEllipticKernel s lower upper (fun _ : ℝ => K n) :=
    (hKdata n).1
  have htrans (n : ℕ) : ∀ x y a : Space 1, K n (x + a) (y + a) = K n x y :=
    (hKdata n).2
  have hDopen (n : ℕ) : IsOpen (D n) := (hDdata n).1
  have hDbounded (n : ℕ) : Bornology.IsBounded (D n) := (hDdata n).2.1
  have hDunit (n : ℕ) : closedBall (0 : Space 1) 1 ⊆ D n := (hDdata n).2.2
  have hrange (n : ℕ) : ∀ x, 0 ≤ u n x ∧ u n x ≤ 1 := (hprofiles n).1
  have hcont (n : ℕ) : ContinuousOn (u n : Space 1 → ℝ) (D n) := (hprofiles n).2.1
  have hzero (n : ℕ) : u n 0 = 0 := (hprofiles n).2.2.1
  have hfree (n : ℕ) : (0 : Space 1) ∈ closure {x | 0 < u n x} := by
    exact (closure_mono (inter_subset_right :
      D n ∩ {x | 0 < u n x} ⊆ {x | 0 < u n x})) (hprofiles n).2.2.2.1
  have hleft (n : ℕ) : ∀ x ∈ D n, x 0 ≤ 0 → u n x = 0 :=
    (hprofiles n).2.2.2.2.1
  have hpositive (n : ℕ) : ∀ x ∈ D n, 0 < x 0 → 0 < u n x :=
    (hprofiles n).2.2.2.2.2.1
  have hmono (n : ℕ) : ∀ x ∈ D n, ∀ y ∈ D n, x 0 ≤ y 0 → u n x ≤ u n y :=
    (hprofiles n).2.2.2.2.2.2
  obtain ⟨v, hvcontinuous, hvtail, _hvzero, _hvnonneg, _hvgrowth,
    σ, hσ, hlocal, _hweighted, hregional, hharmonic⟩ :=
    hharmonicFactory K0 hK0 htrans0 K hK htrans D hDopen hDbounded hDunit
      u hminimum hrange hcont hzero hpositive R hR hRzero hkernel
  have hRσzero : Tendsto (fun n : ℕ => R (σ n)) atTop (𝓝 0) :=
    hRzero.comp hσ.tendsto_atTop
  have hbounds := hboundsFactory
    (fun n => K (σ n)) (fun n => hK (σ n)) (fun n => htrans (σ n))
    (fun n => D (σ n)) (fun n => hDopen (σ n)) (fun n => hDbounded (σ n))
    (fun n => hDunit (σ n)) (fun n => u (σ n))
    (fun n => hminimum (σ n)) (fun n => hrange (σ n)) (fun n => hcont (σ n))
    (fun n => hzero (σ n)) (fun n => hfree (σ n))
    (fun n => hleft (σ n)) (fun n => hmono (σ n))
    (fun n => R (σ n)) (fun n => hR (σ n)) hRσzero v hlocal
  obtain ⟨hvnonneg, hvleft, hvmono, hvholder, hvpowers⟩ := hbounds
  refine ⟨v, hvcontinuous, hvnonneg, hvleft, hvmono, ?_, hvpowers,
    hvtail, hregional, hharmonic⟩
  intro x y
  simpa only [dist_eq_norm] using hvholder x y

end MathLeanDirichletHeatKernelBounds.Internal
