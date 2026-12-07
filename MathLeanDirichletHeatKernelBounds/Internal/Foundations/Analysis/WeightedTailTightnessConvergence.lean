/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedTruncationWeightedTailConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou

/-! A local-to-global weighted-tail convergence step from tightness. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Global almost-everywhere pointwise convergence, eventual uniform bounds on
each ball, and uniformly vanishing actual exterior weighted tails imply strong
convergence in the literal `weightedTailNorm`. The local and tail thresholds
may depend on the chosen radius and tolerance. -/
theorem weightedTailNorm_tendsto_zero_of_ae_tendsto_of_eventual_local_bound_of_vanishing_tails
    {d : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hlocal : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) R)),
          |u n x| ≤ C)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (u n)) ≤
          ENNReal.ofReal ε) :
    Tendsto (fun n => weightedTailNorm s (fun x => u n x - v x)) atTop (𝓝 0) := by
  classical
  let normSeq : ℕ → ℝ≥0∞ := fun n =>
    weightedTailNorm s (fun x => u n x - v x)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · simp [htop]
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let δ : ℝ := ε.toReal / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let q : ℝ≥0∞ := ENNReal.ofReal δ
  have hq : 0 < q := ENNReal.ofReal_pos.mpr hδ
  have hqsum : q + (q + q) = ε := by
    calc
      q + (q + q) = ENNReal.ofReal δ + ENNReal.ofReal (δ + δ) := by
        simp only [q, ← ENNReal.ofReal_add hδ.le hδ.le]
      _ = ENNReal.ofReal (δ + (δ + δ)) :=
        (ENNReal.ofReal_add hδ.le (add_nonneg hδ.le hδ.le)).symm
      _ = ENNReal.ofReal ε.toReal := by
        congr 1
        dsimp [δ]
        ring
      _ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨R, hR, htailEventually⟩ := htail δ hδ
  obtain ⟨C, hC, hlocalEventually⟩ := hlocal R hR
  obtain ⟨Ntail, hNtail⟩ := Filter.eventually_atTop.1 htailEventually
  obtain ⟨Nlocal, hNlocal⟩ := Filter.eventually_atTop.1 hlocalEventually
  let N : ℕ := max Nlocal Ntail
  let B : Set (Space d) := ball (0 : Space d) R
  let uShift : ℕ → Space d → ℝ := fun n x => u (n + N) x
  have hballSet : MeasurableSet B := by
    dsimp [B]
    exact isOpen_ball.measurableSet
  have hfarSet : MeasurableSet Bᶜ := hballSet.compl
  have hlocalShiftBound : ∀ n,
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict B), |uShift n x| ≤ C := by
      intro n
      have hindex : Nlocal ≤ n + N :=
        (le_max_left _ _).trans (Nat.le_add_left N n)
      simpa only [uShift] using hNlocal (n + N) hindex
  have htailShiftBound : ∀ n,
        weightedTailNorm s (Bᶜ.indicator (uShift n)) ≤ q := by
      intro n
      have hindex : Ntail ≤ n + N :=
        (le_max_right _ _).trans (Nat.le_add_left N n)
      simpa [uShift, B, q] using hNtail (n + N) hindex
  have hconvShift : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => uShift n x) atTop (𝓝 (v x)) := by
      filter_upwards [hconv] with x hx
      simpa only [uShift, Function.comp_def] using hx.comp (Filter.tendsto_add_atTop_nat N)
  obtain ⟨_, _, hballLimitMeas, hlocalConv⟩ :=
      bounded_truncation_weightedTailNorm_tendsto s hs (0 : Space d) R C hC
        uShift v hv hlocalShiftBound
        (ae_restrict_of_ae (s := B) hconvShift)
  have hballSeqMeas (n : ℕ) :
        AEMeasurable (B.indicator (uShift n)) (volume : Measure (Space d)) := by
      exact (aemeasurable_indicator_iff hballSet).2
        ((hu (n + N)).restrict)
  have hfarSeqMeas (n : ℕ) :
        AEMeasurable (Bᶜ.indicator (uShift n)) (volume : Measure (Space d)) := by
      exact (aemeasurable_indicator_iff hfarSet).2
        ((hu (n + N)).restrict)
  have hfarLimitMeas :
        AEMeasurable (Bᶜ.indicator v) (volume : Measure (Space d)) := by
      exact (aemeasurable_indicator_iff hfarSet).2 hv.restrict
  have hconvFar : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => Bᶜ.indicator (uShift n) x) atTop
          (𝓝 (Bᶜ.indicator v x)) := by
      filter_upwards [hconvShift] with x hx
      by_cases hxB : x ∈ B
      · have hxnot : x ∉ Bᶜ := by simpa [Set.mem_compl_iff] using hxB
        simp [Set.indicator_of_notMem hxnot]
      · have hxcomp : x ∈ Bᶜ := by simpa [Set.mem_compl_iff] using hxB
        simpa only [Set.indicator_of_mem hxcomp] using hx
  have htailFatou := weightedTailNorm_liminf_le_of_ae s
      (fun n => Bᶜ.indicator (uShift n)) (Bᶜ.indicator v) hfarSeqMeas hconvFar
  have htailLiminf :
        liminf (fun n => weightedTailNorm s (Bᶜ.indicator (uShift n))) atTop ≤ q := by
      refine liminf_le_of_le (by isBoundedDefault) ?_
      intro b hb
      obtain ⟨n, hn⟩ :=
        (hb.and (Filter.Eventually.of_forall htailShiftBound)).exists
      exact hn.1.trans hn.2
  have htailLimit : weightedTailNorm s (Bᶜ.indicator v) ≤ q :=
      htailFatou.trans htailLiminf
  have hlocalSmall : ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s
          (fun x => B.indicator (uShift n) x - B.indicator v x) ≤ q :=
      (ENNReal.tendsto_nhds_zero.1 hlocalConv) q hq
  have hdecomp (n : ℕ) :
        (fun x => uShift n x - v x) =
          (fun x => B.indicator (uShift n) x - B.indicator v x) +
            (fun x => Bᶜ.indicator (uShift n) x - Bᶜ.indicator v x) := by
      funext x
      by_cases hx : x ∈ B
      · have hxnot : x ∉ Bᶜ := by simpa [Set.mem_compl_iff] using hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hxnot]
      · have hxcomp : x ∈ Bᶜ := by simpa [Set.mem_compl_iff] using hx
        simp [Set.indicator_of_notMem hx, Set.indicator_of_mem hxcomp]
  have hlocalDiffMeas (n : ℕ) :
        AEMeasurable
          (fun x => B.indicator (uShift n) x - B.indicator v x)
          (volume : Measure (Space d)) :=
      (hballSeqMeas n).sub hballLimitMeas
  have hfarDiffMeas (n : ℕ) :
        AEMeasurable
          (fun x => Bᶜ.indicator (uShift n) x - Bᶜ.indicator v x)
          (volume : Measure (Space d)) :=
      (hfarSeqMeas n).sub hfarLimitMeas
  have hfarDiffBound (n : ℕ) :
        weightedTailNorm s
          (fun x => Bᶜ.indicator (uShift n) x - Bᶜ.indicator v x) ≤
          weightedTailNorm s (Bᶜ.indicator (uShift n)) +
            weightedTailNorm s (Bᶜ.indicator v) := by
      have h := weightedTailNorm_add_le_ae s (hfarSeqMeas n) hfarLimitMeas.neg
      have hneg : weightedTailNorm s (-Bᶜ.indicator v) =
          weightedTailNorm s (Bᶜ.indicator v) := by
        unfold weightedTailNorm
        simp only [Pi.neg_apply, abs_neg]
      rw [hneg] at h
      simpa only [sub_eq_add_neg, Pi.neg_apply] using h
  have hwholeBound (n : ℕ) :
        weightedTailNorm s (fun x => uShift n x - v x) ≤
          weightedTailNorm s
            (fun x => B.indicator (uShift n) x - B.indicator v x) + (q + q) := by
      calc
        _ ≤ weightedTailNorm s
              (fun x => B.indicator (uShift n) x - B.indicator v x) +
              weightedTailNorm s
                (fun x => Bᶜ.indicator (uShift n) x - Bᶜ.indicator v x) := by
          rw [hdecomp n]
          exact weightedTailNorm_add_le_ae s (hlocalDiffMeas n) (hfarDiffMeas n)
        _ ≤ weightedTailNorm s
              (fun x => B.indicator (uShift n) x - B.indicator v x) +
              (weightedTailNorm s (Bᶜ.indicator (uShift n)) +
                weightedTailNorm s (Bᶜ.indicator v)) :=
          add_le_add le_rfl (hfarDiffBound n)
        _ ≤ weightedTailNorm s
              (fun x => B.indicator (uShift n) x - B.indicator v x) + (q + q) :=
          add_le_add le_rfl (add_le_add (htailShiftBound n) htailLimit)
  have hshiftSmall : ∀ᶠ n : ℕ in atTop, normSeq (n + N) ≤ ε := by
      filter_upwards [hlocalSmall] with n hn
      change weightedTailNorm s (fun x => u (n + N) x - v x) ≤ ε
      calc
        _ ≤ weightedTailNorm s
              (fun x => B.indicator (uShift n) x - B.indicator v x) + (q + q) := by
          simpa only [uShift] using hwholeBound n
        _ ≤ q + (q + q) := add_le_add hn le_rfl
        _ = ε := hqsum
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hshiftSmall
  refine Filter.eventually_atTop.2 ⟨M + N, ?_⟩
  intro m hm
  have hNle : N ≤ m := (Nat.le_add_left N M).trans hm
  have hMle : M ≤ m - N := (Nat.le_sub_iff_add_le hNle).2 hm
  simpa [Nat.sub_add_cancel hNle] using hM (m - N) hMle

end MathLeanDirichletHeatKernelBounds.Internal
