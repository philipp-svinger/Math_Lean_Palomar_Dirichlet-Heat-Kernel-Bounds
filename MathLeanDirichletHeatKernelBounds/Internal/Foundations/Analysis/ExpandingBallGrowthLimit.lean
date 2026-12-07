/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Transfer a fixed growth bound from expanding balls to a pointwise limit.
The sequence members are only assumed to satisfy the bound eventually on the
expanding balls where it is known; no global profile for those members is used.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A bound on expanding balls passes to a pointwise limit with the same
constant and exponent. -/
theorem pointwise_growth_of_expanding_ball_bounds {d : ℕ}
    {un : ℕ → Space d → ℝ} {R : ℕ → ℝ} {v : Space d → ℝ}
    (C β : ℝ) (hR : Tendsto R atTop atTop)
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) (R n), |un n x| ≤ C * ‖x‖ ^ β)
    (hconv : ∀ x, Tendsto (fun n : ℕ => un n x) atTop (𝓝 (v x))) :
    ∀ x, |v x| ≤ C * ‖x‖ ^ β := by
  intro x
  have hR_x : ∀ᶠ n : ℕ in atTop, ‖x‖ < R n :=
    hR.eventually (Ioi_mem_atTop ‖x‖)
  have hbound_x : ∀ᶠ n : ℕ in atTop, |un n x| ≤ C * ‖x‖ ^ β := by
    filter_upwards [hbound, hR_x] with n hn hRn
    apply hn x
    simpa only [mem_ball_zero_iff] using hRn
  have hconv_abs : Tendsto (fun n : ℕ => |un n x|) atTop (𝓝 |v x|) := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      (continuous_norm.tendsto (v x)).comp (hconv x)
  exact le_of_tendsto hconv_abs hbound_x

/-- A pointwise global subcritical polynomial bound implies finiteness of the
existing weighted-tail norm. -/
theorem weightedTailNorm_lt_top_of_pointwise_subcritical_growth {d : ℕ}
    (hd : 0 < d) (s β C : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hC : 0 ≤ C) {v : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hgrowth : ∀ x, |v x| ≤ C * ‖x‖ ^ β) :
    weightedTailNorm s v < ∞ := by
  apply weightedTailNorm_lt_top_of_ae_subcritical_growth
    hd s β C hs hβ₀ hβ hC hv
  filter_upwards [] with x
  have hpow : ‖x‖ ^ β ≤ (1 + ‖x‖) ^ β :=
    Real.rpow_le_rpow (norm_nonneg x) (by linarith) hβ₀
  calc
    |v x| ≤ C * ‖x‖ ^ β := hgrowth x
    _ ≤ C * (1 + ‖x‖) ^ β := mul_le_mul_of_nonneg_left hpow hC

/-- The expanding-ball bound and pointwise convergence produce the global
profile needed by the subcritical weighted-tail estimate. -/
theorem weightedTailNorm_lt_top_of_expanding_ball_growth {d : ℕ}
    (hd : 0 < d) (s β C : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hC : 0 ≤ C)
    {un : ℕ → Space d → ℝ} {R : ℕ → ℝ} {v : Space d → ℝ}
    (hR : Tendsto R atTop atTop)
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) (R n), |un n x| ≤ C * ‖x‖ ^ β)
    (hconv : ∀ x, Tendsto (fun n : ℕ => un n x) atTop (𝓝 (v x)))
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    weightedTailNorm s v < ∞ := by
  apply weightedTailNorm_lt_top_of_pointwise_subcritical_growth
    hd s β C hs hβ₀ hβ hC hv
  exact pointwise_growth_of_expanding_ball_bounds C β hR hbound hconv

/-- Along a strictly increasing subsequence, eventual growth on the original
expanding balls and locally uniform convergence produce both global growth
of the limit and its finite subcritical weighted-tail norm. -/
theorem expanding_ball_subsequence_growth_and_weighted_tail {d : ℕ}
    (hd : 0 < d) (s β C : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hC : 0 ≤ C)
    {un : ℕ → Space d → ℝ} {R : ℕ → ℝ} {σ : ℕ → ℕ} {v : Space d → ℝ}
    (hR : Tendsto R atTop atTop) (hσ : StrictMono σ)
    (hbound : ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) (R n), |un n x| ≤ C * ‖x‖ ^ β)
    (hconv : TendstoLocallyUniformlyOn
      (fun n : ℕ => fun x : Space d => un (σ n) x) v atTop Set.univ)
    (hv : AEMeasurable v (volume : Measure (Space d))) :
    (∀ x, |v x| ≤ C * ‖x‖ ^ β) ∧ weightedTailNorm s v < ∞ := by
  have hσ_tendsto : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have hRσ : Tendsto (fun n : ℕ => R (σ n)) atTop atTop :=
    hR.comp hσ_tendsto
  have hboundσ : ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) (R (σ n)), |un (σ n) x| ≤ C * ‖x‖ ^ β :=
    hσ_tendsto.eventually hbound
  have hconv_pointwise :
      ∀ x, Tendsto (fun n : ℕ => un (σ n) x) atTop (𝓝 (v x)) := by
    intro x
    exact hconv.tendsto_at (Set.mem_univ x)
  have hgrowth : ∀ x, |v x| ≤ C * ‖x‖ ^ β :=
    pointwise_growth_of_expanding_ball_bounds C β hRσ hboundσ hconv_pointwise
  exact ⟨hgrowth,
    weightedTailNorm_lt_top_of_pointwise_subcritical_growth
      hd s β C hs hβ₀ hβ hC hv hgrowth⟩

end MathLeanDirichletHeatKernelBounds.Internal
