/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedLocalGrowthRescaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderWeightedCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

/-! Blow-up compactness for globally bounded functions with actual local
Hölder control at a zero. The global bound is an explicit additional input;
expanding-ball growth alone is not used to infer prelimit tail tightness. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Local Hölder control and a global bound produce one blow-up subsequence
converging both locally uniformly and in the weighted tail norm. No
minimizing property or nontriviality of the limit is asserted here. -/
theorem exists_weighted_blowup_subsequence_of_uniformly_bounded_local_holder
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : ℕ → Space d → ℝ) (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (x₀ : Space d) (hzero : ∀ n, u n x₀ = 0)
    (r₀ C H : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hbound : ∀ n x, |u n x| ≤ H)
    (hholder : ∀ n, ∀ x ∈ ball x₀ r₀, ∀ y ∈ ball x₀ r₀,
      |u n x - u n y| ≤ C * ‖x - y‖ ^ s)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRzero : Tendsto R atTop (𝓝 0)) :
    ∃ v : Space d → ℝ, Continuous v ∧ weightedTailNorm s v < ⊤ ∧
      v 0 = 0 ∧ (∀ x, |v x| ≤ (C+H/r₀^s)*‖x‖^s) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly
          (fun n x => (R (σ n)^s)⁻¹*u (σ n) (x₀+R (σ n) • x)) v atTop ∧
        (∀ K : Set (Space d), IsCompact K →
          TendstoUniformlyOn
            (fun n x => (R (σ n)^s)⁻¹*u (σ n) (x₀+R (σ n) • x)) v atTop K) ∧
        Tendsto (fun n => weightedTailNorm s
          (fun x => (R (σ n)^s)⁻¹*u (σ n) (x₀+R (σ n) • x)-v x)) atTop (𝓝 0) := by
  let f : ℕ → Space d → ℝ := fun n x => (R n^s)⁻¹*u n (x₀+R n • x)
  let A : ℝ := C+H/r₀^s
  have hA : 0 ≤ A := add_nonneg hC (div_nonneg hH (Real.rpow_nonneg hr₀.le _))
  have hlocal (n : ℕ) : ∀ y ∈ ball x₀ r₀, |u n y| ≤ C*‖y-x₀‖^s := by
    intro y hy
    simpa only [hzero n, sub_zero] using hholder n y hy x₀ (mem_ball_self hr₀)
  have hgrowth (n : ℕ) (x : Space d) : |f n x| ≤ A*‖x‖^s := by
    exact rescaled_global_growth_of_bounded_local_growth s hs x₀ (u n) r₀ hr₀ C hC H hH
      (hbound n) (hlocal n) (R n) (hR n) x
  have hmeas (n : ℕ) : AEMeasurable (f n) (volume : Measure (Space d)) := by
    let S := spatialAffine x₀ (R n) (hR n) (LinearIsometryEquiv.refl ℝ (Space d))
    have hq : QuasiMeasurePreserving S
        (volume : Measure (Space d)) volume := by
      refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
      change Measure.map (spatialAffine x₀ (R n) (hR n)
        (LinearIsometryEquiv.refl ℝ (Space d))) volume ≪ volume
      rw [spatialAffine_map_volume]
      exact Measure.smul_absolutelyContinuous
    simpa only [f, S, Function.comp_def, spatialAffine_apply,
      LinearIsometryEquiv.coe_refl, id_eq, Pi.mul_def] using
      (aemeasurable_const.mul ((hu n).comp_quasiMeasurePreserving hq))
  have hbounds : ∀ L : ℝ, 0 < L → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ closedBall (0 : Space d) L, |f n x| ≤ B) ∧
      (∀ x ∈ closedBall (0 : Space d) L, ∀ y ∈ closedBall (0 : Space d) L,
        |f n x-f n y| ≤ B*‖x - y‖ ^ s) := by
    intro L hL
    refine ⟨max C (A*L^s), hC.trans (le_max_left _ _), ?_⟩
    have hevent : ∀ᶠ n : ℕ in atTop, R n*L < r₀ := by
      have ht : Tendsto (fun n => R n*L) atTop (𝓝 0) := by
        simpa only [zero_mul] using hRzero.mul_const L
      exact ht.eventually (gt_mem_nhds hr₀)
    filter_upwards [hevent] with n hn
    constructor
    · intro x hx
      exact (hgrowth n x).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) hs.le) hA).trans
        (le_max_right _ _))
    · intro x hx y hy
      have hh := rescaled_local_holder_of_local_holder s hs x₀ (u n) r₀ hr₀ C hC
        (fun a b ha hb => hholder n a ha b hb)
        (R n) L (hR n) hL hn x y hx hy
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have htail : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      weightedTailNorm s ((ball (0 : Space d) L)ᶜ.indicator (f n)) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨L, hL, htail⟩ :=
      uniform_exterior_tail_tightness_of_ae_subcritical_growth hd s s A hs hs.le
        (by linarith) hA ε hε
    refine ⟨L, hL, Filter.Eventually.of_forall fun n => htail (f n) (hmeas n) ?_⟩
    exact ae_of_all _ fun x => (hgrowth n x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg x) (by linarith) hs.le) hA)
  obtain ⟨v, hv, hvtail, σ, hσ, hloc, hcompact, hweighted⟩ :=
    exists_weighted_locally_uniform_subsequence_of_eventual_holder_bounds
      hs.le hs f hmeas hbounds htail
  have hvbound (x : Space d) : |v x| ≤ A*‖x‖^s := by
    have hp := (hloc.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have ha : Tendsto (fun n => |f (σ n) x|) atTop (𝓝 |v x|) := by
      simpa only [Real.norm_eq_abs, Function.comp_def] using
        (continuous_norm.tendsto (v x)).comp hp
    exact le_of_tendsto ha (Filter.Eventually.of_forall fun n => hgrowth (σ n) x)
  have hvzero : v 0 = 0 := by
    have hz : |v 0| ≤ 0 := by
      simpa only [norm_zero, Real.zero_rpow hs.ne', mul_zero] using hvbound 0
    exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  exact ⟨v, hv, hvtail, hvzero, hvbound, σ, hσ, hloc, hcompact, hweighted⟩

end MathLeanDirichletHeatKernelBounds.Internal
