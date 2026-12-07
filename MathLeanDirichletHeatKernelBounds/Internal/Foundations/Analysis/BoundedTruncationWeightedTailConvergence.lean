/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Weighted-tail convergence of bounded ball truncations.

For functions with a common bound on a fixed ball, local almost-everywhere
pointwise convergence gives convergence of the literal ball truncations in
the existing `weightedTailNorm`. The proof uses a measurable minorant of each
lower lintegral, so no measurability premise on the sequence is needed.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem ennreal_weighted_abs_le {d : ℕ} (s M : ℝ) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (x : Space d) (a : ℝ) (ha : |a| ≤ M) :
    ENNReal.ofReal (|a| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) ≤ ENNReal.ofReal M := by
  have hp : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hden : 1 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hp
  have hden_pos : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
    lt_of_lt_of_le zero_lt_one hden
  have hmul : M ≤ M * (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
    calc
      M = M * 1 := by ring
      _ ≤ M * (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
        mul_le_mul_of_nonneg_left hden hM
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ hden_pos).2 (ha.trans hmul)

/-- Uniformly bounded truncations on a fixed ball converge strongly in the
existing weighted tail norm. The limit's local bound is deduced from the
pointwise convergence and the common sequence bound. -/
theorem bounded_truncation_weightedTailNorm_tendsto
    {d : ℕ} (s : ℝ) (hs : 0 ≤ s) (x₀ : Space d) (R C : ℝ) (hC : 0 ≤ C)
    (vSeq : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hbound : ∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ R)),
      |vSeq n x| ≤ C)
    (hconv : ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ R)),
      Tendsto (fun n => vSeq n x) atTop (𝓝 (v x))) :
    (∀ n, weightedTailNorm s ((ball x₀ R).indicator (vSeq n)) < ⊤) ∧
      weightedTailNorm s ((ball x₀ R).indicator v) < ⊤ ∧
      AEMeasurable ((ball x₀ R).indicator v) (volume : Measure (Space d)) ∧
      Tendsto
        (fun n => weightedTailNorm s
          (fun x => (ball x₀ R).indicator (vSeq n) x -
            (ball x₀ R).indicator v x))
        atTop (𝓝 0) := by
  classical
  let B : Set (Space d) := ball x₀ R
  let μ : Measure (Space d) := volume
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hboundAll : ∀ᵐ x ∂μ.restrict B, ∀ n, |vSeq n x| ≤ C :=
    ae_all_iff.mpr hbound
  have hconvAmbient : ∀ᵐ x ∂μ, x ∈ B →
      Tendsto (fun n => vSeq n x) atTop (𝓝 (v x)) :=
    (ae_restrict_iff' hB).mp hconv
  have hboundAmbient : ∀ᵐ x ∂μ, x ∈ B → ∀ n, |vSeq n x| ≤ C :=
    (ae_restrict_iff' hB).mp hboundAll
  have hlimitLocal : ∀ᵐ x ∂μ.restrict B, |v x| ≤ C := by
    filter_upwards [hboundAll, hconv] with x hxn hx
    have hupper : v x ≤ C :=
      le_of_tendsto hx (Filter.Eventually.of_forall fun n => (abs_le.mp (hxn n)).2)
    have hlower : -C ≤ v x :=
      ge_of_tendsto hx (Filter.Eventually.of_forall fun n => (abs_le.mp (hxn n)).1)
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hlimitAmbient : ∀ᵐ x ∂μ, x ∈ B → |v x| ≤ C :=
    (ae_restrict_iff' hB).mp hlimitLocal
  have hvolumeBound : ENNReal.ofReal C * μ B < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hweightedNorm_le (M : ℝ) (hM : 0 ≤ M) (u : Space d → ℝ)
      (hu : ∀ᵐ x ∂μ, x ∈ B → |u x| ≤ M) :
      weightedTailNorm s (B.indicator u) ≤ ENNReal.ofReal M * μ B := by
    unfold weightedTailNorm
    calc
      (∫⁻ x, ENNReal.ofReal
          (|(B.indicator u) x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) ∂μ) ≤
        ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal M) x ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hu] with x hx
          by_cases hBx : x ∈ B
          · simpa only [Set.indicator_of_mem hBx] using
              ennreal_weighted_abs_le s M hs hM x (u x) (hx hBx)
          · simp [Set.indicator_of_notMem hBx]
      _ = ENNReal.ofReal M * μ B := lintegral_indicator_const hB _
  have hseqFinite : ∀ n,
      weightedTailNorm s (B.indicator (vSeq n)) < ⊤ := by
    intro n
    exact (hweightedNorm_le C hC (vSeq n)
      (hboundAmbient.mono (fun x hx hBx => hx hBx n))).trans_lt hvolumeBound
  have hlimitFinite : weightedTailNorm s (B.indicator v) < ⊤ := by
    exact (hweightedNorm_le C hC v hlimitAmbient).trans_lt hvolumeBound
  have hlimitMeas : AEMeasurable (B.indicator v) μ :=
    (aemeasurable_indicator_iff hB).2 hv.restrict
  let F : ℕ → Space d → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (|(B.indicator (vSeq n)) x - (B.indicator v) x| /
      (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
  let G : Space d → ℝ≥0∞ := B.indicator (fun _ => ENNReal.ofReal (2 * C))
  have hGfinite : (∫⁻ x, G x ∂μ) < ⊤ := by
    change (∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (2 * C)) x ∂μ) < ⊤
    rw [lintegral_indicator_const hB]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hFbound : ∀ n, F n ≤ᵐ[μ] G := by
    intro n
    filter_upwards [hboundAmbient, hlimitAmbient] with x hxn hxv
    by_cases hBx : x ∈ B
    · have hdiff : |vSeq n x - v x| ≤ 2 * C := by
        calc
          |vSeq n x - v x| ≤ |vSeq n x| + |v x| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le (vSeq n x) (v x)
          _ ≤ C + C := add_le_add (hxn hBx n) (hxv hBx)
          _ = 2 * C := by ring
      calc
        F n x = ENNReal.ofReal
            (|vSeq n x - v x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
              simp [F, Set.indicator_of_mem hBx]
        _ ≤ ENNReal.ofReal (2 * C) :=
          ennreal_weighted_abs_le s (2 * C) hs (by positivity) x _ hdiff
        _ = G x := by simp [G, Set.indicator_of_mem hBx]
    · simp [F, G, Set.indicator_of_notMem hBx]
  have hFzero : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hconvAmbient] with x hx
    by_cases hBx : x ∈ B
    · have hsub : Tendsto
          (fun n => (B.indicator (vSeq n)) x - (B.indicator v) x)
          atTop (𝓝 0) := by
        simpa [Set.indicator_of_mem hBx] using (hx hBx).sub_const (v x)
      have hreal : Tendsto
          (fun n => |vSeq n x - v x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
          atTop (𝓝 0) := by
        have h := (continuous_abs.continuousAt.tendsto.comp hsub).div_const
          ((1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
        simpa only [Set.indicator_of_mem hBx, abs_zero, zero_div, Function.comp_def] using h
      simpa [F, Set.indicator_of_mem hBx] using ENNReal.tendsto_ofReal hreal
    · simp [F, Set.indicator_of_notMem hBx]
  have hminorant (n : ℕ) : ∃ g : Space d → ℝ≥0∞,
      Measurable g ∧ g ≤ F n ∧
        (∫⁻ x, F n x ∂μ) = ∫⁻ x, g x ∂μ :=
    exists_measurable_le_lintegral_eq μ (F n)
  choose g hgmeas hgle hgeq using hminorant
  have hgBound : ∀ n, g n ≤ᵐ[μ] G := by
    intro n
    filter_upwards [hFbound n] with x hx
    exact (hgle n x).trans hx
  have hgLimit : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [hFzero] with x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hx
      (Filter.Eventually.of_forall fun n => bot_le)
      (Filter.Eventually.of_forall fun n => hgle n x)
  have hgIntegral : Tendsto (fun n => ∫⁻ x, g n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence G hgmeas hgBound
      (ne_of_lt hGfinite) hgLimit
  have hFIntegral : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 0) :=
    hgIntegral.congr' (Filter.Eventually.of_forall fun n => (hgeq n).symm)
  refine ⟨hseqFinite, hlimitFinite, hlimitMeas, ?_⟩
  simpa [weightedTailNorm, F, B] using hFIntegral

end MathLeanDirichletHeatKernelBounds.Internal
