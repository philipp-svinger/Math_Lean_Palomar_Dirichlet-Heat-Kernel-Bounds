/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationContinuity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormDominatedConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier

/-! Strong L²-time convergence of normal contractions and their fixed spatial
cutoffs. These are approximation results for nonlinear energy tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- A normal contraction decreases a single zero-exterior energy norm. -/
theorem hsZero_comp_lipschitz_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (u : HsZero d s D) :
    ‖HsZero.comp_lipschitz s D u hF h0‖ ≤ ‖u‖ :=
  hs_comp_lipschitz_norm_le s hF h0 (u : Hs d s)

/-- Normal contraction preserves the actual L²-time energy class. -/
theorem hsZero_comp_lipschitz_memLp {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} {U : ℝ → HsZero d s D} (hU : MemLp U 2 μ)
    {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    MemLp (fun t => HsZero.comp_lipschitz s D (U t) hF h0) 2 μ :=
  memLp_comp_of_continuous_norm_le hU (hsZero_comp_lipschitz_continuous s D hF h0)
    (hsZero_comp_lipschitz_norm_le s D hF h0)

/-- Truncations of strongly convergent energy approximants converge in the
full L²-time Hˢ norm, including the Gagliardo difference part. -/
theorem truncation_energyApprox_tendsto {d : ℕ} (s : ℝ) (D : Set (Space d))
    {μ : Measure ℝ} {U : ℕ → Lp (HsZero d s D) 2 μ} {u : Lp (HsZero d s D) 2 μ}
    (hU : Tendsto U atTop (𝓝 u)) {F : ℝ → ℝ} (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) :
    Tendsto (fun n => eLpNorm (fun t =>
      HsZero.comp_lipschitz s D (U n t) hF h0 -
        HsZero.comp_lipschitz s D (u t) hF h0) 2 μ) atTop (𝓝 0) := by
  let P : HsZero d s D → HsZero d s D := fun v => HsZero.comp_lipschitz s D v hF h0
  have hc : Continuous P := hsZero_comp_lipschitz_continuous s D hF h0
  have hb : ∀ v, ‖P v‖ ≤ ‖v‖ := hsZero_comp_lipschitz_norm_le s D hF h0
  have ht := ((continuous_l2_composition_of_norm_le (μ := μ) hc hb).tendsto u).comp hU
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => memLp_comp_of_continuous_norm_le (Lp.memLp (U n)) hc hb)
    _ (memLp_comp_of_continuous_norm_le (Lp.memLp u) hc hb)).mp ht

/-- Fixed smooth spatial cutoffs preserve the strong convergence of
truncations in L²-time energy. The product is the existing concrete cutoff. -/
theorem cutoff_truncation_energyApprox_tendsto {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (D : Set (Space d))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {μ : Measure ℝ} {U : ℕ → Lp (HsZero d s D) 2 μ} {u : Lp (HsZero d s D) 2 μ}
    (hU : Tendsto U atTop (𝓝 u)) {F : ℝ → ℝ} (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) :
    Tendsto (fun n => eLpNorm (fun t =>
      ballCutoffHsZeroCLM hd hs hs1 x₀ R hR D
        (HsZero.comp_lipschitz s D (U n t) hF h0) -
      ballCutoffHsZeroCLM hd hs hs1 x₀ R hR D
        (HsZero.comp_lipschitz s D (u t) hF h0)) 2 μ) atTop (𝓝 0) := by
  let P : HsZero d s D → HsZero d s D := fun v => HsZero.comp_lipschitz s D v hF h0
  have hc : Continuous P := hsZero_comp_lipschitz_continuous s D hF h0
  have hb : ∀ v, ‖P v‖ ≤ ‖v‖ := hsZero_comp_lipschitz_norm_le s D hF h0
  let V (v : Lp (HsZero d s D) 2 μ) :=
    (memLp_comp_of_continuous_norm_le (Lp.memLp v) hc hb).toLp (P ∘ v)
  have ht : Tendsto (fun n => V (U n)) atTop (𝓝 (V u)) :=
    ((continuous_l2_composition_of_norm_le hc hb).tendsto u).comp hU
  let L := ballCutoffHsZeroCLM hd hs hs1 x₀ R hR D
  have hm := (L.compLpL 2 μ).continuous.tendsto (V u) |>.comp ht
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hm
  apply hraw.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [L.coeFn_compLp (V (U n)), L.coeFn_compLp (V u),
    (memLp_comp_of_continuous_norm_le (Lp.memLp (U n)) hc hb).coeFn_toLp,
    (memLp_comp_of_continuous_norm_le (Lp.memLp u) hc hb).coeFn_toLp]
    with t hn h₀ hVn hV₀
  change L.compLp (V (U n)) t - L.compLp (V u) t = _
  have hfirst := congrArg₂ (fun x y : HsZero d s D => x - y) hn h₀
  have hsecond := congrArg₂ (fun x y : HsZero d s D => L x - L y) hVn hV₀
  exact hfirst.trans hsecond

end MathLeanDirichletHeatKernelBounds.Internal.Variational
