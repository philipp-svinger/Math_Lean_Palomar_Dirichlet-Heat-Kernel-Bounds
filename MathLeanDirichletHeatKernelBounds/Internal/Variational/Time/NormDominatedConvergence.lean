/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.UnifTight

/-! A varying-majorant convergence lemma for nonlinear energy tests.
The majorants converge in Lᵖ; a common pointwise majorant is not required.
This is the Vitali step in the strong-continuity proof for truncations. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Almost-everywhere convergence is strong Lᵖ convergence when the norms are
bounded by an Lᵖ-convergent family. This works on infinite measure spaces. -/
theorem tendsto_eLpNorm_of_ae_of_convergent_majorant
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f g : ℕ → α → E} {f₀ g₀ : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf₀ : MemLp f₀ p μ)
    (hg : ∀ n, MemLp (g n) p μ) (hg₀ : MemLp g₀ p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖g n x‖)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hgg : Tendsto (fun n => eLpNorm (g n - g₀) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0) := by
  obtain ⟨_, hUI, hTight⟩ :=
    (tendstoInMeasure_iff_tendsto_Lp hp hp_top hg hg₀).mpr hgg
  have hUI_f : UnifIntegrable f p μ := hUI.ae_mono hf (fun n => by
    filter_upwards [hbound n] with x hx
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx)
  have hTight_f : UnifTight f p μ := by
    intro ε hε
    obtain ⟨S, hS, hμS, hsmall⟩ := hTight.exists_measurableSet_indicator hε.ne'
    refine ⟨S, hμS.ne, fun n => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.compl.nullMeasurableSet]
    apply (eLpNorm_mono_ae (hf n).restrict
      ((hbound n).filter_mono ae_restrict_le)).trans
    simpa only [eLpNorm_indicator_eq_eLpNorm_restrict hS.compl.nullMeasurableSet] using hsmall n
  exact tendsto_Lp_of_tendsto_ae hp hp_top hf hf₀ hUI_f hTight_f hfg

/-- A continuous map whose value norm is bounded by its input norm preserves
L² membership. No Lipschitz bound on differences is assumed. -/
theorem memLp_comp_of_continuous_norm_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ)
    {P : E → E} (hP : Continuous P) (hbound : ∀ x, ‖P x‖ ≤ ‖x‖) :
    MemLp (P ∘ f) 2 μ :=
  hf.of_le (hP.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall (fun x => hbound (f x)))

/-- Continuous norm-decreasing maps induce a continuous map on L² paths.
This transfers spatial energy continuity to strong L²-time continuity. -/
theorem continuous_l2_composition_of_norm_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {P : E → E} (hP : Continuous P)
    (hbound : ∀ x, ‖P x‖ ≤ ‖x‖) :
    Continuous (fun u : Lp E 2 μ =>
      (memLp_comp_of_continuous_norm_le (Lp.memLp u) hP hbound).toLp (P ∘ u)) := by
  apply SeqContinuous.continuous
  intro u u₀ hu
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hu.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => memLp_comp_of_continuous_norm_le (Lp.memLp (u (ns (ms n)))) hP hbound)
    _ (memLp_comp_of_continuous_norm_le (Lp.memLp u₀) hP hbound)).mpr
  apply tendsto_eLpNorm_of_ae_of_convergent_majorant (by norm_num) (by norm_num)
    (fun n => hP.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (memLp_comp_of_continuous_norm_le (Lp.memLp u₀) hP hbound)
    (fun n => Lp.memLp _) (Lp.memLp u₀)
    (fun n => Eventually.of_forall (fun x => hbound ((u (ns (ms n))) x)))
  · filter_upwards [hae] with x hx
    exact (hP.tendsto _).comp hx
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      ((hu.comp hns).comp hms.tendsto_atTop)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
