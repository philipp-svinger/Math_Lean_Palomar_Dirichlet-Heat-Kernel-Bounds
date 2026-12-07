/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases

/-! Closedness and Hilbert completeness of the Gagliardo graph. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology

/-- The Gagliardo graph is closed in the square-sum L² product. -/
theorem isClosed_gagliardoGraph (d : ℕ) (s : ℝ) :
    IsClosed (hsGraph d s : Set (HsAmbient d)) := by
  apply IsSeqClosed.isClosed
  intro u p hu hp
  have hf : Tendsto (fun n => (u n).fst) atTop (𝓝 p.fst) :=
    (Continuous.tendsto (show Continuous (fun q : HsAmbient d => q.fst) from
      WithLp.continuous_fst (p := 2)
        (α := Lp ℝ 2 (volume : Measure (Space d)))
        (β := Lp ℝ 2 (volume : Measure (Space d × Space d)))) p).comp hp
  obtain ⟨a, ha, hfa⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hg : Tendsto (fun n => (u (a n)).snd) atTop (𝓝 p.snd) :=
    (Continuous.tendsto (show Continuous (fun q : HsAmbient d => q.snd) from
      WithLp.continuous_snd (p := 2)
        (α := Lp ℝ 2 (volume : Measure (Space d)))
        (β := Lp ℝ 2 (volume : Measure (Space d × Space d)))) p).comp
          (hp.comp ha.tendsto_atTop)
  obtain ⟨b, hb, hgb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hfab : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => (u (a (b n))).fst x) atTop (𝓝 (p.fst x)) := by
    filter_upwards [hfa] with x hx
    exact hx.comp hb.tendsto_atTop
  have hfabTrue : (fun x : Space d =>
      Tendsto (fun n => (u (a (b n))).fst x) atTop (𝓝 (p.fst x))) =ᵐ[volume]
        (fun _ => True) := by
    filter_upwards [hfab] with x hx
    exact propext ⟨fun _ => trivial, fun _ => hx⟩
  have hpairProd : ∀ᵐ z ∂((volume : Measure (Space d)).prod volume),
      Tendsto (fun n => gagliardoDifference s
        ((u (a (b n))).fst : Space d → ℝ) z) atTop
          (𝓝 (gagliardoDifference s (p.fst : Space d → ℝ) z)) := by
    filter_upwards [ae_pair_of_ae hfabTrue hfabTrue] with z hz
    have hx := hz.1.symm ▸ trivial
    have hy := hz.2.symm ▸ trivial
    simp only [gagliardoDifference]
    exact ((hx.sub hy).div_const _)
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      Tendsto (fun n => gagliardoDifference s
        ((u (a (b n))).fst : Space d → ℝ) z) atTop
          (𝓝 (gagliardoDifference s (p.fst : Space d → ℝ) z)) := by
    simpa only [space_pair_volume_eq_prod] using hpairProd
  have hgraph : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      ∀ n, (u (a (b n))).snd z =
        gagliardoDifference s ((u (a (b n))).fst : Space d → ℝ) z := by
    exact ae_all_iff.mpr (fun n => hu (a (b n)))
  change HsGraphRel s (p.fst : Space d → ℝ) p.snd
  filter_upwards [hpair, hgb, hgraph] with z hG hL hEq
  exact tendsto_nhds_unique (by simpa only [hEq] using hL) hG

instance instCompleteSpaceHs (d : ℕ) (s : ℝ) : CompleteSpace (Hs d s) := by
  let : IsClosed (hsGraph d s : Set (HsAmbient d)) := isClosed_gagliardoGraph d s
  infer_instance

instance instSecondCountableTopologyHs (d : ℕ) (s : ℝ) :
    SecondCountableTopology (Hs d s) := by
  have : MeasurableSpace.CountablyGenerated (Space d) := inferInstance
  have : MeasurableSpace.CountablyGenerated (Space d × Space d) := inferInstance
  have : SFinite (volume : Measure (Space d)) := inferInstance
  have : SFinite (volume : Measure (Space d × Space d)) := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : IsSeparable (volume : Measure (Space d)) := inferInstance
  have : IsSeparable (volume : Measure (Space d × Space d)) := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (Space d))) := inferInstance
  have : SecondCountableTopology
      (Lp ℝ 2 (volume : Measure (Space d × Space d))) := inferInstance
  have : SecondCountableTopology (HsAmbient d) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology
    (hsGraph d s : Set (HsAmbient d))

namespace Hs

/-- Norm convergence in the graph gives convergence in the spatial L² component. -/
theorem tendsto_toL2 {d : ℕ} (s : ℝ) {u : ℕ → Hs d s} {v : Hs d s}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => toL2 s (u n)) atTop (𝓝 (toL2 s v)) := by
  exact (Continuous.tendsto
    ((show Continuous (fun q : HsAmbient d => q.fst) from
      WithLp.continuous_fst (p := 2)
        (α := Lp ℝ 2 (volume : Measure (Space d)))
        (β := Lp ℝ 2 (volume : Measure (Space d × Space d)))).comp continuous_subtypeVal)
    v).comp h

/-- The Gagliardo energy of a graph element is the squared norm of its difference field. -/
theorem energy_eq_snd_norm_sq {d : ℕ} (s : ℝ) (u : Hs d s) :
    (fractionalEnergy s Set.univ Set.univ
      (toL2 s u : Space d → ℝ)).toReal = ‖u.val.snd‖ ^ 2 := by
  have h₁ := norm_sq s u
  have h₂ := norm_sq_eq_energy s u
  linarith

/-- Norm convergence makes the energy of the differences tend to zero. -/
theorem tendsto_energy_sub_zero {d : ℕ} (s : ℝ)
    {u : ℕ → Hs d s} {v : Hs d s} (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => (fractionalEnergy s Set.univ Set.univ
      (toL2 s (u n - v) : Space d → ℝ)).toReal) atTop (𝓝 0) := by
  simp_rw [energy_eq_snd_norm_sq]
  have hsub : Tendsto (fun n => u n - v) atTop (𝓝 (0 : Hs d s)) := by
    simpa using h.sub (show Tendsto (fun _ : ℕ => v) atTop (𝓝 v) from
      tendsto_const_nhds)
  have hsnd : Tendsto (fun n => (u n - v).val.snd) atTop
      (𝓝 ((0 : Hs d s).val.snd)) := by
    exact (Continuous.tendsto
      ((show Continuous (fun q : HsAmbient d => q.snd) from
        WithLp.continuous_snd (p := 2)
          (α := Lp ℝ 2 (volume : Measure (Space d)))
          (β := Lp ℝ 2 (volume : Measure (Space d × Space d)))).comp continuous_subtypeVal)
      0).comp hsub
  convert (hsnd.norm.pow 2) using 1; simp

end Hs

end MathLeanDirichletHeatKernelBounds.Internal
