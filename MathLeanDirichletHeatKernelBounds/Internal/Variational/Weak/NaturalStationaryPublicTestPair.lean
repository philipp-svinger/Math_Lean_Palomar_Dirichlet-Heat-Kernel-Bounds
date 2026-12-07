/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyAbsolutePairBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual absolute spacetime pair integrability for a stationary continuous
profile with buffered regional energy and finite linear weighted tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem naturalPublicPair_joint_aestronglyMeasurable
    {d : ℕ} {s lower upper : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt) :
    AEStronglyMeasurable (fun z : ℝ × Space d × Space d =>
      (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
        (K0 z.2.1 z.2.2).toReal) (volume.restrict (I ×ˢ univ)) := by
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hproj :
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
    rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ, space_pair_volume_eq_prod]
    exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst,
      QuasiMeasurePreserving.prodMap
        (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_snd⟩
  have hum : AEStronglyMeasurable (fun z : SpaceTime d => u z.2)
      (volume.restrict (I ×ˢ univ)) :=
    (hucont.measurable.comp measurable_snd).aestronglyMeasurable.restrict
  have hφm := hφ.1.1.aestronglyMeasurable
  have hKm : AEStronglyMeasurable (fun z : ℝ × Space d × Space d => (K0 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := hK.1.ennreal_toReal.aestronglyMeasurable.restrict
  exact (((hum.comp_quasiMeasurePreserving hproj.1).sub
    (hum.comp_quasiMeasurePreserving hproj.2)).mul
      ((hφm.comp_quasiMeasurePreserving hproj.1).sub
        (hφm.comp_quasiMeasurePreserving hproj.2))).mul hKm

/-- Every actual public weak test has an absolutely integrable full
spacetime energy pair with a stationary natural-carrier profile. The input
needs only buffered regional energy and linear weighted tail, not full
interaction energy, global L2/Hs, harmonicity or a time-cancellation premise. -/
theorem natural_stationary_publicTest_pair_integrable
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (R : ℝ) (hR : 0 < R) (a b : ℝ) (_hab : a < b)
    {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) (ball (0 : Space d) R) φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
        (K0 z.2.1 z.2.2).toReal) (volume.restrict (Ioo a b ×ˢ univ)) := by
  let D : Set (Space d) := ball 0 R
  let U : Set (Space d) := ball 0 (R + 1)
  let I : Set ℝ := Ioo a b
  let f : ℝ × Space d × Space d → ℝ := fun z =>
    (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K0 z.2.1 z.2.2).toReal
  have hR1 : 0 < R + 1 := by linarith only [hR]
  have hDsub : D ⊆ U := ball_subset_ball (by linarith)
  have hDmeas : MeasurableSet D := measurableSet_ball
  have hUmeas : MeasurableSet U := measurableSet_ball
  have hclosure : closure D ⊆ U := by
    intro x hx
    have h := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    exact mem_ball.mpr (lt_of_le_of_lt h (by linarith))
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < R := by simpa only [D, mem_ball, dist_zero_right] using hx
    have hynorm : R + 1 ≤ ‖y‖ := by
      apply le_of_not_gt
      intro h
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using h))
    have ht := norm_add_le (y - x) x
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using ht
    linarith only [hxnorm, hynorm, htri]
  have huBig := huLocal (R + 1) hR1
  have hu : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume hDsub),
      (fractionalEnergy_mono s u hDsub (Subset.rfl)).trans_lt huBig.2.2⟩
  have hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) :=
    hucont.measurable.aemeasurable.restrict
  obtain ⟨C, _hC, hbound⟩ := localEnergy_testPair_absIntegral_hs_bound
    hd hs0 hlower hupper D U isBounded_ball hDmeas hUmeas hclosure
    1 (by norm_num) hsep u hu hext hutail
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hvnorm : Integrable (fun t => ‖v t‖) ((volume : Measure ℝ).restrict I) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp v).norm
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hfm : AEStronglyMeasurable f
      ((volume.restrict I).prod (volume : Measure (Space d × Space d))) := by
    have hm := naturalPublicPair_joint_aestronglyMeasurable K0 hK u hucont hφ
    rw [htriple] at hm
    exact hm
  have hrows : ∀ᵐ t ∂volume.restrict I,
      Integrable (fun z : Space d × Space d => f (t, z)) volume ∧
        (∫ z : Space d × Space d, ‖f (t, z)‖) ≤ C * ‖v t‖ := by
    filter_upwards [hv] with t ht
    have htest : MemHs s (fun x => φ (t, x)) :=
      (Hs.memHs_iff_exists_graph s _).2 ⟨(v t : Hs d s), ht⟩
    have htestzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, φ (t, x) = 0 := by
      have hrepD := ht.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (Space d))) (s := Dᶜ)))
      filter_upwards [hrepD, HsZero.exterior_ae_zero s D (v t)] with x hx hz
      exact hx.symm.trans hz
    have hgraph : Hs.ofMemHs s (fun x => φ (t, x)) htest = (v t : Hs d s) :=
      (Hs.ofMemHs_eq_iff s _ htest (v t : Hs d s)).2 ht
    refine ⟨localEnergy_testPair_integrable hd hs0 hK hlower hupper 0 D U isBounded_ball
      hDmeas hUmeas hclosure 1 (by norm_num) hsep u (fun x => φ (t, x)) hu
      hext hutail htest htestzero, ?_⟩
    have hb := hbound (fun _ : ℝ => K0) hK 0 (fun x => φ (t, x)) htest htestzero
    rw [hgraph] at hb
    simpa only [f, energyIntegrand, Real.norm_eq_abs, Submodule.norm_coe] using hb
  have hrowIntegrable : Integrable (fun t => ∫ z : Space d × Space d, ‖f (t, z)‖)
      (volume.restrict I) := by
    apply Integrable.mono' (hvnorm.const_mul C) hfm.norm.integral_prod_right'
    filter_upwards [hrows] with t ht
    have hn : 0 ≤ ∫ z : Space d × Space d, ‖f (t, z)‖ :=
      integral_nonneg fun z => norm_nonneg (f (t, z))
    have houter : ‖(∫ z : Space d × Space d, ‖f (t, z)‖)‖ =
        ∫ z : Space d × Space d, ‖f (t, z)‖ := by
      calc
        _ = |(∫ z : Space d × Space d, ‖f (t, z)‖)| := Real.norm_eq_abs _
        _ = _ := abs_of_nonneg hn
    exact houter.le.trans ht.2
  change Integrable f (volume.restrict (I ×ˢ univ))
  rw [htriple]
  exact (integrable_prod_iff hfm).2 ⟨hrows.mono (fun _ ht => ht.1), hrowIntegrable⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
