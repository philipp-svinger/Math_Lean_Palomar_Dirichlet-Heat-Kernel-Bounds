/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.VectorProductRule

/-! Physical affine paths of interaction data, with all-time interior sections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

theorem FiniteIntervalC1ScalarPath.continuousOn_value {a b : ℝ}
    (χ : FiniteIntervalC1ScalarPath a b) : ContinuousOn χ.value (Icc a b) := by
  intro t ht
  exact (χ.derivative_hasDerivAt t ht).continuousAt.continuousWithinAt

/-- The literal spatial combination represents the affine interior L² path at every time. -/
theorem finite_interval_affine_sections {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : Space d → ℝ)
    (hψ : MemLp ψ 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (t : ℝ) :
    ∃ hm : MemLp (fun x => χ.value t * ψ x + β.value t * g x) 2 (volume.restrict D),
      hm.toLp (fun x => χ.value t * ψ x + β.value t * g x) =
        finiteIntervalAffinePath χ β (hψ.toLp ψ) (hg.toLp g) t := by
  exact ⟨(hψ.const_smul (χ.value t)).add (hg.const_smul (β.value t)), rfl⟩

/-- Genuine right trace of the literal affine function, on every subset of the domain. -/
theorem finite_interval_affine_physical_trace {d : ℕ} {a b : ℝ}
    (hab : a < b) (D : Set (Space d)) (χ β : FiniteIntervalC1ScalarPath a b)
    (ψ g : Space d → ℝ) (hψ : MemLp ψ 2 (volume.restrict D))
    (hg : MemLp g 2 (volume.restrict D)) (E : Set (Space d)) (hED : E ⊆ D) :
    Tendsto (fun t => eLpNorm (fun x =>
      (χ.value t * ψ x + β.value t * g x) -
        (χ.value a * ψ x + β.value a * g x)) 2 (volume.restrict E))
      (𝓝[>] a) (𝓝 0) := by
  let u : SpaceTime d → ℝ := fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2
  let h := finiteIntervalAffinePath χ β (hψ.toLp ψ) (hg.toLp g)
  obtain ⟨hm, he⟩ := finite_interval_affine_sections χ β ψ g hψ hg a
  exact energyRepresentative_shiftedInitialTrace D hab u h
    (finite_interval_affine_path_continuousOn χ β _ _)
    (fun t _ => finite_interval_affine_sections χ β ψ g hψ hg t)
    (fun x => χ.value a * ψ x + β.value a * g x) hm he E hED

/-- Finite public norms, interaction energy and tail of the literal affine path.
Neither spatial input is required to lie in full-space Hs or L². -/
theorem interactionLift_affine_time_data {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) (χ β : FiniteIntervalC1ScalarPath a b)
    (ψ g : InteractionLift d s D) :
    let u : SpaceTime d → ℝ := fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2
    AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
    mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ ∧
    mixedLpNorm 2 2 (Ioo a b) D u < ∞ ∧
    (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ ∧
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞ := by
  let u : SpaceTime d → ℝ := fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2
  have hψm : AEMeasurable (ψ : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using ψ.localEnergy.1
  have hgm : AEMeasurable (g : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using g.localEnergy.1
  have hχm : AEStronglyMeasurable χ.value (volume.restrict (Ioo a b)) :=
    χ.continuousOn_value.aestronglyMeasurable_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hβm : AEStronglyMeasurable β.value (volume.restrict (Ioo a b)) :=
    β.continuousOn_value.aestronglyMeasurable_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (hχm.comp_fst.mul hψm.aestronglyMeasurable.comp_snd).add
      (hβm.comp_fst.mul hgm.aestronglyMeasurable.comp_snd)
  have hnorms := energyRepresentative_mixedNorms D u
    (finiteIntervalAffinePath χ β (ψ.localEnergy.2.1.toLp ψ) (g.localEnergy.2.1.toLp g))
    (finite_interval_affine_path_continuousOn χ β _ _)
    (fun t _ => finite_interval_affine_sections χ β ψ g ψ.localEnergy.2.1 g.localEnergy.2.1 t)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn χ.continuousOn_value).isBounded.exists_norm_le
  obtain ⟨G, hG⟩ :=
    (isCompact_Icc.image_of_continuousOn β.continuousOn_value).isBounded.exists_norm_le
  have hbndχ : ∀ t ∈ Ioo a b, |χ.value t| ≤ C := by
    intro t ht
    exact hC _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  have hbndβ : ∀ t ∈ Ioo a b, |β.value t| ≤ G := by
    intro t ht
    exact hG _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  have henergy : ∀ t ∈ Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x)) ≤
        2 * (ENNReal.ofReal (C ^ 2) * fractionalEnergy s D univ ψ) +
        2 * (ENNReal.ofReal (G ^ 2) * fractionalEnergy s D univ g) := by
    intro t ht
    have hsum := fractionalEnergy_add_le_ae s D univ
      (hψm.const_mul (χ.value t)) (hgm.const_mul (β.value t))
    change fractionalEnergy s D univ (fun x => u (t, x)) ≤ _ at hsum
    rw [fractionalEnergy_smul, fractionalEnergy_smul] at hsum
    apply hsum.trans
    have hχsq : χ.value t ^ 2 ≤ C ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le (hbndχ t ht)) (le_of_abs_le (hbndχ t ht))
    have hβsq : β.value t ^ 2 ≤ G ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le (hbndβ t ht)) (le_of_abs_le (hbndβ t ht))
    gcongr
  have htail : ∀ t ∈ Ioo a b,
      weightedTailNorm s (fun x => u (t, x)) ≤
        ENNReal.ofReal C * weightedTailNorm s ψ +
        ENNReal.ofReal G * weightedTailNorm s g := by
    intro t ht
    have hsum := weightedTailNorm_add_le_ae s
      (hψm.const_mul (χ.value t)) (hgm.const_mul (β.value t))
    change weightedTailNorm s (fun x => u (t, x)) ≤ _ at hsum
    rw [weightedTailNorm_smul, weightedTailNorm_smul] at hsum
    apply hsum.trans
    gcongr
    · exact hbndχ t ht
    · exact hbndβ t ht
  refine ⟨hum, hnorms.1, hnorms.2, ?_, ?_⟩
  · have hle : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) ≤
        ∫⁻ _t in Ioo a b,
          2 * (ENNReal.ofReal (C ^ 2) * fractionalEnergy s D univ ψ) +
          2 * (ENNReal.ofReal (G ^ 2) * fractionalEnergy s D univ g) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact henergy t ht
    apply lt_of_le_of_lt hle
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ψ.localEnergy.2.2),
         ENNReal.mul_lt_top (by norm_num)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top g.localEnergy.2.2)⟩)
        (by simpa only [Measure.restrict_apply_univ] using
          (measure_Ioo_lt_top : volume (Ioo a b) < ∞))
  · have hle : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) ≤
        ∫⁻ _t in Ioo a b, ENNReal.ofReal C * weightedTailNorm s ψ +
          ENNReal.ofReal G * weightedTailNorm s g := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact htail t ht
    apply lt_of_le_of_lt hle
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ψ.tail,
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top g.tail⟩)
        (by simpa only [Measure.restrict_apply_univ] using
          (measure_Ioo_lt_top : volume (Ioo a b) < ∞))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
