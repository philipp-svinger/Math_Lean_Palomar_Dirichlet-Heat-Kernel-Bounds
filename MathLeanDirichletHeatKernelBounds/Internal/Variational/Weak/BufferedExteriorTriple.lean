/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import Mathlib.Tactic.Ring

/-! The separated term is absolutely integrable on the original public triple measure. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

private theorem bufferedCross_projections {d : ℕ} (I : Set ℝ) (D U : Set (Space d)) :
    let μ : Measure (ℝ × Space d × Space d) := volume.restrict (I ×ˢ (D ×ˢ Uᶜ))
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
      μ (volume.restrict (I ×ˢ D)) ∧
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
      μ (volume.restrict (I ×ˢ univ)) := by
  dsimp
  rw [spacetime_pair_restrict_eq_prod, spacetime_restrict_eq_prod I D,
    spacetime_restrict_eq_prod I univ, Measure.restrict_univ]
  exact ⟨QuasiMeasurePreserving.prodMap
    (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_fst,
    QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      (Measure.quasiMeasurePreserving_snd.mono_right
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))⟩

/-- A uniform strip bound on the weighted tail pairs absolutely with any
integrable test on a separated cross region, for the actual kernel. -/
theorem buffered_exterior_cross_integrable
    {d : ℕ} (hd : 0 < d) {s upper : ℝ} (hs : 0 < s) (hUpper : 0 ≤ upper)
    (I : Set ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDm : MeasurableSet D) (hUm : MeasurableSet U)
    (δ : ℝ) (hδ : 0 < δ) (hSep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (K : Kernel d)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y → K t x y ≤
      ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u φ : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hφ : Integrable φ (volume.restrict (I ×ˢ D)))
    (A : ℝ≥0∞) (hA : A < ⊤)
    (hTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => u (t, x)) ≤ A) :
    Integrable (fun z : ℝ × Space d × Space d =>
      u (z.1, z.2.2) * (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      (volume.restrict (I ×ˢ (D ×ˢ Uᶜ))) := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)
  let lift (z : ℝ × Space d × Space d) :=
    u (z.1, z.2.2) * (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1)
  let major (z : ℝ × Space d × Space d) :=
    |φ (z.1, z.2.1)| * (|u (z.1, z.2.2)| / ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))
  have hμν : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ (D ×ˢ Uᶜ)) =
      μ.prod ν := by rw [spacetime_pair_restrict_eq_prod, ← space_pair_restrict_eq_prod]
  obtain ⟨hπx, hπy⟩ := bufferedCross_projections (d := d) I D U
  rw [hμν] at hπx hπy
  have hUφ := hφ.aestronglyMeasurable.comp_quasiMeasurePreserving hπx
  have hUy := hu.comp_quasiMeasurePreserving hπy
  have hMajor : AEStronglyMeasurable major (μ.prod ν) := by
    simpa only [major, Pi.mul_def, Pi.div_def, Real.norm_eq_abs, Function.comp_apply] using
      hUφ.norm.mul (hUy.norm.div₀
        (by fun_prop : Measurable (fun z : ℝ × Space d × Space d =>
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))).aestronglyMeasurable)
  have hφAbs : Integrable (fun t => ∫ x in D, |φ (t, x)|) μ := by
    have h := hφ.abs
    rw [spacetime_restrict_eq_prod] at h
    exact h.integral_prod_left
  have hφSec : ∀ᵐ t ∂μ, IntegrableOn (fun x => φ (t, x)) D volume := by
    rw [spacetime_restrict_eq_prod] at hφ
    exact hφ.prod_right_ae
  have huSec := ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have huM : ∀ᵐ t ∂μ, AEMeasurable (fun y => u (t, y)) (volume.restrict Uᶜ) := by
    filter_upwards [huSec] with t ht
    have hEq : (fun y => u (t, y)) =ᵐ[(volume : Measure (Space d)).restrict Uᶜ]
        fun y => hu.mk u (t, y) := by
      apply ae_restrict_of_ae
      simpa only [Measure.restrict_univ] using ht
    exact ((hu.measurable_mk.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr
      hEq.symm
  obtain ⟨C, hC, hCbound⟩ :=
    separated_exterior_tail_product_integral_le hd s hs D U hD hDm hUm δ hδ hSep
  have hNorm (t : ℝ) : (∫ z, ‖major (t, z)‖ ∂ν) = ∫ z, major (t, z) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun z => Real.norm_of_nonneg
      (mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))))
  have hIntMaj : Integrable major (μ.prod ν) := by
    apply (integrable_prod_iff hMajor).2
    constructor
    · filter_upwards [huM, hφSec, hTail] with t ht hψ hT
      exact separated_exterior_tail_product_integrable hd s hs D U hD hDm hUm δ hδ hSep
        (fun x => u (t, x)) (fun x => φ (t, x)) ht (hT.trans_lt hA) hψ
    · apply (hφAbs.const_mul (C * A.toReal)).mono' hMajor.norm.integral_prod_right'
      filter_upwards [huM, hφSec, hTail] with t ht hψ hT
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hNorm]
      exact (hCbound (fun x => u (t, x)) (fun x => φ (t, x)) ht (hT.trans_lt hA) hψ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hA.ne hT) hC.le) (integral_nonneg fun _ => abs_nonneg _))
  change Integrable lift _
  rw [hμν]
  apply (hIntMaj.const_mul upper).mono'
    ((hUy.mul hKm.ennreal_toReal.aestronglyMeasurable).mul hUφ)
  have hReg : ∀ᵐ z ∂μ.prod ν, z.2.1 ∈ D ∧ z.2.2 ∈ Uᶜ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (hDm.prod hUm.compl))
  filter_upwards [hReg] with z hz
  have hxy : z.2.1 ≠ z.2.2 := by
    intro heq
    have hpos := hSep z.2.1 hz.1 z.2.2 hz.2
    rw [heq, sub_self, norm_zero] at hpos
    exact hδ.not_ge hpos
  have hKle := hK z.1 z.2.1 z.2.2 hxy
  have hReal : (K z.1 z.2.1 z.2.2).toReal ≤ upper / ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hKle).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hUpper (Real.rpow_nonneg (norm_nonneg _) _)))
  calc
    ‖lift z‖ = |u (z.1, z.2.2)| * (K z.1 z.2.1 z.2.2).toReal * |φ (z.1, z.2.1)| := by
      simp only [lift, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ |u (z.1, z.2.2)| * (upper / ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s)) * |φ (z.1, z.2.1)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hReal (abs_nonneg _)) (abs_nonneg _)
    _ = upper * major z := by dsimp only [major]; ring

/-- Add both separated cross contributions to the absolutely integrable
buffered pairing. The result uses the original full-space values of the solution. -/
theorem buffered_raw_triple_integrable_of_cross
    {d : ℕ} {s lower upper : ℝ} (I : Set ℝ) (D U : Set (Space d))
    (hDm : MeasurableSet D) (hUm : MeasurableSet U) (hDU : D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u φ : SpaceTime d → ℝ) (hφ : φ =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0)
    (hCut : Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (U.indicator (fun x => u (z.1, x)))
        (fun x => φ (z.1, x)) z.2) (volume.restrict (I ×ˢ univ)))
    (hCross : Integrable (fun z : ℝ × Space d × Space d =>
      u (z.1, z.2.2) * (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      (volume.restrict (I ×ˢ (D ×ˢ Uᶜ)))) :
    Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => u (z.1, x))
        (fun x => φ (z.1, x)) z.2) (volume.restrict (I ×ˢ univ)) := by
  classical
  let μ : Measure (ℝ × Space d × Space d) := volume.restrict (I ×ˢ univ)
  let W : Set (ℝ × Space d × Space d) := univ ×ˢ (D ×ˢ Uᶜ)
  let W' : Set (ℝ × Space d × Space d) := univ ×ˢ (Uᶜ ×ˢ D)
  let f (z : ℝ × Space d × Space d) :=
    u (z.1, z.2.2) * (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1)
  let g (z : ℝ × Space d × Space d) :=
    u (z.1, z.2.1) * (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.2)
  have hW : MeasurableSet W := MeasurableSet.univ.prod (hDm.prod hUm.compl)
  have hW' : MeasurableSet W' := MeasurableSet.univ.prod (hUm.compl.prod hDm)
  have hf : Integrable (W.indicator f) μ := by
    apply (integrable_indicator_iff hW).2
    change Integrable f (μ.restrict W)
    rw [show μ.restrict W = volume.restrict (I ×ˢ (D ×ˢ Uᶜ)) by
      simp only [μ, Measure.restrict_restrict hW, W, prod_inter_prod, univ_inter, inter_univ]]
    exact hCross
  have hg : Integrable (W'.indicator g) μ := by
    apply (integrable_indicator_iff hW').2
    change Integrable g (μ.restrict W')
    rw [show μ.restrict W' = volume.restrict (I ×ˢ (Uᶜ ×ˢ D)) by
      simp only [μ, Measure.restrict_restrict hW', W', prod_inter_prod, univ_inter, inter_univ]]
    simpa only [g, sub_zero, one_mul] using
      (exteriorCutoff_signed_reverse_cross_integrable_triple hK I D U (fun _ => 0) u φ
        (by simpa only [sub_zero, one_mul] using hCross))
  have hTest : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)]
      fun z => if z.2 ∈ D then φ z else 0 := by
    let m : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
    have hSet : MeasurableSet ((univ : Set ℝ) ×ˢ Dᶜ) := MeasurableSet.univ.prod hDm.compl
    have hMeasure : m.restrict (univ ×ˢ Dᶜ) = volume.restrict (I ×ˢ Dᶜ) := by
      simp only [m, Measure.restrict_restrict hSet, prod_inter_prod, univ_inter, inter_univ]
    have he : φ =ᵐ[m.restrict (univ ×ˢ Dᶜ)] (0 : SpaceTime d → ℝ) := hMeasure.symm ▸ hφ
    filter_upwards [(ae_restrict_iff' hSet).1 he] with z hz
    by_cases h : z.2 ∈ D
    · simp only [ite_eq_left h]
    · simpa only [ite_eq_right h, Pi.zero_apply] using hz ⟨mem_univ _, h⟩
  have hPair := ae_spacetime_pair_of_ae_spacetime_restrict I hTest
  apply ((hCut.sub hf).sub hg).congr
  filter_upwards [hPair] with z hz
  by_cases hx : z.2.1 ∈ D
  · have hxu := hDU hx
    by_cases hy : z.2.2 ∈ D
    · have hyu := hDU hy
      simp [energyIntegrand, W, W', hxu, hyu]
    · have hzY : φ (z.1, z.2.2) = 0 := by simpa only [ite_eq_right hy] using hz.2
      by_cases hyu : z.2.2 ∈ U
      · simp [energyIntegrand, W, W', hxu, hyu]
      · simp [energyIntegrand, W, W', f, hx, hxu, hyu, hzY]; ring
  · have hzX : φ (z.1, z.2.1) = 0 := by simpa only [ite_eq_right hx] using hz.1
    by_cases hy : z.2.2 ∈ D
    · have hyu := hDU hy
      by_cases hxu : z.2.1 ∈ U
      · simp [energyIntegrand, W, W', hxu, hyu]
      · simp [energyIntegrand, W, W', g, hy, hxu, hyu, hzX]; ring
    · have hzY : φ (z.1, z.2.2) = 0 := by simpa only [ite_eq_right hy] using hz.2
      simp [energyIntegrand, W, W', hx, hy, hzX, hzY]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
