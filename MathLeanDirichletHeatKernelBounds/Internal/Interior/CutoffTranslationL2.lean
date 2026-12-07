/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffPublicPath
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTranslation

/-! Quantitative spatial translations of an actual weak solution after smooth
localization. The energy on the right is an output quantity. No ellipticity,
sign, forcing bound, or dimension/order comparison is needed for this leaf. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ}

private theorem cutoffTranslation_shift_preserving (I : Set ℝ) (h : Space d) :
    MeasurePreserving (fun z : SpaceTime d => (z.1, h + z.2))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  exact (MeasurePreserving.id (volume.restrict I)).prod
    (measurePreserving_vadd h (volume : Measure (Space d)))

/-- Make the energy section measurable using one genuine global measurable
model, then return to the original representative on the time carrier. -/
private theorem cutoffTranslation_energy_aemeasurable (s : ℝ) (I : Set ℝ)
    (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ))) :
    AEMeasurable (fun t => fractionalEnergy s univ univ (fun x => v (t, x)))
      (volume.restrict I) := by
  let V : SpaceTime d → ℝ := hv.mk v
  have hV : Measurable V := hv.measurable_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hv.ae_eq_mk
  have hEm : Measurable (fun t =>
      fractionalEnergy s univ univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hm.lintegral_prod_right
  apply hEm.aemeasurable.congr
  filter_upwards [hsec] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht.symm

private theorem cutoffTranslation_norm_sq_eq_lintegral
    (I : Set ℝ) (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ))) :
    (eLpNorm v 2 (volume.restrict (I ×ˢ univ))) ^ 2 =
      ∫⁻ z, ENNReal.ofReal (v z ^ 2) ∂volume.restrict (I ×ˢ univ) := by
  have hp := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num : (2 : NNReal) ≠ 0) hv
  norm_num at hp
  rw [hp]
  apply lintegral_congr_ae
  filter_upwards [] with z
  rw [← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]

/-- Generic integration of the already proved spatial translation estimate.
This private helper's energy inputs are produced by the PDE theorem below. -/
private theorem cutoffTranslation_time_integrated
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (v : SpaceTime d → ℝ),
      MemLp v 2 (volume.restrict (I ×ˢ univ)) →
      (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => v (t, x))) →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ →
      Integrable (fun t =>
        (fractionalEnergy s univ univ (fun x => v (t, x))).toReal)
        (volume.restrict I) ∧
      ∀ h : Space d,
        MemLp (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
          (volume.restrict (I ×ˢ univ)) ∧
        (eLpNorm (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
          (volume.restrict (I ×ˢ univ))) ^ 2 ≤
          ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
            (∫ t in I,
              (fractionalEnergy s univ univ (fun x => v (t, x))).toReal)) := by
  obtain ⟨C, hC, htranslation⟩ := translation_L2_bound hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro I v hv hHs hE
  let E : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s univ univ (fun x => v (t, x))
  have hEm : AEMeasurable E (volume.restrict I) :=
    cutoffTranslation_energy_aemeasurable s I v hv.aestronglyMeasurable
  have hEI : Integrable (fun t => (E t).toReal) (volume.restrict I) :=
    integrable_toReal_of_lintegral_ne_top hEm hE.ne
  have hEae : ∀ᵐ t ∂volume.restrict I, E t < ∞ := by
    filter_upwards [hHs] with t ht
    exact ht.2
  have hEreal : ENNReal.ofReal (∫ t in I, (E t).toReal) = ∫⁻ t in I, E t := by
    rw [integral_toReal hEm hEae, ENNReal.ofReal_toReal hE.ne]
  refine ⟨hEI, ?_⟩
  intro h
  let a : ℝ := C * ‖h‖ ^ (2 * s)
  have ha : 0 ≤ a := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
  let delta : SpaceTime d → ℝ := fun z => v (z.1, z.2 + h) - v z
  have hshift : MemLp (fun z : SpaceTime d => v (z.1, z.2 + h)) 2
      (volume.restrict (I ×ˢ univ)) := by
    simpa only [Function.comp_def, add_comm] using
      hv.comp_measurePreserving (cutoffTranslation_shift_preserving I h)
  have hdelta : MemLp delta 2 (volume.restrict (I ×ˢ univ)) := hshift.sub hv
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x : Space d, ENNReal.ofReal (delta (t, x) ^ 2)) ≤
        ENNReal.ofReal a * E t := by
    filter_upwards [hHs] with t ht
    have hspatial := htranslation (fun x => v (t, x)) ht h
    calc
      _ = ENNReal.ofReal
          (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s (fun x => v (t, x)) ht)) -
            Hs.toL2 s (Hs.ofMemHs s (fun x => v (t, x)) ht)‖ ^ 2) := by
          simpa only [delta, add_comm] using
            translation_L2_lintegral_sq_concrete s (fun x => v (t, x)) ht h
      _ ≤ ENNReal.ofReal (a * (E t).toReal) :=
          ENNReal.ofReal_le_ofReal hspatial
      _ = _ := by
          rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal ht.2.ne]
  have hjoint :
      (∫⁻ z, ENNReal.ofReal (delta z ^ 2) ∂volume.restrict (I ×ˢ univ)) ≤
        ENNReal.ofReal a * ∫⁻ t in I, E t := by
    have hdm := (hdelta.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hdm ⊢
    rw [lintegral_prod _ hdm]
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal a * E t := lintegral_mono_ae hpoint
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨hdelta, ?_⟩
  change (eLpNorm delta 2 (volume.restrict (I ×ˢ univ))) ^ 2 ≤ _
  rw [cutoffTranslation_norm_sq_eq_lintegral I delta hdelta.aestronglyMeasurable]
  calc
    _ ≤ ENNReal.ofReal a * ∫⁻ t in I, E t := hjoint
    _ = ENNReal.ofReal (a * (∫ t in I, (E t).toReal)) := by
        rw [ENNReal.ofReal_mul ha, hEreal]

/-- One smooth cutoff is chosen before the kernel, weak solution, source and
all shifts. Its actual global energy is finite before taking real values.
The quantitative conclusion is the basic Hˢ translation gain, with no claim
of higher Hölder or gradient regularity. -/
theorem publicWeak_unit_cutoff_translation_L2_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ eta : Space d → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
      (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Space d) (1 / 2), eta x = 1) ∧
      HasCompactSupport eta ∧
      tsupport eta ⊆ Metric.ball (0 : Space d) (3 / 4) ∧
      ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u f →
        let I : Set ℝ := Ioo (-1) 0
        let v : SpaceTime d → ℝ := fun z => eta z.2 * u z
        (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => v (t, x))) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ ∧
        Integrable (fun t =>
          (fractionalEnergy s univ univ (fun x => v (t, x))).toReal)
          (volume.restrict I) ∧
        MemLp v 2 (volume.restrict (I ×ˢ univ)) ∧
        ∀ h : Space d,
          MemLp (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
            (volume.restrict (I ×ˢ univ)) ∧
          (eLpNorm (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
            (volume.restrict (I ×ˢ univ))) ^ 2 ≤
            ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
              (∫ t in I,
                (fractionalEnergy s univ univ (fun x => v (t, x))).toReal)) ∧
          (‖h‖ ≤ 1 / 4 →
            MemLp (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) 2
              (volume.restrict (I ×ˢ Metric.ball (0 : Space d) (1 / 4))) ∧
            (eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) 2
              (volume.restrict (I ×ˢ Metric.ball (0 : Space d) (1 / 4)))) ^ 2 ≤
              ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
                (∫ t in I,
                  (fractionalEnergy s univ univ (fun x => v (t, x))).toReal))) := by
  obtain ⟨C, hC, htime⟩ := cutoffTranslation_time_integrated hd hs0 hs1
  obtain ⟨Cchi, _hCchi, Cenergy, _hCenergy, hgeometry⟩ :=
    publicWeak_nestedBallCutoff_energyPath_exists hd hs0 hs1
  obtain ⟨eta, heta, hrange, hone, hcompact, hsupport, _hlip, hpath⟩ :=
    hgeometry (0 : Space d) (1 / 2) 1 1 (by norm_num) (by norm_num)
      le_rfl zero_lt_one
  have hsupport' : tsupport eta ⊆ Metric.ball (0 : Space d) (3 / 4) := by
    convert hsupport using 1; norm_num
  refine ⟨C, hC, eta, heta, hrange, hone, hcompact, hsupport', ?_⟩
  intro K u f hu I v
  have hu' : IsWeakSolution s K (Ioo (-1) 0)
      (univ ∩ Metric.ball (0 : Space d) 1) u f := by
    simpa only [univ_inter] using hu
  have hzero : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ univ))] 0 := by
    simp [Filter.EventuallyEq]
  obtain ⟨W, hrep, _hmeas, hL2, hE, _hregionalBound⟩ :=
    hpath (-1) 0 (by norm_num) univ isOpen_univ K u f hu' hzero
  have hHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => v (t, x)) := by
    filter_upwards [hrep] with t ht
    exact (Hs.memHs_iff_exists_graph s _).2
      ⟨((W : ℝ → HsZero d s (univ ∩ Metric.ball (0 : Space d) 1)) t : Hs d s), ht⟩
  obtain ⟨hEI, hdiff⟩ := htime I v hL2 hHs hE
  refine ⟨hHs, hE, hEI, hL2, ?_⟩
  intro h
  obtain ⟨hdelta, hbound⟩ := hdiff h
  refine ⟨hdelta, hbound, ?_⟩
  intro hh
  let J : Set (SpaceTime d) := I ×ˢ Metric.ball (0 : Space d) (1 / 4)
  have hJ : J ⊆ I ×ˢ univ := prod_mono_right (subset_univ _)
  have heq : (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) =ᵐ[
      volume.restrict J] (fun z => u (z.1, z.2 + h) - u z) := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod
      Metric.isOpen_ball.measurableSet)] with z hz
    have hx : ‖z.2‖ < 1 / 4 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    have hxh : ‖z.2 + h‖ ≤ 1 / 2 := by
      have hn := norm_add_le z.2 h
      linarith only [hx, hh, hn]
    have hxhalf : z.2 ∈ Metric.closedBall (0 : Space d) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith only [hx]
    have hxhhalf : z.2 + h ∈ Metric.closedBall (0 : Space d) (1 / 2) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxh
    change eta (z.2 + h) * u (z.1, z.2 + h) - eta z.2 * u z = _
    rw [hone _ hxhhalf, hone _ hxhalf, one_mul, one_mul]
  have hsmall : MemLp (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) 2
      (volume.restrict J) := MemLp.ae_eq heq
        (hdelta.mono_measure (Measure.restrict_mono hJ le_rfl))
  refine ⟨hsmall, ?_⟩
  rw [← eLpNorm_congr_ae heq]
  exact (pow_le_pow_left₀ zero_le
    (eLpNorm_mono_measure _ (Measure.restrict_mono hJ le_rfl)) 2).trans hbound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
