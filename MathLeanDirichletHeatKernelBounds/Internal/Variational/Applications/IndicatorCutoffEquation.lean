/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffSource

/-! Indicator localization of the weak equation, with the exterior interaction retained as a
source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

variable {d : ℕ}

private theorem indicatorCutoff_6_9_7_9_separation
    (x : Space d) (hx : x ∈ Metric.ball 0 (6 / 9 : ℝ))
    (y : Space d) (hy : y ∈ (Metric.ball 0 (7 / 9 : ℝ))ᶜ) :
    (1 / 9 : ℝ) ≤ ‖x - y‖ := by
  have hxnorm : ‖x‖ < (6 / 9 : ℝ) := by
    simpa [dist_eq_norm] using hx
  have hynorm : (7 / 9 : ℝ) ≤ ‖y‖ := by
    have hnot : ¬ dist y 0 < (7 / 9 : ℝ) := by
      simpa only [Set.mem_compl_iff, Metric.mem_ball] using hy
    have hdist := le_of_not_gt hnot
    simpa [dist_eq_norm] using hdist
  have htriangle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    calc
      ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
  linarith

/- This is the scalar geometry estimate from IndicatorCutoffSource's private
   helper, restated for the absolute-value input needed by the signed-cross
   integrability argument. Its only data are section measurability and the
   actual weighted tail of that section. -/
private theorem indicatorCutoffSource_scalar_bound
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y => u (t, y))
      (volume.restrict (Metric.ball 0 (7 / 9 : ℝ))ᶜ))
    (htail : weightedTailNorm s (fun y => u (t, y)) < ∞)
    (x : Space d) (hx : x ∈ Metric.ball 0 (6 / 9 : ℝ)) :
    |exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
        (fun _ : Space d => (0 : ℝ)) u t x| ≤
      (Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        (tail s (1 / 2 : ℝ) 0 u t).toReal := by
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let V : Set (Space d) := Metric.ball 0 (1 / 2 : ℝ)
  let radial : ℝ≥0∞ := ∫⁻ y in Vᶜ,
    ENNReal.ofReal (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s))
  let kernelConstant : ℝ := Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s)
  have hLambda0 : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hU : MeasurableSet U := by dsimp [U]; exact Metric.isOpen_ball.measurableSet
  have hV : MeasurableSet V := by dsimp [V]; exact Metric.isOpen_ball.measurableSet
  have hsep : ∀ z ∈ Metric.ball 0 (6 / 9 : ℝ),
      ∀ y ∈ Uᶜ, (1 / 9 : ℝ) ≤ ‖z - y‖ := by
    intro z hz y hy
    exact indicatorCutoff_6_9_7_9_separation z hz y hy
  have hsource := exteriorCutoffSource_integrable hd hs hK hlambda hLambda
    (Metric.ball 0 (6 / 9 : ℝ)) U Metric.isBounded_ball hU (1 / 9 : ℝ)
    (by norm_num) hsep (fun _ : Space d => (0 : ℝ)) measurable_const
    (by intro y; norm_num) u t hu htail
  have hsource' : IntegrableOn
      (fun y => u (t, y) * (K t x y).toReal) Uᶜ volume := by
    simpa only [U, sub_zero, one_mul] using hsource x hx
  have hsingletonSep : ∀ z ∈ ({(0 : Space d)} : Set (Space d)),
      ∀ y ∈ Vᶜ, (1 / 2 : ℝ) ≤ ‖z - y‖ := by
    intro z hz y hy
    have hz0 : z = 0 := Set.mem_singleton_iff.mp hz
    subst z
    have hdist : (1 / 2 : ℝ) ≤ dist y (0 : Space d) := le_of_not_gt hy
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  have hradialRaw := separated_exterior_tail_finite hd s hs
    ({(0 : Space d)} : Set (Space d)) V Bornology.isBounded_singleton hV
    (1 / 2 : ℝ) (by norm_num) hsingletonSep (fun y => u (t, y)) htail
    (0 : Space d) (Set.mem_singleton (0 : Space d))
  have hradial : radial < ∞ := by
    simpa only [radial, norm_sub_rev] using hradialRaw
  have hq : 0 < (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hkernelConstant : 0 ≤ kernelConstant := by
    dsimp [kernelConstant]
    positivity
  have hpoint : ∀ y ∈ Uᶜ,
      |u (t, y) * (K t x y).toReal| ≤
        kernelConstant *
          (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s)) := by
    intro y hy
    have hsepXY := indicatorCutoff_6_9_7_9_separation x hx y hy
    have hxnorm : ‖x‖ < (6 / 9 : ℝ) := by
      simpa [dist_eq_norm] using hx
    have hynorm : (7 / 9 : ℝ) ≤ ‖y‖ := by
      have hnot : ¬ dist y 0 < (7 / 9 : ℝ) := by
        simpa only [U, Set.mem_compl_iff, Metric.mem_ball] using hy
      have hdist := le_of_not_gt hnot
      simpa [dist_eq_norm] using hdist
    have htriangle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
    have hxypos : 0 < ‖x - y‖ := by linarith
    have hcomp : ‖y‖ ≤ 7 * ‖x - y‖ := by linarith
    have hpower := Real.rpow_le_rpow (norm_nonneg _) hcomp hq.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) (norm_nonneg _)] at hpower
    have hypos : 0 < ‖y‖ := by linarith
    have hdenXY : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hxypos _
    have hdenY : 0 < ‖y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hypos _
    have hweight : 1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        (7 : ℝ) ^ ((d : ℝ) + 2 * s) /
          ‖y‖ ^ ((d : ℝ) + 2 * s) := by
      apply (div_le_div_iff₀ hdenXY hdenY).2
      nlinarith [hpower]
    have hfrac : |u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        (7 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (|u (t, y)| / ‖y‖ ^ ((d : ℝ) + 2 * s)) := by
      calc
        _ = |u (t, y)| *
            (1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
        _ ≤ |u (t, y)| * ((7 : ℝ) ^ ((d : ℝ) + 2 * s) /
            ‖y‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hweight (abs_nonneg _)
        _ = _ := by ring
    have hxy : x ≠ y := by
      intro h
      have hz : ‖x - y‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith [hsepXY]
    have hkernelBound := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
    calc
      |u (t, y) * (K t x y).toReal| =
          |u (t, y)| * (K t x y).toReal := by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ |u (t, y)| *
            (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hkernelBound (abs_nonneg _)
      _ = Lambda *
          (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ ≤ Lambda * ((7 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (|u (t, y)| / ‖y‖ ^ ((d : ℝ) + 2 * s))) :=
          mul_le_mul_of_nonneg_left hfrac hLambda0
      _ = kernelConstant *
          (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s)) := by
            dsimp [kernelConstant]
            rw [sub_zero]
            ring
  have hlintegral :
      (∫⁻ y in Uᶜ, ENNReal.ofReal
        (|u (t, y) * (K t x y).toReal|)) ≤
        ENNReal.ofReal kernelConstant * radial := by
    calc
      _ ≤ ∫⁻ y in Uᶜ, ENNReal.ofReal kernelConstant *
          ENNReal.ofReal
            (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU.compl] with y hy
        calc
          _ ≤ ENNReal.ofReal (kernelConstant *
              (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s))) :=
            ENNReal.ofReal_le_ofReal (hpoint y hy)
          _ = _ := ENNReal.ofReal_mul hkernelConstant
      _ = ENNReal.ofReal kernelConstant *
          (∫⁻ y in Uᶜ, ENNReal.ofReal
            (|u (t, y)| / ‖y - (0 : Space d)‖ ^ ((d : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal kernelConstant * radial := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        dsimp [radial, U, V]
        apply lintegral_mono_set
        exact compl_subset_compl.mpr
          (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9))
  have htop : ENNReal.ofReal kernelConstant * radial ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hradial).ne
  have habsInt := hsource'.abs
  have habsNonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict Uᶜ]
      (fun y => |u (t, y) * (K t x y).toReal|) :=
    Filter.Eventually.of_forall fun _ => abs_nonneg _
  have hIntEq := ofReal_integral_eq_lintegral_ofReal habsInt habsNonneg
  have hrealBound := ENNReal.toReal_mono htop hlintegral
  rw [← hIntEq] at hrealBound
  have hsourceBound :
      (∫ y in Uᶜ, |u (t, y) * (K t x y).toReal|) ≤
        kernelConstant * radial.toReal := by
    simpa only [ENNReal.toReal_ofReal
      (integral_nonneg_of_ae habsNonneg), ENNReal.toReal_mul, hradial.ne,
      ENNReal.toReal_ofReal hkernelConstant] using hrealBound
  have hsourceEq :
      exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u t x =
        ∫ y in Uᶜ, u (t, y) * (K t x y).toReal := by
    simp only [exteriorCutoffSource, sub_zero, one_mul]
  have hsourceAbs :
      |exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u t x| ≤
        kernelConstant * radial.toReal := by
    calc
      _ = |∫ y in Uᶜ, u (t, y) * (K t x y).toReal| := by rw [hsourceEq]
      _ ≤ ∫ y in Uᶜ, |u (t, y) * (K t x y).toReal| :=
        abs_integral_le_integral_abs
      _ ≤ _ := hsourceBound
  have hradialTail :
      radial.toReal = (2 : ℝ) ^ (2 * s) *
        (tail s (1 / 2 : ℝ) 0 u t).toReal := by
    have hcoef : 0 < ((1 / 2 : ℝ) ^ (2 * s)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have htailEq :
        (tail s (1 / 2 : ℝ) 0 u t).toReal =
          ((1 / 2 : ℝ) ^ (2 * s)) * radial.toReal := by
      change (ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * s)) * radial).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef.le]
    have hscale : ((1 / 2 : ℝ) ^ (2 * s))⁻¹ = (2 : ℝ) ^ (2 * s) := by
      have h := half_radius_tail_scale s 1 (by norm_num)
      simpa using h
    calc
      radial.toReal = ((1 / 2 : ℝ) ^ (2 * s))⁻¹ *
          (((1 / 2 : ℝ) ^ (2 * s)) * radial.toReal) := by
            field_simp [ne_of_gt hcoef]
      _ = (2 : ℝ) ^ (2 * s) *
          (tail s (1 / 2 : ℝ) 0 u t).toReal := by rw [hscale, ← htailEq]
  calc
    _ ≤ kernelConstant * radial.toReal := hsourceAbs
    _ = (Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        (tail s (1 / 2 : ℝ) 0 u t).toReal := by
          rw [hradialTail]
          dsimp [kernelConstant]
          ring

private theorem indicatorCutoff_sectionTail_ae
    {s : ℝ} {K : Kernel d} (I : Set ℝ) (Ω : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      AEMeasurable (fun y => u (t, y))
        (volume.restrict (Metric.ball 0 (7 / 9 : ℝ))ᶜ) ∧
      weightedTailNorm s (fun y => u (t, y)) < ∞ := by
  rcases hsol with ⟨_, _, _, huMeas, _, _, _, _, htail, _⟩
  let hu : AEMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
    huMeas.aemeasurable
  let w := hu.mk u
  have hw : Measurable w := hu.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) hu.ae_eq_mk
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  have hweightedMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y))) μI := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[(volume : Measure (Space d))]
        (fun y => w (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have hweightedFinite : ∀ᵐ t ∂μI,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' hweightedMeas htail.ne
  have hsectionMeas : ∀ᵐ t ∂μI,
      AEMeasurable (fun y => u (t, y))
        (volume.restrict (Metric.ball 0 (7 / 9 : ℝ))ᶜ) := by
    filter_upwards [hsl] with t ht
    have hwSlice : Measurable (fun y : Space d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    apply hwSlice.aemeasurable.restrict.congr
    have hslice : (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using ht.mono (fun y hy => hy.symm)
    exact ae_restrict_of_ae hslice
  filter_upwards [hsectionMeas, hweightedFinite] with t ht htailt
  exact ⟨ht, htailt⟩

/- The mixed-norm step follows the scalar majorant used for the literal
   source. It is stated directly for the absolute-value source, without
   treating |u| as a weak solution. -/
private theorem indicatorCutoff_absSource_mixedLpNorm_lt_top
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (I : Set ℝ) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (htail : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞) :
    mixedLpNorm p ∞ I (Ω ∩ Metric.ball 0 (6 / 9 : ℝ))
      (fun z => exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
        (fun _ : Space d => (0 : ℝ)) (fun z => |u z|) z.1 z.2) < ∞ := by
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ))
      (fun z => |u z|) z.1 z.2
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μE : Measure (Space d) := (volume : Measure (Space d)).restrict E
  let C : ℝ := Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
  have hE : MeasurableSet E := by
    dsimp [E]
    exact hΩ.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hC : 0 ≤ C := by
    dsimp [C]
    have hΛ : 0 ≤ Lambda := le_trans hlambda.le hLambda
    positivity
  have hdata := indicatorCutoff_sectionTail_ae I Ω u f hsol
  have huAbs : AEMeasurable (fun z : SpaceTime d => |u z|)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    simpa only [Real.norm_eq_abs] using hsol.2.2.2.1.norm.aemeasurable
  have hFmeas : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) := by
    dsimp [F, U]
    exact exteriorCutoffSource_aemeasurable hK I E
      (Metric.ball 0 (7 / 9 : ℝ)) (fun _ : Space d => (0 : ℝ))
      measurable_const (fun z => |u z|) huAbs
  let G := hFmeas.mk F
  have hG : Measurable G := hFmeas.measurable_mk
  have hFslice := ae_slices_of_ae_spacetime_restrict hFmeas.ae_eq_mk
  have hsliceNormMeas : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => G (t, x)) ∞ μE) μI :=
    (measurable_spatial_eLpNorm ∞ E G hG).aestronglyMeasurable.restrict
  have hsourceAE : ∀ᵐ t ∂μI, ∀ x ∈ E,
      |F (t, x)| ≤ C * (tail s (1 / 2 : ℝ) 0 u t).toReal := by
    filter_upwards [hdata] with t ht
    intro x hx
    have huabs : AEMeasurable (fun y => |u (t, y)|)
        (volume.restrict Uᶜ) := by
      simpa only [Real.norm_eq_abs] using ht.1.norm
    have htailabs : weightedTailNorm s (fun y => |u (t, y)|) < ∞ := by
      simpa only [weightedTailNorm, abs_abs] using ht.2
    have hpoint := indicatorCutoffSource_scalar_bound hd hs hK hlambda hLambda
      (fun z => |u z|) t huabs htailabs x (inter_subset_right hx)
    simpa only [F, U, C, tail, abs_abs] using hpoint
  have htime : ∀ᵐ t ∂μI,
      eLpNorm (fun x => G (t, x)) ∞ μE ≤
        ENNReal.ofReal C * tail s (1 / 2 : ℝ) 0 u t := by
    filter_upwards [hFslice, hsourceAE] with t hrep hbound
    have hslice : AEStronglyMeasurable (fun x => G (t, x)) μE := by
      have hm : Measurable (fun x : Space d => G (t, x)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact hm.aestronglyMeasurable.restrict
    have hspatial : eLpNorm (fun x => G (t, x)) ∞ μE ≤
        ENNReal.ofReal (C * (tail s (1 / 2 : ℝ) 0 u t).toReal) := by
      rw [eLpNorm_exponent_top hslice, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hrep, ae_restrict_mem hE] with x hxrep hx
      change F (t, x) = G (t, x) at hxrep
      rw [← hxrep, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    calc
      _ ≤ ENNReal.ofReal (C * (tail s (1 / 2 : ℝ) 0 u t).toReal) := hspatial
      _ = ENNReal.ofReal C * ENNReal.ofReal
          (tail s (1 / 2 : ℝ) 0 u t).toReal := ENNReal.ofReal_mul hC
      _ ≤ _ := mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
    (g := fun t => tail s (1 / 2 : ℝ) 0 u t) (c := ENNReal.ofReal C)
    p hsliceNormMeas (by simpa only [eNorm_eq_self] using htime)
  have hnorm' : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal C * tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    calc
      _ = mixedLpNorm p ∞ I E G :=
        mixedLpNorm_congr_ae p ∞ I E hFmeas.ae_eq_mk
      _ ≤ _ := by
        simpa only [mixedLpNorm, tailTimeNorm, μI, μE] using hnorm
  exact lt_of_le_of_lt hnorm'
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)

/-! The sharp 6/9--7/9 indicator localization for the original kernel and
    forcing. The source and all public testing clauses are actual objects. -/
theorem IsWeakSolution.exteriorCutoff_indicator_equation
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (hp : (2 : ℝ≥0∞) ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (htail : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞) :
    IsWeakSolution s K I (Ω ∩ Metric.ball 0 (6 / 9 : ℝ))
      (fun z => Set.indicator (Metric.ball 0 (7 / 9 : ℝ))
        (fun x => u (z.1, x)) z.2)
      (fun z => f z + exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
        (fun _ : Space d => (0 : ℝ)) u z.1 z.2) := by
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let η : Space d → ℝ := Set.indicator U (fun _ => (1 : ℝ))
  let F0 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let Fη : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U η u z.1 z.2
  have hU : MeasurableSet U := by
    dsimp [U]
    exact Metric.isOpen_ball.measurableSet
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEfin : (volume : Measure (Space d)) E < ∞ := by
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hED : E ⊆ Ω ∩ Metric.ball 0 (1 : ℝ) := by
    intro x hx
    exact ⟨hx.1,
      Metric.ball_subset_ball (by norm_num : (6 / 9 : ℝ) ≤ 1) hx.2⟩
  have hEU : E ⊆ U := by
    intro x hx
    have hx6 : dist x 0 < (6 / 9 : ℝ) := by
      simpa only [Metric.mem_ball] using hx.2
    change dist x 0 < (7 / 9 : ℝ)
    linarith
  have hclosureE : closure E ⊆ U := by
    intro x hx
    have hxclosed : x ∈ Metric.closedBall 0 (6 / 9 : ℝ) :=
      Metric.closure_ball_subset_closedBall
        (closure_mono (show E ⊆ Metric.ball 0 (6 / 9 : ℝ) from inter_subset_right) hx)
    have hx6 : dist x 0 ≤ (6 / 9 : ℝ) := by
      simpa only [Metric.mem_closedBall] using hxclosed
    change dist x 0 < (7 / 9 : ℝ)
    linarith
  have hηmeas : Measurable η := by
    dsimp [η]
    exact measurable_const.indicator hU
  have hηU : ∀ x ∈ U, η x = 1 := by
    intro x hx
    simp [η, hx]
  have hηbound : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ U <;> simp [η, hx]
  have hsourceEta_eq_zero (v : SpaceTime d → ℝ) (t : ℝ) (x : Space d) :
      exteriorCutoffSource K U η v t x =
        exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) v t x := by
    unfold exteriorCutoffSource
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.compl] with y hy
    have hηy : η y = 0 := Set.indicator_of_notMem hy _
    simp [hηy]
  have hFηEq : Fη =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ E)] F0 := by
    filter_upwards [] with z
    exact hsourceEta_eq_zero u z.1 z.2
  have hpositiveNorm := indicatorCutoffSource_mixedLpNorm_le
    hd hs0 hK hlambda hLambda p I Ω hΩ u f hsol
  have hpositiveNorm' : mixedLpNorm p ∞ I E F0 ≤
      ENNReal.ofReal
        (Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [E, U, F0] using hpositiveNorm
  have hF0finite : mixedLpNorm p ∞ I E F0 < ∞ :=
    lt_of_le_of_lt hpositiveNorm'
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
  have hFN : mixedLpNorm p ∞ I E Fη < ∞ := by
    rw [mixedLpNorm_congr_ae p ∞ I E hFηEq]
    exact hF0finite
  have hdata := indicatorCutoff_sectionTail_ae I Ω u f hsol
  have huAbs : AEMeasurable (fun z : SpaceTime d => |u z|)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    simpa only [Real.norm_eq_abs] using hsol.2.2.2.1.norm.aemeasurable
  let Fabs : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U η (fun z => |u z|) z.1 z.2
  let Fabs0 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ))
      (fun z => |u z|) z.1 z.2
  have hFabsMeas : AEMeasurable Fabs
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) := by
    dsimp [Fabs]
    exact exteriorCutoffSource_aemeasurable hK I E U η hηmeas
      (fun z => |u z|) huAbs
  have hFabsEq : Fabs =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ E)] Fabs0 := by
    filter_upwards [] with z
    exact hsourceEta_eq_zero (fun z => |u z|) z.1 z.2
  have hFabs0finite := indicatorCutoff_absSource_mixedLpNorm_lt_top
    hd hs0 hK hlambda hLambda p I Ω hΩ u f hsol htail
  have hFabsNorm : mixedLpNorm p ∞ I E Fabs < ∞ := by
    rw [mixedLpNorm_congr_ae p ∞ I E hFabsEq]
    exact hFabs0finite
  have hsep : ∀ x ∈ Metric.ball 0 (6 / 9 : ℝ),
      ∀ y ∈ Uᶜ, (1 / 9 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    exact indicatorCutoff_6_9_7_9_separation x hx y hy
  have htriple : ∀ φ φt, IsWeakTestFunction s I E φ φt →
      Integrable (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (fun x => η x * u (z.1, x))
          (fun x => φ (z.1, x)) z.2)
        (volume.restrict (I ×ˢ Set.univ)) := by
    intro φ φt htest
    have hsmall := IsWeakSolution.restrict_space s K I
      (Ω ∩ Metric.ball 0 (1 : ℝ)) E u f hsol hEopen hED
    have hbase :=
      (hsmall.2.2.2.2.2.2.2.2.2 φ φt htest).2.2.1
    have hsrc : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ x ∈ E, IntegrableOn
          (fun y => (1 - η y) * |u (t, y)| * (K t x y).toReal)
          Uᶜ volume := by
      filter_upwards [hdata] with t ht
      intro x hx
      have huabs : AEMeasurable (fun y => |u (t, y)|)
          (volume.restrict Uᶜ) := by
        simpa only [Real.norm_eq_abs] using ht.1.norm
      have htailabs : weightedTailNorm s (fun y => |u (t, y)|) < ∞ := by
        simpa only [weightedTailNorm, abs_abs] using ht.2
      have hsource0 := exteriorCutoffSource_integrable hd hs0 hK hlambda hLambda
        (Metric.ball 0 (6 / 9 : ℝ)) U Metric.isBounded_ball hU (1 / 9 : ℝ)
        (by norm_num) hsep (fun _ : Space d => (0 : ℝ)) measurable_const
        (by intro y; norm_num) (fun z => |u z|) t huabs htailabs
      have hsourceAbs : IntegrableOn
          (fun y => |u (t, y)| * (K t x y).toReal) Uᶜ volume := by
        simpa only [sub_zero, one_mul] using hsource0 x (inter_subset_right hx)
      apply hsourceAbs.congr
      filter_upwards [ae_restrict_mem hU.compl] with y hy
      have hηy : η y = 0 := Set.indicator_of_notMem hy _
      simp [hηy]
    have hφ : MemLp φ 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
      htest.1.1.mono_measure (Measure.restrict_mono_set volume (by
        intro z hz
        exact ⟨hz.1, Set.mem_univ _⟩))
    have hφabs : MemLp (fun z => |φ z|) 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) := by
      simpa only [Real.norm_eq_abs] using hφ.norm
    have hpair : Integrable (fun z : SpaceTime d => Fabs z * |φ z|)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
      integrable_exteriorSource_test_of_mixedLpNorm p hp I hIfin E hEfin
        Fabs (fun z => |φ z|) hFabsMeas hFabsNorm hφabs
    have hcrossAbs := IsWeakSolution.exteriorCutoff_abs_cross_integrable
      hK I (Ω ∩ Metric.ball 0 (1 : ℝ)) E U u f φ φt hsol hEopen.measurableSet
      htest η hηmeas (fun y => (hηbound y).2) hsrc hpair
    have hcrossSigned := IsWeakSolution.exteriorCutoff_signed_cross_integrable
      hK I (Ω ∩ Metric.ball 0 (1 : ℝ)) E U u f φ φt hsol htest η hηmeas
      (fun y => (hηbound y).2) hcrossAbs
    have hcross := exteriorCutoff_signed_cross_integrable_triple
      K I E U η u φ hcrossSigned
    have hreverse := exteriorCutoff_signed_reverse_cross_integrable_triple
      hK I E U η u φ hcross
    exact exteriorCutoff_triple_integrable_of_cross K I E U
      hsol.1.measurableSet hEopen.measurableSet hU hEU η hηU u φ
      htest.2.1 hbase hcross hreverse
  have hlocalized := IsWeakSolution.exteriorCutoff_of_integrable
    hK hsol p hp hIfin E U hEopen hED Metric.isOpen_ball hclosureE
    η hηmeas hηU hηbound hFN htriple
  have huCut : (fun z => η z.2 * u z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)]
      (fun z => Set.indicator U (fun x => u (z.1, x)) z.2) := by
    filter_upwards [] with z
    by_cases hx : z.2 ∈ U <;> simp [η, hx]
  have hforcing : (fun z => f z + Fη z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ E)]
      (fun z => f z + F0 z) := by
    filter_upwards [hFηEq] with z hz
    rw [hz]
  exact IsWeakSolution.congr_ae s K I E
    (fun z => η z.2 * u z) (fun z => Set.indicator U (fun x => u (z.1, x)) z.2)
    (fun z => f z + Fη z) (fun z => f z + F0 z) hlocalized huCut hforcing

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
