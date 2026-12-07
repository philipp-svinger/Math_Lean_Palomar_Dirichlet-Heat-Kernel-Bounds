/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicExistence

/-! Bounds for the separated source produced by an exterior indicator cutoff. -/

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
      _ ≤ |u (t, y)| * (Lambda /
            ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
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

/-- The literal exterior-indicator source on `I × (Ω ∩ B(0,6/9))` is bounded
in every `Lᵖ_t L∞_x`, including `p = ∞`, by the actual ordinary half-radius
time-tail norm. The constant is independent of `p`, `Ω`, and the solution. -/
theorem indicatorCutoffSource_mixedLpNorm_le
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (I : Set ℝ) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I (Ω ∩ Metric.ball 0 (1 : ℝ)) u f) :
    mixedLpNorm p ∞ I (Ω ∩ Metric.ball 0 (6 / 9 : ℝ))
        (fun z => exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
          (fun _ : Space d => (0 : ℝ)) u z.1 z.2) ≤
      ENNReal.ofReal
        (Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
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
  rcases hsol with ⟨_, _, _, hum, _, _, _, _, htail, _⟩
  let hu : AEMeasurable u (volume.restrict (I ×ˢ Set.univ)) := hum.aemeasurable
  let w := hu.mk u
  have hw : Measurable w := hu.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) hu.ae_eq_mk
  have hweightedMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y))) μI := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[(volume : Measure (Space d))]
        (fun y => w (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have hweightedFiniteAE : ∀ᵐ t ∂μI,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' hweightedMeas htail.ne
  have hsectionMeas : ∀ᵐ t ∂μI,
      AEMeasurable (fun y => u (t, y)) (volume.restrict Uᶜ) := by
    filter_upwards [hsl] with t ht
    have hwSlice : Measurable (fun y : Space d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    apply hwSlice.aemeasurable.restrict.congr
    have hslice : (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using ht.mono (fun y hy => hy.symm)
    exact ae_restrict_of_ae hslice
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ E)) := by
    dsimp [F, U]
    exact exteriorCutoffSource_aemeasurable hK I E (Metric.ball 0 (7 / 9 : ℝ))
      (fun _ : Space d => (0 : ℝ)) measurable_const u hu
  let G := hFmeas.mk F
  have hG : Measurable G := hFmeas.measurable_mk
  have hFslice := ae_slices_of_ae_spacetime_restrict hFmeas.ae_eq_mk
  have hsliceNormMeas : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => G (t, x)) ∞ μE) μI :=
    (measurable_spatial_eLpNorm ∞ E G hG).aestronglyMeasurable.restrict
  have hsourceAE : ∀ᵐ t ∂μI, ∀ x ∈ E,
      |F (t, x)| ≤ C * (tail s (1 / 2 : ℝ) 0 u t).toReal := by
    filter_upwards [hsectionMeas, hweightedFiniteAE] with t hut hfin
    intro x hx
    exact indicatorCutoffSource_scalar_bound hd hs hK hlambda hLambda u t
      hut hfin x (inter_subset_right hx)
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
      _ ≤ ENNReal.ofReal C * tail s (1 / 2 : ℝ) 0 u t :=
        mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
    (g := fun t => tail s (1 / 2 : ℝ) 0 u t) (c := ENNReal.ofReal C)
    p hsliceNormMeas (by simpa only [eNorm_eq_self] using htime)
  calc
    _ = mixedLpNorm p ∞ I E F :=
      by rfl
    _ = mixedLpNorm p ∞ I E G :=
      mixedLpNorm_congr_ae p ∞ I E hFmeas.ae_eq_mk
    _ ≤ _ := by
      simpa only [mixedLpNorm, tailTimeNorm, μI, μE, C] using hnorm

private theorem indicatorCutoff_zeroInitial_energy {x y z C : ℝ}
    (hx : x = 0) (h : y ≤ C * (x + z)) : y ≤ C * z := by
  simpa only [hx, zero_add] using h

/-- Apply the strict mixed-source public solver to the literal exterior-
indicator source. The source-solver constant is fixed before the interval,
domain, kernels, and data. The enclosing radius is fixed before the kernels
and data; the energy constant is fixed before the original solution data. -/
theorem indicatorCutoffSource_zeroInitial_publicSolution_exists_interval
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) < p) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∃ R : ℝ, 0 < R ∧
        Ω ∩ Metric.ball 0 (6 / 9 : ℝ) ⊆ Metric.ball 0 R ∧
        b - a < R ^ (2 * s) ∧
        ∀ (lambdaT LambdaT : ℝ) (Ktilde : Kernel d),
          IsEllipticKernel s lambdaT LambdaT Ktilde →
          0 < lambdaT → lambdaT ≤ LambdaT →
        ∃ C_energy : ℝ, 0 < C_energy ∧
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b)
              (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
            tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞ →
          let I : Set ℝ := Ioo a b
          let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
          let F : SpaceTime d → ℝ := fun z =>
            exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
              (fun _ : Space d => (0 : ℝ)) u z.1 z.2
          ∃ w : SpaceTime d → ℝ, ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
            IsWeakSolution s Ktilde I E w F ∧
            (∀ t x, x ∉ E → w (t, x) = 0) ∧
            ContinuousOn h (Icc a b) ∧ h a = 0 ∧
            (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2
              (volume.restrict E), hm.toLp (fun x => w (t, x)) = h t) ∧
            (∀ t ∈ Icc a b,
              ‖h t‖ ^ 2 ≤ C_energy *
                (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                  (d : ℝ) * invExponent (⊤ : ℝ≥0∞) - 2 * s * invExponent p) *
                  (mixedLpNorm p ∞ I E F).toReal) ^ 2) ∧
            ∀ E' : Set (Space d), E' ⊆ E →
              Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
                (volume.restrict E')) (𝓝[>] a) (𝓝 (0 : ℝ≥0∞)) := by
  have hgap : 2 * s * invExponent p +
      (d : ℝ) * invExponent (⊤ : ℝ≥0∞) < 2 * s := by
    have hinvENN : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp.le
    have hinvReal := ENNReal.toReal_mono
      (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hinvENN
    have hinv : invExponent p ≤ 1 / 2 := by
      simpa [invExponent, ENNReal.toReal_inv] using hinvReal
    have hmul : 2 * s * invExponent p ≤ s := by
      calc
        _ ≤ 2 * s * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ 2 * s)
        _ = s := by ring
    calc
      2 * s * invExponent p + (d : ℝ) * invExponent (⊤ : ℝ≥0∞) =
          2 * s * invExponent p := by simp [invExponent_top]
      _ ≤ s := hmul
      _ < 2 * s := by linarith
  have hq : (1 : ℝ≥0∞) ≤ p :=
    le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp.le
  have hr : (1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞) := le_top
  have hsourceSolver := mixedSource_bounded_publicSolution_exists_interval
    ⟨hs0, hs1⟩ hds p ⊤ hq hr hgap
  let C_source : ℝ := Classical.choose hsourceSolver
  have hC_source : 0 < C_source := (Classical.choose_spec hsourceSolver).1
  have hsourceGeometry := (Classical.choose_spec hsourceSolver).2
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab Ω hΩ
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEbounded : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  have hgeometry := hsourceGeometry a b hab E hEopen hEbounded
  let R : ℝ := Classical.choose hgeometry
  have hRdata := Classical.choose_spec hgeometry
  have hR : 0 < R := hRdata.1
  have hER : E ⊆ Metric.ball 0 R := hRdata.2.1
  have htime : b - a < R ^ (2 * s) := hRdata.2.2.1
  have hkernelData := hRdata.2.2.2
  refine ⟨R, hR, ?_, htime, ?_⟩
  · exact hER
  intro lambdaT LambdaT Ktilde hKtilde hlambdaT hLambdaT
  have henergyData := hkernelData lambdaT LambdaT Ktilde hKtilde
    hlambdaT hLambdaT
  let C_energy : ℝ := Classical.choose henergyData
  have hC_energy : 0 < C_energy := (Classical.choose_spec henergyData).1
  have hforcing := (Classical.choose_spec henergyData).2
  refine ⟨C_energy, hC_energy, ?_⟩
  intro lambda Lambda K hK hlambda hLambda u f hsol htail
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  have hnormBound := indicatorCutoffSource_mixedLpNorm_le hd hs0 hK
    hlambda hLambda p I Ω hΩ u f hsol
  have hnormBound' : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal
        (Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [I, E, F, U] using hnormBound
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ := by
    exact lt_of_le_of_lt hnormBound'
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ E)) := by
    dsimp [F, U]
    exact exteriorCutoffSource_aemeasurable hK I E
      (Metric.ball 0 (7 / 9 : ℝ)) (fun _ : Space d => (0 : ℝ))
      measurable_const u hsol.2.2.2.1.aemeasurable
  have hFstrong : AEStronglyMeasurable F (volume.restrict (I ×ˢ E)) :=
    hFmeas.aestronglyMeasurable
  have hz : MemLp (0 : Space d → ℝ) 2 (volume.restrict E) := MemLp.zero
  have hzLp : hz.toLp (0 : Space d → ℝ) = 0 := hz.toLp_zero
  have hsolution := hforcing F hFstrong hsourceFinite (0 : Space d → ℝ) hz
  let w : SpaceTime d → ℝ := Classical.choose hsolution
  have hwData := Classical.choose_spec hsolution
  let h : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hwData
  have hout := Classical.choose_spec hwData
  have hinit : h a = 0 := by
    calc
      h a = hz.toLp (0 : Space d → ℝ) := hout.2.2.2.1
      _ = 0 := hzLp
  have henergy : ∀ t ∈ Icc a b,
      ‖h t‖ ^ 2 ≤ C_energy *
        (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent (⊤ : ℝ≥0∞) - 2 * s * invExponent p) *
          (mixedLpNorm p ∞ I E F).toReal) ^ 2 := by
    intro t ht
    have hbound := hout.2.2.2.2.2.1 t ht
    have hzeroNorm : ‖hz.toLp (0 : Space d → ℝ)‖ ^ 2 = 0 := by
      rw [hzLp, norm_zero]
      norm_num
    exact indicatorCutoff_zeroInitial_energy hzeroNorm hbound
  have htrace : ∀ E' : Set (Space d), E' ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
        (volume.restrict E')) (𝓝[>] a) (𝓝 (0 : ℝ≥0∞)) := by
    intro E' hE'
    have heq :
        (fun t => eLpNorm (fun x => w (t, x) - (0 : Space d → ℝ) x) 2
          (volume.restrict E')) =
        (fun t => eLpNorm (fun x => w (t, x)) 2 (volume.restrict E')) := by
      funext t
      apply congrArg (fun g : Space d → ℝ => eLpNorm g 2 (volume.restrict E'))
      funext x
      exact sub_zero _
    exact heq ▸ hout.2.2.2.2.2.2 E' hE' 
  refine ⟨w, h, hout.1, hout.2.1, hout.2.2.1, hinit,
    hout.2.2.2.2.1, henergy, htrace⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

