/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteLpQuantitativeMixedBound
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliTimeTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SharpCutoffMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual finite-p ordinary-tail local bound on the sixth cylinder,
assembled from the original-data half-cylinder Caccioppoli estimate and the
quantitative unit-third estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem finiteLpOriginalL2_farTail_le
    {d : ℕ} (s : ℝ) (hs : 0 < s)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s (1 / 4 : ℝ) (0 : Space d)
        (fun z => (Metric.ball (0 : Space d) (1 / 2 : ℝ))ᶜ.indicator
          (fun x => u (z.1, x)) z.2) t ≤
      tail s (1 / 2 : ℝ) (0 : Space d) u t := by
  let Bq : Set (Space d) := Metric.ball 0 (1 / 4 : ℝ)
  let Bh : Set (Space d) := Metric.ball 0 (1 / 2 : ℝ)
  let m : ℝ := (d : ℝ) + 2 * s
  let vfar : SpaceTime d → ℝ := fun z => Bhᶜ.indicator
    (fun x => u (z.1, x)) z.2
  have hBq : MeasurableSet Bq := Metric.isOpen_ball.measurableSet
  have hBh : MeasurableSet Bh := Metric.isOpen_ball.measurableSet
  have hsubset : Bq ⊆ Bh := by
    exact Metric.ball_subset_ball (by norm_num)
  have hpoint (x : Space d) :
      Bqᶜ.indicator (fun y => ENNReal.ofReal
        (|vfar (t, y)| / ‖y‖ ^ m)) x ≤
      Bhᶜ.indicator (fun y => ENNReal.ofReal
        (|u (t, y)| / ‖y‖ ^ m)) x := by
    by_cases hxBh : x ∈ Bh
    · simp only [vfar, Set.indicator, Set.mem_compl_iff, hxBh,
        not_true_eq_false, ite_false, abs_zero, zero_div,
        ENNReal.ofReal_zero, ite_self, le_refl]
    · have hxBq : x ∉ Bq := fun hxq => hxBh (hsubset hxq)
      simp only [vfar, Set.indicator, Set.mem_compl_iff, hxBh, hxBq,
        not_false_eq_true, ite_true, le_refl]
  have hlin :
      (∫⁻ x in Bqᶜ, ENNReal.ofReal
        (|vfar (t, x)| / ‖x‖ ^ m)) ≤
      ∫⁻ x in Bhᶜ, ENNReal.ofReal
        (|u (t, x)| / ‖x‖ ^ m) := by
    calc
      _ = ∫⁻ x, Bqᶜ.indicator (fun y => ENNReal.ofReal
          (|vfar (t, y)| / ‖y‖ ^ m)) x := by
        rw [← lintegral_indicator hBq.compl]
      _ ≤ ∫⁻ x, Bhᶜ.indicator (fun y => ENNReal.ofReal
          (|u (t, y)| / ‖y‖ ^ m)) x := lintegral_mono hpoint
      _ = _ := by rw [lintegral_indicator hBh.compl]
  have hpow : (1 / 4 : ℝ) ^ (2 * s) ≤ (1 / 2 : ℝ) ^ (2 * s) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  calc
    tail s (1 / 4 : ℝ) (0 : Space d) vfar t ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s)) *
          (∫⁻ x in Bhᶜ, ENNReal.ofReal
            (|u (t, x)| / ‖x‖ ^ m)) := by
      unfold tail
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left hlin bot_le
    _ ≤ tail s (1 / 2 : ℝ) (0 : Space d) u t := by
      unfold tail
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) bot_le

private theorem finiteLpOriginalL2_annularTail_le
    {d : ℕ} (s : ℝ) (hs : 0 < s)
    (Csep Cweight : ℝ) (hCsep : 0 < Csep)
    (hsep : ∀ (v : Space d → ℝ) (x : Space d), x = 0 →
      (∫⁻ y in (Metric.ball (0 : Space d) (1 / 4 : ℝ))ᶜ,
        ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal Csep * weightedTailNorm s v)
    (hweight : ∀ (v : Space d → ℝ), MemLp v 2 (volume : Measure (Space d)) →
      weightedTailNorm s v ≤ ENNReal.ofReal Cweight * eLpNorm v 2 volume)
    (u : SpaceTime d → ℝ) (hu : Measurable u) (t : ℝ)
    (hlocal : MemLp (fun x => u (t, x)) 2
      (volume.restrict (Metric.ball (0 : Space d) (1 / 2 : ℝ)))) :
    tail s (1 / 4 : ℝ) (0 : Space d) u t ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) *
          eLpNorm (fun x => u (t, x)) 2
            (volume.restrict (Metric.ball (0 : Space d) (1 / 2 : ℝ))) +
        tail s (1 / 2 : ℝ) (0 : Space d) u t := by
  let Bh : Set (Space d) := Metric.ball 0 (1 / 2 : ℝ)
  let vnear : SpaceTime d → ℝ := fun z => Bh.indicator
    (fun x => u (z.1, x)) z.2
  let vfar : SpaceTime d → ℝ := fun z => Bhᶜ.indicator
    (fun x => u (z.1, x)) z.2
  have hBh : MeasurableSet Bh := Metric.isOpen_ball.measurableSet
  have hnearMem : MemLp (fun x => Bh.indicator (fun y => u (t, y)) x) 2
      (volume : Measure (Space d)) :=
    (memLp_indicator_iff_restrict hBh.nullMeasurableSet).2 hlocal
  have hnearNorm :
      eLpNorm (fun x => Bh.indicator (fun y => u (t, y)) x) 2 volume =
        eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bh) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBh.nullMeasurableSet]
  have hnearTail :
      tail s (1 / 4 : ℝ) (0 : Space d) vnear t ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) *
          eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bh) := by
    have hsepNear := hsep (fun x => Bh.indicator (fun y => u (t, y)) x)
      (0 : Space d) rfl
    have hsepNear' :
        (∫⁻ y in (Metric.ball (0 : Space d) (1 / 4 : ℝ))ᶜ,
          ENNReal.ofReal
            (|vnear (t, y)| / ‖y‖ ^ ((d : ℝ) + 2 * s))) ≤
          ENNReal.ofReal Csep *
            weightedTailNorm s (fun x => Bh.indicator (fun y => u (t, y)) x) := by
      simpa only [vnear, zero_sub, norm_neg, sub_zero] using hsepNear
    have hweightNear := hweight
      (fun x => Bh.indicator (fun y => u (t, y)) x) hnearMem
    calc
      tail s (1 / 4 : ℝ) 0 vnear t ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s)) *
          (ENNReal.ofReal Csep * weightedTailNorm s
            (fun x => Bh.indicator (fun y => u (t, y)) x)) := by
        unfold tail
        simp only [sub_zero]
        exact mul_le_mul_of_nonneg_left hsepNear' bot_le
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s)) *
          (ENNReal.ofReal Csep *
            (ENNReal.ofReal Cweight *
              eLpNorm (fun x => Bh.indicator (fun y => u (t, y)) x) 2 volume)) := by
        gcongr
      _ = _ := by
        rw [hnearNorm]
        calc
          _ = (ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s)) *
              ENNReal.ofReal Csep * ENNReal.ofReal Cweight) *
                eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bh) := by ac_rfl
          _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) *
                eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bh) := by
            rw [← ENNReal.ofReal_mul
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _),
              ← ENNReal.ofReal_mul (by positivity :
                0 ≤ (1 / 4 : ℝ) ^ (2 * s) * Csep)]
  have hsplit : (fun z => u z) = fun z => vnear z + vfar z := by
    funext z
    by_cases hz : z.2 ∈ Bh <;>
      simp only [vnear, vfar, Set.indicator, Set.mem_compl_iff, hz,
        not_true_eq_false, not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
  have htailSplit : tail s (1 / 4 : ℝ) (0 : Space d) u t ≤
      tail s (1 / 4 : ℝ) (0 : Space d) vnear t +
        tail s (1 / 4 : ℝ) (0 : Space d) vfar t := by
    have hnearMeas : Measurable (fun x : Space d => vnear (t, x)) := by
      exact (hu.comp (Measurable.prodMk measurable_const measurable_id)).indicator hBh
    calc
      _ = tail s (1 / 4 : ℝ) (0 : Space d)
          (fun z => vnear z + vfar z) t := by
        exact tail_congr_ae s (1 / 4 : ℝ) 0 t
          (Filter.Eventually.of_forall fun x => congrFun hsplit (t, x))
      _ ≤ _ := tail_add_le s (1 / 4 : ℝ) 0 t hnearMeas
  have htailFar := finiteLpOriginalL2_farTail_le s hs u t
  calc
    _ ≤ tail s (1 / 4 : ℝ) (0 : Space d) vnear t +
        tail s (1 / 4 : ℝ) (0 : Space d) vfar t := htailSplit
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) *
        eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bh) +
          tail s (1 / 2 : ℝ) (0 : Space d) u t := by
      exact add_le_add hnearTail htailFar

private theorem finiteLpOriginalL2_halfTail_time_bound
    {d : ℕ} (s : ℝ) (hs : 0 < s)
    (Csep Cweight : ℝ) (hCsep : 0 < Csep)
    (hsep : ∀ (v : Space d → ℝ) (x : Space d), x = 0 →
      (∫⁻ y in (Metric.ball (0 : Space d) (1 / 4 : ℝ))ᶜ,
        ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal Csep * weightedTailNorm s v)
    (hweight : ∀ (v : Space d → ℝ), MemLp v 2 (volume : Measure (Space d)) →
      weightedTailNorm s v ≤ ENNReal.ofReal Cweight * eLpNorm v 2 volume)
    (p : ℝ≥0∞) (hp : 2 ≤ p) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (N : ℝ≥0∞)
    (hN : mixedLpNorm ∞ 2 (backwardInterval s 0 (1 / 2 : ℝ))
      (Metric.ball (0 : Space d) (1 / 2 : ℝ)) u ≤ N)
    (hNfinite : N < ∞) :
    tailTimeNorm p (backwardInterval s 0 (1 / 2 : ℝ)) s (1 / 4 : ℝ) 0 u ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N +
        tailTimeNorm p (backwardInterval s 0 (1 / 2 : ℝ)) s (1 / 2 : ℝ) 0 u := by
  let Ihalf : Set ℝ := backwardInterval s 0 (1 / 2 : ℝ)
  let Bhalf : Set (Space d) := Metric.ball 0 (1 / 2 : ℝ)
  let μhalf : Measure ℝ := (volume : Measure ℝ).restrict Ihalf
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bhalf)
  have hFmeas : Measurable F := by
    simpa only [F, Bhalf] using measurable_spatial_eLpNorm_two Bhalf u hu
  have hFstrong : AEStronglyMeasurable F μhalf :=
    hFmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hFess : eLpNorm F ∞ μhalf =
      mixedLpNorm ∞ 2 Ihalf Bhalf u := by
    change eLpNorm F ∞ μhalf = eLpNorm F ∞ μhalf
    rfl
  have hessBound : eLpNormEssSup F μhalf ≤ N := by
    calc
      eLpNormEssSup F μhalf = eLpNorm F ∞ μhalf :=
        (eLpNorm_exponent_top hFstrong).symm
      _ = mixedLpNorm ∞ 2 Ihalf Bhalf u := hFess
      _ ≤ N := hN
  have hFbound : ∀ᵐ t ∂μhalf, F t ≤ N := by
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := μhalf)] with t ht
    simpa only [eNorm_eq_self] using ht.trans hessBound
  have hpoint : ∀ᵐ t ∂μhalf,
      tail s (1 / 4 : ℝ) 0 u t ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N +
          tail s (1 / 2 : ℝ) 0 u t := by
    filter_upwards [hFbound] with t ht
    have hlocal : MemLp (fun x => u (t, x)) 2 (volume.restrict Bhalf) :=
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 (lt_of_le_of_lt ht hNfinite)
    have hNpoint : eLpNorm (fun x => u (t, x)) 2
        (volume.restrict Bhalf) ≤ N := by
      simpa only [F] using ht
    calc
      tail s (1 / 4 : ℝ) 0 u t ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) *
              eLpNorm (fun x => u (t, x)) 2 (volume.restrict Bhalf) +
            tail s (1 / 2 : ℝ) 0 u t :=
        finiteLpOriginalL2_annularTail_le s hs Csep Cweight hCsep
          hsep hweight u hu t hlocal
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N +
            tail s (1 / 2 : ℝ) 0 u t :=
        add_le_add (mul_le_mul_of_nonneg_left hNpoint bot_le) le_rfl
  have hTquarterStrong : AEStronglyMeasurable
      (fun t => tail s (1 / 4 : ℝ) 0 u t) μhalf :=
    (measurable_tail_time s (1 / 4 : ℝ) 0 hu).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hhalfLengthPos : 0 < (1 / 2 : ℝ) ^ (2 * s) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hhalfLengthLe : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hμhalf : volume Ihalf = ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * s)) := by
    dsimp [Ihalf, backwardInterval]
    rw [Real.volume_Ioo]
    simp
  have hμhalfLe : μhalf Set.univ ≤ 1 := by
    simpa only [μhalf, Measure.restrict_apply_univ, hμhalf, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal hhalfLengthLe
  have hμhalfPos : μhalf Set.univ ≠ 0 := by
    simpa only [μhalf, Measure.restrict_apply_univ, hμhalf] using
      (ENNReal.ofReal_pos.mpr hhalfLengthPos).ne'
  have hμhalfNe : μhalf ≠ 0 := by
    intro hzero
    apply hμhalfPos
    simp [hzero]
  have hconstNorm : eLpNorm
      (fun _ : ℝ => ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N)
      p μhalf ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N := by
    rw [eLpNorm_const _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hp)) hμhalfNe]
    exact mul_le_of_le_one_right bot_le
      (ENNReal.rpow_le_one hμhalfLe (by positivity))
  have hpone : (1 : ℝ≥0∞) ≤ p := le_trans (by norm_num) hp
  calc
    _ ≤ eLpNorm
        (fun t => ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N +
          tail s (1 / 2 : ℝ) 0 u t) p μhalf := by
      apply eLpNorm_mono_eNorm_ae hTquarterStrong
      filter_upwards [hpoint] with t ht
      simpa only [eNorm_eq_self] using ht
    _ ≤ eLpNorm (fun _ : ℝ =>
        ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N) p μhalf +
          eLpNorm (fun t => tail s (1 / 2 : ℝ) 0 u t) p μhalf :=
      eLpNorm_add_le hpone
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight) * N +
          tailTimeNorm p Ihalf s (1 / 2 : ℝ) 0 u := by
      exact add_le_add hconstNorm le_rfl

private theorem finiteLpOriginalL2_half_restriction {d : ℕ} {s : ℝ}
    (hs0 : 0 < s) (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (u f : SpaceTime d → ℝ) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let Dunit := Ω ∩ Bunit
    let Dhalf := Ω ∩ Bhalf
    IsWeakSolution s K Iunit Dunit u f →
    u =ᵐ[volume.restrict (Iunit ×ˢ (Bunit \ Ω))] 0 →
    Ihalf ⊆ Iunit ∧ Dhalf ⊆ Dunit ∧ IsOpen Dhalf ∧
    IsWeakSolution s K Ihalf Dhalf u f ∧ u =ᵐ[volume.restrict (Ihalf ×ˢ (Bhalf \ Ω))] 0 := by
  intro Rscale Iunit Bunit Ihalf Bhalf Dunit Dhalf hweak hzero
  have hIhalfSub : Ihalf ⊆ Iunit := by
    intro t ht
    have ht' : -Rscale ^ (2 * s) < t ∧ t < 0 := by
      simpa only [Ihalf, backwardInterval, zero_sub, mem_Ioo] using ht
    constructor
    · have hpow : Rscale ^ (2 * s) ≤ 1 := by
        apply Real.rpow_le_one (by norm_num [Rscale])
          (by norm_num [Rscale])
        positivity
      linarith only [ht'.1, hpow]
    · exact ht'.2
  have hBhalfSub : Bhalf ⊆ Bunit := by
    exact Metric.ball_subset_ball (by norm_num [Rscale])
  have hDhalfSub : Dhalf ⊆ Dunit := by
    intro x hx
    exact ⟨hx.1, hBhalfSub hx.2⟩
  have hDhalfOpen : IsOpen Dhalf := hΩ.inter Metric.isOpen_ball
  have hweakHalf : IsWeakSolution s K Ihalf Dhalf u f := by
    apply IsWeakSolution.restrict s K (Ioo (-1) 0) Ihalf Dunit Dhalf u f hweak
      (by simpa [Ihalf, backwardInterval] using isOpen_Ioo)
    · exact hIhalfSub
    · exact hDhalfOpen
    · exact hDhalfSub
  have hzeroHalf : u =ᵐ[volume.restrict
      (Ihalf ×ˢ (Bhalf \ Ω))] 0 := by
    have hbadSub : Bhalf \ Ω ⊆ Bunit \ Ω := by
      intro x hx
      exact ⟨hBhalfSub hx.1, hx.2⟩
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIhalfSub hbadSub) hzero
  exact ⟨hIhalfSub, hDhalfSub, hDhalfOpen, hweakHalf, hzeroHalf⟩

private theorem finiteLpOriginalL2_rescale_carriers {d : ℕ} (s : ℝ) (hRscale : 0 < (1 / 2 : ℝ)) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let Tmap := timeAffine 0 Rscale s hRscale
    let Smap := spatialAffine 0 Rscale hRscale O
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    (∀ J E, P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E)) ∧
    Tmap ⁻¹' Ihalf = Iunit ∧ Smap ⁻¹' Bhalf = Bunit := by
  intro Rscale Iunit Bunit Ihalf Bhalf O Tmap Smap P
  have hPapply (z : SpaceTime d) : P z = (Tmap z.1, Smap z.2) := rfl
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hIpre : Tmap ⁻¹' Ihalf = Iunit := by
    simpa [Tmap, Ihalf, Iunit] using
      timeAffine_preimage_backwardInterval 0 Rscale s hRscale
  have hBpre : Smap ⁻¹' Bhalf = Bunit := by
    have h := spatialAffine_preimage_ball (0 : Space d) Rscale hRscale O
      (0 : Space d) 1
    simpa [Smap, Bhalf, Bunit, Rscale, O, spatialAffine_apply] using h
  exact ⟨hpreProd, hIpre, hBpre⟩

private theorem finiteLpOriginalL2_rescale_solution {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hRscale : 0 < (1 / 2 : ℝ)) (Ω : Set (Space d))
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K) (u f : SpaceTime d → ℝ) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let Dhalf := Ω ∩ Bhalf
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let Smap := spatialAffine 0 Rscale hRscale O
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    let Ωunit := Smap ⁻¹' Ω
    let DunitRescaled := Ωunit ∩ Bunit
    let uunit := fun z => 1⁻¹ * u (P z)
    let funit := fun z => (Rscale ^ (2 * s) / 1) * f (P z)
    IsWeakSolution s K Ihalf Dhalf u f →
    u =ᵐ[volume.restrict (Ihalf ×ˢ (Bhalf \ Ω))] 0 →
    IsEllipticKernel s lambda Lambda (rescaleKernel K s 0 0 Rscale hRscale O) ∧
    IsWeakSolution s (rescaleKernel K s 0 0 Rscale hRscale O) Iunit DunitRescaled uunit funit ∧
    uunit =ᵐ[volume.restrict (Iunit ×ˢ (Bunit \ Ωunit))] 0 := by
  intro Rscale Iunit Bunit Ihalf Bhalf Dhalf O Smap P Ωunit DunitRescaled uunit funit
    hweakHalf hzeroHalf
  let Tmap := timeAffine 0 Rscale s hRscale
  obtain ⟨hpreProd, hIpre, hBpre⟩ := finiteLpOriginalL2_rescale_carriers (d := d) s hRscale
  change Tmap ⁻¹' Ihalf = Iunit at hIpre
  change Smap ⁻¹' Bhalf = Bunit at hBpre
  have hDpre : Smap ⁻¹' Dhalf = DunitRescaled := by
    simp only [Dhalf, DunitRescaled, Ωunit, preimage_inter, hBpre]
  have hpreZero : P ⁻¹' (Ihalf ×ˢ (Bhalf \ Ω)) = Iunit ×ˢ (Bunit \ Ωunit) := by
    rw [hpreProd, hIpre, preimage_sdiff, hBpre]
  have hunitWeakRescaled := IsWeakSolution.rescale hd s hs0 K Ihalf Dhalf u f
    hweakHalf 0 0 Rscale 1 hRscale (by norm_num) O
  have hunitWeak : IsWeakSolution s
      (rescaleKernel K s 0 0 Rscale hRscale O) Iunit DunitRescaled uunit funit := by
    change IsWeakSolution s (rescaleKernel K s 0 0 Rscale hRscale O)
      (Tmap ⁻¹' Ihalf) (Smap ⁻¹' Dhalf) uunit funit at hunitWeakRescaled
    rw [hIpre, hDpre] at hunitWeakRescaled
    exact hunitWeakRescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s 0 0 Rscale hRscale O) :=
    IsEllipticKernel.rescale hK 0 0 Rscale hRscale O
  have hzeroUnit : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Bunit \ Ωunit))] 0 := by
    have hpull := spacetimeAffine_ae_pull 0 0 Rscale s hRscale O
      (Ihalf ×ˢ (Bhalf \ Ω)) hzeroHalf
    rw [hpreZero] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  exact ⟨hKunit, hunitWeak, hzeroUnit⟩

private theorem finiteLpOriginalL2_rescale_forcing {d : ℕ} {s : ℝ}
    (q r : ℝ≥0∞) (hRscale : 0 < (1 / 2 : ℝ)) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (f : SpaceTime d → ℝ) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let Dunit := Ω ∩ Bunit
    let Dhalf := Ω ∩ Bhalf
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let Smap := spatialAffine 0 Rscale hRscale O
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    let Ωunit := Smap ⁻¹' Ω
    let DunitRescaled := Ωunit ∩ Bunit
    let funit := fun z => (Rscale ^ (2 * s) / 1) * f (P z)
    let Csource := Rscale ^ (2 * s) *
      (Rscale ^ (-(2 * s) * invExponent q) * Rscale ^ (-(d : ℝ) * invExponent r))
    let SourceHalf := mixedLpNorm q r Ihalf Dhalf f
    let SourceUnit := mixedLpNorm q r Iunit DunitRescaled funit
    Ihalf ⊆ Iunit → Dhalf ⊆ Dunit →
    AEStronglyMeasurable f (volume.restrict (Iunit ×ˢ Dunit)) →
    mixedLpNorm q r Iunit Dunit f < ∞ →
    SourceUnit < ∞ ∧ SourceUnit = ENNReal.ofReal Csource * SourceHalf ∧
      SourceHalf ≤ mixedLpNorm q r Iunit Dunit f := by
  intro Rscale Iunit Bunit Ihalf Bhalf Dunit Dhalf O Smap P Ωunit DunitRescaled funit
    Csource SourceHalf SourceUnit hIhalfSub hDhalfSub hsourceMeasData hsource
  let Tmap := timeAffine 0 Rscale s hRscale
  obtain ⟨hpreProd, hIpre, hBpre⟩ := finiteLpOriginalL2_rescale_carriers (d := d) s hRscale
  change Tmap ⁻¹' Ihalf = Iunit at hIpre
  change Smap ⁻¹' Bhalf = Bunit at hBpre
  have hDpre : Smap ⁻¹' Dhalf = DunitRescaled := by
    simp only [Dhalf, DunitRescaled, Ωunit, preimage_inter, hBpre]
  have hpreDomain : P ⁻¹' (Ihalf ×ˢ Dhalf) = Iunit ×ˢ DunitRescaled := by
    rw [hpreProd, hIpre, hDpre]
  have hIhalfMeas : MeasurableSet Ihalf := measurableSet_Ioo
  have hDhalfMeas : MeasurableSet Dhalf := hΩ.measurableSet.inter measurableSet_ball
  have hPapply (z : SpaceTime d) : P z = (Tmap z.1, Smap z.2) := rfl
  let fmodel : SpaceTime d → ℝ := hsourceMeasData.mk f
  have hfmodel : Measurable fmodel := hsourceMeasData.measurable_mk
  have hfModelEqUnit : f =ᵐ[volume.restrict (Iunit ×ˢ Dunit)] fmodel :=
    hsourceMeasData.ae_eq_mk
  have hfModelEq : f =ᵐ[volume.restrict (Ihalf ×ˢ Dhalf)] fmodel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIhalfSub hDhalfSub) hfModelEqUnit
  have hsourceHalf : SourceHalf < ∞ := by
    have hmodelHalf : mixedLpNorm q r Ihalf Dhalf fmodel = SourceHalf := by
      dsimp [SourceHalf]
      exact (mixedLpNorm_congr_ae q r Ihalf Dhalf hfModelEq).symm
    have hmodelMono : mixedLpNorm q r Ihalf Dhalf fmodel ≤
        mixedLpNorm q r Iunit Dunit fmodel := by
      calc
        mixedLpNorm q r Ihalf Dhalf fmodel ≤
            mixedLpNorm q r Iunit Dhalf fmodel :=
          mixedLpNorm_mono_time q r hIhalfSub Dhalf fmodel
        _ ≤ mixedLpNorm q r Iunit Dunit fmodel :=
          mixedLpNorm_mono_space q r Iunit hDhalfSub fmodel hfmodel
    have hmodelOrig : mixedLpNorm q r Iunit Dunit fmodel =
        mixedLpNorm q r Iunit Dunit f :=
      (mixedLpNorm_congr_ae q r Iunit Dunit hfModelEqUnit).symm
    calc
      SourceHalf = mixedLpNorm q r Ihalf Dhalf fmodel := hmodelHalf.symm
      _ ≤ mixedLpNorm q r Iunit Dunit fmodel := hmodelMono
      _ = mixedLpNorm q r Iunit Dunit f := hmodelOrig
      _ < ∞ := hsource
  have hsourceHalfLeOriginal : SourceHalf ≤
      mixedLpNorm q r Iunit Dunit f := by
    have hmodelHalf : mixedLpNorm q r Ihalf Dhalf fmodel = SourceHalf := by
      dsimp [SourceHalf]
      exact (mixedLpNorm_congr_ae q r Ihalf Dhalf hfModelEq).symm
    have hmodelMono : mixedLpNorm q r Ihalf Dhalf fmodel ≤
        mixedLpNorm q r Iunit Dunit fmodel := by
      calc
        mixedLpNorm q r Ihalf Dhalf fmodel ≤
            mixedLpNorm q r Iunit Dhalf fmodel :=
          mixedLpNorm_mono_time q r hIhalfSub Dhalf fmodel
        _ ≤ mixedLpNorm q r Iunit Dunit fmodel :=
          mixedLpNorm_mono_space q r Iunit hDhalfSub fmodel hfmodel
    have hmodelOrig : mixedLpNorm q r Iunit Dunit fmodel =
        mixedLpNorm q r Iunit Dunit f :=
      (mixedLpNorm_congr_ae q r Iunit Dunit hfModelEqUnit).symm
    calc
      SourceHalf = mixedLpNorm q r Ihalf Dhalf fmodel := hmodelHalf.symm
      _ ≤ mixedLpNorm q r Iunit Dunit fmodel := hmodelMono
      _ = _ := hmodelOrig
  have hfPull : (fun z => f (P z)) =ᵐ[volume.restrict
      (Iunit ×ˢ DunitRescaled)] (fun z => fmodel (P z)) := by
    have hpull := spacetimeAffine_ae_pull 0 0 Rscale s hRscale O
      (Ihalf ×ˢ Dhalf) hfModelEq
    rw [hpreDomain] at hpull
    exact hpull
  have hImeas : MeasurableSet Ihalf := hIhalfMeas
  have hsourceModel : mixedLpNorm q r Ihalf Dhalf fmodel = SourceHalf := by
    dsimp [SourceHalf]
    exact (mixedLpNorm_congr_ae q r Ihalf Dhalf hfModelEq).symm
  have hsourceFormula := mixedLpNorm_rescaled_forcing_rpow q r Ihalf Dhalf
    hImeas hDhalfMeas fmodel hfmodel 0 0 Rscale s 1 hRscale
      (by norm_num) O
  have hsourceScale : SourceUnit = ENNReal.ofReal Csource * SourceHalf := by
    calc
      SourceUnit = mixedLpNorm q r Iunit DunitRescaled
          (fun z => (Rscale ^ (2 * s) / 1) * fmodel (P z)) := by
        dsimp [SourceUnit]
        apply mixedLpNorm_congr_ae
        filter_upwards [hfPull] with z hz
        simp [funit, hz]
      _ = mixedLpNorm q r (Tmap ⁻¹' Ihalf) (Smap ⁻¹' Dhalf)
          (fun z => (Rscale ^ (2 * s) / 1) * fmodel
            (timeAffine 0 Rscale s hRscale z.1,
              spatialAffine 0 Rscale hRscale O z.2)) := by
        rw [← hIpre, ← hDpre]
        simp only [hPapply, Tmap, Smap]
      _ = ENNReal.ofReal Csource * mixedLpNorm q r Ihalf Dhalf fmodel := by
        have hcoef : ENNReal.ofReal (Rscale ^ (2 * s) / 1) *
            (ENNReal.ofReal (Rscale ^ (-(2 * s) * invExponent q)) *
              ENNReal.ofReal (Rscale ^ (-(d : ℝ) * invExponent r))) =
            ENNReal.ofReal Csource := by
          rw [div_one, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
        have hformula := hsourceFormula
        rw [hcoef] at hformula
        exact hformula
      _ = _ := by rw [hsourceModel]
  have hsourceUnitFinite : SourceUnit < ∞ := by
    rw [hsourceScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsourceHalf
  exact ⟨hsourceUnitFinite, hsourceScale, hsourceHalfLeOriginal⟩

private theorem finiteLpOriginalL2_original_mass_finite {d : ℕ}
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (u : SpaceTime d → ℝ) :
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Dunit := Ω ∩ Bunit
    AEStronglyMeasurable u (volume.restrict (Iunit ×ˢ univ)) →
    u =ᵐ[volume.restrict (Iunit ×ˢ (Bunit \ Ω))] 0 →
    mixedLpNorm ∞ 2 Iunit Dunit u < ∞ →
    eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) < ∞ := by
  intro Iunit Bunit Dunit humeasData hzero hdomain
  have hL2fullMixed : mixedLpNorm ∞ 2 Iunit Bunit u < ∞ := by
    let cutoff : SpaceTime d → ℝ := fun z =>
      Bunit.indicator (fun x => u (z.1, x)) z.2
    have hcutNorm : mixedLpNorm ∞ 2 Iunit univ cutoff =
        mixedLpNorm ∞ 2 Iunit Bunit u := by
      unfold mixedLpNorm
      simp only [Measure.restrict_univ]
      apply eLpNorm_congr_ae
      filter_upwards [] with t
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict
        Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    have hsharp := mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior
      Iunit Ω hΩ.measurableSet 1 0 u hzero
    calc
      mixedLpNorm ∞ 2 Iunit Bunit u = mixedLpNorm ∞ 2 Iunit univ cutoff :=
        hcutNorm.symm
      _ = mixedLpNorm ∞ 2 Iunit Dunit u := by
        simpa only [cutoff, Bunit, Dunit] using hsharp
      _ < ∞ := hdomain
  have humeasB : AEStronglyMeasurable u
      (volume.restrict (Iunit ×ˢ Bunit)) :=
    humeasData.mono_measure
      (Measure.restrict_mono (Set.prod_mono (Subset.rfl : Iunit ⊆ Iunit)
        (Set.subset_univ Bunit)) le_rfl)
  have hBfinite : volume Bunit < ∞ := measure_ball_lt_top
  have hL2Mem : MemLp u 2 (volume.restrict (Iunit ×ˢ Bunit)) :=
    memLp_two_of_finite_mixedLpNorm (⊤ : ℝ≥0∞) 2 le_top le_rfl
      Iunit measure_Ioo_lt_top Bunit hBfinite u humeasB hL2fullMixed
  have hL2finite : eLpNorm u 2
      (volume.restrict (Iunit ×ˢ Bunit)) < ∞ := hL2Mem.eLpNorm_lt_top
  exact hL2finite

private theorem finiteLpOriginalL2_rescale_mass {d : ℕ} {s : ℝ}
    (hRscale : 0 < (1 / 2 : ℝ)) (u umodel : SpaceTime d → ℝ) (humodel : Measurable umodel) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    let uunit := fun z => 1⁻¹ * u (P z)
    let Cspace := Rscale ^ (-(d : ℝ) / 2)
    let Nhalf := mixedLpNorm ∞ 2 Ihalf Bhalf u
    let Nunit := mixedLpNorm ∞ 2 Iunit Bunit uunit
    u =ᵐ[volume.restrict (Ihalf ×ˢ univ)] umodel →
    (uunit =ᵐ[volume.restrict (Iunit ×ˢ univ)] (fun z => umodel (P z))) ∧
    mixedLpNorm ∞ 2 Ihalf Bhalf umodel = Nhalf ∧
    Nunit = ENNReal.ofReal Cspace * Nhalf := by
  intro Rscale Iunit Bunit Ihalf Bhalf O P uunit Cspace Nhalf Nunit huModelHalf
  let Tmap := timeAffine 0 Rscale s hRscale
  let Smap := spatialAffine 0 Rscale hRscale O
  obtain ⟨hpreProd, hIpre, hBpre⟩ := finiteLpOriginalL2_rescale_carriers (d := d) s hRscale
  change Tmap ⁻¹' Ihalf = Iunit at hIpre
  change Smap ⁻¹' Bhalf = Bunit at hBpre
  have hpreAll : P ⁻¹' (Ihalf ×ˢ (Set.univ : Set (Space d))) = Iunit ×ˢ univ := by
    rw [hpreProd, hIpre]
    simp
  have hIhalfMeas : MeasurableSet Ihalf := measurableSet_Ioo
  have hBhalfMeas : MeasurableSet Bhalf := measurableSet_ball
  have hPapply (z : SpaceTime d) : P z = (Tmap z.1, Smap z.2) := rfl
  have hNhalfModel :
      mixedLpNorm ∞ 2 Ihalf Bhalf umodel = Nhalf := by
    dsimp [Nhalf]
    exact (mixedLpNorm_congr_ae ∞ 2 Ihalf Bhalf
      (ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (Subset.rfl : Ihalf ⊆ Ihalf) (Set.subset_univ _))
        huModelHalf)).symm
  have huPullAll : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Set.univ : Set (Space d)))] (fun z => umodel (P z)) := by
    have hpull := spacetimeAffine_ae_pull 0 0 Rscale s hRscale O
      (Ihalf ×ˢ (Set.univ : Set (Space d))) huModelHalf
    rw [hpreAll] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  have hUunit : mixedLpNorm ∞ 2 Iunit Bunit uunit =
      mixedLpNorm ∞ 2 Iunit Bunit (fun z => umodel (P z)) := by
    apply mixedLpNorm_congr_ae ∞ 2 Iunit Bunit
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : Iunit ⊆ Iunit) (Set.subset_univ Bunit)) huPullAll
  have hNhalfModelAffine := mixedLpNorm_affine ∞ 2 Ihalf Bhalf
    hIhalfMeas hBhalfMeas umodel humodel 0 0 Rscale s hRscale O
  have hNunitScale : Nunit = ENNReal.ofReal Cspace * Nhalf := by
    calc
      Nunit = mixedLpNorm ∞ 2 Iunit Bunit (fun z => umodel (P z)) := by
        dsimp [Nunit]
        exact hUunit
      _ = (ENNReal.ofReal ((Rscale ^ (2 * s))⁻¹) ^ invExponent (⊤ : ℝ≥0∞) *
          ENNReal.ofReal ((Rscale ^ d)⁻¹) ^ invExponent (2 : ℝ≥0∞)) *
            mixedLpNorm ∞ 2 Ihalf Bhalf umodel := by
        simp only [hPapply]
        have hformula := hNhalfModelAffine
        change mixedLpNorm ∞ 2 (Tmap ⁻¹' Ihalf) (Smap ⁻¹' Bhalf)
          (fun z => umodel (Tmap z.1, Smap z.2)) = _ at hformula
        rw [hIpre, hBpre] at hformula
        exact hformula
      _ = ENNReal.ofReal Cspace * Nhalf := by
        rw [invExponent_top, ENNReal.rpow_zero, one_mul,
          spatialNormFactor_eq_rpow (2 : ℝ≥0∞) Rscale hRscale,
          invExponent_two]
        have hspaceExponent : -(d : ℝ) * (1 / 2 : ℝ) = -(d : ℝ) / 2 := by ring
        rw [hspaceExponent, hNhalfModel]
  exact ⟨huPullAll, hNhalfModel, hNunitScale⟩

private theorem finiteLpOriginalL2_rescale_tail {d : ℕ} (hd : 0 < d) {s Cacc Cann : ℝ}
    (hs0 : 0 < s) (hRscale : 0 < (1 / 2 : ℝ)) (hCacc : 0 < Cacc) (hCann : 0 < Cann)
    (q r p : ℝ≥0∞) (hp : 2 ≤ p) (Ω : Set (Space d)) (u umodel f : SpaceTime d → ℝ)
    (humodel : Measurable umodel) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Ihalf := backwardInterval s 0 Rscale
    let Bhalf := Metric.ball (0 : Space d) Rscale
    let Dunit := Ω ∩ Bunit
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    let uunit := fun z => 1⁻¹ * u (P z)
    let OriginalData := eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) +
      tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u + mixedLpNorm q r Iunit Dunit f
    let Ctail := Rscale ^ (-s)
    let Nhalf := mixedLpNorm ∞ 2 Ihalf Bhalf u
    let TailUnit := tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 uunit
    Ihalf ⊆ Iunit →
    u =ᵐ[volume.restrict (Iunit ×ˢ univ)] umodel →
    (uunit =ᵐ[volume.restrict (Iunit ×ˢ univ)] fun z => umodel (P z)) →
    (tailTimeNorm p Ihalf s (1 / 4 : ℝ) 0 umodel ≤
      ENNReal.ofReal Cann * Nhalf + tailTimeNorm p Ihalf s (1 / 2 : ℝ) 0 umodel) →
    Nhalf ≤ ENNReal.ofReal Cacc * OriginalData →
    TailUnit ≤ ENNReal.ofReal (Ctail * (Cann * Cacc + 1)) * OriginalData := by
  intro Rscale Iunit Bunit Ihalf Bhalf Dunit O P uunit OriginalData
    Ctail Nhalf TailUnit hIhalfSub huModelEq huPullAll hhalfTailModel hNhalfBound
  let Tmap := timeAffine 0 Rscale s hRscale
  let Smap := spatialAffine 0 Rscale hRscale O
  obtain ⟨_, hIpre, _⟩ := finiteLpOriginalL2_rescale_carriers (d := d) s hRscale
  change Tmap ⁻¹' Ihalf = Iunit at hIpre
  have hIhalfMeas : MeasurableSet Ihalf := measurableSet_Ioo
  have hPapply (z : SpaceTime d) : P z = (Tmap z.1, Smap z.2) := rfl
  have hCtail : 0 < Ctail := Real.rpow_pos_of_pos hRscale _
  have htailHalfModel : tailTimeNorm p Ihalf s (1 / 2 : ℝ) 0 umodel ≤
      tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u := by
    have htailModelEq : tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 umodel =
        tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u := by
      unfold tailTimeNorm
      apply eLpNorm_congr_ae
      filter_upwards [ae_slices_of_ae_spacetime_restrict huModelEq] with t ht
      have ht' : (fun x => u (t, x)) =ᵐ[volume]
          (fun x => umodel (t, x)) := by
        simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
      exact (tail_congr_ae s (1 / 2 : ℝ) 0 t ht').symm
    calc
      tailTimeNorm p Ihalf s (1 / 2 : ℝ) 0 umodel ≤
          tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 umodel := by
        unfold tailTimeNorm
        exact eLpNorm_mono_measure _
          (Measure.restrict_mono hIhalfSub le_rfl)
      _ = _ := htailModelEq
  have hquarterTailBound :
      tailTimeNorm p Ihalf s (1 / 4 : ℝ) 0 umodel ≤
        ENNReal.ofReal Cann * Nhalf +
          tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u := by
    exact hhalfTailModel.trans (add_le_add le_rfl htailHalfModel)
  have hIhalfTimePre : Tmap ⁻¹' Ihalf = Iunit := hIpre
  have hquarterTailFormula := tail_time_eLpNorm_spatialAffine
    hd s hs0 p Ihalf hIhalfMeas umodel humodel 0 0 Rscale hRscale O
    (0 : Space d) (1 / 2 : ℝ) (by norm_num)
  have htailUnitModel : tailTimeNorm p Iunit s (1 / 2 : ℝ) 0
      (fun z => umodel (P z)) =
      ENNReal.ofReal (Rscale ^ (-(2 * s) * invExponent p)) *
        tailTimeNorm p Ihalf s (1 / 4 : ℝ) 0 umodel := by
    unfold tailTimeNorm
    rw [← hIhalfTimePre]
    simp only [hPapply]
    rw [
      show Rscale * (1 / 2 : ℝ) = (1 / 4 : ℝ) by norm_num [Rscale],
      show Smap 0 = (0 : Space d) by
        simp [Smap, spatialAffine_apply, O]] at hquarterTailFormula
    simpa only [Tmap, Smap] using hquarterTailFormula
  have htailUnitModelEq : TailUnit =
      tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 (fun z => umodel (P z)) := by
    dsimp [TailUnit]
    unfold tailTimeNorm
    apply eLpNorm_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict huPullAll] with t ht
    have ht' : (fun x => uunit (t, x)) =ᵐ[volume]
        (fun x => umodel (P (t, x))) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact tail_congr_ae s (1 / 2 : ℝ) 0 t ht'
  have hinvP : invExponent p ≤ (1 / 2 : ℝ) := by
    have hinv : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
    have hinvReal := ENNReal.toReal_mono (by norm_num) hinv
    simpa [invExponent] using hinvReal
  have htailFactor : Rscale ^ (-(2 * s) * invExponent p) ≤ Ctail := by
    apply Real.rpow_le_rpow_of_exponent_ge
      (by norm_num [Rscale] : 0 < Rscale)
      (by norm_num [Rscale] : Rscale ≤ 1)
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * s)
      (sub_nonneg.mpr hinvP)]
  have htailUnitBound : TailUnit ≤
      ENNReal.ofReal (Ctail * (Cann * Cacc + 1)) * OriginalData := by
    rw [htailUnitModelEq, htailUnitModel]
    have hquarter := hquarterTailBound
    have hquarterScale :
        ENNReal.ofReal (Rscale ^ (-(2 * s) * invExponent p)) *
          tailTimeNorm p Ihalf s (1 / 4 : ℝ) 0 umodel ≤
        ENNReal.ofReal Ctail *
          (ENNReal.ofReal Cann * Nhalf +
            tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u) := by
      calc
        _ ≤ ENNReal.ofReal (Rscale ^ (-(2 * s) * invExponent p)) *
            (ENNReal.ofReal Cann * Nhalf +
              tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal htailFactor) (by positivity)
    have hNhalfToData : ENNReal.ofReal Cann * Nhalf ≤
        ENNReal.ofReal (Cann * Cacc) * OriginalData := by
      calc
        _ ≤ ENNReal.ofReal Cann * (ENNReal.ofReal Cacc * OriginalData) :=
          mul_le_mul_of_nonneg_left hNhalfBound bot_le
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have htailLeData : tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u ≤ OriginalData := by
      dsimp [OriginalData]
      calc
        _ ≤ eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) +
            tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u :=
          le_add_of_nonneg_left bot_le
        _ ≤ _ := le_add_of_nonneg_right bot_le
    calc
      _ ≤ ENNReal.ofReal Ctail *
          (ENNReal.ofReal Cann * Nhalf +
            tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u) := hquarterScale
      _ ≤ ENNReal.ofReal Ctail *
          (ENNReal.ofReal (Cann * Cacc) * OriginalData + OriginalData) :=
        mul_le_mul_of_nonneg_left (add_le_add hNhalfToData htailLeData) bot_le
      _ = ENNReal.ofReal (Ctail * (Cann * Cacc + 1)) * OriginalData := by
        rw [ENNReal.ofReal_mul hCtail.le,
          ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_one]
        simp only [mul_add, add_mul, mul_assoc, one_mul]
  exact htailUnitBound

private theorem finiteLpOriginalL2_budget {Cspace Ctail Cacc Csource Cann : ℝ}
    (hCspace : 0 < Cspace) (hCtail : 0 < Ctail) (hCacc : 0 < Cacc)
    (hCsource : 0 < Csource) (hCann : 0 < Cann)
    {Nunit Nhalf SourceUnit SourceHalf TailUnit OriginalData : ℝ≥0∞}
    (hNunitScale : Nunit = ENNReal.ofReal Cspace * Nhalf)
    (hNhalfBound : Nhalf ≤ ENNReal.ofReal Cacc * OriginalData)
    (hsourceScale : SourceUnit = ENNReal.ofReal Csource * SourceHalf)
    (hsourceHalfLeOriginal : SourceHalf ≤ OriginalData)
    (htailUnitBound : TailUnit ≤ ENNReal.ofReal (Ctail * (Cann * Cacc + 1)) * OriginalData)
    (hOriginalDataFinite : OriginalData < ∞) :
    let Cinner := Cspace * Cacc + Ctail * (Cann * Cacc + 1) + Csource
    TailUnit < ∞ ∧ Nunit + TailUnit + SourceUnit ≤ ENNReal.ofReal Cinner * OriginalData := by
  intro Cinner
  have hNunitBound : Nunit ≤ ENNReal.ofReal (Cspace * Cacc) * OriginalData := by
    calc
      _ = ENNReal.ofReal Cspace * Nhalf := hNunitScale
      _ ≤ ENNReal.ofReal Cspace * (ENNReal.ofReal Cacc * OriginalData) :=
        mul_le_mul_of_nonneg_left hNhalfBound bot_le
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hsourceUnitBound : SourceUnit ≤ ENNReal.ofReal Csource * OriginalData := by
    rw [hsourceScale]
    exact mul_le_mul_of_nonneg_left
      (show SourceHalf ≤ OriginalData by
        exact hsourceHalfLeOriginal) bot_le
  have hsumBound : Nunit + TailUnit + SourceUnit ≤
      ENNReal.ofReal Cinner * OriginalData := by
    calc
      _ ≤ ENNReal.ofReal (Cspace * Cacc) * OriginalData +
          ENNReal.ofReal (Ctail * (Cann * Cacc + 1)) * OriginalData +
          ENNReal.ofReal Csource * OriginalData := by
        exact add_le_add (add_le_add hNunitBound htailUnitBound) hsourceUnitBound
      _ = ENNReal.ofReal Cinner * OriginalData := by
        rw [← add_mul, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hTailUnitFinite : TailUnit < ∞ := by
    exact lt_of_le_of_lt htailUnitBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOriginalDataFinite)
  exact ⟨hTailUnitFinite, hsumBound⟩

private theorem finiteLpOriginalL2_return_to_cylinder {d : ℕ} {s Cmix Cinner : ℝ}
    (hs0 : 0 < s) (hCmix : 0 < Cmix) (hRscale : 0 < (1 / 2 : ℝ))
    {Nunit TailUnit SourceUnit OriginalData : ℝ≥0∞}
    (hsumBound : Nunit + TailUnit + SourceUnit ≤ ENNReal.ofReal Cinner * OriginalData)
    (hOriginalDataFinite : OriginalData < ∞)
    (u : SpaceTime d → ℝ) :
    let Rscale := (1 / 2 : ℝ)
    let Iunit := Ioo (-1 : ℝ) 0
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine 0 0 Rscale s hRscale O
    let uunit := fun z => 1⁻¹ * u (P z)
    let Qsixth := centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 6 : ℝ)
    let Qthird := centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3 : ℝ)
    let C := Cmix * Cinner
    AEStronglyMeasurable uunit (volume.restrict (Iunit ×ˢ univ)) →
    eLpNorm uunit ∞ (volume.restrict Qthird) ≤
      ENNReal.ofReal Cmix * (Nunit + TailUnit + SourceUnit) →
    eLpNorm u ∞ (volume.restrict Qsixth) ≤ ENNReal.ofReal C * OriginalData := by
  intro Rscale Iunit O P uunit Qsixth Qthird C huMeas hthird
  let Tmap := timeAffine 0 Rscale s hRscale
  let Smap := spatialAffine 0 Rscale hRscale O
  have hpreProd := (finiteLpOriginalL2_rescale_carriers (d := d) s hRscale).1
  have hunitRhsFinite :
      ENNReal.ofReal Cmix * (Nunit + TailUnit + SourceUnit) < ∞ := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt hsumBound
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOriginalDataFinite))
  have hunitFinite : eLpNorm uunit ∞
      (volume.restrict Qthird) < ∞ := by
    exact lt_of_le_of_lt hthird hunitRhsFinite
  have hQthirdMeas : MeasurableSet Qthird := by
    dsimp [Qthird, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQsixthMeas : MeasurableSet Qsixth := by
    dsimp [Qsixth, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQthirdSubset : Qthird ⊆ Iunit ×ˢ univ := by
    intro z hz
    rcases z with ⟨t, x⟩
    change t ∈ backwardInterval s 0 (1 / 3 : ℝ) ∧
      x ∈ univ ∩ Metric.ball 0 (1 / 3 : ℝ) at hz
    change t ∈ Iunit ∧ x ∈ univ
    constructor
    · have hpow : (1 / 3 : ℝ) ^ (2 * s) ≤ 1 := by
        apply Real.rpow_le_one (by norm_num) (by norm_num)
        positivity
      change -1 < t ∧ t < 0
      constructor
      · have ht := hz.1.1
        simp only [zero_sub] at ht
        linarith only [ht, hpow]
      · exact hz.1.2
    · exact Set.mem_univ _
  have huunitStrong : AEStronglyMeasurable uunit
      (volume.restrict Qthird) :=
    huMeas.mono_measure
      (Measure.restrict_mono hQthirdSubset le_rfl)
  have huunitMemLp : MemLp uunit ∞ (volume.restrict Qthird) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by norm_num), eLpNorm_exponent_top huunitStrong]
    simpa only [eLpNorm_exponent_top huunitStrong] using hunitFinite
  have htimeSixth : Tmap ⁻¹' backwardInterval s 0 (1 / 6 : ℝ) =
      backwardInterval s 0 (1 / 3 : ℝ) := by
    simp only [backwardInterval, zero_sub]
    change timeAffine 0 Rscale s hRscale ⁻¹'
      Ioo (-(1 / 6 : ℝ) ^ (2 * s)) 0 = _
    rw [timeAffine_preimage_Ioo]
    have hpow : (1 / 6 : ℝ) ^ (2 * s) =
        Rscale ^ (2 * s) * (1 / 3 : ℝ) ^ (2 * s) := by
      rw [show (1 / 6 : ℝ) = Rscale * (1 / 3 : ℝ) by norm_num [Rscale],
        Real.mul_rpow hRscale.le (by norm_num)]
    have hRpow : Rscale ^ (2 * s) ≠ 0 :=
      (Real.rpow_pos_of_pos hRscale _).ne'
    have hleft : (timeAffine 0 Rscale s hRscale).symm
        (-(1 / 6 : ℝ) ^ (2 * s)) = -(1 / 3 : ℝ) ^ (2 * s) := by
      rw [timeAffine_symm_apply, hpow]
      simp only [sub_zero]
      rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hRpow, one_mul]
    have hright : (timeAffine 0 Rscale s hRscale).symm 0 = 0 := by
      simp [timeAffine_symm_apply]
    rw [hleft, hright]
  have hballSixth : Smap ⁻¹' Metric.ball (0 : Space d) (1 / 6 : ℝ) =
      Metric.ball 0 (1 / 3 : ℝ) := by
    have hball := spatialAffine_preimage_ball (0 : Space d) Rscale hRscale O
      (0 : Space d) (1 / 3 : ℝ)
    rw [show Rscale * (1 / 3 : ℝ) = (1 / 6 : ℝ) by norm_num [Rscale]] at hball
    simpa only [Smap, spatialAffine_apply, map_zero, smul_zero, add_zero] using hball
  have hpreSixth : P ⁻¹' Qsixth = Qthird := by
    change P ⁻¹' (backwardInterval s 0 (1 / 6 : ℝ) ×ˢ
      (univ ∩ Metric.ball (0 : Space d) (1 / 6 : ℝ))) =
      backwardInterval s 0 (1 / 3 : ℝ) ×ˢ
        (univ ∩ Metric.ball (0 : Space d) (1 / 3 : ℝ))
    simp only [univ_inter]
    rw [hpreProd, htimeSixth, hballSixth]
  have huPullSixth : MemLp (fun z => u (P z)) ∞
      (volume.restrict (P ⁻¹' Qsixth)) := by
    rw [hpreSixth]
    simpa [uunit] using huunitMemLp
  have hunitBound := spacetime_eLpNorm_affine_of_memLp
    0 0 Rscale s hRscale O Qsixth hQsixthMeas u ∞ huPullSixth
  have hnormAffine := hunitBound.2
  have hnormAffineP : eLpNorm (fun z => u (P z)) ∞
      (volume.restrict (P ⁻¹' Qsixth)) =
        ENNReal.ofReal ((Rscale ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent ∞ *
          eLpNorm u ∞ (volume.restrict Qsixth) := by
    simpa only [P] using hnormAffine
  have hnormUnit : eLpNorm (fun z => u (P z)) ∞
      (volume.restrict Qthird) = eLpNorm u ∞ (volume.restrict Qsixth) := by
    rw [hpreSixth] at hnormAffineP
    simpa only [invExponent_top, ENNReal.rpow_zero, one_mul] using hnormAffineP
  have hunitFunction : uunit = fun z => u (P z) := by
    funext z
    simp [uunit]
  rw [← hnormUnit, ← hunitFunction]
  calc
    eLpNorm uunit ∞ (volume.restrict Qthird) ≤
        ENNReal.ofReal Cmix * (Nunit + TailUnit + SourceUnit) := hthird
    _ ≤ ENNReal.ofReal Cmix *
        (ENNReal.ofReal Cinner * OriginalData) :=
      mul_le_mul_of_nonneg_left hsumBound bot_le
    _ = ENNReal.ofReal C * OriginalData := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private theorem finiteLpOriginalL2_project_half_mass {N energy rhs : ℝ≥0∞}
    (hbound : N + energy ≤ rhs) : N ≤ rhs := by
  have hproject : N ≤ N + energy := le_add_of_nonneg_right bot_le
  exact hproject.trans hbound

/-- Quantitative original-L² local boundedness on the actual sixth unit
cylinder. The constant is selected before `p`, the domain, kernel, solution,
and forcing. The finite-p tail remains the actual public tail norm. -/
theorem publicWeak_finiteLp_tail_unit_sixth_L2_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (-1) 0)
              (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
            u =ᵐ[volume.restrict
              (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
            mixedLpNorm q r (Ioo (-1) 0)
              (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞ →
            tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞ →
            eLpNorm u ∞ (volume.restrict
              (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 6 : ℝ))) ≤
              ENNReal.ofReal C *
                (eLpNorm u 2 (volume.restrict
                    (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) +
                  tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u +
                  mixedLpNorm q r (Ioo (-1) 0)
                    (Ω ∩ Metric.ball (0 : Space d) 1) f) := by
  obtain ⟨Cmix, hCmix, hCmixFamily⟩ :=
    publicWeak_finiteLp_tail_unit_third_mixed_bound hd hs0 hs1 hds
      q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  obtain ⟨Cacc, hCacc, hCaccFamily⟩ :=
    publicWeak_mixed_ballCutoff_caccioppoli_timeTail hd hs0 hs1
      hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  obtain ⟨Cweight, hCweight, hweight⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Variational.weightedTailNorm_le_of_memLp_two
      hd hs0
  let Bquarter : Set (Space d) := Metric.ball 0 (1 / 4 : ℝ)
  obtain ⟨Csep, hCsep, hsepFamily⟩ :=
    separated_exterior_tail_le hd s hs0 {0} Bquarter
      Bornology.isBounded_singleton Metric.isOpen_ball.measurableSet
      (1 / 4 : ℝ) (by norm_num) (by
        intro x hx y hy
        have hxzero : x = (0 : Space d) := Set.mem_singleton_iff.mp hx
        subst x
        have hy' : (1 / 4 : ℝ) ≤ dist y (0 : Space d) := le_of_not_gt hy
        have hy'' : (1 / 4 : ℝ) ≤ ‖y‖ := by
          simpa only [dist_zero_right] using hy'
        simpa only [zero_sub, norm_neg] using hy'')
  have hsepBound : ∀ (v : Space d → ℝ) (x : Space d), x = 0 →
      (∫⁻ y in (Metric.ball (0 : Space d) (1 / 4 : ℝ))ᶜ,
        ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal Csep * weightedTailNorm s v := by
    intro v x hx
    subst x
    exact hsepFamily v 0 (by simp)
  let Cann : ℝ := (1 / 4 : ℝ) ^ (2 * s) * Csep * Cweight
  let Rscale : ℝ := 1 / 2
  let Cspace : ℝ := Rscale ^ (-(d : ℝ) / 2)
  let Ctail : ℝ := Rscale ^ (-s)
  let Csource : ℝ := Rscale ^ (2 * s) *
    (Rscale ^ (-(2 * s) * invExponent q) *
      Rscale ^ (-(d : ℝ) * invExponent r))
  let Cinner : ℝ := Cspace * Cacc + Ctail * (Cann * Cacc + 1) + Csource
  let C : ℝ := Cmix * Cinner
  have hCann : 0 < Cann := by
    dsimp [Cann]
    positivity
  have hRscale : 0 < Rscale := by norm_num [Rscale]
  have hCspace : 0 < Cspace := by
    dsimp [Cspace, Rscale]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hCtail : 0 < Ctail := by
    dsimp [Ctail, Rscale]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hCsource : 0 < Csource := by
    dsimp [Csource, Rscale]
    positivity
  have hCinner : 0 < Cinner := by
    dsimp [Cinner]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ K hK u f hweak hzero hsource htail
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let Dunit : Set (Space d) := Ω ∩ Bunit
  let Ihalf : Set ℝ := backwardInterval s 0 Rscale
  let Bhalf : Set (Space d) := Metric.ball 0 Rscale
  let Dhalf : Set (Space d) := Ω ∩ Bhalf
  let Qsixth : Set (SpaceTime d) :=
    centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 6 : ℝ)
  let Qthird : Set (SpaceTime d) :=
    centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3 : ℝ)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine 0 Rscale s hRscale
  let Smap : Space d ≃ₜ Space d := spatialAffine 0 Rscale hRscale O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine 0 0 Rscale s hRscale O
  let Ωunit : Set (Space d) := Smap ⁻¹' Ω
  let DunitRescaled : Set (Space d) := Ωunit ∩ Bunit
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let funit : SpaceTime d → ℝ := fun z =>
    (Rscale ^ (2 * s) / 1) * f (P z)
  let Nhalf : ℝ≥0∞ := mixedLpNorm ∞ 2 Ihalf Bhalf u
  let SourceHalf : ℝ≥0∞ := mixedLpNorm q r Ihalf Dhalf f
  let SourceUnit : ℝ≥0∞ := mixedLpNorm q r (Ioo (-1) 0) DunitRescaled funit
  let Nunit : ℝ≥0∞ := mixedLpNorm ∞ 2 (Ioo (-1) 0) Bunit uunit
  let TailUnit : ℝ≥0∞ :=
    tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 uunit
  let OriginalData : ℝ≥0∞ :=
    eLpNorm u 2 (volume.restrict
      (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) +
      tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u +
      mixedLpNorm q r (Ioo (-1) 0) Dunit f
  obtain ⟨hIhalfSub, hDhalfSub, hDhalfOpen, hweakHalf, hzeroHalf⟩ :=
    finiteLpOriginalL2_half_restriction hs0 Ω hΩ K u f hweak hzero
  obtain ⟨hKunit, hunitWeak, hzeroUnit⟩ :=
    finiteLpOriginalL2_rescale_solution hd hs0 hRscale Ω K hK u f hweakHalf hzeroHalf
  obtain ⟨hsourceUnitFinite, hsourceScale, hsourceHalfLeOriginal⟩ :=
    finiteLpOriginalL2_rescale_forcing q r hRscale Ω hΩ f hIhalfSub hDhalfSub
      hweak.2.2.2.2.1 hsource
  have humeasData := hweak.2.2.2.1
  let umodel : SpaceTime d → ℝ := humeasData.mk u
  have humodel : Measurable umodel := humeasData.measurable_mk
  have huModelEq : u =ᵐ[volume.restrict
      (Iunit ×ˢ (Set.univ : Set (Space d)))] umodel := humeasData.ae_eq_mk
  have huModelHalf : u =ᵐ[volume.restrict
      (Ihalf ×ˢ (Set.univ : Set (Space d)))] umodel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIhalfSub (Set.subset_univ _)) huModelEq
  obtain ⟨huPullAll, hNhalfModel, hNunitScale⟩ :=
    finiteLpOriginalL2_rescale_mass hRscale u umodel humodel huModelHalf
  have hL2finite :=
    finiteLpOriginalL2_original_mass_finite Ω hΩ u humeasData hzero hweak.2.2.2.2.2.1
  have hOriginalDataFinite : OriginalData < ∞ := by
    dsimp [OriginalData]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hL2finite, htail⟩, hsource⟩
  have hweakAtOne : IsWeakSolution s K (Ioo (0 - (1 : ℝ) ^ (2 * s)) 0)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f := by
    simpa only [Real.one_rpow, zero_sub] using hweak
  have hzeroAtOne : u =ᵐ[volume.restrict
      (Ioo (0 - (1 : ℝ) ^ (2 * s)) 0 ×ˢ
        (Metric.ball (0 : Space d) 1 \ Ω))] 0 := by
    simpa only [Real.one_rpow, zero_sub] using hzero
  have hCaccAtOne := hCaccFamily p hp 0 0 1 (by norm_num) Ω hΩ K hK u f
    hweakAtOne hzeroAtOne
  have hNhalfBound : Nhalf ≤ ENNReal.ofReal Cacc * OriginalData := by
    have hbound : Nhalf +
        ENNReal.rpow (∫⁻ t in Ihalf,
          fractionalEnergy s Bhalf Bhalf (fun x => u (t, x)))
          (1 / 2 : ℝ) ≤ ENNReal.ofReal Cacc *
          ((eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) +
            tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u) +
            mixedLpNorm q r Iunit Dunit f) := by
      simpa [Nhalf, Ihalf, Bhalf, Rscale, OriginalData, Iunit, Dunit,
        Bunit, backwardInterval, Real.one_rpow, ENNReal.ofReal_one,
        one_mul, div_one] using hCaccAtOne
    exact finiteLpOriginalL2_project_half_mass hbound
  have hNhalfFinite : Nhalf < ∞ := by
    exact (lt_of_le_of_lt hNhalfBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨hL2finite, htail⟩, hsource⟩)))
  have hhalfTailModel := finiteLpOriginalL2_halfTail_time_bound s hs0
    Csep Cweight hCsep hsepBound hweight p hp umodel humodel Nhalf
    (by rw [hNhalfModel]) hNhalfFinite
  have htailUnitBound := finiteLpOriginalL2_rescale_tail hd hs0 hRscale hCacc hCann
    q r p hp Ω u umodel f humodel hIhalfSub huModelEq huPullAll hhalfTailModel hNhalfBound
  have hsourceHalfLeData : SourceHalf ≤ OriginalData :=
    hsourceHalfLeOriginal.trans (le_add_of_nonneg_left bot_le)
  have hNunitScale' : Nunit = ENNReal.ofReal Cspace * Nhalf := hNunitScale
  have hsourceScale' : SourceUnit = ENNReal.ofReal Csource * SourceHalf := hsourceScale
  obtain ⟨hTailUnitFinite, hsumBound⟩ := finiteLpOriginalL2_budget hCspace hCtail hCacc
    hCsource hCann hNunitScale' hNhalfBound hsourceScale' hsourceHalfLeData
    htailUnitBound hOriginalDataFinite
  have hthird := hCmixFamily p hp Ωunit (by
      exact (hΩ.preimage Smap.continuous))
    (rescaleKernel K s 0 0 Rscale hRscale O) hKunit uunit funit
    hunitWeak hzeroUnit hsourceUnitFinite hTailUnitFinite
  exact finiteLpOriginalL2_return_to_cylinder hs0 hCmix hRscale hsumBound
    hOriginalDataFinite u hunitWeak.2.2.2.1 hthird

end MathLeanDirichletHeatKernelBounds.Internal.Interior
