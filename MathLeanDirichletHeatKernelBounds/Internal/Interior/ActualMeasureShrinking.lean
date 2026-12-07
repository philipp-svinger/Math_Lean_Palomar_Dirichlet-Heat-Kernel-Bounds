/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeMixedMassBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual spacetime low-set estimate obtained from the mixed truncation
mass and the two assumed spatial distribution bounds. The proof works with a
measurable representative only to justify the level-set/Fubini steps, and
transfers all set measures back to the original public representative. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

private theorem shrinking_level_models
    {d : ℕ} {s a b R M : ℝ} (x₀ : Space d) (hR : 0 < R)
    (K : Kernel d) (u : SpaceTime d → ℝ) :
    let I := Ioo a b
    let B := Metric.ball x₀ R
    let μt := (volume : Measure ℝ).restrict I
    let μx := (volume : Measure (Space d)).restrict B
    let D := Metric.ball x₀ (2 * R)
    IsWeakSolution s K I D u 0 →
    ∃ uModel : SpaceTime d → ℝ,
      Measurable uModel ∧ u =ᵐ[μt.prod μx] uModel ∧
      (∀ᵐ t ∂μt, Integrable (fun x => positivePart (M - u (t, x))) μx) ∧
      (∀ᵐ t ∂μt, Integrable (fun x => positivePart (u (t, x) - M)) μx) := by
  intro I B μt μx D hu
  have hIfinite : (volume : Measure ℝ) I < ∞ := by
    simpa only [I] using (measure_Ioo_lt_top : (volume : Measure ℝ) (Ioo a b) < ∞)
  have hBfinite : (volume : Measure (Space d)) B < ∞ := by
    simpa only [B] using (measure_ball_lt_top : (volume : Measure (Space d)) (Metric.ball x₀ R) < ∞)
  have hDfinite : (volume : Measure (Space d)) D < ∞ := by
    simpa only [D] using
      (measure_ball_lt_top : (volume : Measure (Space d)) (Metric.ball x₀ (2 * R)) < ∞)
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfinite.ne
  have hμtTop : μt Set.univ < ∞ := by
    simpa only [μt, Measure.restrict_apply_univ] using hIfinite
  have hμxTop : μx Set.univ < ∞ := by
    simpa only [μx, Measure.restrict_apply_univ] using hBfinite
  have hUnivProd : (Set.univ : Set (SpaceTime d)) = Set.univ ×ˢ Set.univ := by
    ext z
    simp
  have hProductTop : (μt.prod μx) Set.univ < ∞ := by
    rw [hUnivProd, Measure.prod_prod]
    exact ENNReal.mul_lt_top hμtTop hμxTop
  let : IsFiniteMeasure (μt.prod μx) :=
    ⟨hProductTop⟩
  have hBallSub : B ⊆ D := by
    apply Metric.ball_subset_ball
    linarith
  let hum : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    simpa only [I] using hu.2.2.2.1
  have hUParentMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    exact hum.mono_measure
      (Measure.restrict_mono
        (Set.prod_mono (Set.Subset.refl I) (Set.subset_univ D)) le_rfl)
  have hMixParent : mixedLpNorm (∞ : ℝ≥0∞) 2 I D u < ∞ := by
    simpa only [I, D] using hu.2.2.2.2.2.1
  have hMemParent : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm (∞ : ℝ≥0∞) 2 le_top le_rfl I hIfinite D hDfinite
      u hUParentMeas hMixParent
  have hMemLocal : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) :=
    hMemParent.mono_measure
      (Measure.restrict_mono
        (Set.prod_mono (Set.Subset.refl I) hBallSub) le_rfl)
  have hProductEq :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ B) = μt.prod μx := by
    simpa only [μt, μx] using spacetime_restrict_eq_prod I B
  have hMemProduct : MemLp u 2 (μt.prod μx) := by
    rw [← hProductEq]
    exact hMemLocal
  have hMemOne : MemLp u 1 (μt.prod μx) :=
    hMemProduct.mono_exponent (by norm_num)
  have hUInt : Integrable u (μt.prod μx) := memLp_one_iff_integrable.mp hMemOne
  let uModel : SpaceTime d → ℝ := hum.mk u
  have huModel : Measurable uModel := hum.measurable_mk
  have huProduct : AEStronglyMeasurable u (μt.prod μx) := by
    rw [← hProductEq]
    exact hum.mono_measure
      (Measure.restrict_mono
        (Set.prod_mono (Set.Subset.refl I) (Set.subset_univ B)) le_rfl)
  have huModelEq : u =ᵐ[μt.prod μx] uModel := by
    rw [← hProductEq]
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Set.Subset.refl I) (Set.subset_univ B)) hum.ae_eq_mk
  have huSlices := Measure.ae_ae_of_ae_prod huModelEq
  have hLowAEMeas : AEStronglyMeasurable (fun z => positivePart (M - u z))
      (μt.prod μx) := by
    change AEStronglyMeasurable (fun z => max (M - u z) 0) (μt.prod μx)
    exact ((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable
      huProduct
  have hHighAEMeas : AEStronglyMeasurable (fun z => positivePart (u z - M))
      (μt.prod μx) := by
    change AEStronglyMeasurable (fun z => max (u z - M) 0) (μt.prod μx)
    exact ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      huProduct
  have hMajorInt : Integrable (fun z : SpaceTime d => |M| + |u z|) (μt.prod μx) :=
    (integrable_const |M|).add hUInt.norm
  have hLowInt : Integrable (fun z => positivePart (M - u z)) (μt.prod μx) := by
    apply hMajorInt.mono' hLowAEMeas
    filter_upwards with z
    change |max (M - u z) 0| ≤ |M| + |u z|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have hMabs := le_abs_self M
      have huabs := le_abs_self (-u z)
      rw [abs_neg] at huabs
      linarith
    · positivity
  have hHighInt : Integrable (fun z => positivePart (u z - M)) (μt.prod μx) := by
    apply hMajorInt.mono' hHighAEMeas
    filter_upwards with z
    change |max (u z - M) 0| ≤ |M| + |u z|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have hMabs := le_abs_self (-M)
      rw [abs_neg] at hMabs
      have huabs := le_abs_self (u z)
      linarith
    · positivity
  have hLowSlicesInt := hLowInt.prod_right_ae
  have hHighSlicesInt := hHighInt.prod_right_ae
  exact ⟨uModel, huModel, huModelEq, hLowSlicesInt, hHighSlicesInt⟩

private theorem shrinking_level_volumes {d : ℕ} {a b R M H alpha : ℝ}
    (x₀ : Space d) (u uModel : SpaceTime d → ℝ) (huModel : Measurable uModel) :
    let I := Ioo a b
    let B := Metric.ball x₀ R
    let μt := (volume : Measure ℝ).restrict I
    let μx := (volume : Measure (Space d)).restrict B
    let lowSet := {z | u z ≤ M / 2} ∩ (I ×ˢ B)
    let F := fun t => μx {x : Space d | uModel (t, x) ≤ M / 2}
    u =ᵐ[μt.prod μx] uModel →
    (∀ᵐ t ∂μt, alpha * (volume : Measure (Space d)).real B ≤
      (volume : Measure (Space d)).real (B ∩ {x | H ≤ u (t, x)})) →
    Integrable (fun t => (F t).toReal) μt ∧
    (volume : Measure (SpaceTime d)).real lowSet = (∫ t, (F t).toReal ∂μt) ∧
    (∀ᵐ t ∂μt, alpha * μx.real Set.univ ≤ μx.real {x : Space d | H ≤ uModel (t, x)}) := by
  intro I B μt μx lowSet F huModelEq hHigh
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hμxTop : μx Set.univ < ∞ := measure_lt_top _ _
  have huSlices := Measure.ae_ae_of_ae_prod huModelEq
  have hProductEq := spacetime_restrict_eq_prod I B
  let lowModelSet : Set (SpaceTime d) := {z | uModel z ≤ M / 2}
  have hLowModelMeas : MeasurableSet lowModelSet := by
    exact measurableSet_le huModel measurable_const
  have hFMeas : Measurable F := by
    exact measurable_measure_prodMk_left hLowModelMeas
  have hFBound (t : ℝ) : F t ≤ μx Set.univ :=
    measure_mono (Set.subset_univ _)
  have hFFinite (t : ℝ) : F t < ∞ := (hFBound t).trans_lt hμxTop
  have hFRealInt : Integrable (fun t => (F t).toReal) μt := by
    apply (integrable_const (μx Set.univ).toReal).mono'
      (hFMeas.ennreal_toReal.aestronglyMeasurable)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hμxTop.ne (hFBound t)
  have hProdApply :
      (μt.prod μx) lowModelSet = ∫⁻ t, F t ∂μt := by
    rw [Measure.prod_apply hLowModelMeas]
    rfl
  have hLowModelReal :
      (μt.prod μx).real lowModelSet = ∫ t, (F t).toReal ∂μt := by
    calc
      (μt.prod μx).real lowModelSet = ((μt.prod μx) lowModelSet).toReal := rfl
      _ = (∫⁻ t, F t ∂μt).toReal := by rw [hProdApply]
      _ = ∫ t, (F t).toReal ∂μt :=
        (integral_toReal hFMeas.aemeasurable (Filter.Eventually.of_forall hFFinite)).symm
  have hBallMeas : MeasurableSet B := by
    simpa only [B] using (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball x₀ R))
  have hCylinderMeas : MeasurableSet (I ×ˢ B) := by
    exact measurableSet_Ioo.prod hBallMeas
  have hLowActualSetEq :
      ({z | u z ≤ M / 2} : Set (SpaceTime d)) =ᵐ[μt.prod μx] lowModelSet := by
    filter_upwards [huModelEq] with z hz
    simp [lowModelSet, hz]
  have hLowVolumeEq :
      (volume : Measure (SpaceTime d)) lowSet = (μt.prod μx) lowModelSet := by
    calc
      (volume : Measure (SpaceTime d)) lowSet =
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) {z | u z ≤ M / 2} := by
        dsimp [lowSet]
        exact (Measure.restrict_apply₀' hCylinderMeas.nullMeasurableSet).symm
      _ = (μt.prod μx) {z | u z ≤ M / 2} := by rw [hProductEq]
      _ = (μt.prod μx) lowModelSet := measure_congr hLowActualSetEq
  have hLowVolumeReal :
      (volume : Measure (SpaceTime d)).real lowSet = ∫ t, (F t).toReal ∂μt := by
    calc
      (volume : Measure (SpaceTime d)).real lowSet =
          ((volume : Measure (SpaceTime d)) lowSet).toReal := rfl
      _ = ((μt.prod μx) lowModelSet).toReal := congrArg ENNReal.toReal hLowVolumeEq
      _ = ∫ t, (F t).toReal ∂μt := hLowModelReal
  have hBallReal : μx.real Set.univ =
      (volume : Measure (Space d)).real B := by
    simp [Measure.real_def, μx]
  have hHighTransfer : ∀ᵐ t ∂μt,
      alpha * μx.real Set.univ ≤
        μx.real {x : Space d | H ≤ uModel (t, x)} := by
    filter_upwards [hHigh, huSlices] with t hhigh hslice
    have hsets :
        μx {x : Space d | H ≤ u (t, x)} =
          μx {x : Space d | H ≤ uModel (t, x)} := by
      apply measure_congr
      filter_upwards [hslice] with x hx
      simp [hx]
    have hhighRealEq :
        (volume : Measure (Space d)).real
            (B ∩ {x : Space d | H ≤ u (t, x)}) =
          μx.real {x : Space d | H ≤ u (t, x)} := by
      simp only [Measure.real_def, μx, Measure.restrict_apply' hBallMeas, Set.inter_comm]
    calc
      alpha * μx.real Set.univ =
          alpha * (volume : Measure (Space d)).real B := by rw [hBallReal]
      _ ≤ (volume : Measure (Space d)).real
            (B ∩ {x : Space d | H ≤ u (t, x)}) := hhigh
      _ = μx.real {x : Space d | H ≤ u (t, x)} := hhighRealEq
      _ = μx.real {x : Space d | H ≤ uModel (t, x)} := by
        rw [Measure.real_def, Measure.real_def, hsets]
  exact ⟨hFRealInt, hLowVolumeReal, hHighTransfer⟩

private theorem shrinking_mixed_point {d : ℕ} {a b R M H alpha coefficient : ℝ}
    (x₀ : Space d) (u uModel : SpaceTime d → ℝ) (huModel : Measurable uModel)
    (hMhalf : M ≤ H / 2) (hH : 0 < H) (hAlpha : 0 < alpha)
    (hCoefficient : 0 ≤ coefficient) :
    let I := Ioo a b
    let B := Metric.ball x₀ R
    let μt := (volume : Measure ℝ).restrict I
    let μx := (volume : Measure (Space d)).restrict B
    let lower := fun t => ∫ x, positivePart (M - u (t, x)) ∂μx
    let upper := fun t => ∫ x, positivePart (u (t, x) - M) ∂μx
    let F := fun t => μx {x : Space d | uModel (t, x) ≤ M / 2}
    let G := coefficient * (alpha * M * H * (volume : Measure (Space d)).real B / 4)
    u =ᵐ[μt.prod μx] uModel →
    (∀ᵐ t ∂μt, alpha * μx.real Set.univ ≤ μx.real {x : Space d | H ≤ uModel (t, x)}) →
    (∀ᵐ t ∂μt, Integrable (fun x => positivePart (M - u (t, x))) μx) →
    (∀ᵐ t ∂μt, Integrable (fun x => positivePart (u (t, x) - M)) μx) →
    ∀ᵐ t ∂μt, G * (F t).toReal ≤ coefficient * (lower t * upper t) := by
  intro I B μt μx lower upper F G huModelEq hHighTransfer hLowerSlices hUpperSlices
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huSlices := Measure.ae_ae_of_ae_prod huModelEq
  have hBallReal : μx.real Set.univ = (volume : Measure (Space d)).real B := by
    simp [Measure.real_def, μx]
  have hLowSectionMeas (t : ℝ) :
      MeasurableSet {x : Space d | uModel (t, x) ≤ M / 2} := by
    exact measurableSet_le
      (huModel.comp (Measurable.prodMk measurable_const measurable_id)) measurable_const
  have hHighSectionMeas (t : ℝ) :
      MeasurableSet {x : Space d | H ≤ uModel (t, x)} := by
    exact measurableSet_le measurable_const
      (huModel.comp (Measurable.prodMk measurable_const measurable_id))
  have hFSection (t : ℝ) :
      F t = μx {x : Space d | uModel (t, x) ≤ M / 2} := by
    rfl
  have hFRealSection (t : ℝ) :
      (F t).toReal = μx.real {x : Space d | uModel (t, x) ≤ M / 2} := by
    rw [Measure.real_def, ← hFSection]
  filter_upwards [huSlices, hHighTransfer, hLowerSlices, hUpperSlices]
    with t hslice hhigh hlowInt hupperInt
  have hLowModelInt :
      Integrable (fun x => positivePart (M - uModel (t, x))) μx :=
    hlowInt.congr (by
      filter_upwards [hslice] with x hx
      simp [hx])
  have hUpperModelInt :
      Integrable (fun x => positivePart (uModel (t, x) - M)) μx :=
    hupperInt.congr (by
      filter_upwards [hslice] with x hx
      simp [hx])
  have hLowModelBound :
      (M / 2) * (F t).toReal ≤
        ∫ x, positivePart (M - uModel (t, x)) ∂μx := by
    have hsetMeas := hLowSectionMeas t
    have hIndicatorInt := (integrable_const (μ := μx) (M / 2 : ℝ)).indicator hsetMeas
    have hpointwise (x : Space d) :
        ({x : Space d | uModel (t, x) ≤ M / 2}).indicator
            (fun _ => (M / 2 : ℝ)) x ≤ positivePart (M - uModel (t, x)) := by
      by_cases hx : uModel (t, x) ≤ M / 2
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, positivePart]
        have hgap : M / 2 ≤ M - uModel (t, x) := by linarith
        exact hgap.trans (le_max_left _ _)
      · simp [hx, positivePart]
    calc
      (M / 2) * (F t).toReal =
          ∫ x, ({x : Space d | uModel (t, x) ≤ M / 2}).indicator
            (fun _ => (M / 2 : ℝ)) x ∂μx := by
        rw [integral_indicator_const (M / 2) hsetMeas, smul_eq_mul,
          hFRealSection t]
        ring
      _ ≤ ∫ x, positivePart (M - uModel (t, x)) ∂μx :=
        integral_mono_ae hIndicatorInt hLowModelInt (ae_of_all _ hpointwise)
  have hHighModelBound :
      (H / 2) * μx.real {x : Space d | H ≤ uModel (t, x)} ≤
        ∫ x, positivePart (uModel (t, x) - M) ∂μx := by
    have hsetMeas := hHighSectionMeas t
    have hIndicatorInt := (integrable_const (μ := μx) (H / 2 : ℝ)).indicator hsetMeas
    have hpointwise (x : Space d) :
        ({x : Space d | H ≤ uModel (t, x)}).indicator
            (fun _ => (H / 2 : ℝ)) x ≤ positivePart (uModel (t, x) - M) := by
      by_cases hx : H ≤ uModel (t, x)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ite_true, positivePart]
        have hgap : H / 2 ≤ uModel (t, x) - M := by linarith
        exact hgap.trans (le_max_left _ _)
      · simp [hx, positivePart]
    calc
      (H / 2) * μx.real {x : Space d | H ≤ uModel (t, x)} =
          ∫ x, ({x : Space d | H ≤ uModel (t, x)}).indicator
            (fun _ => (H / 2 : ℝ)) x ∂μx := by
        rw [integral_indicator_const (H / 2) hsetMeas, smul_eq_mul]
        ring
      _ ≤ ∫ x, positivePart (uModel (t, x) - M) ∂μx :=
        integral_mono_ae hIndicatorInt hUpperModelInt (ae_of_all _ hpointwise)
  have hLowEq : lower t =
      ∫ x, positivePart (M - uModel (t, x)) ∂μx := by
    dsimp [lower]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    simp [hx]
  have hUpperEq : upper t =
      ∫ x, positivePart (uModel (t, x) - M) ∂μx := by
    dsimp [upper]
    apply integral_congr_ae
    filter_upwards [hslice] with x hx
    simp [hx]
  have hLowBound : (M / 2) * (F t).toReal ≤ lower t := by
    exact hLowModelBound.trans_eq hLowEq.symm
  have hUpperBound :
      (H / 2) * (alpha * (volume : Measure (Space d)).real B) ≤ upper t := by
    calc
      _ ≤ (H / 2) * μx.real {x : Space d | H ≤ uModel (t, x)} :=
        mul_le_mul_of_nonneg_left (by rw [← hBallReal]; exact hhigh) (by positivity)
      _ ≤ upper t := by
        exact hHighModelBound.trans_eq hUpperEq.symm
  have hLowerNonneg : 0 ≤ lower t :=
    integral_nonneg (fun x => le_max_right (M - u (t, x)) 0)
  have hSecondNonneg :
      0 ≤ (H / 2) * (alpha * (volume : Measure (Space d)).real B) := by
    positivity
  have hProductLower := mul_le_mul hLowBound hUpperBound hSecondNonneg hLowerNonneg
  have hCoeffNonneg : 0 ≤ coefficient := hCoefficient
  calc
    G * (F t).toReal = coefficient *
        ((M / 2) * (F t).toReal * ((H / 2) *
          (alpha * (volume : Measure (Space d)).real B))) := by
      dsimp [G]
      ring
    _ ≤ coefficient * (lower t * upper t) :=
      mul_le_mul_of_nonneg_left hProductLower hCoeffNonneg

/-- An actual weak solution with a positive high-set fraction and controlled
negative tail has a small spacetime low set. The mixed-mass coefficient is
kept exactly as supplied by the PDE estimate; the final constant is uniform
in the level, radii, center, time interval, kernel, and solution. -/
theorem publicWeak_negative_measure_shrinking
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (alpha sigma H : ℝ), 0 < alpha → alpha ≤ 1 →
      0 < sigma → sigma ≤ 1 / 2 → 0 < H →
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
      ∀ (a b : ℝ), a < b →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
        MemLp (fun t => (tail s R x₀ u t).toReal) 2 (volume.restrict (Ioo a b)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo a b ×ˢ Metric.ball x₀ (2 * R)), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal (sigma * H)) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          alpha * (volume : Measure (Space d)).real (Metric.ball x₀ R) ≤
            (volume : Measure (Space d)).real
              (Metric.ball x₀ R ∩ {x | H ≤ u (t, x)})) →
        (volume : Measure (SpaceTime d)).real
            ({z | u z ≤ sigma * H / 2} ∩
              (Ioo a b ×ˢ Metric.ball x₀ R)) ≤
          C * (sigma / alpha) *
            (volume : Measure (Space d)).real (Metric.ball x₀ R) *
              (R ^ (2 * s) + (b - a)) := by
  obtain ⟨C₀, hC₀, hMixedMass⟩ :=
    publicWeak_negative_mixed_mass_bound hd hs0 hs1 lambda Lambda hlambda hLambda
  let omega : ℝ :=
    (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  let C : ℝ :=
    4 * C₀ * 2 ^ ((d : ℝ) + 2 * s) / (lambda * omega)
  have hOmega : 0 < omega := by
    dsimp [omega]
    exact unit_ball_volume_real_pos hd
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hC₀)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (mul_pos hlambda hOmega)
  refine ⟨C, hC, ?_⟩
  intro alpha sigma H hAlpha hAlpha1 hSigma hSigma1 hH R x₀ hR a b hab K hK u hu hTail2 hNonneg
    hTailMinus hHigh
  let I : Set ℝ := Ioo a b
  let B : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Metric.ball x₀ (2 * R)
  let M : ℝ := sigma * H
  let μt : Measure ℝ := (volume : Measure ℝ).restrict I
  let μx : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let lowSet : Set (SpaceTime d) :=
    {z | u z ≤ M / 2} ∩ (I ×ˢ B)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hMhalf : M ≤ H / 2 := by
    dsimp [M]
    nlinarith
  obtain ⟨uModel, huModel, huModelEq, hLowerSlices, hUpperSlices⟩ :=
    shrinking_level_models (M := M) x₀ hR K u hu
  let F : ℝ → ℝ≥0∞ := fun t => μx {x : Space d | uModel (t, x) ≤ M / 2}
  obtain ⟨hFRealInt, hLowVolumeReal, hHighTransfer⟩ :=
    shrinking_level_volumes (M := M) x₀ u uModel huModel huModelEq hHigh
  let lower : ℝ → ℝ := fun t =>
    ∫ x, positivePart (M - u (t, x)) ∂μx
  let upper : ℝ → ℝ := fun t =>
    ∫ x, positivePart (u (t, x) - M) ∂μx
  have hMassData := hMixedMass R x₀ hR a b hab K hK u hu hTail2 hNonneg M hM.le hTailMinus
  have hMixedDensity : Integrable (fun t =>
      (lambda / (2 * R) ^ ((d : ℝ) + 2 * s)) * (lower t * upper t)) μt := by
    simpa [I, lower, upper, μx] using hMassData.1
  have hMixedBound :
      (lambda / (2 * R) ^ ((d : ℝ) + 2 * s)) *
        (∫ t in Ioo a b, lower t * upper t ∂volume) ≤
      C₀ * M ^ 2 * (volume : Measure (Space d)).real B *
        (1 + (b - a) * R ^ (-2 * s)) := by
    simpa [I, lower, upper, μx] using hMassData.2
  let coefficient : ℝ := lambda / (2 * R) ^ ((d : ℝ) + 2 * s)
  let G : ℝ := coefficient * (alpha * M * H *
    (volume : Measure (Space d)).real B / 4)
  have hVolB : (volume : Measure (Space d)).real B = R ^ d * omega := by
    simpa only [omega] using ball_volume_real_eq_radius_pow hd x₀ hR
  have hVolBpos : 0 < (volume : Measure (Space d)).real B := by
    rw [hVolB]
    exact mul_pos (pow_pos hR d) hOmega
  have hCoefficientPos : 0 < coefficient := by
    dsimp [coefficient]
    exact div_pos hlambda (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * R) _)
  have hGpos : 0 < G := by
    dsimp [G]
    positivity
  have hMixedPoint := shrinking_mixed_point x₀ u uModel huModel hMhalf hH hAlpha
    hCoefficientPos.le huModelEq hHighTransfer hLowerSlices hUpperSlices
  have hDensityIntegralEq :
      (∫ t, coefficient * (lower t * upper t) ∂μt) =
        coefficient * (∫ t in Ioo a b, lower t * upper t ∂volume) := by
    simp only [μt]
    rw [← integral_const_mul]
  have hMixedIntegralBound :
      (∫ t, coefficient * (lower t * upper t) ∂μt) ≤
        C₀ * M ^ 2 * (volume : Measure (Space d)).real B *
          (1 + (b - a) * R ^ (-2 * s)) := by
    rw [hDensityIntegralEq]
    exact hMixedBound
  have hIntegratedLower :
      G * (∫ t, (F t).toReal ∂μt) ≤
        ∫ t, coefficient * (lower t * upper t) ∂μt := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hFRealInt.const_mul G) hMixedDensity hMixedPoint
  let target : ℝ := C * (sigma / alpha) *
    (volume : Measure (Space d)).real B * (R ^ (2 * s) + (b - a))
  have hRpow : R ^ ((d : ℝ) + 2 * s) = R ^ d * R ^ (2 * s) := by
    rw [Real.rpow_add hR, Real.rpow_natCast]
  have h2Rpow : (2 * R) ^ ((d : ℝ) + 2 * s) =
      2 ^ ((d : ℝ) + 2 * s) * R ^ ((d : ℝ) + 2 * s) := by
    rw [show 2 * R = (2 : ℝ) * R by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
  have hRpowD : 0 < R ^ d := pow_pos hR d
  have hRpowS : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hScaleIdentity :
      G * target = C₀ * M ^ 2 * (volume : Measure (Space d)).real B *
        (1 + (b - a) * R ^ (-2 * s)) := by
    dsimp [G, target, C, coefficient, M]
    rw [h2Rpow, hRpow, hVolB, show -2 * s = -(2 * s) by ring,
      Real.rpow_neg hR.le (2 * s)]
    dsimp only [omega]
    field_simp [ne_of_gt hlambda, ne_of_gt hAlpha, ne_of_gt hOmega,
      ne_of_gt hRpowD, ne_of_gt hRpowS, ne_of_gt h2pow]
  have hFinalMul :
      G * (volume : Measure (SpaceTime d)).real lowSet ≤ G * target := by
    calc
      G * (volume : Measure (SpaceTime d)).real lowSet =
          G * (∫ t, (F t).toReal ∂μt) := by rw [hLowVolumeReal]
      _ ≤ ∫ t, coefficient * (lower t * upper t) ∂μt := hIntegratedLower
      _ ≤ C₀ * M ^ 2 * (volume : Measure (Space d)).real B *
          (1 + (b - a) * R ^ (-2 * s)) := hMixedIntegralBound
      _ = G * target := hScaleIdentity.symm
  have hLowMeasureBound : (volume : Measure (SpaceTime d)).real lowSet ≤ target :=
    (mul_le_mul_iff_of_pos_left hGpos).mp hFinalMul
  simpa only [target, lowSet, I, B, M] using hLowMeasureBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
