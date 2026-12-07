/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedNegativeDeficitGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedInteriorTrace
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CutoffTraceComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TraceMeasurePersistence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InnerBallVolume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cubic-time buffered measure persistence for actual unforced solutions.
The larger regional split gives a data-only alpha⁻² deficit-growth constant.
A time length c alpha³ R^(2s) therefore gives the required alpha energy budget.
The common original continuous trace is selected before all heights. The
ordinary real-tail L² premise remains preliminary analytic data; no global
tail adapter or expansion of positivity is asserted here. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem cubicPersistence_time_budget {C c alpha R s T : ℝ}
    (hC : 0 < C) (hcC : c * C ≤ (1 / 16 : ℝ))
    (halpha : 0 < alpha) (hR : 0 < R)
    (hT : T ≤ (c * alpha ^ 3) * R ^ (2 * s)) :
    T * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) ≤ alpha / 16 := by
  have haInv : alpha ^ (-2 : ℝ) = (alpha ^ 2)⁻¹ := by
    rw [Real.rpow_neg halpha.le, Real.rpow_two]
  have hRInv : R ^ (-2 * s) = (R ^ (2 * s))⁻¹ := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le]
  have hRp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hcancel : ((c * alpha ^ 3) * R ^ (2 * s)) * C *
      alpha ^ (-2 : ℝ) * R ^ (-2 * s) = (c * C) * alpha := by
    rw [haInv, hRInv]
    field_simp [ne_of_gt halpha, ne_of_gt hRp]
  calc
    T * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) ≤
        ((c * alpha ^ 3) * R ^ (2 * s)) * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hT hC.le) (Real.rpow_nonneg halpha.le _))
        (Real.rpow_nonneg hR.le _)
    _ = (c * C) * alpha := hcancel
    _ ≤ (1 / 16 : ℝ) * alpha := mul_le_mul_of_nonneg_right hcC halpha.le
    _ = alpha / 16 := by ring

private theorem cubic_ae_level_measure_lower
    {d : ℕ} {a b L m : ℝ} {μ : Measure (Space d)}
    {H : ℝ → Lp ℝ 2 μ} {u : SpaceTime d → ℝ}
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b), (H t : Space d → ℝ) =ᵐ[μ] fun x => u (t, x))
    (hclosed : ∀ t ∈ Icc a b, L ≤ (μ {x | m ≤ (H t : Space d → ℝ) x}).toReal) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), L ≤ (μ {x | m ≤ u (t, x)}).toReal := by
  filter_upwards [hrep, ae_restrict_mem measurableSet_Ioo] with t ht htime
  have heq : μ {x | m ≤ (H t : Space d → ℝ) x} = μ {x | m ≤ u (t, x)} := by
    apply measure_congr
    filter_upwards [ht] with x hx
    simp only [hx]
  exact (hclosed t (Ioo_subset_Icc_self htime)).trans_eq (congrArg ENNReal.toReal heq)

private theorem cubic_nonnegative_trace_level_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : X → ℝ} {alpha : ℝ}
    (halpha : alpha ≤ 1) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) :
    (alpha / 2) * (μ univ).toReal ≤ (μ {x | (alpha / 16) * 0 ≤ v x}).toReal := by
  have hFull : μ {x | (alpha / 16) * 0 ≤ v x} = μ univ := by
    apply measure_congr
    filter_upwards [hv] with x hx
    change ((alpha / 16) * 0 ≤ v x) ↔ True
    simpa only [mul_zero, iff_true] using hx
  rw [hFull]
  exact (mul_le_mul_of_nonneg_right (by linarith only [halpha] : alpha / 2 ≤ 1)
    (ENNReal.toReal_nonneg)).trans_eq (one_mul _)

private theorem cubic_deficit_level_measure_persists
    {d : ℕ} {E D : Set (Space d)} (hEmeas : MeasurableSet E) (hD : MeasurableSet D)
    (hBE : D ⊆ E) (hEfinite : volume E < ∞)
    {alpha M a t : ℝ} (halpha : 0 < alpha) (halpha1 : alpha ≤ 1) (hM : 0 < M)
    {eta : Space d → ℝ} (hone : ∀ x ∈ D, eta x = 1)
    {H hdef : ℝ → Lp ℝ 2 (volume.restrict E)}
    (hCutRep : (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
      fun x => eta x * (M - (H t : Space d → ℝ) x))
    (hDefClosed : ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M)
    (hHnonneg : ∀ᵐ x ∂volume.restrict E, 0 ≤ (H a : Space d → ℝ) x)
    (hPotentialA : positivePartPotential (hdef a) ≤ (1 / 2 : ℝ) *
      (∫ x in E, max (M - (H a : Space d → ℝ) x) 0 ^ 2))
    (hGrowthAt : positivePartPotential (hdef t) ≤ positivePartPotential (hdef a) +
      (alpha / 16) * M ^ 2 * ((volume.restrict E) univ).toReal)
    (hInitial : alpha * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal)
    (hInner : (1 - alpha / 4) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict D) univ).toReal) :
    (alpha / 2) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfinite.ne
  let VE := ((volume.restrict E) univ).toReal
  have hCutRepD : (hdef t : Space d → ℝ) =ᵐ[volume.restrict (D)]
      (fun x => eta x * (M - (H t : Space d → ℝ) x)) :=
    ae_restrict_of_ae_restrict_of_subset hBE hCutRep
  have hInnerEq :
      (∫ x in D, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) =
        ∫ x in D, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hCutRepD, ae_restrict_mem hD]
      with x hx hxb
    have hEta : eta x = 1 := hone x hxb
    rw [hx, hEta, one_mul]
  have hSqMem : MemLp (fun x => max ((hdef t : Space d → ℝ) x) 0) 2
      (volume.restrict E) := by
    apply MemLp.of_bound
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (hdef t))) M
    filter_upwards [hDefClosed] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hx hM.le
  have hInnerPot :
      (∫ x in D, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) ≤
        2 * positivePartPotential (hdef t) := by
    calc
      _ = ∫ x in D, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 := hInnerEq
      _ ≤ ∫ x in E, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 :=
        integral_mono_measure (Measure.restrict_mono hBE le_rfl)
          (ae_of_all _ (fun x => sq_nonneg _)) hSqMem.integrable_sq
      _ = 2 * positivePartPotential (hdef t) := by
        rw [positivePartPotential_eq_integral, integral_const_mul]
        ring
  have hEnergy :
      (∫ x in D, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) ≤
        (∫ x in E, (max (M - (H a : Space d → ℝ) x) 0) ^ 2) +
          (alpha / 8) * M ^ 2 * ((volume.restrict E) univ).toReal := by
    calc
      _ ≤ 2 * positivePartPotential (hdef t) := hInnerPot
      _ ≤ 2 * (positivePartPotential (hdef a) + (alpha / 16) * M ^ 2 * VE) :=
        mul_le_mul_of_nonneg_left hGrowthAt (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ 2 * ((1 / 2 : ℝ) *
          (∫ x in E, (max (M - (H a : Space d → ℝ) x) 0) ^ 2) +
            (alpha / 16) * M ^ 2 * VE) :=
        mul_le_mul_of_nonneg_left (add_le_add hPotentialA le_rfl)
          (by norm_num : (0 : ℝ) ≤ 2)
      _ = _ := by dsimp only [VE]; ring
  have hPersist := positive_deficit_measure_persists E (D)
    hEmeas hD hBE hEfinite
    alpha M halpha halpha1 hM (H a) (H t) (Lp.memLp (H a))
    ((Lp.memLp (H t)).mono_measure (Measure.restrict_mono hBE le_rfl))
    (hHnonneg) hInitial hInner hEnergy
  have hMeasureMono :
      (volume.restrict (D))
          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} ≤
        (volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} :=
    Measure.le_iff'.1 (Measure.restrict_mono hBE le_rfl) _
  exact hPersist.trans (ENNReal.toReal_mono (measure_ne_top (volume.restrict E) _) hMeasureMono)

/-- A data-only cubic time scale preserves a fixed fraction of an initial high
set on one genuine continuous trace of the original solution. All heights,
including zero, use that same trace; no pointwise value of raw u at a is used. -/
theorem publicWeak_cubic_buffered_negative_measure_persistence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) :
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
        ∀ (R : ℝ) (x₀ : Space d), 0 < R →
          ∀ (a b : ℝ), a < b → b - a ≤ (c * alpha ^ 3) * R ^ (2 * s) →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ u : SpaceTime d → ℝ,
                IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (3 * R / 2)) u
                  (fun _ => 0) →
                MemLp (fun t =>
                    (tail s ((3 * R / 2) / 2) x₀ u t).toReal) 2
                  (volume.restrict (Ioo a b)) →
                (∀ᵐ z ∂volume.restrict
                  (Ioo a b ×ˢ Metric.ball x₀ (3 * R / 2)), 0 ≤ u z) →
                ∃ H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ R)),
                  ContinuousOn H (Icc a b) ∧
                  (∀ᵐ t ∂volume.restrict (Ioo a b),
                    (H t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ R)]
                      (fun x => u (t, x))) ∧
                  (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R),
                    0 ≤ (H t : Space d → ℝ) x) ∧
                  ∀ M : ℝ, 0 ≤ M →
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      tail s ((3 * R / 2) / 2) x₀
                        (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
                    alpha * (volume : Measure (Space d)).real
                        (Metric.ball x₀ R) ≤
                      ((volume.restrict (Metric.ball x₀ R))
                        {x | M ≤ (H a : Space d → ℝ) x}).toReal →
                    (∀ t ∈ Icc a b,
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) ∧
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ u (t, x)}).toReal) := by
  obtain ⟨C, hC, Cchi, chiData⟩ :=
    publicWeak_buffered_negativeDeficit_growth_exists hd hs0 hs1 lambda Lambda hlambda hlambdaLambda
  let c : ℝ := min (1 / 2) (1 / (16 * C))
  have hc : 0 < c := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcC : c * C ≤ (1 / 16 : ℝ) := by
    have hdiv : c ≤ 1 / (16 * C) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * C)).mp hdiv
    nlinarith only [hmul]
  refine ⟨c, hc, hc1, ?_⟩
  intro alpha halpha halpha1 R x₀ hR a b hab hlength K hK u hu hTail₂ hNonneg
  let beta : ℝ := 1 - alpha / (4 * (d : ℝ))
  let gamma : ℝ := (4 - beta) / 3
  let Parent : ℝ := 3 * R / 2
  let rho : ℝ := beta * R
  let sigma : ℝ := gamma * R
  let theta : ℝ := (rho + 3 * sigma) / 4
  have cutoffs := chiData.2 alpha halpha halpha1 R x₀ hR
  refine cutoffs.elim ?_
  intro eta heta
  rcases heta with ⟨hthetaRaw, hsmooth, hrange, hone, _hcompact,
    _hsupport, _hsupportNarrow, _hlip, hpaths⟩
  have hthetaR : theta = R := hthetaRaw
  have volumes := inner_ball_volume_loss hd alpha halpha halpha1
  rcases volumes with ⟨beta', hbeta', _hbetaHalf, hbetaLt, _hbetaPos, hvolumes⟩
  have hbetaEq : beta' = beta := hbeta'
  have hInnerVolume := (hvolumes R x₀ hR).2.2.2.1
  rw [hbetaEq] at hInnerVolume
  have hInner : (1 - alpha / 4) * (volume : Measure (Space d)).real
      (Metric.ball x₀ theta) ≤ (volume : Measure (Space d)).real (Metric.ball x₀ rho) := by
    simpa only [hthetaR, rho, Measure.real_def] using hInnerVolume
  have hParentPos : 0 < Parent := by dsimp only [Parent]; positivity
  have hhalfTheta : Parent / 2 ≤ theta := by
    rw [hthetaR]
    dsimp only [Parent]
    linarith only [hR]
  have hthetaParent : theta < Parent := by
    rw [hthetaR]
    dsimp only [Parent]
    linarith only [hR]
  have hrhoTheta : rho < theta := by
    rw [hbetaEq] at hbetaLt
    rw [hthetaR]
    simpa only [rho, one_mul] using mul_lt_mul_of_pos_right hbetaLt hR
  have hbudget : (b - a) * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) ≤ alpha / 16 :=
    cubicPersistence_time_budget hC hcC halpha hR hlength
  let I := Ioo a b
  let E := Metric.ball x₀ theta
  have hBE : Metric.ball x₀ rho ⊆ E := Metric.ball_subset_ball hrhoTheta.le
  have hEParent : E ⊆ Metric.ball x₀ Parent := Metric.ball_subset_ball hthetaParent.le
  have hEmeas : MeasurableSet E := Metric.isOpen_ball.measurableSet
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have originalTrace := publicWeak_unforced_interior_continuous_trace_exists_unique
    hd hs0 hs1 x₀ Parent theta hParentPos hhalfTheta hthetaParent
    a b hab lambda Lambda K hK hlambda hlambdaLambda u hu hTail₂
  refine originalTrace.elim ?_
  intro H hHdata
  rcases hHdata with ⟨hHcont, hHrep, _⟩
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono (Subset.refl I) hEParent) hNonneg
  have hNonnegProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict E)), 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod]
    exact hNonnegE
  have hNonnegSlices := Measure.ae_ae_of_ae_prod hNonnegProd
  have hHnonneg := continuousOn_lp_ae_nonneg (volume.restrict E) hab H hHcont <| by
    filter_upwards [hHrep, hNonnegSlices] with t ht hn
    filter_upwards [ht, hn] with x hx hnx using hx ▸ hnx
  have solutionGrowth := hpaths a b hab K hK u hu hTail₂ hNonneg
  refine solutionGrowth.elim ?_
  intro _hbase baseData
  have hPositiveHeight : ∀ M : ℝ, 0 < M →
      (∀ᵐ t ∂volume.restrict I,
        tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
      alpha * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
      ∀ t ∈ Icc a b, (alpha / 2) * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
    intro M hM hTailMinus hInitial
    have levels := baseData.2.2 M hM.le hTailMinus
    refine levels.elim ?_
    intro hdef afterH
    refine afterH.elim ?_
    intro _Q pdata
    rcases pdata with ⟨hdefCont, hdefRep, _hpositive, _hPrep, _hPdomain,
      _hAC, hDefClosed, hGrowth⟩
    have hDefH : ∀ᵐ t ∂volume.restrict I,
        (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * (M - (H t : Space d → ℝ) x)) := by
      filter_upwards [hdefRep, hHrep] with t hdrep hrep
      filter_upwards [hdrep, hrep] with x hx hux
      rw [hx, hux]
    have comparison := continuousOn_cutoff_deficit_trace_comparison
      (volume.restrict E) hab eta hsmooth.continuous.measurable hrange H hdef hHcont hdefCont hDefH
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hPotentialA := (comparison a ha).2.1
    let VE : ℝ := ((volume.restrict E) univ).toReal
    have hInner' : (1 - alpha / 4) * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict (Metric.ball x₀ rho)) univ).toReal := by
      simpa only [E, Measure.restrict_apply_univ, measureReal_def] using hInner
    intro t ht
    have hV0 : 0 ≤ (volume : Measure (Space d)).real (Metric.ball x₀ R) := ENNReal.toReal_nonneg
    have hTimeCoefficient : (t - a) * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) ≤ alpha / 16 := by
      refine le_trans ?_ hbudget
      gcongr
      exact ht.2
    have hIncrement : (t - a) * C * alpha ^ (-2 : ℝ) * R ^ (-2 * s) * M ^ 2 *
        (volume : Measure (Space d)).real (Metric.ball x₀ R) ≤
        (alpha / 16) * M ^ 2 * VE := by
      simpa only [VE, E, Measure.restrict_apply_univ, measureReal_def, hthetaR] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hTimeCoefficient (sq_nonneg M)) hV0
    have hGrowthAt := (hGrowth a t ha ht ht.1).trans (add_le_add le_rfl hIncrement)
    exact cubic_deficit_level_measure_persists hEmeas Metric.isOpen_ball.measurableSet hBE
      measure_ball_lt_top halpha halpha1 hM (fun x hx => hone x (Metric.ball_subset_closedBall hx))
      ((comparison t ht).1) (hDefClosed t ht) (hHnonneg a ha) hPotentialA hGrowthAt hInitial hInner'
  let motive : Set (Space d) → Prop := fun D =>
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn H (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) ∧
      (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, 0 ≤ (H t : Space d → ℝ) x) ∧
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
        alpha * (volume : Measure (Space d)).real D ≤
          ((volume.restrict D) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
        (∀ t ∈ Icc a b,
          (alpha / 2) * (volume : Measure (Space d)).real D ≤
            ((volume.restrict D)
              {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (alpha / 2) * (volume : Measure (Space d)).real D ≤
            ((volume.restrict D)
              {x | (alpha / 16) * M ≤ u (t, x)}).toReal)
  have hOld : motive (Metric.ball x₀ theta) := by
    refine ⟨H, hHcont, hHrep, hHnonneg, ?_⟩
    intro M hM hTailM hInitial
    have hclosed : ∀ t ∈ Icc a b,
        (alpha / 2) * (volume : Measure (Space d)).real (Metric.ball x₀ theta) ≤
          ((volume.restrict (Metric.ball x₀ theta))
            {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
      intro t ht
      rw [measureReal_def, ← Measure.restrict_apply_univ]
      by_cases hMzero : M = 0
      · subst M
        exact cubic_nonnegative_trace_level_zero halpha1 (hHnonneg t ht)
      · exact hPositiveHeight M (lt_of_le_of_ne hM (Ne.symm hMzero)) hTailM
          (by simpa only [Measure.restrict_apply_univ, ← measureReal_def] using hInitial) t ht
    exact ⟨hclosed, cubic_ae_level_measure_lower hHrep hclosed⟩
  have hballEq : Metric.ball x₀ theta = Metric.ball x₀ R :=
    congrArg (Metric.ball x₀) hthetaR
  have hAtR : motive (Metric.ball x₀ R) :=
    Eq.mp (congrArg motive hballEq) hOld
  simpa only [motive] using hAtR

end MathLeanDirichletHeatKernelBounds.Internal.Interior
