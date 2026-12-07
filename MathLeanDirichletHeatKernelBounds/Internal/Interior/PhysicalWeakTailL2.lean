/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.WeightedTailRecenter
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Physical-ball finite-p tail data discharge the preliminary real-tail L²
class at every center and positive radius. A near/far split upgrades the actual
weighted tail to temporal Lp without global spatial L² assumptions. Extended
tail finiteness is established separately before real-tail representatives
are used. No ellipticity, source gap, upper restriction on s, or dimension
restriction beyond d>0 is needed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The exterior weighted integral is controlled by the ordinary half-radius
tail. Translation costs a finite factor; no measurability is required for this
pointwise comparison of nonnegative integrals. -/
private theorem physicalTail_weighted_compl_ball_le
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    weightedTailNorm s
        ((Metric.ball x₀ R₀)ᶜ.indicator (fun x => u (t, x))) ≤
      ENNReal.ofReal
        ((1 + ‖x₀‖) ^ ((d : ℝ) + 2 * s) * ((R₀ / 2) ^ (2 * s))⁻¹) *
          tail s (R₀ / 2) x₀ u t := by
  let B : Set (Space d) := Metric.ball x₀ R₀
  let r : ℝ := R₀ / 2
  let m : ℝ := (d : ℝ) + 2 * s
  let c₀ : ℝ := (1 + ‖x₀‖) ^ m
  let c : ℝ := c₀ * (r ^ (2 * s))⁻¹
  have hm : 0 < m := add_pos (Nat.cast_pos.mpr hd) (by positivity)
  have hr : 0 < r := half_pos hR₀
  have hrR : r ≤ R₀ := by dsimp only [r]; linarith only [hR₀]
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hrpow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hc : 0 < c := mul_pos hc₀ (inv_pos.mpr hrpow)
  have hcancel : ENNReal.ofReal c * ENNReal.ofReal (r ^ (2 * s)) =
      ENNReal.ofReal c₀ := by
    rw [← ENNReal.ofReal_mul hc.le]
    have hmul : c * r ^ (2 * s) = c₀ := by
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hrpow.ne', mul_one]
    rw [hmul]
  have hhalf : MeasurableSet (Metric.ball x₀ r) := Metric.isOpen_ball.measurableSet
  have hpoint (x : Space d) :
      ENNReal.ofReal (|Bᶜ.indicator (fun y => u (t, y)) x| / (1 + ‖x‖) ^ m) ≤
        ENNReal.ofReal c₀ * (Metric.ball x₀ r)ᶜ.indicator
          (fun y => ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ m)) x := by
    by_cases hx : x ∈ Bᶜ
    · have hdist : R₀ ≤ dist x x₀ := le_of_not_gt hx
      have hnorm : R₀ ≤ ‖x - x₀‖ := by simpa only [dist_eq_norm] using hdist
      have hnormpos : 0 < ‖x - x₀‖ := hR₀.trans_le hnorm
      have hxhalf : x ∈ (Metric.ball x₀ r)ᶜ := by
        intro hball
        exact (not_lt_of_ge (hrR.trans hdist)) (Metric.mem_ball.mp hball)
      have hnormCompare : ‖x - x₀‖ ≤ (1 + ‖x₀‖) * (1 + ‖x‖) := by
        have hn := norm_sub_le x x₀
        have hprod := mul_nonneg (norm_nonneg x₀) (norm_nonneg x)
        nlinarith only [hn, hprod]
      have hpow : ‖x - x₀‖ ^ m ≤ c₀ * (1 + ‖x‖) ^ m := by
        calc
          _ ≤ ((1 + ‖x₀‖) * (1 + ‖x‖)) ^ m :=
            Real.rpow_le_rpow (norm_nonneg _) hnormCompare hm.le
          _ = _ := Real.mul_rpow (by positivity) (by positivity)
      have hwpos : 0 < (1 + ‖x‖) ^ m := Real.rpow_pos_of_pos (by positivity) _
      have hdpos : 0 < ‖x - x₀‖ ^ m := Real.rpow_pos_of_pos hnormpos _
      have hfrac : |u (t, x)| / (1 + ‖x‖) ^ m ≤
          c₀ * (|u (t, x)| / ‖x - x₀‖ ^ m) := by
        apply (div_le_iff₀ hwpos).2
        calc
          |u (t, x)| = (|u (t, x)| / ‖x - x₀‖ ^ m) * ‖x - x₀‖ ^ m :=
            (div_mul_cancel₀ _ hdpos.ne').symm
          _ ≤ (|u (t, x)| / ‖x - x₀‖ ^ m) * (c₀ * (1 + ‖x‖) ^ m) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg (abs_nonneg _) hdpos.le)
          _ = _ := by ac_rfl
      calc
        _ = ENNReal.ofReal (|u (t, x)| / (1 + ‖x‖) ^ m) := by
          rw [Set.indicator_of_mem hx]
        _ ≤ ENNReal.ofReal (c₀ * (|u (t, x)| / ‖x - x₀‖ ^ m)) :=
          ENNReal.ofReal_le_ofReal hfrac
        _ = _ := by rw [Set.indicator_of_mem hxhalf, ENNReal.ofReal_mul hc₀.le]
    · rw [Set.indicator_of_notMem hx, abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
  let F : ℝ≥0∞ := ∫⁻ x in (Metric.ball x₀ r)ᶜ,
    ENNReal.ofReal (|u (t, x)| / ‖x - x₀‖ ^ m)
  have htailFormula : tail s r x₀ u t = ENNReal.ofReal (r ^ (2 * s)) * F := rfl
  unfold weightedTailNorm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal c₀ * (Metric.ball x₀ r)ᶜ.indicator
        (fun y => ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ m)) x := lintegral_mono hpoint
    _ = ENNReal.ofReal c₀ * F := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hhalf.compl]
    _ = ENNReal.ofReal c * tail s r x₀ u t := by
      rw [htailFormula]
      calc
        ENNReal.ofReal c₀ * F =
            (ENNReal.ofReal c * ENNReal.ofReal (r ^ (2 * s))) * F := by rw [hcancel]
        _ = _ := mul_assoc _ _ _

/-- Local spatial L² control on any positive physical ball, essentially
bounded in time, and finite temporal Lp ordinary-tail data at its half radius
supply finite temporal Lp weighted-tail data. Exponent infinity is included. -/
theorem eLpNorm_weightedTailNorm_lt_top_of_ball_mixed_top_two
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (x₀ : Space d) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (hI : (volume : Measure ℝ) I < ∞) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hmixed : mixedLpNorm ∞ 2 I (Metric.ball x₀ R₀) u < ∞)
    (htail : tailTimeNorm p I s (R₀ / 2) x₀ u < ∞) :
    eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      ((volume : Measure ℝ).restrict I) < ∞ := by
  obtain ⟨Cnear, _, hnearSpatial⟩ :=
    weightedTailNorm_le_of_memLp_two hd hs
  let B : Set (Space d) := Metric.ball x₀ R₀
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μcyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))
  have hμI : μI Set.univ < ∞ := by
    simpa only [μI, Measure.restrict_apply_univ] using hI
  let : IsFiniteMeasure μI := ⟨hμI⟩
  let huAE : AEMeasurable u μcyl := hu.aemeasurable
  let uModel : SpaceTime d → ℝ := huAE.mk u
  have huModelMeas : Measurable uModel := huAE.measurable_mk
  have huModelEq : u =ᵐ[μcyl] uModel := huAE.ae_eq_mk
  have huSlices :=
    ae_slices_of_ae_spacetime_restrict
      (I := I) (D := (Set.univ : Set (Space d))) huModelEq
  have huSliceEq : ∀ᵐ t ∂μI,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x)) := by
    filter_upwards [huSlices] with t ht
    change ∀ᵐ x ∂volume, u (t, x) = uModel (t, x)
    simpa only [Measure.restrict_univ] using ht
  have hmodelEqBall : u =ᵐ[volume.restrict (I ×ˢ B)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I) (Set.subset_univ B)) huModelEq
  have hmixedModel : mixedLpNorm ∞ 2 I B uModel = mixedLpNorm ∞ 2 I B u :=
    (mixedLpNorm_congr_ae ∞ 2 I B hmodelEqBall).symm
  let g : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => uModel (t, x)) 2 (volume.restrict B)
  have hgMeas : Measurable g := by
    simpa only [g] using measurable_spatial_eLpNorm_two B uModel huModelMeas
  have hgStrong : AEStronglyMeasurable g μI :=
    hgMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hessModel : eLpNormEssSup g μI = mixedLpNorm ∞ 2 I B uModel := by
    calc
      eLpNormEssSup g μI = eLpNorm g ∞ μI :=
        (eLpNorm_exponent_top hgStrong).symm
      _ = mixedLpNorm ∞ 2 I B uModel := by rfl
  let N : ℝ≥0∞ := mixedLpNorm ∞ 2 I B u
  have hessActual : eLpNormEssSup g μI = N := by
    rw [hessModel, hmixedModel]
  have hgBound : ∀ᵐ t ∂μI, g t ≤ N := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μI)] with t ht
    simpa only [eNorm_eq_self, hessActual] using ht
  let T : ℝ → ℝ≥0∞ := fun t => tail s (R₀ / 2) x₀ uModel t
  let W : ℝ → ℝ≥0∞ := fun t => weightedTailNorm s (fun x => uModel (t, x))
  have htailModelAE : (fun t => tail s (R₀ / 2) x₀ u t) =ᵐ[μI] T := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s (R₀ / 2) x₀ t ht
  have htailModelFinite : eLpNorm T p μI < ∞ := by
    calc
      eLpNorm T p μI = tailTimeNorm p I s (R₀ / 2) x₀ u := by
        simpa only [tailTimeNorm, T] using (eLpNorm_congr_ae htailModelAE).symm
      _ < ∞ := htail
  have htailModelMeas : AEMeasurable T μI := by
    have hm := aemeasurable_tail_time s (R₀ / 2) x₀ huModelMeas.aemeasurable
    exact hm.mono_measure Measure.restrict_le_self
  have htailModelStrong : AEStronglyMeasurable T μI :=
    htailModelMeas.aestronglyMeasurable
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let cnear : ℝ≥0∞ := ENNReal.ofReal Cnear * N
  let cfar : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖x₀‖) ^ ((d : ℝ) + 2 * s) * ((R₀ / 2) ^ (2 * s))⁻¹)
  let G : ℝ → ℝ≥0∞ := fun t => cnear + cfar * T t
  have hnearPoint : ∀ᵐ t ∂μI,
      weightedTailNorm s (B.indicator (fun x => uModel (t, x))) ≤ cnear := by
    filter_upwards [hgBound] with t ht
    have hlocalFinite : g t < ∞ := lt_of_le_of_lt ht hmixed
    have hlocalMem : MemLp (fun x => uModel (t, x)) 2 (volume.restrict B) := by
      exact (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hlocalFinite
    have hcutMem : MemLp (B.indicator (fun x => uModel (t, x))) 2 volume :=
      (memLp_indicator_iff_restrict hBmeas.nullMeasurableSet).2 hlocalMem
    have hcutNorm :
        eLpNorm (B.indicator (fun x => uModel (t, x))) 2 volume = g t := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hBmeas.nullMeasurableSet]
    calc
      _ ≤ ENNReal.ofReal Cnear *
          eLpNorm (B.indicator (fun x => uModel (t, x))) 2 volume :=
        hnearSpatial _ hcutMem
      _ = ENNReal.ofReal Cnear * g t := by rw [hcutNorm]
      _ ≤ cnear := mul_le_mul_of_nonneg_left ht bot_le
  have hWpoint : ∀ᵐ t ∂μI, W t ≤ G t := by
    filter_upwards [hnearPoint] with t hnear
    let near : Space d → ℝ := B.indicator (fun x => uModel (t, x))
    let far : Space d → ℝ := Bᶜ.indicator (fun x => uModel (t, x))
    have hsliceMeas : Measurable (fun x => uModel (t, x)) :=
      huModelMeas.comp (Measurable.prodMk measurable_const measurable_id)
    have hnearMeas : Measurable near := by
      exact hsliceMeas.indicator hBmeas
    have hfarMeas : Measurable far := by
      exact hsliceMeas.indicator hBmeas.compl
    have hparts : (fun x => uModel (t, x)) =ᵐ[volume] (fun x => near x + far x) := by
      filter_upwards [] with x
      by_cases hx : x ∈ B <;> simp [near, far, hx]
    have htriangle :
        W t ≤ weightedTailNorm s near + weightedTailNorm s far := by
      calc
        W t = weightedTailNorm s (fun x => near x + far x) :=
          weightedTailNorm_congr_ae s hparts
        _ ≤ weightedTailNorm s near + weightedTailNorm s far :=
          weightedTailNorm_add_le_ae s hnearMeas.aemeasurable hfarMeas.aemeasurable
    have hfar := physicalTail_weighted_compl_ball_le hd hs x₀ R₀ hR₀ uModel t
    change weightedTailNorm s far ≤ cfar * T t at hfar
    exact htriangle.trans ((add_le_add hnear hfar).trans_eq (by simp [G]))
  have hnearFinite : cnear < ∞ := by
    dsimp [cnear]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmixed
  have hfarFinite : cfar < ∞ := by
    dsimp [cfar]
    exact ENNReal.ofReal_lt_top
  have hscaleFinite : eLpNorm (fun t => cfar * T t) p μI < ∞ := by
    rw [eLpNorm_ennreal_const_mul μI p cfar ENNReal.ofReal_ne_top T htailModelStrong]
    exact ENNReal.mul_lt_top hfarFinite htailModelFinite
  have hconstMem : MemLp (fun _ : ℝ => cnear) p μI :=
    memLp_const_eNorm hnearFinite.ne
  have hscaleMem : MemLp (fun t => cfar * T t) p μI := by
    exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 hscaleFinite
  have hGfinite : eLpNorm G p μI < ∞ := by
    calc
      eLpNorm G p μI ≤ eLpNorm (fun _ : ℝ => cnear) p μI +
          eLpNorm (fun t => cfar * T t) p μI := by
        exact eLpNorm_add_le hp
      _ < ∞ := ENNReal.add_lt_top.mpr
        ⟨hconstMem.eLpNorm_lt_top, hscaleMem.eLpNorm_lt_top⟩
  have hGmem : MemLp G p μI := by
    exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 hGfinite
  have hWstrong : AEStronglyMeasurable W μI := by
    have hmeas := aemeasurable_weightedTailNorm_time s huModelMeas.aemeasurable
    exact (hmeas.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hWmem : MemLp W p μI :=
    hGmem.of_le_eNorm hWstrong (hWpoint.mono fun t ht => by
      simpa only [eNorm_eq_self] using ht)
  have hWactualAE :
      (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[μI] W := by
    filter_upwards [huSliceEq] with t ht
    exact weightedTailNorm_congr_ae s ht
  have hWactualMem :
      MemLp (fun t => weightedTailNorm s (fun x => u (t, x))) p μI :=
    hWmem.ae_eq hWactualAE.symm
  exact hWactualMem.eLpNorm_lt_top


/-- The preliminary real-tail L² class follows from the actual physical-cylinder
weak-solution class and finite time-Lp ordinary-tail data, p>=2. The conclusion
holds at every positive radius and center; finiteness of the extended tail is
proved separately before taking real representatives. No forcing gap or
Sobolev dimension restriction is needed. -/
theorem publicWeak_physical_ordinaryTail_memLp_two
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (a b : ℝ) (x₀ : Space d) (R₀ : ℝ) (hR₀ : 0 < R₀) (K : Kernel d) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R₀) u f)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (R₀ / 2) x₀ u < ∞) :
    ∀ (y₀ : Space d) (r : ℝ), 0 < r →
      (∀ᵐ t ∂volume.restrict (Ioo a b), tail s r y₀ u t < ∞) ∧
      MemLp (fun t => (tail s r y₀ u t).toReal) 2 (volume.restrict (Ioo a b)) := by
  let I : Set ℝ := Ioo a b
  have hIfinite : (volume : Measure ℝ) I < ∞ := measure_Ioo_lt_top
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hlocal : mixedLpNorm ∞ 2 I (Metric.ball x₀ R₀) u < ∞ :=
    hu.2.2.2.2.2.1
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp
  have hweightedP := eLpNorm_weightedTailNorm_lt_top_of_ball_mixed_top_two
    hd hs0 x₀ R₀ hR₀ p hp1 I hIfinite u hum hlocal htail
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have hweightedMeas :
      AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x))) (volume.restrict I) := by
    apply (measurable_weightedTailNorm_time s hU).aemeasurable.restrict.congr
    filter_upwards [hslices] with t ht
    exact (weightedTailNorm_congr_ae s ht).symm
  have hweightedInt : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have hweightedFinite := ae_lt_top' hweightedMeas hweightedInt.ne
  intro y₀ r hr
  have hfinite : ∀ᵐ t ∂volume.restrict I, tail s r y₀ u t < ∞ := by
    filter_upwards [hweightedFinite] with t ht
    simpa only [tail] using
      tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 ht y₀ r hr
  have htailP : tailTimeNorm p I s r y₀ u < ∞ :=
    tailTimeNorm_lt_top_of_weightedTailTimeLp hd hs0 hr y₀ p I u hum hweightedP
  have hrealP : MemLp (fun t => (tail s r y₀ u t).toReal) p (volume.restrict I) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')]
    exact (tailTimeNorm_toReal_le p I s r y₀ u).trans_lt htailP
  exact ⟨hfinite, hrealP.mono_exponent hp⟩


end MathLeanDirichletHeatKernelBounds.Internal.Interior
