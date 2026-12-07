/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Finite temporal Lᵖ control of the actual weighted tail from local-in-space
L∞ₜL²ₓ control and finite temporal Lᵖ control of an ordinary exterior tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The weighted integral outside the unit ball is controlled by the ordinary
tail outside the half ball. The constant is the exact inverse of the tail's
half-radius prefactor. -/
private theorem weightedTailNorm_compl_unit_ball_le_tail_half
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    weightedTailNorm s
        ((Metric.ball (0 : Space d) 1)ᶜ.indicator (fun x => u (t, x))) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹) *
        tail s (1 / 2 : ℝ) 0 u t := by
  let B : Set (Space d) := Metric.ball (0 : Space d) 1
  let R : ℝ := 1 / 2
  let m : ℝ := (d : ℝ) + 2 * s
  let c : ℝ := (R ^ (2 * s))⁻¹
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < m := by dsimp [m]; linarith
  have hR : 0 < R := by norm_num [R]
  have hRle : R ≤ 1 := by norm_num [R]
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hc : 0 < c := by dsimp [c]; positivity
  have hcancel : ENNReal.ofReal c * ENNReal.ofReal (R ^ (2 * s)) = 1 := by
    rw [← ENNReal.ofReal_mul hc.le]
    have hmul : c * R ^ (2 * s) = 1 := by
      dsimp [c]
      exact inv_mul_cancel₀ hRpow.ne'
    rw [hmul]
    simp
  have hhalf : MeasurableSet (Metric.ball (0 : Space d) R) :=
    Metric.isOpen_ball.measurableSet
  have hpoint (x : Space d) :
      ENNReal.ofReal
          (|Bᶜ.indicator (fun y => u (t, y)) x| /
            (1 + ‖x‖) ^ m) ≤
        (Metric.ball (0 : Space d) R)ᶜ.indicator
          (fun y => ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ m)) x := by
    by_cases hx : x ∈ Bᶜ
    · have hdist : 1 ≤ dist x (0 : Space d) := le_of_not_gt hx
      have hnorm : 1 ≤ ‖x‖ := by simpa only [dist_zero_right] using hdist
      have hxhalf : x ∈ (Metric.ball (0 : Space d) R)ᶜ := by
        intro hball
        have hdist' : dist x (0 : Space d) < R := Metric.mem_ball.mp hball
        have hnorm' : ‖x‖ < R := by simpa only [dist_zero_right] using hdist'
        exact (not_le_of_gt (lt_of_lt_of_le hnorm' hRle)) hnorm
      have hden1 : 0 < (1 + ‖x‖) ^ m :=
        Real.rpow_pos_of_pos (by positivity) _
      have hnormpos : 0 < ‖x‖ := zero_lt_one.trans_le hnorm
      have hden2 : 0 < ‖x‖ ^ m := Real.rpow_pos_of_pos hnormpos _
      have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith) hm.le
      have hfrac : |u (t, x)| / (1 + ‖x‖) ^ m ≤
          |u (t, x)| / ‖x‖ ^ m := by
        apply (div_le_div_iff₀ hden1 hden2).2
        nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, x)))]
      simpa [Set.indicator, hx, hxhalf] using ENNReal.ofReal_le_ofReal hfrac
    · have hzero : ENNReal.ofReal
          (|Bᶜ.indicator (fun y => u (t, y)) x| / (1 + ‖x‖) ^ m) = 0 := by
        simp [Set.indicator, hx]
      rw [hzero]
      exact bot_le
  let F : ℝ≥0∞ :=
    ∫⁻ x in (Metric.ball (0 : Space d) R)ᶜ,
      ENNReal.ofReal (|u (t, x)| / ‖x‖ ^ m)
  have htailFormula : tail s R 0 u t = ENNReal.ofReal (R ^ (2 * s)) * F := by
    simp [tail, F, R, m, sub_zero]
  unfold weightedTailNorm
  calc
    _ ≤ ∫⁻ x,
        (Metric.ball (0 : Space d) R)ᶜ.indicator
          (fun y => ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ m)) x :=
      lintegral_mono hpoint
    _ = F := by rw [lintegral_indicator hhalf.compl]
    _ = ENNReal.ofReal c * tail s R 0 u t := by
      rw [htailFormula]
      calc
        F = (ENNReal.ofReal c * ENNReal.ofReal (R ^ (2 * s))) * F := by
          rw [hcancel, one_mul]
        _ = ENNReal.ofReal c * (ENNReal.ofReal (R ^ (2 * s)) * F) := by ac_rfl

/-- The actual weighted-tail function belongs to the same temporal `Lᵖ`
space whenever the local spatial `L²` norm is essentially bounded and the
actual half-radius ordinary tail belongs to `Lᵖ`. The proof keeps all norms
extended-valued, including at `p = ∞`, and does not assume global `L²` data. -/
theorem eLpNorm_weightedTailNorm_lt_top_of_local_mixed_top_two
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (hI : (volume : Measure ℝ) I < ∞) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hmixed : mixedLpNorm ∞ 2 I (Metric.ball (0 : Space d) 1) u < ∞)
    (htail : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞) :
    eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      ((volume : Measure ℝ).restrict I) < ∞ := by
  obtain ⟨Cnear, _, hnearSpatial⟩ :=
    weightedTailNorm_le_of_memLp_two hd hs
  let B : Set (Space d) := Metric.ball (0 : Space d) 1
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
  let T : ℝ → ℝ≥0∞ := fun t => tail s (1 / 2 : ℝ) 0 uModel t
  let W : ℝ → ℝ≥0∞ := fun t => weightedTailNorm s (fun x => uModel (t, x))
  have htailModelAE : (fun t => tail s (1 / 2 : ℝ) 0 u t) =ᵐ[μI] T := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s (1 / 2 : ℝ) 0 t ht
  have htailModelFinite : eLpNorm T p μI < ∞ := by
    calc
      eLpNorm T p μI = tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
        simpa only [tailTimeNorm, T] using (eLpNorm_congr_ae htailModelAE).symm
      _ < ∞ := htail
  have htailModelMeas : AEMeasurable T μI := by
    have hm := aemeasurable_tail_time s (1 / 2 : ℝ) 0 huModelMeas.aemeasurable
    exact hm.mono_measure Measure.restrict_le_self
  have htailModelStrong : AEStronglyMeasurable T μI :=
    htailModelMeas.aestronglyMeasurable
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let cnear : ℝ≥0∞ := ENNReal.ofReal Cnear * N
  let cfar : ℝ≥0∞ := ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹)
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
    have hfar := weightedTailNorm_compl_unit_ball_le_tail_half hd hs uModel t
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

end MathLeanDirichletHeatKernelBounds.Internal.Interior
