/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalCommutator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff

/-! The exact-radius regional far source as a genuine L²-in-time L²-in-space
field. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem separated_tail_source_le_ordinary_tail
    {s lambda Lambda R t : ℝ} (hs : 0 < s) (hR : 0 < R)
    {x₀ x : Space d} (hx : x ∈ Metric.ball x₀ (R / 2))
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) {u : SpaceTime d → ℝ}
    (hsource : IntegrableOn (fun y => (1 - (fun _ : Space d => (0 : ℝ)) y) *
      u (t, y) * (K t x y).toReal) (Metric.ball x₀ R)ᶜ volume)
    (hhalf : (∫⁻ y in (Metric.ball x₀ (R / 2))ᶜ,
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) < ∞) :
    |separatedTailSource K (Metric.ball x₀ R) (ballCutoff x₀ R hR) u t x| ≤
      (Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * ((R / 2) ^ (2 * s))⁻¹) *
        (tail s (R / 2) x₀ u t).toReal := by
  let radial (r : ℝ) := ∫⁻ y in (Metric.ball x₀ r)ᶜ,
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
  have hradial : radial R ≤ radial (R / 2) :=
    lintegral_mono_set (compl_subset_compl.mpr (Metric.ball_subset_ball (by linarith)))
  have hr2 : 2 * R / 2 = R := by ring
  have hr4 : 2 * R / 4 = R / 2 := by ring
  have hExterior :=
    MathLeanDirichletHeatKernelBounds.Internal.exteriorCutoffSource_abs_le_tail_integral
      hs hK hlambda hLambda x₀ (2 * R) (by positivity) (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) u t x (by simpa only [hr4] using hx)
      (by simpa only [hr2] using hsource)
      (by simpa only [hr2, radial] using hradial.trans_lt hhalf)
  have hExterior' : |exteriorCutoffSource K (Metric.ball x₀ R) (fun _ => 0) u t x| ≤
      Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (radial R).toReal := by
    simpa only [hr2, radial] using hExterior
  have hcutoff := ballCutoff_mem_Icc x₀ R hR x
  have hsourceEq :
      separatedTailSource K (Metric.ball x₀ R) (ballCutoff x₀ R hR) u t x =
        ballCutoff x₀ R hR x * exteriorCutoffSource K (Metric.ball x₀ R) (fun _ => 0) u t x := by
    simp only [separatedTailSource, exteriorCutoffSource, sub_zero, one_mul]
  have hscale : 0 < (R / 2) ^ (2 * s) := Real.rpow_pos_of_pos (half_pos hR) _
  have htail : (radial (R / 2)).toReal =
      ((R / 2) ^ (2 * s))⁻¹ * (tail s (R / 2) x₀ u t).toReal := by
    rw [tail, ENNReal.toReal_mul, ENNReal.toReal_ofReal hscale.le]
    field_simp [hscale.ne']
    rfl
  calc
    _ ≤ |exteriorCutoffSource K (Metric.ball x₀ R) (fun _ => 0) u t x| := by
      rw [hsourceEq, abs_mul, abs_of_nonneg hcutoff.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hcutoff.2
    _ ≤ Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (radial R).toReal := hExterior'
    _ ≤ Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (radial (R / 2)).toReal :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hhalf.ne hradial)
        (mul_nonneg (hlambda.le.trans hLambda) (Real.rpow_nonneg (by norm_num) _))
    _ = _ := by rw [htail]; ring

/-- The exact-radius separated far source is an actual L²-in-time L²-in-space
field when the original ordinary tail has that time regularity. The common
a.e.-time event still represents the scalar source and pairs with every
zero-exterior energy test. -/
theorem ballCutoff_farSource_L2_exactRadius
    {lambdaPrime LambdaPrime : ℝ}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (hEquarter : E ⊆ Metric.ball x₀ (R / 4))
    (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ Set.univ)))
    (Kprime : Kernel d)
    (hKprime : IsEllipticKernel s lambdaPrime LambdaPrime Kprime)
    (hlambda : 0 < lambdaPrime) (hLambda : lambdaPrime ≤ LambdaPrime)
    (htail : (∫⁻ t in I, weightedTailNorm s (fun y => u (t, y))) < ∞)
    (htailL2 : MemLp
      (fun t => (tail s (R / 2) x₀ u t).toReal) 2 (volume.restrict I)) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict E)) 2 (volume.restrict I),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict E]
          fun x => separatedTailSource Kprime (Metric.ball x₀ R)
            (ballCutoff x₀ R hR) u t x) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ v : HsZero d s E,
        IntegrableOn
            (fun x => separatedTailSource Kprime (Metric.ball x₀ R)
              (ballCutoff x₀ R hR) u t x * energyTestRep v x)
            E volume ∧
          ⟪k t, HsZero.toL2Domain s E v⟫_ℝ =
            ∫ x in E, separatedTailSource Kprime (Metric.ball x₀ R)
              (ballCutoff x₀ R hR) u t x * energyTestRep v x) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μE : Measure (Space d) := (volume : Measure (Space d)).restrict E
  have hEfinite : (volume : Measure (Space d)) E < ∞ :=
    lt_of_le_of_lt (measure_mono hEquarter) measure_ball_lt_top
  let : IsFiniteMeasure μE := isFiniteMeasure_restrict.mpr hEfinite.ne
  let Cvol : ℝ := Real.sqrt (μE Set.univ).toReal
  have hfactor :
      (measureUnivNNReal μE : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = Cvol := by
    rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
    have hmeasure : (measureUnivNNReal μE : ℝ) = (μE Set.univ).toReal := by
      rfl
    dsimp [Cvol]
    rw [hmeasure]
  have hEsevenEighths : E ⊆ Metric.ball x₀ (7 * R / 8) :=
    hEquarter.trans (Metric.ball_subset_ball (by nlinarith [hR]))
  obtain ⟨_, _, hfar⟩ :=
    ballCutoff_farSource_exactRadius hd s hs E hE x₀ R hR hEsevenEighths
  have hLambdaNonneg : 0 ≤ LambdaPrime := le_trans hlambda.le hLambda
  obtain ⟨k₀, hk₀integrable, hk₀rep, hk₀pair, _, _⟩ :=
    hfar I u Kprime LambdaPrime hKprime.1 hLambdaNonneg
      (fun t x y hxy => (hKprime.2.2 t x y hxy).2) hu htail
  let huAEMeasurable := hu.aemeasurable
  let w := huAEMeasurable.mk u
  have hw : Measurable w := huAEMeasurable.measurable_mk
  have hslice := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) huAEMeasurable.ae_eq_mk
  have hweightedMeasurable : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y))) μI := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hslice] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume] (fun y => w (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have hweightedFiniteAE : ∀ᵐ t ∂μI,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' hweightedMeasurable htail.ne
  have hsliceMeasurable : ∀ᵐ t ∂μI,
      AEMeasurable (fun y => u (t, y))
        (volume.restrict (Metric.ball x₀ R)ᶜ) := by
    filter_upwards [hslice] with t ht
    have hwSlice : Measurable (fun y : Space d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    apply hwSlice.aemeasurable.restrict.congr
    have hslice' : (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂(volume : Measure (Space d)), w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using ht.mono (fun y hy => hy.symm)
    exact ae_restrict_of_ae hslice'
  have hseparation : ∀ x ∈ Metric.ball x₀ (R / 2),
      ∀ y ∈ (Metric.ball x₀ R)ᶜ, R / 2 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < R / 2 := hx
    have hy' : R ≤ dist y x₀ := le_of_not_gt hy
    have htriangle := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at htriangle
    linarith only [hx', hy', htriangle]
  have hzeroIcc : ∀ y : Space d, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => ⟨le_rfl, by norm_num⟩
  have hsourceIntegrableAE : ∀ᵐ t ∂μI,
      ∀ x ∈ Metric.ball x₀ (R / 2),
        IntegrableOn
          (fun y => (1 - (fun _ : Space d => (0 : ℝ)) y) *
            u (t, y) * (Kprime t x y).toReal)
          (Metric.ball x₀ R)ᶜ volume := by
    filter_upwards [hsliceMeasurable, hweightedFiniteAE] with t hut ht
    exact MathLeanDirichletHeatKernelBounds.Internal.exteriorCutoffSource_integrable
      hd hs hKprime hlambda hLambda
      (Metric.ball x₀ (R / 2)) (Metric.ball x₀ R) Metric.isBounded_ball
      Metric.isOpen_ball.measurableSet (R / 2) (by positivity) hseparation
      (fun _ => 0) measurable_const hzeroIcc u t hut ht
  let radialTail : ℝ → ℝ → ℝ≥0∞ := fun ρ t =>
    ∫⁻ y in (Metric.ball x₀ ρ)ᶜ,
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
  have hsingletonSeparation : ∀ x ∈ ({x₀} : Set (Space d)),
      ∀ y ∈ (Metric.ball x₀ (R / 2))ᶜ, R / 2 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
    subst x
    have hy' : R / 2 ≤ dist y x₀ := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using hy'
  have hradialHalfFiniteAE : ∀ᵐ t ∂μI, radialTail (R / 2) t < ∞ := by
    filter_upwards [hweightedFiniteAE] with t ht
    have hradial := MathLeanDirichletHeatKernelBounds.Internal.separated_exterior_tail_finite
      hd s hs ({x₀} : Set (Space d)) (Metric.ball x₀ (R / 2))
      Bornology.isBounded_singleton Metric.isOpen_ball.measurableSet
      (R / 2) (by positivity) hsingletonSeparation
      (fun y => u (t, y)) ht x₀ (Set.mem_singleton x₀)
    simpa only [radialTail, norm_sub_rev] using hradial
  let Ckernel : ℝ := LambdaPrime * (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let Csource : ℝ := Ckernel * ((R / 2) ^ (2 * s))⁻¹
  let Cmajor : ℝ := Cvol * Csource
  have hCkernel : 0 ≤ Ckernel := by
    dsimp [Ckernel]
    exact mul_nonneg hLambdaNonneg (Real.rpow_nonneg (by norm_num) _)
  have hCsource : 0 ≤ Csource := by
    dsimp [Csource]
    exact mul_nonneg hCkernel (inv_nonneg.mpr (Real.rpow_nonneg (half_pos hR).le _))
  have hnormMajorant : ∀ᵐ t ∂μI,
      ‖k₀ t‖ ≤ Cmajor * ‖(tail s (R / 2) x₀ u t).toReal‖ := by
    filter_upwards [hk₀rep, hsourceIntegrableAE, hradialHalfFiniteAE] with t hrep hsourceAt hhalfAt
    have hpoint : ∀ᵐ x ∂μE,
        ‖k₀ t x‖ ≤ Csource * (tail s (R / 2) x₀ u t).toReal := by
      filter_upwards [hrep, ae_restrict_mem hE] with x hxrep hx
      rw [hxrep, Real.norm_eq_abs]
      have hxh := Metric.ball_subset_ball (by linarith only [hR] : R / 4 ≤ R / 2) (hEquarter hx)
      exact separated_tail_source_le_ordinary_tail hs hR hxh hKprime hlambda hLambda
        (hsourceAt x hxh) hhalfAt
    have hLpBound := Lp.norm_le_of_ae_bound
      (μ := μE) (p := (2 : ℝ≥0∞))
      (C := Csource * (tail s (R / 2) x₀ u t).toReal)
      (mul_nonneg hCsource ENNReal.toReal_nonneg) hpoint
    calc
      ‖k₀ t‖ ≤
          (measureUnivNNReal μE : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
            (Csource * (tail s (R / 2) x₀ u t).toReal) := hLpBound
      _ = Cvol * (Csource * (tail s (R / 2) x₀ u t).toReal) := by
        rw [hfactor]
      _ = Cmajor * ‖(tail s (R / 2) x₀ u t).toReal‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        dsimp [Cmajor]
        ring
  have hk₀MemLp : MemLp k₀ 2 μI :=
    MemLp.of_le_mul (c := Cmajor) htailL2 hk₀integrable.aestronglyMeasurable
      hnormMajorant
  let k : Lp (Lp ℝ 2 μE) 2 μI := hk₀MemLp.toLp k₀
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [hk₀MemLp.coeFn_toLp, hk₀rep] with t htk hrep
    change ((hk₀MemLp.toLp k₀ t : Lp ℝ 2 μE) : Space d → ℝ) =ᵐ[μE]
      fun x => separatedTailSource Kprime (Metric.ball x₀ R)
        (ballCutoff x₀ R hR) u t x
    rw [htk]
    exact hrep
  · filter_upwards [hk₀MemLp.coeFn_toLp, hk₀pair] with t htk hpair
    intro v
    have htk' : k t = k₀ t := by
      simpa only [k] using htk
    rw [htk']
    exact hpair v

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
