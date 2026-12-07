/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffNearBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating and restricting the actual weighted cutoff bounds used in Caccioppoli estimates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal Interval InnerProductSpace

theorem caccioppoli_weighted_error_le {a b e : ℝ} (he : e ∈ Icc a b)
    {θ g : ℝ → ℝ} (hθ : Continuous θ) (hθ₁ : ∀ t, θ t ≤ 1)
    (hg : Integrable g (volume.restrict (Ioo a b))) (hg₀ : ∀ t, 0 ≤ g t) :
    (∫ t in a..e, θ t * g t) ≤ ∫ t in Ioo a b, g t := by
  have hsub : Ioo a e ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le he.2⟩
  have hμ := Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl
  have hgSub : IntegrableOn g (Ioo a e) volume := hg.mono_measure hμ
  have hMul := IntegrableOn.continuousOn_mul_of_subset hθ.continuousOn hgSub
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo]
  exact (integral_mono_ae hMul hgSub
    (Eventually.of_forall fun t => mul_le_of_le_one_left (hg₀ t) (hθ₁ t))).trans
    (integral_mono_measure hμ (Eventually.of_forall hg₀) hg)

theorem caccioppoli_cutoff_derivative_le {a b e M : ℝ} (he : e ∈ Icc a b)
    {θ trace mass : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hTrace : ContinuousOn trace (Icc a b))
    (hTrace0 : ∀ t, 0 ≤ trace t) (hM : 0 ≤ M) (hDeriv : ∀ t, |deriv θ t| ≤ 2 * M)
    (hMass : Integrable mass (volume.restrict (Ioo a b))) (hMass0 : ∀ t, 0 ≤ mass t)
    (hTraceMass : ∀ᵐ t ∂volume.restrict (Ioo a b), trace t ≤ mass t / 2) :
    (∫ t in a..e, deriv θ t * trace t) ≤ M * ∫ t in Ioo a b, mass t := by
  have hsub : Ioo a e ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le he.2⟩
  have hμ := Measure.restrict_mono (μ := (volume : Measure ℝ)) hsub le_rfl
  have hTraceInt : IntegrableOn trace (Icc a e) volume :=
    (hTrace.mono (Icc_subset_Icc le_rfl he.2)).integrableOn_compact isCompact_Icc
  have hLeft := IntegrableOn.continuousOn_mul_of_subset hθ.continuous_deriv_one.continuousOn
    (hTraceInt.mono_set Ioo_subset_Icc_self) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hPoint : ∀ᵐ t ∂volume.restrict (Ioo a e), deriv θ t * trace t ≤ M * mass t := by
    filter_upwards [ae_mono hμ hTraceMass] with t ht
    calc
      _ ≤ (2 * M) * trace t :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hDeriv t)) (hTrace0 t)
      _ ≤ (2 * M) * (mass t / 2) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  simp only [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ t in Ioo a e, M * mass t :=
      integral_mono_ae hLeft ((hMass.const_mul M).mono_measure hμ) hPoint
    _ = M * ∫ t in Ioo a e, mass t := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_measure hμ (Eventually.of_forall hMass0) hMass) hM

theorem caccioppoli_trace_derivative_le {a b e M total : ℝ} (he : e ∈ Icc a b)
    {H : Type*} [NormedAddCommGroup H] {h : ℝ → H} {θ mass : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hh : ContinuousOn h (Icc a b))
    (hM : 0 ≤ M) (hDeriv : ∀ t, |deriv θ t| ≤ 2 * M)
    (hMass : Integrable mass (volume.restrict (Ioo a b))) (hMass0 : ∀ t, 0 ≤ mass t)
    (hTraceMass : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ^ 2 ≤ mass t)
    (hTotal : (∫ t in Ioo a b, mass t) = total) :
    (∫ t in a..e, deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) ≤ M * total := by
  have hHalf : ∀ᵐ t ∂volume.restrict (Ioo a b), (1 / 2 : ℝ) * ‖h t‖ ^ 2 ≤ mass t / 2 := by
    filter_upwards [hTraceMass] with t ht
    linarith only [ht]
  rw [← hTotal]
  exact caccioppoli_cutoff_derivative_le he hθ (trace := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2)
    (continuousOn_const.mul (hh.norm.pow 2)) (fun _ => by positivity) hM hDeriv hMass hMass0 hHalf

theorem caccioppoli_trace_sup {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {h : ℝ → H} (hh : ContinuousOn h (Icc a b)) :
    0 ≤ traceWeightedSup a b χ h ∧
      ∃ t ∈ Icc a b, traceWeightedSup a b χ h = χ t ^ 2 * ((1 / 2 : ℝ) * ‖h t‖ ^ 2) := by
  obtain ⟨hNonneg, _, t, ht, hEq⟩ := traceWeightedSup_spec hab χ hχ h hh
  refine ⟨hNonneg, t, ht, hEq.trans ?_⟩
  ring

/-- The integrated form is nonnegative on the entire strip and the
weighted balance bounds its sum with the endpoint trace. -/
theorem caccioppoli_endpoint_trace_energy {a b bound X Y : ℝ}
    {trace form : ℝ → ℝ} (hab : a ≤ b)
    (hTrace : ∀ t ∈ Icc a b, 0 ≤ trace t)
    (hForm : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ form t)
    (hBalance : ∀ e ∈ Icc a b, trace e + (∫ t in a..e, form t) ≤ bound)
    (hSup : ∃ t ∈ Icc a b, X = trace t) (hFormEnergy : Y ≤ ∫ t in Ioo a b, form t) :
    X ≤ bound ∧ Y ≤ bound := by
  obtain ⟨e, he, hXe⟩ := hSup
  have hsub : Ioo a e ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le he.2⟩
  have hFormNonneg : 0 ≤ ∫ t in a..e, form t := by
    rw [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hForm)
  have hRight := hBalance b (right_mem_Icc.mpr hab)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hRight
  exact ⟨hXe.trans_le ((le_add_of_nonneg_right hFormNonneg).trans (hBalance e he)),
    hFormEnergy.trans ((le_add_of_nonneg_left (hTrace b (right_mem_Icc.mpr hab))).trans hRight)⟩

theorem caccioppoli_source_cutoff_integral {d : ℕ} {a e : ℝ} {E D : Set (Space d)}
    (hD : MeasurableSet D) (hED : E ⊆ D) {θ : ℝ → ℝ} {ξ : Space d → ℝ}
    (hξzero : ∀ x ∈ D \ E, ξ x = 0) (f v : SpaceTime d → ℝ) :
    (∫ z in Ioo a e ×ˢ D, θ z.1 * (f z * (ξ z.2 ^ 2 * v z))) =
      ∫ z in Ioo a e ×ˢ E, (ξ z.2 * f z) * (θ z.1 * (ξ z.2 * v z)) := by
  have hT : MeasurableSet (Ioo a e ×ˢ D) := measurableSet_Ioo.prod hD
  have hST : Ioo a e ×ˢ E ⊆ Ioo a e ×ˢ D := prod_mono Subset.rfl hED
  have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := (volume : Measure (SpaceTime d))) (f := fun z => θ z.1 * (f z * (ξ z.2 ^ 2 * v z)))
    hT hST
    (fun z hz => by
      have hx : z.2 ∈ D \ E := ⟨hz.1.2, fun he => hz.2 ⟨hz.1.1, he⟩⟩
      simp [hξzero _ hx])
  calc
    _ = ∫ z in Ioo a e ×ˢ E, θ z.1 * (f z * (ξ z.2 ^ 2 * v z)) := h
    _ = _ := by
      congr 1
      funext z
      ring

theorem caccioppoli_cutoff_source_bound {d : ℕ} {a e R G C L S : ℝ}
    {x₀ : Space d} {Ω : Set (Space d)} (hR : 0 < R) (hΩ : MeasurableSet Ω)
    (f v : SpaceTime d → ℝ) {χ : ℝ → ℝ} {test : ℝ}
    (hTest : test = ∫ z in Ioo a e ×ˢ (Ω ∩ Metric.ball x₀ (7 * R / 8)),
      (ballCutoff x₀ R hR z.2 * f z) * (χ z.1 ^ 2 * (ballCutoff x₀ R hR z.2 * v z)))
    (hBound : |test| ≤ G + C * L) (hLS : L ≤ S) (hC : 0 ≤ C) :
    (∫ z in Ioo a e ×ˢ (Ω ∩ Metric.ball x₀ R),
      χ z.1 ^ 2 * (f z * (ballCutoff x₀ R hR z.2 ^ 2 * v z))) ≤ G + C * S := by
  have hSub : Ω ∩ Metric.ball x₀ (7 * R / 8) ⊆ Ω ∩ Metric.ball x₀ R :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  have hZero : ∀ x ∈ (Ω ∩ Metric.ball x₀ R) \ (Ω ∩ Metric.ball x₀ (7 * R / 8)),
      ballCutoff x₀ R hR x = 0 := by
    intro x hx
    refine Function.notMem_support.mp fun hx' => hx.2 ⟨hx.1.1, ?_⟩
    rw [ballCutoff_support] at hx'
    exact Metric.ball_subset_ball (by linarith only [hR]) hx'
  rw [caccioppoli_source_cutoff_integral (hΩ.inter Metric.isOpen_ball.measurableSet)
    hSub (θ := fun t => χ t ^ 2) hZero f v, ← hTest]
  exact (le_abs_self _).trans (hBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLS hC)))

theorem caccioppoli_cutoff_inner_data {d : ℕ} {s : ℝ} {a b R : ℝ} {x₀ : Space d}
    (hR : 0 < R) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ Ioo a b) (hχone : ∀ t ∈ J, χ t = 1)
    {v : SpaceTime d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b ×ˢ univ))) :
    let B := Metric.ball x₀ (R / 2)
    let ξ := ballCutoff x₀ R hR
    let vcut : SpaceTime d → ℝ := fun z => ξ z.2 * v z
    mixedLpNorm ∞ 2 J B v ≤ mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => (χ z.1) ^ 2 * vcut z) ∧
      (∫⁻ t in J, fractionalEnergy s B B (fun x => v (t, x))) ≤
        traceWeightedEnergy s a b χ vcut := by
  intro B ξ vcut
  let w : SpaceTime d → ℝ := fun z => (χ z.1) ^ 2 * vcut z
  have hw : AEStronglyMeasurable w (volume.restrict (Ioo a b ×ˢ univ)) :=
    ((hχ.pow 2).comp continuous_fst).aestronglyMeasurable.mul
      (((ballCutoff_contDiff x₀ R hR).continuous.comp continuous_snd).aestronglyMeasurable.mul hv)
  have hwEq : v =ᵐ[volume.restrict (J ×ˢ B)] w := by
    filter_upwards [ae_restrict_mem (hJ.prod Metric.isOpen_ball.measurableSet)] with z hz
    simp only [w, vcut, hχone _ hz.1, one_pow, one_mul,
      show ξ z.2 = 1 from ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hz.2)]
  refine ⟨?_, ?_⟩
  · rw [mixedLpNorm_congr_ae ∞ 2 J B hwEq]
    exact mixedLpNorm_mono_of_aestronglyMeasurable ∞ 2 hJI (subset_univ B) hw
  · unfold traceWeightedEnergy
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hJI)
    filter_upwards [ae_restrict_mem hJ] with t ht
    simpa only [hχone t ht, one_pow, ENNReal.ofReal_one, one_mul, vcut] using
      ballCutoff_controls_inner_regionalEnergy x₀ R hR (fun x => v (t, x))

theorem caccioppoli_ball_inner_bounds {d : ℕ} {s a b R : ℝ}
    {x₀ : Space d} {E : Set (Space d)} (hR : 0 < R) (hab : a ≤ b) (hE : MeasurableSet E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ₀ : ∀ t, 0 ≤ χ t) (hχ₁ : ∀ t, χ t ≤ 1)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ Ioo a b) (hχone : ∀ t ∈ J, χ t = 1)
    {v : SpaceTime d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b ×ˢ univ)))
    (U : ParabolicEnergy d s E (Ioo a b))
    (hU : ParabolicEnergy.Represents U (fun z => ballCutoff x₀ R hR z.2 * v z))
    {h : ℝ → Lp ℝ 2 (volume.restrict E)} (hh : ContinuousOn h (Icc a b))
    (hTrace : ∀ᵐ t ∂volume.restrict (Ioo a b), HsZero.toL2Domain s E (U.val.1 t) = h t) :
    (mixedLpNorm ∞ 2 J (Metric.ball x₀ (R / 2)) v) ^ 2 ≤
      ENNReal.ofReal (2 * traceWeightedSup a b χ h) ∧
    (∫⁻ t in J, fractionalEnergy s (Metric.ball x₀ (R / 2))
      (Metric.ball x₀ (R / 2)) (fun x => v (t, x))) ≤
      traceWeightedEnergy s a b χ (fun z => ballCutoff x₀ R hR z.2 * v z) := by
  obtain ⟨hNorm, hEnergy⟩ := caccioppoli_cutoff_inner_data (s := s) hR hχ hJ hJI hχone hv
  refine ⟨(pow_le_pow_left' hNorm 2).trans ?_, hEnergy⟩
  exact parabolicEnergy_traceWeighted_mixedLpNorm_sq_le hE hab U _ hU h hh hTrace χ hχ hχ₀ hχ₁

theorem caccioppoli_level_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hu : MemLp u 2 μ) :
    MemLp (fun z => levelPositivePart κ (u z)) 2 μ := by
  apply MemLp.of_le_mul (c := 1) hu
    ((levelPositivePart_lipschitz κ).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  filter_upwards [] with z
  simpa only [Real.norm_eq_abs, one_mul] using Interior.levelPositivePart_abs_le_abs κ (u z) hκ

private theorem caccioppoli_eLpNorm_sq_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hnorm : eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    have h := hf.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)]
  simp only [Real.norm_eq_abs, sq_abs]

theorem caccioppoli_mass_error_data {d : ℕ} {I : Set ℝ} {B : Set (Space d)}
    {v : SpaceTime d → ℝ} (hv : MemLp v 2 (volume.restrict (I ×ˢ B)))
    {T : ℝ → ℝ} (hT : MemLp T 2 (volume.restrict I)) (b : ℝ) :
    let mass : ℝ → ℝ := fun t => ∫ x in B, v (t, x) ^ 2
    Integrable mass (volume.restrict I) ∧
      (∫ t in I, mass t) = (eLpNorm v 2 (volume.restrict (I ×ˢ B))).toReal ^ 2 ∧
      (∫ t in I, (mass t + b * T t ^ 2)) =
        (eLpNorm v 2 (volume.restrict (I ×ˢ B))).toReal ^ 2 +
          b * (eLpNorm T 2 (volume.restrict I)).toReal ^ 2 := by
  intro mass
  have hvSq : Integrable (fun z => v z ^ 2) (volume.restrict (I ×ˢ B)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.integrable_sq
  have hTSq : Integrable (fun t => T t ^ 2) (volume.restrict I) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hT.integrable_sq
  have hvProd := hvSq
  rw [spacetime_restrict_eq_prod] at hvProd
  have hm : Integrable mass (volume.restrict I) := hvProd.integral_prod_left
  have hmeq : (∫ t in I, mass t) = (eLpNorm v 2 (volume.restrict (I ×ˢ B))).toReal ^ 2 := by
    rw [← integral_prod _ hvProd, ← spacetime_restrict_eq_prod,
      caccioppoli_eLpNorm_sq_eq_integral v hv]
  refine ⟨hm, hmeq, ?_⟩
  rw [integral_add hm (hTSq.const_mul _), integral_const_mul, hmeq,
    caccioppoli_eLpNorm_sq_eq_integral T hT]

theorem caccioppoli_weighted_form_nonneg {d : ℕ} {s a b lambda Lambda : ℝ}
    (hd : 0 < d) {E : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {U : ParabolicEnergy d s E (Ioo a b)} {v : SpaceTime d → ℝ}
    (hU : ParabolicEnergy.Represents U v) {θ : ℝ → ℝ} (hθ : ∀ t, 0 ≤ θ t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      0 ≤ θ t * energyForm K t (fun x => v (t, x)) (fun x => v (t, x)) := by
  filter_upwards [hU.2] with t ht
  have h := Hs.memHs_rep s (U.val.1 t : Hs d s)
  have hv : MemHs s (fun x => v (t, x)) := by
    refine ⟨(memLp_congr_ae ht).mp h.1, ?_⟩
    rw [← fractionalEnergy_congr_ae s univ univ ht]
    exact h.2
  exact mul_nonneg (hθ t) ((mul_nonneg (by positivity) ENNReal.toReal_nonneg).trans
    (energyForm_lower_bound hd hK hlambda hLambda t (fun x => v (t, x)) hv))

theorem caccioppoli_ofReal_mul_norm_sq {c : ℝ} (hc : 0 ≤ c) {E : ℝ≥0∞} (hE : E < ∞) :
    ENNReal.ofReal (c * E.toReal ^ 2) = ENNReal.ofReal c * E ^ 2 := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE.ne]

theorem caccioppoli_ofReal_sum_bound {A B E : ℝ≥0∞} {X C : ℝ}
    (hX : 0 ≤ X) (hE : E < ∞) (hA : A ≤ ENNReal.ofReal X) (hB : B ≤ E)
    (h : X + E.toReal ≤ C) :
    A + B ≤ ENNReal.ofReal C := by
  calc
    _ ≤ ENNReal.ofReal X + E := add_le_add hA hB
    _ = ENNReal.ofReal (X + E.toReal) := by
      rw [ENNReal.ofReal_add hX ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE.ne]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

theorem caccioppoli_ofReal_three_cost {A B F E : ℝ≥0∞} {a b c X C : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A < ∞) (hB : B < ∞) (hF : F < ∞)
    (hX : 0 ≤ X) (hE : E < ∞) {N Y : ℝ≥0∞} (hN : N ≤ ENNReal.ofReal X) (hY : Y ≤ E)
    (h : X + E.toReal ≤ C * (a * A.toReal ^ 2 + b * B.toReal ^ 2 + c * F.toReal ^ 2)) :
    N + Y ≤ ENNReal.ofReal C *
      (ENNReal.ofReal a * A ^ 2 + ENNReal.ofReal b * B ^ 2 + ENNReal.ofReal c * F ^ 2) := by
  have hm : 0 ≤ a * A.toReal ^ 2 := by positivity
  have ht : 0 ≤ b * B.toReal ^ 2 := by positivity
  have hf : 0 ≤ c * F.toReal ^ 2 := by positivity
  have hbound := caccioppoli_ofReal_sum_bound hX hE hN hY h
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (add_nonneg hm ht) hf, ENNReal.ofReal_add hm ht,
    caccioppoli_ofReal_mul_norm_sq ha hA, caccioppoli_ofReal_mul_norm_sq hb hB,
    caccioppoli_ofReal_mul_norm_sq hc hF] at hbound
  exact hbound

theorem caccioppoli_ball_geometry {d : ℕ} {s b R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x₀ : Space d) (Ω : Set (Space d)) :
    let a := b - R ^ (2 * s)
    let I := Ioo a b
    let J := Ioo (b - (R / 2) ^ (2 * s)) b
    let B := Metric.ball x₀ R
    let D := Ω ∩ B
    let E := Ω ∩ Metric.ball x₀ (7 * R / 8)
    a < b ∧ J ⊆ I ∧ E ⊆ B ∧ E ⊆ D ∧ B \ D = B \ Ω := by
  intro a I J B D E
  have ha : a < b := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hJ : J ⊆ I :=
    Ioo_subset_Ioo
      (sub_le_sub_left (Real.rpow_le_rpow (half_pos hR).le (half_le_self hR.le)
        (by positivity)) b) le_rfl
  have hEB : E ⊆ B := inter_subset_right.trans (Metric.ball_subset_ball (by linarith only [hR]))
  refine ⟨ha, hJ, hEB, fun x hx => ⟨hx.1, hEB hx⟩, ?_⟩
  ext x
  simp [B, D]

theorem caccioppoli_coefficient_two {A B M T : ℝ} (hBA : B ≤ A) (hT : 0 ≤ T) :
    A * M + B * T ≤ A * (M + T) := by
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hBA hT)

theorem caccioppoli_coefficient_three {A B C D M T F : ℝ}
    (hA : A ≤ D) (hB : B ≤ D) (hC : C ≤ D) (hM : 0 ≤ M) (hT : 0 ≤ T) (hF : 0 ≤ F) :
    A * M + B * T + C * F ≤ D * (M + T + F) := by
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA hM)
    (mul_le_mul_of_nonneg_right hB hT)) (mul_le_mul_of_nonneg_right hC hF)

private theorem squaredCutoff_deriv_bound
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (A : ℝ) (hA : 0 ≤ A) (hderiv : ∀ t, |deriv χ t| ≤ A) :
    ∀ t, |deriv (fun t => χ t ^ 2) t| ≤ 2 * A := by
  intro t
  have hd : HasDerivAt (fun t => χ t ^ 2)
      (2 * χ t * deriv χ t) t := by
    have hder := (hχ.differentiable (by simp) t).hasDerivAt.pow 2
    have hfun : (χ ^ 2 : ℝ → ℝ) = (fun r => χ r ^ 2) := by
      ext r
      simp only [Pi.pow_apply]
    rw [hfun] at hder
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hder
  have hfactor : 0 ≤ 2 * χ t := mul_nonneg (by norm_num) (hχ0 t)
  have hfirst : (2 * χ t) * |deriv χ t| ≤ (2 * χ t) * A :=
    mul_le_mul_of_nonneg_left (hderiv t) hfactor
  have hχscaled : 2 * χ t ≤ 2 := by
    linarith only [hχ1 t]
  have hsecond : (2 * χ t) * A ≤ 2 * A :=
    mul_le_mul_of_nonneg_right hχscaled hA
  calc
    |deriv (fun t => χ t ^ 2) t| = (2 * χ t) * |deriv χ t| := by
      rw [hd.deriv, abs_mul, abs_of_nonneg hfactor]
    _ ≤ (2 * χ t) * A := hfirst
    _ ≤ 2 * A := hsecond

/-- The square of a rising cutoff keeps the unit range and doubles the
derivative bound. -/
theorem caccioppoli_squared_cutoff {a M : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ₀ : ∀ t, 0 ≤ χ t) (hχ₁ : ∀ t, χ t ≤ 1)
    (ha : χ a = 0) (hM : 0 ≤ M) (hDeriv : ∀ t, |deriv χ t| ≤ M) :
    let θ : ℝ → ℝ := fun t => χ t ^ 2
    ContDiff ℝ 1 θ ∧ (∀ t, 0 ≤ θ t) ∧ (∀ t, θ t ≤ 1) ∧
      θ a = 0 ∧ ∀ t, |deriv θ t| ≤ 2 * M := by
  intro θ
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  refine ⟨hχ'.pow 2, fun _ => sq_nonneg _, fun t => ?_, by simp [θ, ha], ?_⟩
  · exact (pow_le_pow_left₀ (hχ₀ t) (hχ₁ t) 2).trans_eq (one_pow 2)
  · exact squaredCutoff_deriv_bound χ hχ hχ₀ hχ₁ M hM hDeriv

theorem caccioppoli_absorb
    {lambda ε X Y D : ℝ} (hlambda : 0 < lambda)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hεX : ε ≤ 1 / 16) (hεY : ε ≤ lambda / 16)
    (hX : X ≤ D + ε * (2 * X + Y))
    (hY : (lambda / 2) * Y ≤ D + ε * (2 * X + Y)) :
    2 * X + Y ≤ (8 + 8 / lambda) * D := by
  have hsum0 := add_le_add hX hY
  have hsmallX : 4 * ε * X ≤ X / 4 := by
    have hm := mul_le_mul_of_nonneg_right hεX hX0
    nlinarith only [hm]
  have hsmallY : 2 * ε * Y ≤ (lambda / 8) * Y :=
    mul_le_mul_of_nonneg_right (by linarith only [hεY]) hY0
  have hlambdaY0 : 0 ≤ lambda * Y := mul_nonneg hlambda.le hY0
  have hsum : X + (lambda / 2) * Y ≤ 4 * D := by
    nlinarith only [hsum0, hsmallX, hsmallY, hlambdaY0, hX0]
  have hYbound : Y ≤ (8 / lambda) * D := by
    have hlambdaY : lambda * Y ≤ 8 * D := by
      nlinarith only [hsum, hX0]
    have hdiv : Y ≤ (8 * D) / lambda :=
      (le_div_iff₀ hlambda).2 (by simpa only [mul_comm] using hlambdaY)
    calc
      Y ≤ (8 * D) / lambda := hdiv
      _ = (8 / lambda) * D := by ring
  have hXbound : X ≤ 4 * D := by
    have hterm : 0 ≤ (lambda / 2) * Y :=
      mul_nonneg (by positivity) hY0
    linarith only [hsum, hterm]
  nlinarith only [hXbound, hYbound]

theorem caccioppoli_radius_error_factor {d : ℕ} {R s A B M T : ℝ} (hR : 0 < R) :
    A * R ^ (-2 * s) * M + B * R ^ (-2 * s) * (M + R ^ (d : ℝ) * T) =
      (A + B) * (R ^ (-2 * s) * M) + B * (R ^ ((d : ℝ) - 2 * s) * T) := by
  have hPow : R ^ (-2 * s) * R ^ (d : ℝ) = R ^ ((d : ℝ) - 2 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc
    _ = (A + B) * (R ^ (-2 * s) * M) + B * ((R ^ (-2 * s) * R ^ (d : ℝ)) * T) := by ring
    _ = _ := by rw [hPow]

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
