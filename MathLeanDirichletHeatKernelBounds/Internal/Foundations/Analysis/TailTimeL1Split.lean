/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! A same-center radius split for the extended ordinary tail, with the local
piece charged to the actual L¹ mass in the containing ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- Split the ordinary tail at a larger radius. The exterior contribution has
its exact scale factor, while the intervening annulus is paid for by the
un-normalized L¹ mass in the larger ball. -/
theorem tail_le_radius_split_add_ball_mass
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x₀ u t ≤
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t +
        ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let S : Set (Space d) := (ball x₀ r)ᶜ ∩ ball x₀ R
  let F : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ q)
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hS : MeasurableSet S :=
    measurableSet_ball.compl.inter measurableSet_ball
  have hfarSet : (ball x₀ r)ᶜ \ ball x₀ R = (ball x₀ R)ᶜ := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    constructor
    · exact fun h => h.2
    · intro hy
      refine ⟨?_, hy⟩
      intro hyr
      exact hy (Metric.ball_subset_ball hrR hyr)
  have hballR : MeasurableSet (ball x₀ R : Set (Space d)) :=
    Metric.isOpen_ball.measurableSet
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) (B := ball x₀ R) F
    (ball x₀ r)ᶜ hballR
  rw [hfarSet] at hsplit
  have hkernel :
      (∫⁻ y in S, F y) ≤
        ENNReal.ofReal (r ^ (-q)) *
          (∫⁻ y in S, ENNReal.ofReal |u (t, y)|) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with y hy
    have hdist : r ≤ ‖y - x₀‖ := by
      have hnot : ¬ ‖y - x₀‖ < r := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy.1
      exact le_of_not_gt hnot
    have hdist0 : 0 < ‖y - x₀‖ := lt_of_lt_of_le hr hdist
    have hpow : ‖y - x₀‖ ^ (-q) ≤ r ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hr hdist (neg_nonpos.mpr hq)
    have hpoint : F y =
        ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-q)) := by
      dsimp [F, q]
      congr 1
      rw [Real.rpow_neg hdist0.le]
      ring
    rw [hpoint]
    have hreal := mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, y)))
    rw [mul_comm (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (abs_nonneg (u (t, y)))]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hreal)
  have hmass :
      (∫⁻ y in S, ENNReal.ofReal |u (t, y)|) ≤
        (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) := by
    apply lintegral_mono_set
    exact Set.inter_subset_right
  have hradial :
      r ^ (2 * s) * r ^ (-((d : ℝ) + 2 * s)) = r ^ (-(d : ℝ)) := by
    calc
      _ = r ^ (2 * s + (-((d : ℝ) + 2 * s))) := by
        rw [← Real.rpow_add hr]
      _ = _ := by congr 1; ring
  have hcoeff :
      ENNReal.ofReal (r ^ (2 * s)) *
          ENNReal.ofReal (r ^ (-((d : ℝ) + 2 * s))) =
        ENNReal.ofReal (r ^ (-(d : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hradial]
  have hnear :
      ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in S, F y) ≤
        ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) := by
    calc
      _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
          (ENNReal.ofReal (r ^ (-q)) *
            (∫⁻ y in S, ENNReal.ofReal |u (t, y)|)) :=
        mul_le_mul_of_nonneg_left hkernel (by simp)
      _ = ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in S, ENNReal.ofReal |u (t, y)|) := by
        rw [← mul_assoc, hcoeff]
      _ ≤ ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) :=
        mul_le_mul_of_nonneg_left hmass (by simp)
  have hfar :
      ENNReal.ofReal (r ^ (2 * s)) *
          (∫⁻ y in (ball x₀ R)ᶜ, F y) =
        ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
    have hpow : (r / R) ^ (2 * s) * R ^ (2 * s) = r ^ (2 * s) := by
      rw [Real.div_rpow hr.le hR.le]
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
    rw [tail, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hR.le) _), hpow]
  change ENNReal.ofReal (r ^ (2 * s)) *
      (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤
    ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t +
      ENNReal.ofReal (r ^ (-(d : ℝ))) *
        (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|)
  rw [← hsplit, mul_add]
  calc
    _ = ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in S, F y) +
        ENNReal.ofReal (r ^ (2 * s)) *
          (∫⁻ y in (ball x₀ R)ᶜ, F y) := by
          rfl
    _ ≤ ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) +
        ENNReal.ofReal (r ^ (2 * s)) *
          (∫⁻ y in (ball x₀ R)ᶜ, F y) :=
        add_le_add hnear le_rfl
    _ = _ := by rw [hfar]; ac_rfl

/-- The time-L¹ version of the radius split. The local term is the actual joint
space-time L¹ norm on `I × B_R`; no normalized annular average or finite-volume
factor is inserted. -/
theorem tailTimeNorm_one_le_radius_split_add_jointL1
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (I : Set ℝ) (_hI : MeasurableSet I) (x₀ : Space d)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d))))) :
    tailTimeNorm 1 I s r x₀ u ≤
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tailTimeNorm 1 I s R x₀ u +
        ENNReal.ofReal (r ^ (-(d : ℝ))) *
          eLpNorm u 1
            ((volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R)) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μB : Measure (Space d) :=
    (volume : Measure (Space d)).restrict (ball x₀ R)
  let μC : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R)
  let uM : SpaceTime d → ℝ := hu.mk u
  let Tsmall : ℝ → ℝ≥0∞ := fun t => tail s r x₀ (fun z => uM z) t
  let Tlarge : ℝ → ℝ≥0∞ := fun t => tail s R x₀ (fun z => uM z) t
  let M : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ y : Space d, ENNReal.ofReal |uM (t, y)| ∂μB
  let a : ℝ≥0∞ := ENNReal.ofReal ((r / R) ^ (2 * s))
  let b : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(d : ℝ)))
  have huM : Measurable uM := hu.measurable_mk
  have huAE : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] uM := hu.ae_eq_mk
  have hSlices : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume]
        (fun y : Space d => uM (t, y)) := by
    simpa only [μI, Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict
        (I := I) (D := (Set.univ : Set (Space d))) huAE
  have hsmallAE :
      (fun t => tail s r x₀ u t) =ᵐ[μI] Tsmall := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s r x₀ t ht
  have hlargeAE :
      (fun t => tail s R x₀ u t) =ᵐ[μI] Tlarge := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s R x₀ t ht
  have hTsmallMeas : Measurable Tsmall := by
    exact measurable_tail_time s r x₀ huM
  have hTlargeMeas : Measurable Tlarge := by
    exact measurable_tail_time s R x₀ huM
  have hAbsMeas : Measurable
      (fun z : SpaceTime d => ENNReal.ofReal |uM z|) := by
    fun_prop
  have hMMeas : Measurable M := by
    dsimp [M]
    exact hAbsMeas.lintegral_prod_right (ν := μB)
  have huEnormMeas : Measurable
      (fun z : SpaceTime d => ‖uM z‖ₑ) := by
    simpa only [Real.eNorm_eq_ofReal_abs] using hAbsMeas
  have hModelCylinder : u =ᵐ[μC] uM := by
    simpa only [μC, Filter.EventuallyEq] using
      (ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (fun _ hx => hx)
          (Set.subset_univ (ball x₀ R))) huAE)
  have hMassFubini :
      (∫⁻ t, M t ∂μI) =
        ∫⁻ z, ‖uM z‖ₑ ∂μC := by
    change (∫⁻ t, M t ∂μI) =
      ∫⁻ z, ‖uM z‖ₑ ∂
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R))
    rw [spacetime_restrict_eq_prod I (ball x₀ R)]
    change (∫⁻ t, ∫⁻ y : Space d, ENNReal.ofReal |uM (t, y)| ∂μB ∂μI) =
      ∫⁻ z : SpaceTime d, ‖uM z‖ₑ ∂(μI.prod μB)
    simpa only [Real.eNorm_eq_ofReal_abs] using (lintegral_prod (fun z : SpaceTime d => ‖uM z‖ₑ)
      huEnormMeas.aemeasurable).symm
  have hMassNorm :
      eLpNorm M 1 μI = eLpNorm u 1 μC := by
    calc
      eLpNorm M 1 μI = ∫⁻ t, ‖M t‖ₑ ∂μI :=
        eLpNorm_one_eq_lintegral_eNorm hMMeas.aestronglyMeasurable
      _ = ∫⁻ t, M t ∂μI := by simp
      _ = ∫⁻ z, ‖uM z‖ₑ ∂μC := hMassFubini
      _ = eLpNorm uM 1 μC :=
        (eLpNorm_one_eq_lintegral_eNorm huM.aestronglyMeasurable).symm
      _ = eLpNorm u 1 μC := (eLpNorm_congr_ae hModelCylinder).symm
  have hsmallNorm : tailTimeNorm 1 I s r x₀ u = eLpNorm Tsmall 1 μI := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae hsmallAE
  have hlargeNorm : tailTimeNorm 1 I s R x₀ u = eLpNorm Tlarge 1 μI := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae hlargeAE
  have hpoint : ∀ t, Tsmall t ≤ a * Tlarge t + b * M t := by
    intro t
    simpa only [Tsmall, Tlarge, M, μB, a, b] using
      tail_le_radius_split_add_ball_mass s r R hs hr hR hrR x₀ uM t
  have hmono :
      eLpNorm Tsmall 1 μI ≤
        eLpNorm (fun t => a * Tlarge t + b * M t) 1 μI := by
    apply eLpNorm_mono_eNorm hTsmallMeas.aestronglyMeasurable
    intro t
    simpa only [eNorm_eq_self] using hpoint t
  have hboundModel :
      eLpNorm Tsmall 1 μI ≤
        a * eLpNorm Tlarge 1 μI + b * eLpNorm M 1 μI := by
    calc
      _ ≤ eLpNorm (fun t => a * Tlarge t + b * M t) 1 μI := hmono
      _ ≤ eLpNorm (fun t => a * Tlarge t) 1 μI +
          eLpNorm (fun t => b * M t) 1 μI :=
        eLpNorm_add_le (p := 1) (μ := μI) (by norm_num)
      _ = _ := by
        rw [eLpNorm_ennreal_const_mul _ 1 a ENNReal.ofReal_ne_top Tlarge
              hTlargeMeas.aestronglyMeasurable,
            eLpNorm_ennreal_const_mul _ 1 b ENNReal.ofReal_ne_top M
              hMMeas.aestronglyMeasurable]
  calc
    tailTimeNorm 1 I s r x₀ u = eLpNorm Tsmall 1 μI := hsmallNorm
    _ ≤ a * eLpNorm Tlarge 1 μI + b * eLpNorm M 1 μI := hboundModel
    _ = ENNReal.ofReal ((r / R) ^ (2 * s)) *
          tailTimeNorm 1 I s R x₀ u +
        ENNReal.ofReal (r ^ (-(d : ℝ))) * eLpNorm u 1 μC := by
      rw [← hlargeNorm, hMassNorm]

/-- If the larger tail and the actual joint interior L¹ norm are finite, the
smaller extended time-L¹ tail is finite as well. -/
theorem tailTimeNorm_one_lt_top_of_radius_split_finite
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (I : Set ℝ) (hI : MeasurableSet I) (x₀ : Space d)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : tailTimeNorm 1 I s R x₀ u < ∞)
    (hJoint : eLpNorm u 1
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R)) < ∞) :
    tailTimeNorm 1 I s r x₀ u < ∞ := by
  have hsplit := tailTimeNorm_one_le_radius_split_add_jointL1
    s r R hs hr hR hrR I hI x₀ u hu
  apply hsplit.trans_lt
  apply ENNReal.add_lt_top.mpr
  exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTail,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJoint⟩

end MathLeanDirichletHeatKernelBounds.Internal
