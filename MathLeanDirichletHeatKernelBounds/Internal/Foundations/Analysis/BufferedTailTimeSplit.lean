/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit

/-! Extended time-L¹ tail comparison with buffered displaced centers. -/
@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}

/-- The local mass stays inside the fixed parent ball when the tail center
moves within a buffered inner ball. This is an extended-valued estimate. -/
theorem tailTimeNorm_one_le_buffered_center_split_add_jointL1
    (s r rho a R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrho : 0 < rho)
    (ha : 0 ≤ a) (hR : 0 < R) (haR : a < R) (hrhoR : rho ≤ R)
    (I : Set ℝ) (_hI : MeasurableSet I) (x₀ x : Space d)
    (hx : ‖x - x₀‖ ≤ a) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    tailTimeNorm 1 I s r x u ≤
      ENNReal.ofReal (r ^ (2 * s) * (((R - a) / R) ^ (-((d : ℝ) + 2 * s))) *
        rho ^ (-2 * s)) * tailTimeNorm 1 I s rho x₀ u +
      ENNReal.ofReal (r ^ (-(d : ℝ))) *
        eLpNorm u 1 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R)) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μB : Measure (Space d) :=
    (volume : Measure (Space d)).restrict (ball x₀ R)
  let μC : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ R)
  let uM : SpaceTime d → ℝ := hu.mk u
  let Tsmall : ℝ → ℝ≥0∞ := fun t => tail s r x (fun z => uM z) t
  let Tlarge : ℝ → ℝ≥0∞ := fun t => tail s rho x₀ (fun z => uM z) t
  let M : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ y : Space d, ENNReal.ofReal |uM (t, y)| ∂μB
  let Acoef : ℝ≥0∞ := ENNReal.ofReal (r ^ (2 * s) * (((R - a) / R) ^ (-((d : ℝ) + 2 * s))) *
    rho ^ (-2 * s))
  let Bcoef : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(d : ℝ)))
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
      (fun t => tail s r x u t) =ᵐ[μI] Tsmall := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s r x t ht
  have hlargeAE :
      (fun t => tail s rho x₀ u t) =ᵐ[μI] Tlarge := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s rho x₀ t ht
  have hTsmallMeas : Measurable Tsmall := by
    exact measurable_tail_time s r x huM
  have hTlargeMeas : Measurable Tlarge := by
    exact measurable_tail_time s rho x₀ huM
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
  have hsmallNorm : tailTimeNorm 1 I s r x u = eLpNorm Tsmall 1 μI := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae hsmallAE
  have hlargeNorm : tailTimeNorm 1 I s rho x₀ u = eLpNorm Tlarge 1 μI := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae hlargeAE
  have hpoint : ∀ t, Tsmall t ≤ Acoef * Tlarge t + Bcoef * M t := by
    intro t
    simpa only [Tsmall, Tlarge, M, μB, Acoef, Bcoef] using
      (tail_le_buffered_center_split_add_ball_mass s r rho a R hs hr hrho ha hR haR hrhoR x₀ x hx
        uM t).trans_eq (add_comm _ _)
  have hmono :
      eLpNorm Tsmall 1 μI ≤
        eLpNorm (fun t => Acoef * Tlarge t + Bcoef * M t) 1 μI := by
    apply eLpNorm_mono_eNorm hTsmallMeas.aestronglyMeasurable
    intro t
    simpa only [eNorm_eq_self] using hpoint t
  have hboundModel :
      eLpNorm Tsmall 1 μI ≤
        Acoef * eLpNorm Tlarge 1 μI + Bcoef * eLpNorm M 1 μI := by
    calc
      _ ≤ eLpNorm (fun t => Acoef * Tlarge t + Bcoef * M t) 1 μI := hmono
      _ ≤ eLpNorm (fun t => Acoef * Tlarge t) 1 μI +
          eLpNorm (fun t => Bcoef * M t) 1 μI :=
        eLpNorm_add_le (p := 1) (μ := μI) (by norm_num)
      _ = _ := by
        rw [eLpNorm_ennreal_const_mul _ 1 Acoef ENNReal.ofReal_ne_top Tlarge
              hTlargeMeas.aestronglyMeasurable,
            eLpNorm_ennreal_const_mul _ 1 Bcoef ENNReal.ofReal_ne_top M
              hMMeas.aestronglyMeasurable]
  calc
    tailTimeNorm 1 I s r x u = eLpNorm Tsmall 1 μI := hsmallNorm
    _ ≤ Acoef * eLpNorm Tlarge 1 μI + Bcoef * eLpNorm M 1 μI := hboundModel
    _ = ENNReal.ofReal (r ^ (2 * s) * (((R - a) / R) ^ (-((d : ℝ) + 2 * s))) * rho ^ (-2 * s)) *
          tailTimeNorm 1 I s rho x₀ u +
        ENNReal.ofReal (r ^ (-(d : ℝ))) * eLpNorm u 1 μC := by
      rw [← hlargeNorm, hMassNorm]

end MathLeanDirichletHeatKernelBounds.Internal
