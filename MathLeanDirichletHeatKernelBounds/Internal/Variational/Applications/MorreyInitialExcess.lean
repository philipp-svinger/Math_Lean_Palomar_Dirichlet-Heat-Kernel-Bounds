/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessPreIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Control the initial Morrey excess by the original local height. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual starting excess is finite and has the physical weighted
volume scale. The original local height bounds the boundary-distance
moment and the modified tail on the same time carrier. -/
theorem morrey_initial_excess_le_of_local_height_exists
    {d : ℕ} (hd : 0 < d) {s α σ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hα : α ∈ Ioo 0 1) (hσ : σ < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let L := max R (boundaryDistance Ω x₀)
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume ∧
        modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u < ∞ ∧
        morreyExcess s σ Ω t₀ x₀ R u ≤ C * M * L ^ (-s) * R ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨δ, hδ, C₀, hC₀, hMoment⟩ :=
    integral_boundaryDistance_neg_rpow hd hΩ hα hΩc (0 : Space d) 1 s ⟨hs, hs₁⟩
  let C₁ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s - σ)
  have hC₁ : 0 ≤ C₁ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (sub_nonneg.mpr hσ.le)
  refine ⟨C₀ + C₁, min δ (1 / 2), add_pos_of_pos_of_nonneg hC₀ hC₁,
    lt_min hδ (by norm_num), ?_⟩
  intro t₀ x₀ hx₀ R hR hr u M hM I D L hu hBound
  have hx₀' : x₀ ∈ ball (0 : Space d) 1 := ball_subset_ball (by norm_num) hx₀
  obtain ⟨hWeight, hWBound⟩ := hMoment x₀ hx₀' R hR (hr.trans (min_le_left _ _))
  have hDFit : D ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hx' : dist x x₀ < R := hx.2
    have hx₀'' : dist x₀ (0 : Space d) < 1 / 2 := hx₀
    have hR' : R ≤ 1 / 2 := hr.trans (min_le_right _ _)
    exact mem_ball.mpr ((dist_triangle x x₀ 0).trans_lt (by linarith))
  let W (z : SpaceTime d) := |u z| / boundaryDistance Ω z.2 ^ s
  let μ : Measure ℝ := volume.restrict I
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hProd : IntegrableOn (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ (-s))
      (I ×ˢ D) volume := by
    rw [IntegrableOn, spacetime_restrict_eq_prod]
    exact hWeight.comp_snd μ
  have hdMeas : Measurable (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ s) :=
    ((continuous_infDist_pt Ωᶜ).measurable.comp measurable_snd).pow_const s
  have huD := hu.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ D)))
  have hMeas : AEStronglyMeasurable W (volume.restrict (I ×ˢ D)) := by
    change AEStronglyMeasurable
      ((fun z => |u z|) / fun z => boundaryDistance Ω z.2 ^ s) (volume.restrict (I ×ˢ D))
    simpa only [Real.norm_eq_abs] using
      (huD.aemeasurable.norm.div hdMeas.aemeasurable).aestronglyMeasurable
  have hNonneg (z : SpaceTime d) : 0 ≤ W z :=
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hCompare : ∀ᵐ z ∂volume.restrict (I ×ˢ D), W z ≤ M * boundaryDistance Ω z.2 ^ (-s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_right hDFit) hBound] with z hz
    change |u z| / boundaryDistance Ω z.2 ^ s ≤ _
    rw [div_eq_mul_inv, ← Real.rpow_neg (boundaryDistance_nonneg Ω z.2)]
    exact mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hInt : IntegrableOn W (I ×ˢ D) volume :=
    (hProd.const_mul M).mono' hMeas (hCompare.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg z)]
      exact hz)
  have hTime : μ.real univ = R ^ (2 * s) := by
    rw [Measure.real_def, show μ univ = volume I from Measure.restrict_apply_univ _,
      show I = Ioo (t₀ - R ^ (2 * s)) t₀ from rfl, Real.volume_Ioo, sub_sub_cancel,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  let p := (d : ℝ) + 2 * s
  have hMass : (∫ z in I ×ˢ D, W z) ≤ C₀ * M * L ^ (-s) * R ^ p := by
    calc
      _ ≤ ∫ z in I ×ˢ D, M * boundaryDistance Ω z.2 ^ (-s) :=
        integral_mono_ae hInt (hProd.const_mul M) hCompare
      _ = R ^ (2 * s) * (M * ∫ x in D, boundaryDistance Ω x ^ (-s)) := by
        rw [integral_spacetime_restrict_eq_iterated_of_integrable I D _ (hProd.const_mul M)]
        change (∫ _ : ℝ in I, ∫ x in D, M * boundaryDistance Ω x ^ (-s)) = _
        rw [integral_const_mul, integral_const, smul_eq_mul, hTime]
      _ ≤ R ^ (2 * s) * (M * (C₀ * R ^ d * L ^ (-s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWBound hM) (by positivity)
      _ = _ := by
        rw [show R ^ (2 * s) * (M * (C₀ * R ^ d * L ^ (-s))) =
          C₀ * M * L ^ (-s) * (R ^ d * R ^ (2 * s)) by ring, ← Real.rpow_natCast R d,
          ← Real.rpow_add hR]
  have hT := modifiedTailTimeNorm_top_le_of_local_height hd hσ
    (show 0 < R / 128 by positivity) hM I (ball 0 1) measurableSet_ball x₀ u hu hBound
  have hTreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  rw [ENNReal.toReal_ofReal (mul_nonneg hM hC₁)] at hTreal
  refine ⟨hInt, hT.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  unfold morreyExcess
  change (∫ z in I ×ˢ D, W z) + L ^ (-s) * R ^ p *
    (modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u).toReal ≤ _
  exact (add_le_add hMass (mul_le_mul_of_nonneg_left hTreal (by positivity))).trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
