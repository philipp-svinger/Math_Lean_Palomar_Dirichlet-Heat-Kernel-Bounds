/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackQuotientOscillation
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EighthPatchCampanatoHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity

/-! The common-center Campanato argument for boundary Harnack regularity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Given the sharp heights and the two oscillation estimates with the same
frozen barrier at each center, the genuine solution quotient has a Hölder
representative through the closure of the eighth cylinder. No continuity
in the choice of frozen barrier is needed for this conclusion. -/
theorem boundary_harnack_holder_of_frozen_pair_exists
    {d : ℕ} (hd : 0 < d) {s α β Rcap : ℝ} (hs : 0 < s)
    (hβ : 0 < β) (hβ₁ : β < 1) (hβs : β < 2 * s) (hα : 0 < α) (hRcap : 0 < Rcap)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    {A B low high G : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hLow : 0 < low) (hHigh : 0 < high) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧
      let S := cylinder s Ω (1 / 8)
      let P := cylinder s Ω (1 / 4)
      ∀ u₁ u₂ : SpaceTime d → ℝ,
        AEStronglyMeasurable u₁ (volume.restrict P) →
        AEStronglyMeasurable u₂ (volume.restrict P) →
        (∀ᵐ z ∂volume.restrict P, |u₁ z| ≤ A * boundaryDistance Ω z.2 ^ s) →
        (∀ᵐ z ∂volume.restrict P, B * boundaryDistance Ω z.2 ^ s ≤ u₂ z) →
        (∀ z ∈ S, ∃ ψ : Space d → ℝ,
          (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
            low * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ high * boundaryDistance Ω x ^ s) ∧
          ∀ R : ℝ, 0 < R → R ≤ Rcap →
          let Q := centeredCylinder s Ω z.1 z.2 R
          let q₁ := fun w : SpaceTime d => u₁ w / ψ w.2
          let q₂ := fun w : SpaceTime d => u₂ w / ψ w.2
          IntegrableOn q₁ Q volume ∧ IntegrableOn q₂ Q volume ∧
          (∫ w in Q, |q₁ w - cylinderAverage s Ω z.1 z.2 R q₁|) ≤
            G * R ^ ((d : ℝ) + 2 * s + β) ∧
          (∫ w in Q, |q₂ w - cylinderAverage s Ω z.1 z.2 R q₂|) ≤
            G * R ^ ((d : ℝ) + 2 * s + β)) →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn S (fun z => u₁ z / u₂ z) v ∧
          ContinuousOn v (closure S) ∧
          parabolicHolderNorm s β (closure S) v ≤ ENNReal.ofReal C := by
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 8) (b := 1 / 4) hs (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, hVolume⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 4) (by norm_num) (by norm_num)
  let R₀ := min Rcap (min Rfit (1 / 8))
  have hR₀ : 0 < R₀ := lt_min hRcap (lt_min hRfit (by norm_num))
  have hRcap' : R₀ ≤ Rcap := min_le_left _ _
  have hRfit' : R₀ ≤ Rfit := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀₈ : R₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₀, hC₀, hEmbed⟩ := campanato_holder_on_closed_origin_patch_exists
    hd hs hβ hβ₁ hβs hα hR₀ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1 / 4) Ω hΩ hΩc
  let P := cylinder s Ω (1 / 4)
  let V := (volume : Measure (SpaceTime d)).real P
  let m := B / high
  let a := A / low
  have hm : 0 < m := div_pos hB hHigh
  have ha : 0 ≤ a := div_nonneg hA hLow.le
  let M := 2 * (m⁻¹ * G + (a / (m * m)) * G)
  let N := V * (A / B)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN : 0 ≤ N := mul_nonneg ENNReal.toReal_nonneg (div_nonneg hA hB.le)
  refine ⟨C₀ * (M + N + 1), mul_pos hC₀ (by linarith only [hM, hN]), ?_⟩
  intro S P' u₁ u₂ hu₁ hu₂ hNum hDen hFrozen
  let q (z : SpaceTime d) := u₁ z / u₂ z
  let μ := (volume : Measure (SpaceTime d)).restrict P
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [show P = centeredCylinder s Ω 0 0 (1 / 4) from (centeredCylinder_zero_eq _ _ _).symm]
    exact centeredCylinder_volume_ne_top hd s 0 (1 / 4) 0 (by norm_num) Ω)
  have hPmeas : MeasurableSet P := measurableSet_Ioo.prod
    (hΩ.1.measurableSet.inter measurableSet_ball)
  have hQbound : ∀ᵐ z ∂μ, |q z| ≤ A / B := by
    filter_upwards [hNum, hDen, ae_restrict_mem hPmeas] with z h₁ h₂ hz
    let e := boundaryDistance Ω z.2 ^ s
    have he : 0 < e := Real.rpow_pos_of_pos (boundaryDistance_pos hΩ.1 hΩc hz.2.1) _
    have h₂pos : 0 < u₂ z := (mul_pos hB he).trans_le h₂
    change |u₁ z / u₂ z| ≤ A / B
    rw [abs_div, abs_of_pos h₂pos]
    calc
      _ ≤ (A * e) / u₂ z := div_le_div_of_nonneg_right h₁ h₂pos.le
      _ ≤ (A * e) / (B * e) := div_le_div_of_nonneg_left (mul_nonneg hA he.le) (mul_pos hB he) h₂
      _ = _ := mul_div_mul_right _ _ he.ne'
  have hInt : Integrable q μ := (integrable_const (A / B)).mono'
    (hu₁.aemeasurable.div hu₂.aemeasurable).aestronglyMeasurable
    (hQbound.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx)
  have hMass : (∫ z in P, |q z|) ≤ N := by
    calc
      _ ≤ ∫ _ : SpaceTime d, (A / B) ∂μ := integral_mono_ae hInt.abs (integrable_const _) hQbound
      _ = N := by simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, N, V, μ]
  have hOsc (z : SpaceTime d) (hz : z ∈ S) (R : ℝ) (hR : 0 < R) (hRR : R ≤ R₀) :
      (∫ w in centeredCylinder s Ω z.1 z.2 R,
        |q w - cylinderAverage s Ω z.1 z.2 R q|) ≤ M * R ^ ((d : ℝ) + 2 * s + β) := by
    let Q := centeredCylinder s Ω z.1 z.2 R
    have hAmbient : z ∈ cylinder s (univ : Set (Space d)) (1 / 8) :=
      ⟨hz.1, mem_univ _, hz.2.2⟩
    obtain ⟨hTime, hBall⟩ := hFit z.1 z.2 hAmbient R hR (hRR.trans hRfit')
    have hQP : Q ⊆ P := Set.prod_mono
      (by simpa only [backwardInterval, zero_sub] using hTime) (inter_subset_inter_right _ hBall)
    have hQm : MeasurableSet Q := measurableSet_Ioo.prod
      (hΩ.1.measurableSet.inter measurableSet_ball)
    have hQpos : (volume : Measure (SpaceTime d)) Q ≠ 0 := by
      have h := (mul_pos hδ (Real.rpow_pos_of_pos hR ((d : ℝ) + 2 * s))).trans_le
        (hVolume z.2 (subset_closure hz.2.1) hz.2.2 z.1 R hR
          (hRR.trans (hR₀₈.trans (by norm_num))))
      exact (ENNReal.toReal_pos_iff.mp h).1.ne'
    obtain ⟨ψ, hψ, hCamp⟩ := hFrozen z hz
    obtain ⟨hInt₁, hInt₂, hOsc₁, hOsc₂⟩ := hCamp R hR (hRR.trans hRcap')
    have hUpper₁ : ∀ᵐ w ∂volume.restrict Q, |u₁ w / ψ w.2| ≤ a := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQP hNum, ae_restrict_mem hQm]
        with w hw hwQ
      let e := boundaryDistance Ω w.2 ^ s
      have he : 0 < e := Real.rpow_pos_of_pos (boundaryDistance_pos hΩ.1 hΩc (hQP hwQ).2.1) _
      have hLower := (hψ w.2 (hQP hwQ).2).1
      have hPos : 0 < ψ w.2 := (mul_pos hLow he).trans_le hLower
      rw [abs_div, abs_of_pos hPos]
      calc
        _ ≤ (A * e) / ψ w.2 := div_le_div_of_nonneg_right hw hPos.le
        _ ≤ (A * e) / (low * e) :=
          div_le_div_of_nonneg_left (mul_nonneg hA he.le) (mul_pos hLow he) hLower
        _ = a := mul_div_mul_right _ _ he.ne'
    have hLower₂ : ∀ᵐ w ∂volume.restrict Q, m ≤ u₂ w / ψ w.2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQP hDen, ae_restrict_mem hQm]
        with w hw hwQ
      let e := boundaryDistance Ω w.2 ^ s
      have he : 0 < e := Real.rpow_pos_of_pos (boundaryDistance_pos hΩ.1 hΩc (hQP hwQ).2.1) _
      obtain ⟨hLo, hHi⟩ := hψ w.2 (hQP hwQ).2
      have hPos : 0 < ψ w.2 := (mul_pos hLow he).trans_le hLo
      calc
        m = (B * e) / (high * e) := (mul_div_mul_right _ _ he.ne').symm
        _ ≤ (B * e) / ψ w.2 := div_le_div_of_nonneg_left (mul_nonneg hB.le he.le) hPos hHi
        _ ≤ _ := div_le_div_of_nonneg_right hw hPos.le
    have h := (boundary_harnack_quotient_oscillation_of_common_barrier
      hd s Ω z.1 z.2 hR ha hm u₁ u₂ ψ hQpos hInt₁ hInt₂ hUpper₁ hLower₂).2.2
    refine h.trans ?_
    calc
      _ ≤ 2 * (m⁻¹ * (G * R ^ ((d : ℝ) + 2 * s + β)) +
          (a / (m * m)) * (G * R ^ ((d : ℝ) + 2 * s + β))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hOsc₁ (inv_nonneg.mpr hm.le))
            (mul_le_mul_of_nonneg_left hOsc₂ (div_nonneg ha (mul_nonneg hm.le hm.le))))
              (by norm_num)
      _ = _ := by dsimp only [M]; ring
  obtain ⟨v, hv, hCont, hNorm⟩ := hEmbed q M N hM hN hInt hMass hOsc
  exact ⟨v, hv, hCont, hNorm.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC₀.le))⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
