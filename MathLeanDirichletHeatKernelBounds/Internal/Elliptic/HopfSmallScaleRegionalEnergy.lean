/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliTimeTail

/-! The regional Caccioppoli budget at the height scale of the Hopf barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem regional_two_norm_of_height {d : ℕ} (hd : 0 < d)
    (s t : ℝ) (x : Space d) {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (u : SpaceTime d → ℝ) :
    let P := backwardInterval s t R ×ˢ ball x R
    let V := volume.real (ball (0 : Space d) 1)
    AEStronglyMeasurable u (volume.restrict P) →
    (∀ᵐ z ∂volume.restrict P, |u z| ≤ L * R ^ s) →
    eLpNorm u 2 (volume.restrict P) ≤
      ENNReal.ofReal ((V ^ (1 / 2 : ℝ) * L) * R ^ ((d : ℝ) / 2 + 2 * s)) := by
  intro P V hu hBound
  have hFin : (volume : Measure (SpaceTime d)) P ≠ ∞ := by
    simpa only [P, centeredCylinder, univ_inter] using
      centeredCylinder_volume_ne_top hd s t R x hR (univ : Set (Space d))
  have hVolReal : (volume : Measure (SpaceTime d)).real P ≤ V * R ^ ((d : ℝ) + 2 * s) := by
    simpa only [P, V, centeredCylinder, univ_inter] using
      centeredCylinder_volume_real_upper hd s t R x hR (univ : Set (Space d))
  have hVol : (volume.restrict P) univ ≤ ENNReal.ofReal (V * R ^ ((d : ℝ) + 2 * s)) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hVolReal
  have hHeight : 0 ≤ L * R ^ s := mul_nonneg hL (Real.rpow_nonneg hR.le _)
  have hVolHeight : 0 ≤ V * R ^ ((d : ℝ) + 2 * s) :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hR.le _)
  have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hu
    (hBound.mono fun z hz => (Real.norm_eq_abs (u z)).symm ▸ hz)
  have hp : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [hp] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hVol (by norm_num)) le_rfl).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hVolHeight (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hVolHeight _)]
  congr 1
  have hV₀ : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Real.mul_rpow hV₀ (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  rw [show ((d : ℝ) / 2 + 2 * s) = (((d : ℝ) + 2 * s) * (1 / 2 : ℝ)) + s by ring,
    Real.rpow_add hR]
  ring

/-- A homogeneous solution with local height and ordinary tail bounded at order `L R^s` satisfies
a regional energy estimate on the half-radius cylinder. -/
theorem hopf_homogeneous_regional_energy_le_of_height
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (t₀ : ℝ) (x₀ : Space d) {R L : ℝ},
        0 < R → 0 ≤ L →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      let I := backwardInterval s t₀ R
      let B := ball x₀ R
      let J := backwardInterval s t₀ (R / 2)
      let B₂ := ball x₀ (R / 2)
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K I (Ω ∩ B) u 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z| ≤ L * R ^ s) →
        tailTimeNorm ∞ I s (R / 2) x₀ u ≤ ENNReal.ofReal (L * R ^ s) →
        (∫⁻ t in J, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ≤
          ENNReal.ofReal (C * L ^ 2 * R ^ ((d : ℝ) + 2 * s)) := by
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (show 0 < 2 * s by positivity)
  obtain ⟨A, hA, hCacc⟩ := publicWeak_mixed_ballCutoff_caccioppoli_inftyTail hd hs hs₁
    hds lower upper hlower hupper (q := ∞) (r := ∞) le_top le_top hGap
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let C₁ := A * (V ^ (1 / 2 : ℝ) + 1)
  have hC₁ : 0 < C₁ := mul_pos hA (add_pos_of_nonneg_of_pos
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) one_pos)
  refine ⟨C₁ ^ 2, sq_pos_of_pos hC₁, ?_⟩
  intro Ω hΩ t₀ x₀ R L hR hL K hK I B J B₂ u hu hZero hHeight hTail
  have hm := hu.2.2.2.1.mono_measure (Measure.restrict_mono
    (prod_mono (Subset.rfl : I ⊆ I) (subset_univ B)) le_rfl)
  have hNorm := regional_two_norm_of_height hd s t₀ x₀ hR hL u hm hHeight
  have hBase := hCacc t₀ x₀ R hR Ω hΩ K hK u (fun _ => 0) hu hZero
  have hF : mixedLpNorm ∞ ∞ I (Ω ∩ B) (fun _ => 0) = 0 := by
    simp only [mixedLpNorm, eLpNorm_fun_zero]
  let E := ∫⁻ t in J, fractionalEnergy s B₂ B₂ (fun x => u (t, x))
  have hE : ENNReal.rpow E (1 / 2 : ℝ) ≤ ENNReal.ofReal A *
      (ENNReal.ofReal (R ^ (-s)) * eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
        ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * tailTimeNorm ∞ I s (R / 2) x₀ u) := by
    have hCut : mixedLpNorm ∞ 2 J B₂ u + ENNReal.rpow E (1 / 2 : ℝ) ≤
        ENNReal.ofReal A *
        (ENNReal.ofReal (R ^ (-s)) * eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
          ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * tailTimeNorm ∞ I s (R / 2) x₀ u) := by
      have hF' : mixedLpNorm ∞ ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) (Ω ∩ ball x₀ R)
          (fun _ => 0) = 0 := hF
      simpa only [I, B, J, B₂, backwardInterval, E, hF', mul_zero, add_zero] using hBase
    exact (le_add_of_nonneg_left (zero_le : 0 ≤ mixedLpNorm ∞ 2 J B₂ u)).trans hCut
  have hY : 0 ≤ C₁ * L * R ^ ((d : ℝ) / 2 + s) := by positivity
  have hY₁ : 0 ≤ R ^ (-s) * ((V ^ (1 / 2 : ℝ) * L) * R ^ ((d : ℝ) / 2 + 2 * s)) :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (by positivity)
  have hY₂ : 0 ≤ R ^ ((d : ℝ) / 2) * (L * R ^ s) := by positivity
  have hYEst : ENNReal.rpow E (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C₁ * L * R ^ ((d : ℝ) / 2 + s)) := by
    refine hE.trans ((mul_le_mul' le_rfl
      (add_le_add (mul_le_mul' le_rfl hNorm) (mul_le_mul' le_rfl hTail))).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← ENNReal.ofReal_add hY₁ hY₂,
      ← ENNReal.ofReal_mul hA.le]
    congr 1
    have hPow : R ^ (-s) * R ^ ((d : ℝ) / 2 + 2 * s) = R ^ ((d : ℝ) / 2 + s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    rw [Real.rpow_add hR, show R ^ (-s) * ((V ^ (1 / 2 : ℝ) * L) *
      (R ^ ((d : ℝ) / 2) * R ^ (2 * s))) =
        (V ^ (1 / 2 : ℝ) * L) * (R ^ (-s) * (R ^ ((d : ℝ) / 2) * R ^ (2 * s))) by ring]
    rw [← Real.rpow_add hR, hPow, Real.rpow_add hR]
    dsimp only [C₁]
    ring
  have hSq : (E ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (C₁ * L * R ^ ((d : ℝ) / 2 + s)) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hYEst (by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hY (by norm_num)] at hSq
  refine hSq.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.rpow_two, mul_pow, mul_pow, ← Real.rpow_two (R ^ ((d : ℝ) / 2 + s)),
    ← Real.rpow_mul hR.le]
  congr 2
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
