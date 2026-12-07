/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DepthWeightedDistanceMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Transfer the fixed frozen-barrier mass estimate to the moving quotient. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual barrier difference at the same spatial point gains its
boundary-distance factor. Together with the original solution's subcritical
growth it leaves only the inverse-distance moment of order `2 * η`. -/
theorem moving_barrier_quotient_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s α σ β η b A G H : ℝ}
    (hα : α ∈ Ioo 0 1) (hη : 0 < η) (hη₁ : 2 * η < 1)
    (hβ : β ≤ σ - 2 * η) (hb : 0 < b) (hA : 0 < A) (hG : 0 < G) (hH : 0 < H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 8) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (u ψ : SpaceTime d → ℝ) (ψ₀ : Space d → ℝ) (N : ℝ), 0 ≤ N →
        let Q := centeredCylinder s Ω t₀ x₀ ρ
        let q₀ (z : SpaceTime d) := u z / ψ₀ z.2
        let q (z : SpaceTime d) := u z / ψ z
        AEStronglyMeasurable u (volume.restrict Q) →
        AEMeasurable ψ (volume.restrict Q) →
        IntegrableOn q₀ Q volume →
        (∀ z ∈ Q, b * boundaryDistance Ω z.2 ^ s ≤ ψ₀ z.2) →
        (∀ z ∈ Q, b * boundaryDistance Ω z.2 ^ s ≤ ψ z) →
        (∀ z ∈ Q, |ψ₀ z.2 - ψ z| ≤ H * ρ ^ σ * boundaryDistance Ω z.2 ^ (s - η)) →
        (∀ᵐ z ∂volume.restrict Q, |u z| ≤ G * N * boundaryDistance Ω z.2 ^ (s - η)) →
        barrierQuotientMass s Ω t₀ x₀ ψ₀ u ρ ≤ A * N * ρ ^ ((d : ℝ) + 2 * s + β) →
        IntegrableOn q Q volume ∧
          (∫ z in Q, |q z - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
            C * N * ρ ^ ((d : ℝ) + 2 * s + β) := by
  obtain ⟨B, hB, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_le_depth_weight_exists
      hd hΩ hα hΩc ⟨by positivity, hη₁⟩ (1 / 8) 1
  let P := G * H * b⁻¹ * b⁻¹
  let C := 2 * (A + P * B)
  have hP : 0 < P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ hx₀ ρ hρ hρ₁ u ψ ψ₀ N hN Q q₀ q hu hψ hq₀ hLower₀ hLower hDiff hGrowth hOsc
  let I := backwardInterval s t₀ ρ
  let D := Ω ∩ ball x₀ ρ
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let ν := (volume : Measure (Space d)).restrict D
  let κ := (volume : Measure ℝ).restrict I
  let W (z : SpaceTime d) := boundaryDistance Ω z.2 ^ (-(2 * η))
  let M := P * ρ ^ σ * N
  let p := (d : ℝ) + 2 * s
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ Ω)
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hProd : μ = κ.prod ν := spacetime_restrict_eq_prod I D
  obtain ⟨hSpatial, hInv⟩ := hMoment x₀ hx₀ ρ hρ hρ₁
  have hInv' : (∫ y in D, boundaryDistance Ω y ^ (-(2 * η))) ≤ B * ρ ^ ((d : ℝ) - 2 * η) := by
    refine hInv.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hρ (le_max_left ρ (boundaryDistance Ω x₀))
        (by linarith only [hη] : -(2 * η) ≤ 0)) (by positivity)).trans_eq ?_)
    rw [mul_assoc, ← Real.rpow_add hρ, sub_eq_add_neg]
  have hW : Integrable W μ :=
    hProd ▸ hSpatial.comp_snd κ
  have hWBound : (∫ z, W z ∂μ) ≤ B * ρ ^ (p - 2 * η) := by
    have hTime : κ.real univ = ρ ^ (2 * s) := by
      rw [measureReal_def, Measure.restrict_apply_univ]
      change ((volume : Measure ℝ) (Ioo (t₀ - ρ ^ (2 * s)) t₀)).toReal = _
      rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.le _)]
    calc
      _ = ρ ^ (2 * s) * (∫ y in D, boundaryDistance Ω y ^ (-(2 * η))) := by
        rw [hProd, integral_prod _ (hSpatial.comp_snd κ)]
        change (∫ _t, (∫ y, boundaryDistance Ω y ^ (-(2 * η)) ∂ν) ∂κ) = _
        rw [integral_const, smul_eq_mul, hTime]
      _ ≤ ρ ^ (2 * s) * (B * ρ ^ ((d : ℝ) - 2 * η)) :=
        mul_le_mul_of_nonneg_left hInv' (Real.rpow_nonneg hρ.le _)
      _ = _ := by
        rw [show ρ ^ (2 * s) * (B * ρ ^ ((d : ℝ) - 2 * η)) =
          B * (ρ ^ (2 * s) * ρ ^ ((d : ℝ) - 2 * η)) by ring, ← Real.rpow_add hρ]
        rw [show 2 * s + ((d : ℝ) - 2 * η) = p - 2 * η by dsimp only [p]; ring]
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
  have hErr : ∀ᵐ z ∂μ, |q z - q₀ z| ≤ M * W z := by
    filter_upwards [hGrowth, ae_restrict_mem hQ] with z hz hzMem
    let δ := boundaryDistance Ω z.2
    have hδ : 0 < δ := boundaryDistance_pos hΩ.1 hΩc hzMem.2.1
    let l := b * δ ^ s
    have hl : 0 < l := mul_pos hb (Real.rpow_pos_of_pos hδ _)
    have hp₀ : 0 < ψ₀ z.2 := hl.trans_le (hLower₀ z hzMem)
    have hp₁ : 0 < ψ z := hl.trans_le (hLower z hzMem)
    have hDen : l * l ≤ ψ z * ψ₀ z.2 :=
      mul_le_mul (hLower z hzMem) (hLower₀ z hzMem) hl.le hp₁.le
    have he : q z - q₀ z = (u z * (ψ₀ z.2 - ψ z)) / (ψ z * ψ₀ z.2) := by
      dsimp only [q, q₀]
      field_simp [hp₀.ne', hp₁.ne']
    rw [he, abs_div, abs_mul, abs_of_pos (mul_pos hp₁ hp₀)]
    calc
      _ ≤ |u z| * |ψ₀ z.2 - ψ z| / (l * l) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_pos hl hl) hDen
      _ ≤ ((G * N * δ ^ (s - η)) * (H * ρ ^ σ * δ ^ (s - η))) / (l * l) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hz (hDiff z hzMem) (abs_nonneg _) (by positivity)) (mul_nonneg hl.le hl.le)
      _ = _ := by
        have hδInv : δ ^ (-s) = (δ ^ s)⁻¹ := Real.rpow_neg hδ.le s
        have hPowers : δ ^ (s - η) * δ ^ (s - η) * (δ ^ (-s) * δ ^ (-s)) = δ ^ (-(2 * η)) := by
          rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
          congr 1
          ring
        change ((G * N * δ ^ (s - η)) * (H * ρ ^ σ * δ ^ (s - η))) / (l * l) =
          M * δ ^ (-(2 * η))
        dsimp only [l, M, P]
        rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← hδInv]
        calc
          _ = (G * H * b⁻¹ * b⁻¹ * ρ ^ σ * N) *
              (δ ^ (s - η) * δ ^ (s - η) * (δ ^ (-s) * δ ^ (-s))) := by ring
          _ = _ := by rw [hPowers]
  have hErrInt : Integrable (fun z => q z - q₀ z) μ :=
    (hW.const_mul M).mono'
      ((hu.aemeasurable.div hψ).sub hq₀.aemeasurable).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hErr)
  have hq : Integrable q μ := by
    have he : (fun z => q z - q₀ z) + q₀ = q := funext fun z => sub_add_cancel _ _
    rw [← he]
    exact hErrInt.add hq₀
  refine ⟨hq, ?_⟩
  have hIntErr : (∫ z, |q z - q₀ z| ∂μ) ≤ P * B * N * ρ ^ (p + β) := by
    have h := integral_mono_ae hErrInt.abs (hW.const_mul M) hErr
    rw [integral_const_mul] at h
    have hPower : ρ ^ σ * ρ ^ (p - 2 * η) = ρ ^ (p + (σ - 2 * η)) := by
      rw [← Real.rpow_add hρ, show σ + (p - 2 * η) = p + (σ - 2 * η) by ring]
    calc
      _ ≤ M * (B * ρ ^ (p - 2 * η)) := h.trans (mul_le_mul_of_nonneg_left hWBound hM)
      _ = (P * B * N) * ρ ^ (p + (σ - 2 * η)) := by
        dsimp only [M]
        calc
          _ = (P * B * N) * (ρ ^ σ * ρ ^ (p - 2 * η)) := by ring
          _ = _ := by rw [hPower]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ₁ (by linarith only [hβ])) (by positivity)
  let c := cylinderAverage s Ω t₀ x₀ ρ q₀
  have hTriangle : (∫ z, |q z - c| ∂μ) ≤ barrierQuotientMass s Ω t₀ x₀ ψ₀ u ρ +
      ∫ z, |q z - q₀ z| ∂μ := by
    have h₀ : Integrable (fun z => |q₀ z - c|) μ := (hq₀.sub (integrable_const c)).abs
    have h := integral_mono ((hq.sub (integrable_const c)).abs) (h₀.add hErrInt.abs)
      (fun z => (abs_sub_le (q z) (q₀ z) c).trans_eq (add_comm _ _))
    exact h.trans_eq (integral_add h₀ hErrInt.abs)
  have hTrue := integral_abs_sub_average_le_twice_abs_sub_const μ q hq c
  refine hTrue.trans ((mul_le_mul_of_nonneg_left hTriangle (by norm_num)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add hOsc hIntErr) (by norm_num)).trans_eq
    (by dsimp only [C, p]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
