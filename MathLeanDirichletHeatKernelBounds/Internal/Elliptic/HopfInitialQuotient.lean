/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenCorrectionQuotientExcess

/-! The initial excess and mean for the actual Hopf barrier defect. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The parent Hardy and actual trace budgets control both the initial
quotient excess and its mean. The quotient uses the same stationary
profile as the geometric iteration. -/
theorem hopf_initial_quotient_excess_and_mean_le_exists
    {d : ℕ} (hd : 0 < d) {s σ b H b₀ : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ frontier Ω →
      ∀ {R B L : ℝ}, 0 < R → 0 ≤ B → 0 ≤ L →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R, b * boundaryDistance Ω x ^ s ≤ ψ x) →
        ψ x₀ = 0 →
      ∀ w : SpaceTime d → ℝ,
        let I := backwardInterval s t₀ R
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let W := ∫ z in Q R, |w z| / boundaryDistance Ω z.2 ^ s
        let q (z : SpaceTime d) := w z / ψ z.2
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
        (∀ t x, x ∉ Ω ∩ ball x₀ R → w (t, x) = 0) →
        (∀ᵐ t ∂volume.restrict I,
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (Q R) volume →
        W + R ^ ((d : ℝ) / 2 + s) * L ≤ B * R ^ (p + σ - s) →
        (∀ r : ℝ, 0 < r → r ≤ R → b₀ * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r)) →
        IntegrableOn q (Q R) volume ∧
        barrierQuotientTailNorm s Ω t₀ x₀ ψ w R (R / 128) < ∞ ∧
        barrierQuotientExcess s Ω t₀ x₀ ψ w R (R / 128) ≤ C * B * R ^ (p + σ - s) ∧
        |cylinderAverage s Ω t₀ x₀ R q| ≤ C * B * R ^ (σ - s) := by
  obtain ⟨C₀, hC₀, hStep⟩ := frozen_correction_barrier_quotient_excess_le_exists hd hs hb hH hb₀
  let C₁ := (b * b₀)⁻¹
  let C := max C₀ C₁
  have hC₁ : 0 < C₁ := inv_pos.mpr (mul_pos hb hb₀)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := le_max_right _ _
  refine ⟨C, hC₀.trans_le hC₀C, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ hx₀ R B L hR hB hL ψ hψ hHold hLower hψ₀ w I Q p W q
    hw hZero hSec hWInt hW hDen
  have hxComp : x₀ ∈ Ωᶜ := by
    rw [hΩ.frontier_eq] at hx₀
    exact hx₀.2
  have hDepth : boundaryDistance Ω x₀ = 0 := infDist_zero_of_mem hxComp
  have hAt : |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s := by
    rw [hψ₀, abs_zero]
    positivity
  have hFactor : (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) =
      R ^ ((d : ℝ) / 2 + s) := by
    rw [hDepth, max_eq_left hR.le, ← Real.rpow_add hR]
    congr 1
    ring
  obtain ⟨hq, hX⟩ := hStep Ω hΩ hΩc t₀ x₀ R hR ψ hψ hHold hLower hAt
    w L hL hw (fun t x hx => hZero t x (fun h => hx h.2)) hSec hWInt hDen
  obtain ⟨hTail, hBound⟩ := hX R hR le_rfl (R / 128) le_rfl (by linarith only [hR])
  have hBound' : barrierQuotientExcess s Ω t₀ x₀ ψ w R (R / 128) ≤
      C * B * R ^ (p + σ - s) := by
    rw [hFactor] at hBound
    exact hBound.trans ((mul_le_mul_of_nonneg_left hW hC₀.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C hB)
        (Real.rpow_nonneg hR.le _)))
  refine ⟨hq, hTail, hBound', ?_⟩
  have hQ : Q R ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono le_rfl (subset_univ _)
  obtain ⟨_, hMass⟩ := barrier_quotient_integrable_and_mass_le hb Ω hΩ hΩc t₀ x₀ R
    ψ hψ.measurable w hLower (hw.mono_measure (Measure.restrict_mono hQ le_rfl)) hWInt
  let μ := (volume : Measure (SpaceTime d)).restrict (Q R)
  let m := cylinderAverage s Ω t₀ x₀ R q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hVol : b₀ * R ^ p ≤ μ.real univ := by
    simpa only [μ, measureReal_restrict_apply_univ] using hDen R hR le_rfl
  have hMean : μ.real univ * m = ∫ z, q z ∂μ := by
    simpa only [m, μ, cylinderAverage, smul_eq_mul] using measure_smul_average μ q
  have hAbs := congrArg abs hMean
  rw [abs_mul, abs_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)] at hAbs
  have hWL : W ≤ B * R ^ (p + σ - s) := (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg hR.le _) hL)).trans hW
  have hM : (b₀ * R ^ p) * |m| ≤ b⁻¹ * (B * R ^ (p + σ - s)) :=
    (mul_le_mul_of_nonneg_right hVol (abs_nonneg _)).trans (hAbs.le.trans
      (abs_integral_le_integral_abs.trans (hMass.trans (mul_le_mul_of_nonneg_left hWL
        (inv_nonneg.mpr hb.le)))))
  have hpR := Real.rpow_pos_of_pos hR p
  have hScale : (b₀ * R ^ p) * (C₁ * B * R ^ (σ - s)) =
      b⁻¹ * (B * R ^ (p + σ - s)) := by
    have hPow : R ^ p * R ^ (σ - s) = R ^ (p + σ - s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    have hCz : b₀ * C₁ = b⁻¹ := by dsimp only [C₁]; field_simp [hb.ne', hb₀.ne']
    calc
      _ = (b₀ * C₁) * (B * (R ^ p * R ^ (σ - s))) := by ring
      _ = _ := by rw [hCz, hPow]
  exact ((mul_le_mul_iff_right₀ (mul_pos hb₀ hpR)).mp (hM.trans_eq hScale.symm)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁C hB)
      (Real.rpow_nonneg hR.le _))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
