/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! The ordinary tail of the literal boundary remainder at a positive depth. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The subcritical growth of the actual remainder controls the inner tail.
The original parent tail and the cutoff height pay for the outer region,
with the gain from its higher power (2s). -/
theorem barrier_remainder_tail_at_depth_exists
    {d : ℕ} (hd : 0 < d) {s ε κ A H : ℝ} (hs : 0 < s) (hε : 0 < ε) (hεs : ε < s)
    (hκ : 0 < κ) (hκ₈ : κ ≤ 1 / 8) (hA : 0 < A) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : Space d → ℝ), Measurable ψ →
      (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ (t₀ : ℝ) (x₀ c : Space d), ψ c = 0 →
      ∀ R b : ℝ, 0 < R → 0 < b → b ≤ κ * R / 4 → dist x₀ c ≤ b →
      ∀ (U : SpaceTime d → ℝ) (q M : ℝ), 0 ≤ M →
      |q| ≤ A * M * R ^ (-s) →
      let I := backwardInterval s t₀ b
      let a := κ * R / 2
      let V (z : SpaceTime d) := U z - q * ψ z.2
      (∀ᵐ z ∂volume.restrict (I ×ˢ ball x₀ (R / 4)), |U z| ≤ M) →
      (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal M) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ ((ball x₀ (b / 4))ᶜ ∩ ball x₀ a)),
        |V z| ≤ A * M * R ^ (-(s + ε)) * ‖z.2 - x₀‖ ^ (s + ε)) →
      ∀ᵐ t ∂volume.restrict I, tail s (b / 4) x₀ V t ≤
        ENNReal.ofReal (C * M * (b / R) ^ (s + ε)) := by
  let γ := s + ε
  let θ := κ / 2
  have hγ : 0 < γ := add_pos hs hε
  have hγ₂ : γ < 2 * s := by dsimp only [γ]; linarith only [hεs]
  have hθ : 0 < θ := half_pos hκ
  obtain ⟨C₀, hC₀, hZero⟩ := tail_le_of_local_power_and_outer_tail_exists
    hd (show (0 : ℝ) < 2 * s by positivity)
  obtain ⟨Cγ, hCγ, hPower⟩ := tail_le_of_local_power_and_outer_tail_exists hd hγ₂
  obtain ⟨Cψ, hCψ, hPsi⟩ := tail_le_of_holder_barrier_zero_exists hd hs
  let P := Cψ * (H * (2 : ℝ) ^ s)
  let B := (C₀ + 1) + A * P
  let C := Cγ * A + ((4 * θ)⁻¹) ^ (2 * s) * B
  have hP : 0 < P := by dsimp only [P]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ψ hMeas hHold t₀ x₀ c hc R b hR hb hbSmall hCenter U q M hM hq I a V
    hLocal hTail hAnnulus
  have ha : 0 < a := by dsimp only [a]; positivity
  have hκR : κ * R ≤ R / 8 := (mul_le_mul_of_nonneg_right hκ₈ hR.le).trans_eq (by ring)
  have haR : a ≤ R / 4 := by dsimp only [a]; linarith only [hκR, hR]
  have hbR : b ≤ R := by linarith only [hbSmall, hκR, hR]
  have hbA : b ≤ a := hbSmall.trans (by dsimp only [a]; linarith only [mul_pos hκ hR])
  have hQuarter : 0 < b / 4 := by positivity
  have hb₄A : b / 4 ≤ a := by linarith only [hbA, hb]
  have hRatio (r R' : ℝ) (hr : 0 < r) (hR' : 0 < R') (h : r ≤ R') :
      (r / R') ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hR'.le) ((div_le_one hR').mpr h) (by positivity)
  filter_upwards [ae_slices_of_ae_spacetime_restrict hLocal,
    hTail, ae_slices_of_ae_spacetime_restrict hAnnulus] with t hLt hFar hAt
  have hPower₀ : ∀ᵐ x ∂volume.restrict ((ball x₀ a)ᶜ ∩ ball x₀ (R / 4)),
      |U (t, x)| ≤ M * ‖x - x₀‖ ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hLt
  have hOuterU : tail s a x₀ U t ≤ ENNReal.ofReal ((C₀ + 1) * M) := by
    have hPow := hZero U x₀ t a (R / 4) M ha (by positivity) haR hM hPower₀
    rw [Real.rpow_zero, mul_one] at hPow
    have hLE := (ENNReal.ofReal_le_ofReal (hRatio a _ ha (by positivity) haR))
    rw [ENNReal.ofReal_one] at hLE
    calc
      _ ≤ ENNReal.ofReal (C₀ * M) +
          ENNReal.ofReal ((a / (R / 4)) ^ (2 * s)) * tail s (R / 4) x₀ U t := hPow
      _ ≤ ENNReal.ofReal (C₀ * M) + 1 * ENNReal.ofReal M :=
        add_le_add le_rfl (mul_le_mul' hLE hFar)
      _ = _ := by rw [one_mul, ← ENNReal.ofReal_add (mul_nonneg hC₀.le hM) hM]; congr 1; ring
  have hOuterψ : tail s a x₀ (fun z => ψ z.2) t ≤ ENNReal.ofReal (P * R ^ s) := by
    have hh := hPsi ψ H 1 hH.le zero_le_one hHold c hc x₀ a ha
      (by simpa only [one_mul] using hCenter.trans hbA) t
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le (haR.trans (by linarith only [hR])) hs.le) hP.le))
  have hOuterV : tail s a x₀ V t ≤ ENNReal.ofReal (B * M) := by
    have hh := tail_sub_stationary_le_of_real_bounds s a t x₀ U ψ hMeas q
      ((C₀ + 1) * M) (P * R ^ s) (A * M * R ^ (-s)) (by positivity) (by positivity)
      hOuterU hOuterψ hq
    have hCancel : R ^ (-s) * R ^ s = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    refine hh.trans_eq ?_
    congr 1
    calc
      _ = ((C₀ + 1) * M) + A * P * M * (R ^ (-s) * R ^ s) := by ring
      _ = _ := by rw [hCancel, mul_one]; dsimp only [B]; ring
  have hInner := hPower V x₀ t (b / 4) a (A * M * R ^ (-γ))
    hQuarter ha hb₄A (by positivity) hAt
  have hAddNear : Cγ * (A * M * R ^ (-γ)) * (b / 4) ^ γ ≤ Cγ * A * M * (b / R) ^ γ := by
    have hPow := Real.rpow_le_rpow hQuarter.le (by linarith only [hb] : b / 4 ≤ b) hγ.le
    calc
      _ ≤ Cγ * (A * M * R ^ (-γ)) * b ^ γ := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by rw [Real.div_rpow hb.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]; ring
  have hSplitRatio : (b / 4) / a = (4 * θ)⁻¹ * (b / R) := by
    dsimp only [a, θ]
    field_simp [hκ.ne', hR.ne']
  have hFarCoeff : ((b / 4) / a) ^ (2 * s) ≤ ((4 * θ)⁻¹) ^ (2 * s) * (b / R) ^ γ := by
    rw [hSplitRatio, Real.mul_rpow (by positivity : 0 ≤ (4 * θ)⁻¹) (div_nonneg hb.le hR.le)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hb hR)
      ((div_le_one hR).mpr hbR) hγ₂.le) (by positivity)
  calc
    _ ≤ ENNReal.ofReal (Cγ * (A * M * R ^ (-γ)) * (b / 4) ^ γ) +
        ENNReal.ofReal (((b / 4) / a) ^ (2 * s)) * tail s a x₀ V t := hInner
    _ ≤ ENNReal.ofReal (Cγ * A * M * (b / R) ^ γ) +
        ENNReal.ofReal (((4 * θ)⁻¹) ^ (2 * s) * (b / R) ^ γ) * ENNReal.ofReal (B * M) :=
      add_le_add (ENNReal.ofReal_le_ofReal hAddNear)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hFarCoeff) hOuterV)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
