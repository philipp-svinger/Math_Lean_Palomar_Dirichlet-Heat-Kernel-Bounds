/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1Replacement
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorModifiedTailSplit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift

/-! The actual centered frozen correction with a small near-tail coefficient. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem centeredFrozen_scalar_budget
    (d : ℕ) {s σ k V C₀ R δ a M T E X : ℝ} {N S F energy : ℝ≥0∞}
    (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < 2 * s) (hk : 0 ≤ k) (hβ : 0 < 2 * s - k)
    (hV : 0 < V) (hC₀ : 0 < C₀) (hR : 0 < R) (hR₁ : R ≤ 1) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hE : 0 ≤ E) :
    let p := (d : ℝ) + 2 * s
    let β := 2 * s - k
    let r₀ := R / 8
    let b := 4 * r₀
    let j := (d : ℝ) * V / (2 * s)
    let L := 2 + V⁻¹
    let P := 1 + L * (1 + j + V)
    let S₀ := (8 : ℝ) ^ p + (64 : ℝ) ^ (2 * s) + P + 1
    let C := C₀ * S₀
    let H := M + |a|
    let G := T + |a| * j
    let Y := M + T + E
    let e := -p + σ
    let D := 1 + δ ^ e
    let Tm := (δ / b) ^ σ * ((64 : ℝ) ^ (2 * s) * E) +
      b ^ (2 * s - σ) * (δ ^ e * V * H)
    let A := C * (δ ^ σ * E + D * R ^ σ * E + D * R ^ β * (M + T + F.toReal))
    X ≤ R ^ p * E → H ≤ L * Y → S.toReal ≤ G →
    N.toReal + energy.toReal ^ (1 / 2 : ℝ) ≤
      C₀ * (r₀ ^ (σ - 2 * s - (d : ℝ) / 2) * X +
        r₀ ^ (σ + (d : ℝ) / 2) * Tm +
        r₀ ^ ((d : ℝ) / 2 + 2 * s) * (H + S.toReal + r₀ ^ (-k) * F.toReal)) →
    r₀ ^ (-(d : ℝ) / 2) * N.toReal ≤ A := by
  intro p β r₀ b j L P S₀ C H G Y e D Tm A hX hHY hSreal hBudget
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀R : r₀ ≤ R := by dsimp only [r₀]; linarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbR : b ≤ R := by dsimp only [b, r₀]; linarith
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hG : 0 ≤ G := by dsimp only [G, j]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; exact le_add_of_nonneg_right (by positivity)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hβs : β ≤ 2 * s := sub_le_self _ hk
  have hTwoS : 0 < 2 * s := by positivity
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hScaling : r₀ ^ (-(d : ℝ) / 2) * N.toReal ≤ C₀ *
      (r₀ ^ (σ - p) * X + r₀ ^ σ * Tm + r₀ ^ (2 * s) * (H + S.toReal) +
        r₀ ^ β * F.toReal) := by
    have hLin := (le_add_of_nonneg_right (Real.rpow_nonneg ENNReal.toReal_nonneg (1 / 2 : ℝ))).trans
      hBudget
    refine (mul_le_mul_of_nonneg_left hLin (Real.rpow_nonneg hr₀.le _)).trans_eq ?_
    have h₁ : r₀ ^ (-(d : ℝ) / 2) * r₀ ^ (σ - 2 * s - (d : ℝ) / 2) =
        r₀ ^ (σ - p) := by
      rw [← Real.rpow_add hr₀]
      congr 1
      dsimp only [p]
      ring
    have h₂ : r₀ ^ (-(d : ℝ) / 2) * r₀ ^ (σ + (d : ℝ) / 2) = r₀ ^ σ := by
      rw [← Real.rpow_add hr₀]
      congr 1
      ring
    have h₃ : r₀ ^ (-(d : ℝ) / 2) * r₀ ^ ((d : ℝ) / 2 + 2 * s) = r₀ ^ (2 * s) := by
      rw [← Real.rpow_add hr₀]
      congr 1
      ring
    have h₄ : r₀ ^ (2 * s) * r₀ ^ (-k) = r₀ ^ β := by
      rw [← Real.rpow_add hr₀]
      congr 1
    change r₀ ^ (-(d : ℝ) / 2) *
      (C₀ * (r₀ ^ (σ - 2 * s - (d : ℝ) / 2) * X +
        r₀ ^ (σ + (d : ℝ) / 2) * Tm +
        r₀ ^ ((d : ℝ) / 2 + 2 * s) * (H + S.toReal + r₀ ^ (-k) * F.toReal))) = _
    calc
      _ = C₀ * ((r₀ ^ (-(d : ℝ) / 2) * r₀ ^ (σ - 2 * s - (d : ℝ) / 2)) * X +
          (r₀ ^ (-(d : ℝ) / 2) * r₀ ^ (σ + (d : ℝ) / 2)) * Tm +
          (r₀ ^ (-(d : ℝ) / 2) * r₀ ^ ((d : ℝ) / 2 + 2 * s)) *
            (H + S.toReal + r₀ ^ (-k) * F.toReal)) := by ring
      _ = _ := by
        rw [h₁, h₂, h₃, mul_add (r₀ ^ (2 * s)), ← mul_assoc _ (r₀ ^ (-k)), h₄]
        ring
  have hσR : r₀ ^ σ ≤ R ^ σ := Real.rpow_le_rpow hr₀.le hr₀R hσ
  have h2R : r₀ ^ (2 * s) ≤ R ^ (2 * s) := Real.rpow_le_rpow hr₀.le hr₀R hTwoS.le
  have hMassScale : r₀ ^ (σ - p) * X ≤ (8 : ℝ) ^ p * R ^ σ * E := by
    have hratio : R / r₀ = 8 := by dsimp only [r₀]; field_simp [hR.ne']
    calc
      _ ≤ r₀ ^ (σ - p) * (R ^ p * E) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (8 : ℝ) ^ p * r₀ ^ σ * E := by
        rw [← hratio, Real.div_rpow hR.le hr₀.le, Real.rpow_sub hr₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσR (by positivity)) hE
  have hbPow : b ^ (2 * s) ≤ R ^ (2 * s) := Real.rpow_le_rpow hb.le hbR hTwoS.le
  have hRatio : (r₀ / b) ^ σ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hb).2 (by dsimp only [b]; linarith)) hσ
  have hModScale : r₀ ^ σ * Tm ≤
      (64 : ℝ) ^ (2 * s) * δ ^ σ * E + R ^ (2 * s) * (δ ^ e * V * H) := by
    have hNe : r₀ ^ σ * (δ / b) ^ σ = (r₀ / b) ^ σ * δ ^ σ := by
      rw [Real.div_rpow hδ.le hb.le, Real.div_rpow hr₀.le hb.le]
      ring
    have hFa : r₀ ^ σ * b ^ (2 * s - σ) = (r₀ / b) ^ σ * b ^ (2 * s) := by
      rw [Real.div_rpow hr₀.le hb.le, Real.rpow_sub hb]
      ring
    change r₀ ^ σ * ((δ / b) ^ σ * ((64 : ℝ) ^ (2 * s) * E) +
      b ^ (2 * s - σ) * (δ ^ e * V * H)) ≤ _
    rw [mul_add, ← mul_assoc (r₀ ^ σ) ((δ / b) ^ σ), hNe,
      ← mul_assoc (r₀ ^ σ) (b ^ (2 * s - σ)), hFa]
    have hNear := mul_le_mul_of_nonneg_right hRatio
      (show 0 ≤ δ ^ σ * ((64 : ℝ) ^ (2 * s) * E) by positivity)
    have hFar := mul_le_mul_of_nonneg_right
      (mul_le_mul hRatio hbPow (by positivity) (by norm_num))
      (show 0 ≤ δ ^ e * V * H by positivity)
    linarith only [hNear, hFar]
  have hSscale : r₀ ^ (2 * s) * (H + S.toReal) ≤ R ^ (2 * s) * (H + G) :=
    mul_le_mul h2R (add_le_add le_rfl hSreal) (by positivity) (by positivity)
  have hFscale : r₀ ^ β * F.toReal ≤ R ^ β * F.toReal :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr₀.le hr₀R hβ.le) ENNReal.toReal_nonneg
  have hHfar : H + G + δ ^ e * V * H ≤ P * D * Y := by
    have hYa : |a| ≤ H := le_add_of_nonneg_left hM
    have hTY : T ≤ Y := by dsimp only [Y]; linarith only [hM, hE]
    have h1 : H + G ≤ P * Y := by
      dsimp only [G, P]
      have hCenter := mul_le_mul_of_nonneg_right hYa hj
      have hh := mul_le_mul_of_nonneg_left hHY (show 0 ≤ 1 + j by positivity)
      nlinarith only [hTY, hCenter, hh, (show 0 ≤ L * V * Y by positivity)]
    have h2 : V * H ≤ P * Y := by
      dsimp only [P]
      nlinarith only [mul_le_mul_of_nonneg_left hHY hV.le, hY,
        (show 0 ≤ L * (1 + j) * Y by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hδ.le e)
    change H + G + δ ^ e * V * H ≤ P * (1 + δ ^ e) * Y
    linarith only [h1, h3]
  have hRest :
      r₀ ^ (σ - p) * X + r₀ ^ σ * Tm + r₀ ^ (2 * s) * (H + S.toReal) +
        r₀ ^ β * F.toReal ≤
      S₀ * (δ ^ σ * E + D * R ^ σ * E + D * R ^ β * (M + T + F.toReal)) := by
    have hRM : R ^ (2 * s) ≤ R ^ σ :=
      Real.rpow_le_rpow_of_exponent_ge hR hR₁ hσs.le
    have hRF : R ^ (2 * s) ≤ R ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hR hR₁ hβs
    have hSmall := mul_le_mul_of_nonneg_left hHfar (Real.rpow_nonneg hR.le (2 * s))
    have hYsplit : R ^ (2 * s) * (P * D * Y) ≤
        P * D * R ^ σ * E + P * D * R ^ β * (M + T) := by
      have a := mul_le_mul_of_nonneg_right hRM (show 0 ≤ P * D * E by positivity)
      have b := mul_le_mul_of_nonneg_right hRF (show 0 ≤ P * D * (M + T) by positivity)
      dsimp only [Y]
      linarith only [a, b]
    have hOne : (8 : ℝ) ^ p * R ^ σ * E ≤ (8 : ℝ) ^ p * D * R ^ σ * E := by
      have h := mul_le_mul_of_nonneg_right hD (show 0 ≤ (8 : ℝ) ^ p * R ^ σ * E by positivity)
      linarith only [h]
    have hTwo : R ^ β * F.toReal ≤ D * R ^ β * F.toReal :=
      (le_mul_of_one_le_left (show 0 ≤ R ^ β * F.toReal by positivity) hD).trans_eq (by ring)
    have hC1 : (64 : ℝ) ^ (2 * s) ≤ S₀ := by
      dsimp only [S₀]
      linarith only [hP, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((d : ℝ) + 2 * s)]
    have hC2 : (8 : ℝ) ^ p + P ≤ S₀ := by
      dsimp only [S₀, p]
      linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) (2 * s)]
    have hC3 : P + 1 ≤ S₀ := by
      dsimp only [S₀]
      linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((d : ℝ) + 2 * s),
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) (2 * s)]
    have hh₁ := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ δ ^ σ * E by positivity)
    have hh₂ := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ D * R ^ σ * E by positivity)
    have hh₃ := mul_le_mul_of_nonneg_right hC3 (show 0 ≤ D * R ^ β * (M + T + F.toReal) by
      positivity)
    have hh₄ : D * R ^ β * (P * (M + T) + F.toReal) ≤
        D * R ^ β * ((P + 1) * (M + T + F.toReal)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith only [hM, hT, mul_nonneg hP.le (ENNReal.toReal_nonneg (a := F))]
    linarith only [hMassScale, hModScale, hSscale, hFscale, hSmall, hYsplit, hOne, hTwo,
      hh₁, hh₂, hh₃, hh₄]
  have hNbound : r₀ ^ (-(d : ℝ) / 2) * N.toReal ≤ A := by
    exact hScaling.trans ((mul_le_mul_of_nonneg_left hRest hC₀.le).trans_eq (by
      dsimp only [A, C]
      ring))
  exact hNbound

/-- The original centered weak equation gives the actual frozen correction.
Splitting its modified tail at `δ` isolates `δ^σ` before the radius and
data are chosen. The remaining tail cost retains its full physical power. -/
theorem interior_centered_frozen_correction_exists
    {d : ℕ} (hd : 0 < d) {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R δ : ℝ), 0 < R → R ≤ 1 / 2 → 0 < δ →
      ∀ (u f : SpaceTime d → ℝ) (a M T E : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ E →
        let p := (d : ℝ) + 2 * s
        let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
        let U (z : SpaceTime d) := u z - a
        let I := backwardInterval s t₀ R
        let J := backwardInterval s t₀ (R / 8)
        let B := ball x₀ R
        let F := mixedLpNorm q r I B f
        let D := 1 + δ ^ (-p + σ)
        let A := C * (δ ^ σ * E + D * R ^ σ * E + D * R ^ β * (M + T + F.toReal))
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        (∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal T) →
        eLpNorm U 1 (volume.restrict (I ×ˢ B)) ≤ ENNReal.ofReal (R ^ p * E) →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 128) x₀ U t ≤ ENNReal.ofReal E) →
        ∃ w : SpaceTime d → ℝ,
          IsWeakSolution s (frozenKernel K t₀ x₀) J (ball x₀ (R / 8))
            (fun z => U z - w z) 0 ∧
          AEStronglyMeasurable w (volume.restrict (J ×ˢ univ)) ∧
          (∀ t x, x ∉ ball x₀ (R / 8) → w (t, x) = 0) ∧
          ∀ᵐ t ∂volume.restrict J,
            eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ (R / 8))) ≤
              ENNReal.ofReal (R ^ ((d : ℝ) / 2) * A) := by
  obtain ⟨C₀, hC₀, hFrozen⟩ := frozen_replacement_l1_budget_exists hd hs hs₁ hds
    hσ hσs hlower hupper hq hr hgap
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let j := (d : ℝ) * V / (2 * s)
  let L := 2 + V⁻¹
  let P := 1 + L * (1 + j + V)
  let S₀ := (8 : ℝ) ^ ((d : ℝ) + 2 * s) + (64 : ℝ) ^ (2 * s) + P + 1
  let C := C₀ * S₀
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hj : 0 < j := div_pos (mul_pos (Nat.cast_pos.mpr hd) hV) (by positivity)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hS₀ : 0 < S₀ := by dsimp only [S₀]; positivity
  refine ⟨C, mul_pos hC₀ hS₀, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R δ hR hR₀ hδ u f a M T E hM hT hE
    p β U I J B F D A hu hF hHeight hFar hMass hTail
  let r₀ := R / 8
  let b := 4 * r₀
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let H := M + |a|
  let G := T + |a| * j
  let Y := M + T + E
  let e := -p + σ
  let Tm := (δ / b) ^ σ * ((64 : ℝ) ^ (2 * s) * E) +
    b ^ (2 * s - σ) * (δ ^ e * V * H)
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀R : r₀ ≤ R := by dsimp only [r₀]; linarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have hbR : b ≤ R := by dsimp only [b, r₀]; linarith
  have hR₁ : R ≤ 1 := hR₀.trans (by norm_num)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; exact le_add_of_nonneg_right (by positivity)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hTm : 0 ≤ Tm := by dsimp only [Tm]; positivity
  have hβ : 0 < β := by dsimp only [β]; linarith only [hgap]
  have hk : 0 ≤ k := by dsimp only [k, invExponent]; positivity
  have hβs : β ≤ 2 * s := sub_le_self _ hk
  have hTwoS : 0 < 2 * s := by positivity
  have hRound : 8 * r₀ = R := by dsimp only [r₀]; ring
  have hBall : B ⊆ ball (0 : Space d) 1 := by
    apply ball_subset_of_center_distance
    have hx : ‖x₀‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx₀
    simp only [sub_zero]
    linarith only [hx, hR₀]
  have huM := hu.2.2.2.1
  have hUmeas : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    huM.sub aestronglyMeasurable_const
  have huQ := huM.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ B)))
  have hUQ := hUmeas.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ B)))
  have ha := interior_abs_center_constant_le hd hR hM hE x₀ u a huQ
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_right hBall) hHeight) hMass
  have hHY : H ≤ L * Y := by
    have hMY : M ≤ Y := by dsimp only [Y]; linarith only [hT, hE]
    have hEY : E ≤ Y := by dsimp only [Y]; linarith only [hT, hM]
    dsimp only [H, L]
    rw [div_eq_mul_inv] at ha
    rw [add_mul]
    linarith only [ha, hMY, mul_le_mul_of_nonneg_right hEY (inv_nonneg.mpr hV.le)]
  have hUH : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |U z| ≤ H := by
    filter_upwards [hHeight] with z hz
    exact (show |u z - a| ≤ |u z| + |a| by
      simpa only [Real.norm_eq_abs] using norm_sub_le (u z) a).trans (add_le_add hz le_rfl)
  have hFarU : ∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) U t ≤ ENNReal.ofReal G := by
    filter_upwards [ae_aemeasurable_spatial_section I u huM, hFar] with t ht hTt
    exact interior_tail_sub_const_le hd hs one_pos hT 0 u a t ht hTt
  let S := tailTimeNorm ∞ I s 1 (0 : Space d) U
  have hS : S ≤ ENNReal.ofReal G :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 I 0 U hUmeas _ hFarU
  have hSfin := hS.trans_lt ENNReal.ofReal_lt_top
  have hSreal : S.toReal ≤ G := by
    simpa only [ENNReal.toReal_ofReal hG] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  have hBoundTail : ∀ᵐ t ∂volume.restrict I,
      modifiedTail s σ (ball 0 1) b x₀ U t ≤ ENNReal.ofReal Tm := by
    filter_upwards [hTail, ae_slices_of_ae_spacetime_restrict hUH] with t hSmall hH'
    have h0 : 0 < R / 128 := by positivity
    have h0b : R / 128 ≤ b := by dsimp only [b, r₀]; linarith
    have hratio : b / (R / 128) = 64 := by dsimp only [b, r₀]; field_simp [hR.ne']; norm_num
    have hTb : tail s b x₀ U t ≤ ENNReal.ofReal ((64 : ℝ) ^ (2 * s) * E) := by
      have h := tail_le_scaled_tail_of_radius_le s (R / 128) b h0 h0b x₀ U t
      rw [hratio] at h
      rw [ENNReal.ofReal_mul (by positivity)]
      exact h.trans (mul_le_mul_of_nonneg_left hSmall bot_le)
    have h := modifiedTail_le_ordinary_tail_add_far_height hσ hσs hb hδ hH x₀ U t hH'
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hTb bot_le) le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show -(d : ℝ) - 2 * s + σ = e by dsimp only [e, p]; ring]
  have hConst : IsWeakSolution s K I B U f := by
    have hI : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
    exact publicWeak_sub_const hd hs hs₁ hI hu a
  obtain ⟨w, hwk, hSupp, _, hwM, hNfin, _, hBudget⟩ :=
    hFrozen univ isOpen_univ K hK hHolder t₀ x₀ ht₀ hx₀ r₀ hr₀
      (by dsimp only [r₀]; linarith) U f H Tm hH hTm
      (by simpa only [hRound, univ_inter] using hConst)
      (by simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]; exact eventually_bot)
      (by simpa only [hRound, univ_inter] using hF)
      (by simpa only [hRound] using hUH)
      (by simpa only [hRound] using hSfin)
      (by simpa only [hRound] using hBoundTail)
  simp only [univ_inter] at hwk hSupp
  simp only [hRound, univ_inter] at hBudget
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - r₀ ^ (2 * s)) t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ r₀))
  let X := ∫ z in I ×ˢ B, |U z|
  have hX : X ≤ R ^ p * E := by
    have hEq : X = (eLpNorm U 1 (volume.restrict (I ×ˢ B))).toReal := by
      dsimp only [X]
      rw [eLpNorm_one_eq_lintegral_eNorm hUQ]
      simp only [Real.eNorm_eq_ofReal_abs]
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hUQ.norm)
    rw [hEq]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ R ^ p * E by positivity)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass)
  have hNbound : r₀ ^ (-(d : ℝ) / 2) * N.toReal ≤ A :=
    centeredFrozen_scalar_budget d hs hσ hσs hk hβ hV hC₀
      hR hR₁ hδ hM hT hE hX hHY hSreal hBudget
  have hA : 0 ≤ A := by dsimp only [A, C]; positivity
  have hNr : N.toReal ≤ r₀ ^ ((d : ℝ) / 2) * A := by
    have hPow : r₀ ^ ((d : ℝ) / 2) * r₀ ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr₀, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    simpa only [← mul_assoc, hPow, one_mul] using
      mul_le_mul_of_nonneg_left hNbound (Real.rpow_nonneg hr₀.le ((d : ℝ) / 2))
  have hNfull : N ≤ ENNReal.ofReal (R ^ ((d : ℝ) / 2) * A) := by
    calc
      N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal (show N ≠ ∞ from hNfin.ne)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hNr.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr₀.le hr₀R (by positivity)) hA))
  refine ⟨w, hwk, hwM, hSupp, ?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)]
    with t ht
  exact (le_iSup_of_le t (le_iSup
    (fun _ : t ∈ Ioc (t₀ - r₀ ^ (2 * s)) t₀ => eLpNorm (fun x => w (t, x)) 2
      (volume.restrict (ball x₀ r₀))) ⟨ht.1, ht.2.le⟩)).trans hNfull

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
