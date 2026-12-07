/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorComparisonChildCap
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorComparisonCenteredTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorComparisonL1Mass

/-! One comparison step for the centered interior mass and nonlocal tail. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem comparison_tail_correction_budget
    {d : ℕ} {R κ s D A Z : ℝ} (hR : 0 < R) (hκ : 0 < κ)
    (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk' : κ ^ (2 * s) ≤ κ ^ (-(d : ℝ))) (hZA : κ ^ (-(d : ℝ)) * A ≤ Z) :
    let L := R / 128
    let q := κ * R / 128
    let W := D * (R / 8) ^ ((d : ℝ) / 2) * (R ^ ((d : ℝ) / 2) * A)
    (L ^ (-(d : ℝ)) * κ ^ (2 * s) + q ^ (-(d : ℝ))) * W ≤
      2 * (128 : ℝ) ^ (d : ℝ) * D * Z := by
  intro L q W
  have hL : 0 < L := by dsimp only [L]; positivity
  have hQL : q = κ * L := by dsimp only [q, L]; ring
  have hW : W ≤ D * R ^ (d : ℝ) * A := by
    calc
      _ ≤ D * R ^ ((d : ℝ) / 2) * (R ^ ((d : ℝ) / 2) * A) := by
        dsimp only [W]
        gcongr
        linarith
      _ = _ := by
        rw [show D * R ^ ((d : ℝ) / 2) * (R ^ ((d : ℝ) / 2) * A) =
            D * (R ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2)) * A by ring,
          ← Real.rpow_add hR, show (d : ℝ) / 2 + (d : ℝ) / 2 = d by ring]
  have hLpow : L ^ (-(d : ℝ)) * R ^ (d : ℝ) = (128 : ℝ) ^ (d : ℝ) := by
    have hr' : R / L = 128 := by dsimp only [L]; field_simp [hR.ne']
    rw [← hr', Real.div_rpow hR.le hL.le, Real.rpow_neg hL.le]
    ring
  calc
    _ ≤ (L ^ (-(d : ℝ)) * κ ^ (-(d : ℝ)) + q ^ (-(d : ℝ))) *
        (D * R ^ (d : ℝ) * A) :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hk' (by positivity)) le_rfl)
        hW (by dsimp only [W]; positivity) (by positivity)
    _ = 2 * (128 : ℝ) ^ (d : ℝ) * D * (κ ^ (-(d : ℝ)) * A) := by
      rw [hQL, Real.mul_rpow hκ.le hL.le]
      calc
        _ = 2 * (L ^ (-(d : ℝ)) * R ^ (d : ℝ)) * D * (κ ^ (-(d : ℝ)) * A) := by ring
        _ = _ := by rw [hLpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZA (by positivity)

/-- The center value of the actual homogeneous comparison gives decay of the
original solution's centered mass and tail. The correction enters only through
its true spatial L² sections. -/
theorem publicWeak_homogeneous_comparison_centered_decay_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 128 ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) {R κ : ℝ}, 0 < R → 0 < κ → κ ≤ θ →
      ∀ (u w : SpaceTime d → ℝ) (E A : ℝ), 0 ≤ E → 0 ≤ A →
        let p := (d : ℝ) + 2 * s
        let r := R / 8
        let ρ := κ * R
        let I := backwardInterval s t₀ R
        let J := backwardInterval s t₀ r
        let Iρ := backwardInterval s t₀ ρ
        IsWeakSolution s (fun _ => K₀) J (ball x₀ r) (fun z => u z - w z) 0 →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        AEStronglyMeasurable w (volume.restrict (J ×ˢ univ)) →
        (∀ t x, x ∉ ball x₀ r → w (t, x) = 0) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal (R ^ ((d : ℝ) / 2) * A)) →
        eLpNorm u 1 (volume.restrict (I ×ˢ ball x₀ R)) ≤ ENNReal.ofReal (R ^ p * E) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          tail s (R / 128) x₀ u t ≤ ENNReal.ofReal E) →
        ∃ c : ℝ,
          let U (z : SpaceTime d) := u z - c
          let B := C * (κ ^ α * E + κ ^ (-(d : ℝ)) * A)
          eLpNorm U 1 (volume.restrict (Iρ ×ˢ ball x₀ ρ)) ≤ ENNReal.ofReal (ρ ^ p * B) ∧
          ∀ᵐ t ∂(volume : Measure ℝ).restrict Iρ,
            tail s (ρ / 128) x₀ U t ≤ ENNReal.ofReal B := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hαs : α < 2 * s := hαmax.trans_le (min_le_left _ _)
  obtain ⟨C₀, hC₀, hCap⟩ := publicWeak_frozen_homogeneous_cap_from_parent_data_exists
    (d := d) hs hs₁ hds hlower hupper hα hαmax
  obtain ⟨C₁, hC₁, hTailBound⟩ := interior_comparison_centered_tail_ratio_le_exists hd hs hα hαs
  obtain ⟨θ, hθ, hθ₀, hGeo⟩ := interior_comparison_child_cap_exists (d := d) hs hα
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let D := V ^ (1 / 2 : ℝ)
  let B := C₀ * (8 : ℝ) ^ α
  let Cmass := 2 * B * V + D
  let Ctail := C₁ * (2 * B + 1 + C₀ + 2 * (128 : ℝ) ^ (d : ℝ) * D)
  let C := Cmass + Ctail
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCmass : 0 ≤ Cmass := by dsimp only [Cmass]; positivity
  have hCtail : 0 < Ctail := by dsimp only [Ctail]; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos hCmass hCtail
  refine ⟨C, θ, hC, hθ, hθ₀, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R κ hR hκ hκθ u w E A hE hA p r ρ I J Iρ
    hWeak hu hw hSupp hTwo hMass hTail
  let S := Ioc (t₀ - (1 / 2) * (r / 4) ^ (2 * s)) t₀ ×ˢ ball x₀ (r / 8)
  let L := R / 128
  let q := ρ / 128
  let N := R ^ ((d : ℝ) / 2) * A
  let Z := κ ^ α * E + κ ^ (-(d : ℝ)) * A
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hκ₁ : κ ≤ 1 := (hκθ.trans hθ₀).trans (by norm_num)
  have hkα : κ ^ α ≤ κ ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hκ hκ₁ (by linarith only [hα, hd₀])
  have hkS : κ ^ (2 * s) ≤ κ ^ α :=
    Real.rpow_le_rpow_of_exponent_ge hκ hκ₁ hαs.le
  have hDec : κ ^ α * (E + A) ≤ Z := by
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hkα hA)
  have hρ : 0 < ρ := mul_pos hκ hR
  have hr : 0 < r := by dsimp only [r]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLr : L ≤ r := by dsimp only [L, r]; linarith
  have hq : 0 < q := by dsimp only [q]; positivity
  have hqρ : q ≤ ρ := by dsimp only [q]; linarith
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hJI : J ⊆ I := backwardInterval_subset (sub_le_sub_left
    (radius_two_mul_s_mono hs hr (by dsimp only [r]; linarith)) _) le_rfl
  obtain ⟨hIρJ, hρL, hFit, hTime⟩ := hGeo t₀ x₀ hR hκ hκθ
  have hIρI : Iρ ⊆ I := hIρJ.trans hJI
  have hρr : ρ ≤ r := hρL.trans hLr
  have hqL : q ≤ L := hqρ.trans hρL
  obtain ⟨g, _, hEq, hCenter, hPoint⟩ := hCap K₀ hK hTrans t₀ x₀ R hR u w E A hE hA
    hWeak hu hw hSupp hTwo hMass hTail
  let c := g (t₀, x₀)
  let P := B * (κ ^ α * (E + A))
  let H := C₀ * (E + A) / r ^ α
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hPZ : P ≤ B * Z := mul_le_mul_of_nonneg_left hDec hB.le
  have hRatio : ρ / r = 8 * κ := by dsimp only [ρ, r]; field_simp [hR.ne']
  have hScale : (ρ / r) ^ α = (8 : ℝ) ^ α * κ ^ α := by
    rw [hRatio, Real.mul_rpow (by norm_num) hκ.le]
  have hHS : H * ρ ^ α = P := by
    calc
      _ = C₀ * (E + A) * (ρ / r) ^ α := by
        dsimp only [H]
        rw [Real.div_rpow hρ.le hr.le]
        ring
      _ = _ := by
        rw [hScale]
        dsimp only [P, B]
        ring
  have hNear : ∀ᵐ z ∂volume.restrict (Iρ ×ˢ ball x₀ L),
      |u z - w z - c| ≤ P + H * ‖z.2 - x₀‖ ^ α := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hFit hEq,
      ae_restrict_mem (show MeasurableSet (Iρ ×ˢ ball x₀ L) from
        measurableSet_Ioo.prod measurableSet_ball)] with z hz hMem
    change u z - w z = g z at hz
    rw [hz]
    refine (hPoint z (hFit hMem)).trans ?_
    rw [Real.div_rpow (norm_nonneg _) hr.le, mul_add]
    have ht := mul_le_mul_of_nonneg_left (hTime z.1 hMem.1)
      (mul_nonneg hC₀.le (add_nonneg hE hA))
    calc
      _ = H * ‖z.2 - x₀‖ ^ α +
          C₀ * (E + A) * (|z.1 - t₀| / (R / 8) ^ (2 * s)) ^ (α / (2 * s)) := by
        dsimp only [H]
        ring
      _ ≤ H * ‖z.2 - x₀‖ ^ α + P :=
        add_le_add le_rfl (ht.trans_eq (by dsimp only [P, B]; ring))
      _ = _ := add_comm _ _
  have hMρ : ∀ᵐ z ∂volume.restrict (Iρ ×ˢ ball x₀ ρ), |u z - w z - c| ≤ 2 * P := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (prod_mono Subset.rfl (ball_subset_ball hρL)) hNear,
      ae_restrict_mem (show MeasurableSet (Iρ ×ˢ ball x₀ ρ) from
        measurableSet_Ioo.prod measurableSet_ball)] with z hz hMem
    have hDist : ‖z.2 - x₀‖ ≤ ρ := by simpa [mem_ball, dist_eq_norm] using hMem.2.le
    have hSp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hDist hα.le) hH
    rw [hHS] at hSp
    exact hz.trans (by linarith only [hSp])
  have hTwoρ := ae_restrict_of_ae_restrict_of_subset hIρJ hTwo
  refine ⟨c, ?_, ?_⟩
  · have hUm := hu.mono_measure (Measure.restrict_mono_set _
      (prod_mono hIρI (subset_univ (ball x₀ ρ))))
    have hWm := hw.mono_measure (Measure.restrict_mono_set _
      (prod_mono hIρJ (subset_univ (ball x₀ ρ))))
    have hm := interior_comparison_centered_l1_mass_le hd hρ hρr hN (by positivity : 0 ≤ 2 * P)
      x₀ u w c hUm hWm hTwoρ hMρ
    refine hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hPower : ρ ^ (-(d : ℝ) / 2) * R ^ ((d : ℝ) / 2) = κ ^ (-(d : ℝ) / 2) := by
      rw [show ρ = κ * R from rfl, Real.mul_rpow hκ.le hR.le, mul_assoc, ← Real.rpow_add hR,
        show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    have hHalf : κ ^ (-(d : ℝ) / 2) ≤ κ ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hκ hκ₁ (by linarith only [hd₀])
    have hErr : κ ^ (-(d : ℝ) / 2) * A ≤ Z := by
      refine (mul_le_mul_of_nonneg_right hHalf hA).trans (le_add_of_nonneg_left ?_)
      positivity
    calc
      _ = V * (2 * P) + D * (κ ^ (-(d : ℝ) / 2) * A) := by
        rw [← hPower]
        dsimp only [D, N]
        ring
      _ ≤ Cmass * Z := by
        dsimp only [Cmass]
        linarith only [mul_le_mul_of_nonneg_left hPZ (show 0 ≤ 2 * V by positivity),
          mul_le_mul_of_nonneg_left hErr hD]
      _ ≤ C * Z := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCtail.le) hZ
  · have huρ := hu.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hIρI))
    have hwρ := hw.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hIρJ))
    filter_upwards [ae_aemeasurable_spatial_section Iρ u huρ,
      ae_aemeasurable_spatial_section Iρ w hwρ, hTwoρ,
      ae_restrict_of_ae_restrict_of_subset hIρI hTail, ae_slices_of_ae_spacetime_restrict hNear]
      with t hut hwt hTwo' hTail' hNear'
    have h := hTailBound x₀ u w t r L q c P H E N hL hLr hq hqL hP hH hE hN
      hut hwt (hSupp t) hTwo' hTail' hNear'
    have hQL : q = κ * L := by dsimp only [q, ρ, L]; ring
    have hQratio : q / L = κ := by rw [hQL, mul_div_cancel_right₀ _ hL.ne']
    have hLow : H * q ^ α ≤ P := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hq.le hqρ hα.le) hH).trans_eq hHS
    have hFar : (E + |c|) * κ ^ (2 * s) ≤ (1 + C₀) * Z := by
      calc
        _ ≤ (1 + C₀) * (E + A) * κ ^ α := by
          have hE' : E ≤ E + A := le_add_of_nonneg_right hA
          have hc : |c| ≤ C₀ * (E + A) := hCenter
          have hCost : E + |c| ≤ (1 + C₀) * (E + A) := by
            rw [add_mul 1 C₀, one_mul]
            exact add_le_add hE' hc
          exact mul_le_mul hCost hkS (by positivity) (by positivity)
        _ = (1 + C₀) * (κ ^ α * (E + A)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hDec (by positivity)
    let W := D * r ^ ((d : ℝ) / 2) * N
    have hSum := comparison_tail_correction_budget (d := d) (s := s) (D := D)
      hR hκ hD hA (hkS.trans hkα) (show κ ^ (-(d : ℝ)) * A ≤ Z from
        le_add_of_nonneg_left (by positivity))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change C₁ * (P + H * q ^ α + (E + |c|) * (q / L) ^ (2 * s) +
      (L ^ (-(d : ℝ)) * (q / L) ^ (2 * s) + q ^ (-(d : ℝ))) * W) ≤ C * Z
    rw [hQratio]
    refine (show _ ≤ Ctail * Z from ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCmass) hZ)
    dsimp only [Ctail]
    rw [mul_assoc C₁]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    linarith only [hSum, hFar, hPZ, hLow]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
