/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HomogeneousL1HigherHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorComparisonL1Mass

/-! Higher regularity of the actual frozen comparison on its correction cylinder. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- Parent mass and tail, together with the supported correction's actual
section bound, control the homogeneous comparison through its top time. -/
theorem publicWeak_frozen_homogeneous_cap_from_parent_data_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u w : SpaceTime d → ℝ) (E A : ℝ), 0 ≤ E → 0 ≤ A →
        let p := (d : ℝ) + 2 * s
        let r := R / 8
        let I := backwardInterval s t₀ R
        let J := backwardInterval s t₀ r
        let v (z : SpaceTime d) := u z - w z
        IsWeakSolution s (fun _ => K₀) J (ball x₀ r) v 0 →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        AEStronglyMeasurable w (volume.restrict (J ×ˢ univ)) →
        (∀ t x, x ∉ ball x₀ r → w (t, x) = 0) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal (R ^ ((d : ℝ) / 2) * A)) →
        eLpNorm u 1 (volume.restrict (I ×ˢ ball x₀ R)) ≤ ENNReal.ofReal (R ^ p * E) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          tail s (R / 128) x₀ u t ≤ ENNReal.ofReal E) →
        let S := Ioc (t₀ - (1 / 2) * (r / 4) ^ (2 * s)) t₀ ×ˢ ball x₀ (r / 8)
        ∃ g : SpaceTime d → ℝ, ContinuousOn g S ∧ v =ᵐ[volume.restrict S] g ∧
          |g (t₀, x₀)| ≤ C * (E + A) ∧
          ∀ z ∈ S,
            |g z - g (t₀, x₀)| ≤ C * (E + A) *
              ((‖z.2 - x₀‖ / r) ^ α + (|z.1 - t₀| / r ^ (2 * s)) ^ (α / (2 * s))) := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  obtain ⟨C₀, hC₀, hHolder⟩ := publicWeak_homogeneous_l1_higher_holder_closedTop_exists
    (d := d) hs hs₁ hds hlower hupper hα hαmax
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let K₁ := (8 : ℝ) ^ ((d : ℝ) + 2 * s) + V ^ (1 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2)
  let K₂ := (8 : ℝ) ^ (2 * s) + (16 : ℝ) ^ (d : ℝ) * V ^ (1 / 2 : ℝ)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨C₀ * (K₁ + K₂), mul_pos hC₀ (add_pos hK₁ hK₂), ?_⟩
  intro K₀ hK hTrans t₀ x₀ R hR u w E A hE hA p r I J v hWeak hu hw hSupport
    hTwo hMass hTail S
  let L := R / 128
  let N := R ^ ((d : ℝ) / 2) * A
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : r ≤ R := by dsimp only [r]; linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLr : L ≤ r / 2 := by dsimp only [L, r]; linarith
  have hRJ : J ⊆ I := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hr hrR) _) le_rfl
  have hRQ : J ×ˢ ball x₀ r ⊆ I ×ˢ ball x₀ R := prod_mono hRJ (ball_subset_ball hrR)
  have hwJ := hw.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ
    (ball x₀ r))))
  have hMassW := correction_l1_mass_on_cylinder_le hd hr (le_refl r) hN x₀ w hwJ hTwo
  have hMassU := (eLpNorm_mono_measure u (Measure.restrict_mono_set _ hRQ)).trans hMass
  have hMassV : eLpNorm v 1 (volume.restrict (J ×ˢ ball x₀ r)) ≤
      ENNReal.ofReal (R ^ p * E + r ^ (2 * s) * (V ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2) * N)) := by
    change eLpNorm (u + -w) 1 _ ≤ _
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (p := (1 : ℝ≥0∞)) le_rfl).trans
      (add_le_add hMassU (by simpa only [eLpNorm_neg] using hMassW))
  have hRratio : R / r = 8 := by dsimp only [r]; field_simp [hR.ne']
  have hScale₁ : r ^ (-p) * R ^ p = (8 : ℝ) ^ p := by
    rw [← hRratio, Real.div_rpow hR.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv, mul_comm]
  have hScale₂ : r ^ (-p) * r ^ (2 * s) * r ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2) =
      (8 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr,
      show -p + 2 * s + (d : ℝ) / 2 = -((d : ℝ) / 2) by dsimp only [p]; ring,
      ← hRratio, Real.div_rpow hR.le hr.le, Real.rpow_neg hr.le]
    ring
  have hMassV' : r ^ (-p) * (eLpNorm v 1 (volume.restrict (J ×ˢ ball x₀ r))).toReal ≤
      K₁ * (E + A) := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMassV
    rw [ENNReal.toReal_ofReal (by positivity)] at hm
    refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hr.le _)).trans ?_
    calc
      _ = (r ^ (-p) * R ^ p) * E +
          (V ^ (1 / 2 : ℝ) * (r ^ (-p) * r ^ (2 * s) * r ^ ((d : ℝ) / 2) *
            R ^ ((d : ℝ) / 2))) * A := by dsimp only [N]; ring
      _ ≤ K₁ * (E + A) := by
        rw [hScale₁, hScale₂]
        dsimp only [K₁, p]
        nlinarith only [mul_nonneg hE (show 0 ≤ V ^ (1 / 2 : ℝ) *
          (8 : ℝ) ^ ((d : ℝ) / 2) by positivity),
          mul_nonneg hA (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((d : ℝ) + 2 * s))]
  have hTailV : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      tail s (r / 2) x₀ v t ≤ ENNReal.ofReal (K₂ * (E + A)) := by
    have huJ := hu.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hRJ))
    filter_upwards [ae_aemeasurable_spatial_section J u huJ,
      ae_aemeasurable_spatial_section J w hw, ae_restrict_of_ae_restrict_of_subset hRJ hTail,
      hTwo] with t hu' hw' ht hW
    have hTu := tail_le_scaled_tail_of_radius_le s L (r / 2) hL hLr x₀ u t
    have hratio : (r / 2) / L = 8 := by dsimp only [r, L]; field_simp [hR.ne']; ring
    have hTu' : tail s (r / 2) x₀ u t ≤ ENNReal.ofReal ((8 : ℝ) ^ (2 * s) * E) := by
      rw [hratio] at hTu
      rw [ENNReal.ofReal_mul (by positivity)]
      exact hTu.trans (mul_le_mul_of_nonneg_left ht bot_le)
    have hTw := compact_correction_tail_le_section_two hd hs (show 0 < r / 2 by positivity)
      hr (show r / 2 ≤ r by linarith) hN x₀ w t (hSupport t) hW
    have hTw' : tail s (r / 2) x₀ w t ≤
        ENNReal.ofReal ((16 : ℝ) ^ (d : ℝ) * V ^ (1 / 2 : ℝ) * A) := by
      refine hTw.trans (ENNReal.ofReal_le_ofReal ?_)
      have hHalf : 0 < r / 2 := by positivity
      have hRatio : R / (r / 2) = 16 := by dsimp only [r]; field_simp [hR.ne']; ring
      have hCancel : (r / 2) ^ (-(d : ℝ)) * (R ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2)) =
          (16 : ℝ) ^ (d : ℝ) := by
        rw [← Real.rpow_add hR, show (d : ℝ) / 2 + (d : ℝ) / 2 = d by ring, ← hRatio,
          Real.div_rpow hR.le hHalf.le, Real.rpow_neg hHalf.le]
        ring
      calc
        _ ≤ (r / 2) ^ (-(d : ℝ)) * (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * N) := by
          gcongr
        _ = ((r / 2) ^ (-(d : ℝ)) * (R ^ ((d : ℝ) / 2) * R ^ ((d : ℝ) / 2))) *
            (V ^ (1 / 2 : ℝ) * A) := by dsimp only [N]; ring
        _ = _ := by rw [hCancel]; ring
    have hTailAdd := tail_add_le_ae s (r / 2) x₀ (u := u) (v := fun z => -w z) t hu' hw'.neg
    have hTailNeg : tail s (r / 2) x₀ (fun z => -w z) t = tail s (r / 2) x₀ w t := by
      simp only [tail, abs_neg]
    rw [hTailNeg] at hTailAdd
    refine hTailAdd.trans ((add_le_add hTu' hTw').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [K₂]
    nlinarith only [mul_nonneg hE (show 0 ≤ (16 : ℝ) ^ (d : ℝ) * V ^ (1 / 2 : ℝ) by positivity),
      mul_nonneg hA (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) (2 * s))]
  obtain ⟨g, hg, hEq, hHeight, hPair⟩ := hHolder K₀ hK hTrans t₀ x₀ r hr v
    (K₂ * (E + A)) (by positivity) hWeak hTailV
  have hAt : (t₀, x₀) ∈ S := by
    have hT : 0 < (1 / 2 : ℝ) * (r / 4) ^ (2 * s) := by positivity
    exact ⟨⟨sub_lt_self _ hT, le_rfl⟩, mem_ball_self (by positivity)⟩
  have hCost :
      C₀ * (r ^ (-(d : ℝ) - 2 * s) * (eLpNorm v 1 (volume.restrict (J ×ˢ ball x₀ r))).toReal +
        K₂ * (E + A)) ≤ C₀ * (K₁ + K₂) * (E + A) := by
    rw [mul_assoc C₀, add_mul K₁ K₂,
      show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hMassV' le_rfl) hC₀.le
  refine ⟨g, hg, hEq, (hHeight _ hAt).trans hCost, ?_⟩
  intro z hz
  exact (hPair _ hz _ hAt).trans (mul_le_mul_of_nonneg_right hCost (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
