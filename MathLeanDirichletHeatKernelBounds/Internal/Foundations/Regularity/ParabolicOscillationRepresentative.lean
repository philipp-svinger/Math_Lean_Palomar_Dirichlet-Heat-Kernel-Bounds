/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicOscillationPair
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity
import Mathlib.Topology.Compactness.Lindelof

/-! The limiting constants represent the original function up to the terminal time. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped Topology

/-- Backward-cylinder oscillation bounds at all centers select a
representative on the terminal-half-open cylinder. A countable
subcover at each scale transfers the bounds to the original measure. -/
theorem parabolic_representative_of_geometric_oscillation
    {d : ℕ} {s α r R A a b : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hr : 0 < r) (hr₁ : r < 1) (hR : 0 < R) (hA : 0 ≤ A)
    (D : Set (Space d)) (hD : IsOpen D) (u c : SpaceTime d → ℝ)
    (hc : ∀ z ∈ Ioc a b ×ˢ D, |c z| ≤ A)
    (hOsc : ∀ z ∈ Ioc a b ×ˢ D, ∀ n : ℕ,
      let Rn := R * r ^ n
      ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (z.1 - Rn ^ (2 * s)) z.1 ×ˢ ball z.2 (2 * Rn)),
        |u p - c z| ≤ A * (r ^ α) ^ n) :
    let S := Ioc a b ×ˢ D
    ContinuousOn c S ∧ u =ᵐ[volume.restrict S] c ∧
      ∀ z ∈ S, ∀ w ∈ S,
        |c z - c w| ≤ (2 * A / r ^ α) *
          ((‖z.2 - w.2‖ / R) ^ α + (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))) := by
  intro S
  have hPair := parabolic_pair_bound_of_geometric_oscillation hs hα hr hr₁ hR hA S u c hc hOsc
  let q := r ^ α
  let C := 2 * A / q
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hq₁ : q < 1 := Real.rpow_lt_one hr.le hr₁ hα
  have hC : 0 ≤ C := div_nonneg (by positivity) hq.le
  have hTwoS : 0 < 2 * s := by positivity
  have hDistance (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (max x (y ^ (2 * s)⁻¹) / R) ^ α ≤
        (x / R) ^ α + (y / R ^ (2 * s)) ^ (α / (2 * s)) := by
    have hyEq : (y ^ (2 * s)⁻¹ / R) ^ α = (y / R ^ (2 * s)) ^ (α / (2 * s)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hy _) hR.le, Real.div_rpow hy
        (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hy, ← Real.rpow_mul hR.le]
      rw [show (2 * s)⁻¹ * α = α / (2 * s) by ring,
        show 2 * s * (α / (2 * s)) = α by field_simp [hTwoS.ne']]
    rcases le_total x (y ^ (2 * s)⁻¹) with h | h
    · rw [max_eq_right h, hyEq]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (div_nonneg hx hR.le) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hy (Real.rpow_nonneg hR.le _)) _)
  have hFinal : ∀ z ∈ S, ∀ w ∈ S,
      |c z - c w| ≤ C *
        ((‖z.2 - w.2‖ / R) ^ α + (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))) :=
    fun z hz w hw => (hPair z hz w hw).trans
      (mul_le_mul_of_nonneg_left (hDistance _ _ (norm_nonneg _) (abs_nonneg _)) hC)
  refine ⟨?_, ?_, hFinal⟩
  · have hContBound : ∀ z ∈ S, ∀ w ∈ S,
        |c z - c w| ≤ (C / R ^ α) * (‖z.2 - w.2‖ ^ α + |z.1 - w.1| ^ (α / (2 * s))) := by
      intro z hz w hw
      have h := hFinal z hz w hw
      rw [Real.div_rpow (norm_nonneg _) hR.le, Real.div_rpow (abs_nonneg _)
        (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
        show 2 * s * (α / (2 * s)) = α by field_simp [hTwoS.ne']] at h
      exact h.trans_eq (by ring)
    exact continuousOn_of_parabolic_modulus hα (div_pos hα hTwoS) hContBound
  · let S₀ := Ioo a b ×ˢ D
    have hS₀ : IsOpen S₀ := isOpen_Ioo.prod hD
    have hS₀S : S₀ ⊆ S := prod_mono_left Ioo_subset_Ioc_self
    have hScale (n : ℕ) : ((R * r ^ n) / R) ^ α = q ^ n := by
      rw [show R * r ^ n / R = r ^ n by field_simp [hR.ne']]
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_comm (n : ℝ) α,
        Real.rpow_mul hr.le, Real.rpow_natCast]
    have hErr (n : ℕ) :
        ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict S₀, |u p - c p| ≤ (A + C) * q ^ n := by
      let Rn := R * r ^ n
      let B := Rn ^ (2 * s)
      have hRn : 0 < Rn := mul_pos hR (pow_pos hr _)
      have hB : 0 < B := Real.rpow_pos_of_pos hRn _
      let U (z : S) := (Ioo (z.val.1 - B) z.val.1 ×ˢ ball z.val.2 Rn) ∩ S₀
      have hU (z : S) : IsOpen (U z) := (isOpen_Ioo.prod isOpen_ball).inter hS₀
      have hCover : S₀ ⊆ ⋃ z : S, U z := by
        intro p hp
        let t := p.1 + min (b - p.1) B / 2
        have hMin : 0 < min (b - p.1) B := lt_min (sub_pos.mpr hp.1.2) hB
        have htp : p.1 < t := by dsimp only [t]; linarith only [hMin]
        have htB : t - B < p.1 := by
          dsimp only [t]
          linarith only [min_le_right (b - p.1) B, hB]
        have htb : t ≤ b := by
          dsimp only [t]
          linarith only [min_le_left (b - p.1) B, hp.1.2]
        let z : S := ⟨(t, p.2), ⟨⟨hp.1.1.trans htp, htb⟩, hp.2⟩⟩
        exact mem_iUnion.mpr ⟨z, ⟨⟨⟨htB, htp⟩, mem_ball_self hRn⟩, hp⟩⟩
      have hL : IsLindelof S₀ := HereditarilyLindelofSpace.isLindelof S₀
      obtain ⟨J, hJ, hSubcover⟩ := hL.elim_countable_subcover U hU hCover
      apply ae_restrict_of_ae_restrict_of_subset hSubcover
      apply (ae_restrict_biUnion_iff U hJ _).mpr
      intro z _
      have hSub : U z ⊆ Ioo (z.val.1 - B) z.val.1 ×ˢ ball z.val.2 (2 * Rn) := by
        exact inter_subset_left.trans (prod_mono_right (ball_subset_ball (by linarith only [hRn])))
      filter_upwards [ae_restrict_mem (hU z).measurableSet,
        ae_restrict_of_ae_restrict_of_subset hSub (hOsc z.val z.property n)] with p hp hOscP
      have hx : ‖p.2 - z.val.2‖ ≤ Rn := by
        exact (by simpa only [mem_ball, dist_eq_norm] using hp.1.2 : ‖p.2 - z.val.2‖ < Rn).le
      have ht : |p.1 - z.val.1| ≤ B := by
        rw [abs_of_neg (sub_neg.mpr hp.1.1.2)]
        linarith only [hp.1.1.1]
      have htp : |p.1 - z.val.1| ^ (2 * s)⁻¹ ≤ Rn := by
        apply (Real.rpow_le_rpow (abs_nonneg _) ht (inv_nonneg.mpr hTwoS.le)).trans_eq
        change (Rn ^ (2 * s)) ^ (2 * s)⁻¹ = Rn
        rw [← Real.rpow_mul hRn.le, mul_inv_cancel₀ hTwoS.ne', Real.rpow_one]
      have hcP := hPair p (hS₀S hp.2) z.val z.property
      have hWeight : (max ‖p.2 - z.val.2‖ (|p.1 - z.val.1| ^ (2 * s)⁻¹) / R) ^ α ≤ q ^ n := by
        rw [← hScale n]
        exact Real.rpow_le_rpow (div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) hR.le)
          (div_le_div_of_nonneg_right (max_le hx htp) hR.le) hα.le
      calc
        |u p - c p| ≤ |u p - c z.val| + |c z.val - c p| := abs_sub_le _ _ _
        _ ≤ A * q ^ n + C * q ^ n := by
          rw [abs_sub_comm (c z.val)]
          exact add_le_add hOscP (hcP.trans (mul_le_mul_of_nonneg_left hWeight hC))
        _ = _ := by ring
    rw [← spacetime_volume_restrict_Ioo_eq_Ioc]
    filter_upwards [ae_all_iff.mpr hErr] with p hp
    have hLim : Tendsto (fun n : ℕ => (A + C) * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hLim hp) (abs_nonneg _)))

end MathLeanDirichletHeatKernelBounds.Internal
