/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SpatialCampanatoLinear
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCylinderOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoScaleBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PhysicalStationaryForcedMeanOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first spatial Hölder estimate for bounded stationary forced weak
solutions, obtained by balancing the homogeneous and source oscillations. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem seed_ball_subset {d : ℕ} {x : Space d} (hx : x ∈ ball 0 1)
    {r : ℝ} (hr : r ≤ 1) : ball x r ⊆ ball (0 : Space d) 2 := by
  intro y hy
  simp only [mem_ball] at hx hy ⊢
  exact (dist_triangle y x 0).trans_lt (by linarith)

/-- Bounded stationary data give a spatial `L¹` Campanato estimate at a
positive exponent, on all small balls centered in the unit ball. The
constant and small-scale threshold precede the kernel and data. -/
theorem stationary_bounded_seed_l1_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (γ : ℝ) (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1) :
    let D := (d : ℝ) + 2 * s
    let β := γ * (1 - (D + 2 * γ) / (D + 2 * (2 * s) + 2 * γ))
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ) (M : ℝ), 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
        MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball (0 : Space d) 2) (fun z => u z.2) (fun z => f z.2)) →
      ∃ v : Space d → ℝ, Measurable v ∧ u =ᵐ[volume] v ∧
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |v y| ≤ M) ∧
        weightedTailNorm s v < ⊤ ∧
        let W := M + (weightedTailNorm s v).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
        ∀ x ∈ ball (0 : Space d) 1, ∀ h : ℝ, 0 < h → h ≤ r₀ →
          (∫ y in ball x h, |v y - (⨍ z in ball x h, v z)|) ≤
            C * W * h ^ ((d : ℝ) + β) := by
  intro D β
  have h2s : 0 < 2 * s := mul_pos (by norm_num) hs
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h2s
  obtain ⟨C₀, κ, hC₀, hκ, _, hosc⟩ :=
    stationary_source_physical_mean_oscillation_exists hd hs hs₁ hlower hupper γ hγ hγmax
  obtain ⟨r₁, hr₁, hscale⟩ := campanato_balanced_scale_choice D (2 * s) γ κ (1 / 2)
    hD h2s hγ hκ (by norm_num)
  obtain ⟨C₁, _, hpatch⟩ := stationary_bounded_data_on_buffered_patches hd hs
  let r₀ : ℝ := min r₁ (1 / 2)
  let L : ℝ := max C₁ 1
  let C : ℝ := 2 * C₀ * L ^ 2
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hC₀) (pow_pos hL _)
  refine ⟨V ^ (1 / 2 : ℝ) * Real.sqrt C, r₀,
    mul_pos (Real.rpow_pos_of_pos hV _) (Real.sqrt_pos.mpr hC), ?_⟩
  refine ⟨lt_min hr₁ (by norm_num), min_le_right _ _, ?_⟩
  intro K₀ hK htrans u f M hM huM hf hu
  obtain ⟨v, hv, huv, hvM, hvTail, hvpatch⟩ := hpatch (fun _ => K₀) u f M hM huM hf hu
  refine ⟨v, hv, huv, hvM, hvTail, ?_⟩
  intro W x hx h hh hhr
  let a := (D + 2 * γ) / (D + 2 * (2 * s) + 2 * γ)
  let R := h ^ a
  obtain ⟨hR, hRsmall, hsmall, hbalance⟩ := hscale h hh (hhr.trans (min_le_left _ _))
  change 0 < R at hR
  change R ≤ 1 / 2 at hRsmall
  change h ≤ κ * R at hsmall
  have hbalance' : h ^ (D + 2 * γ) * R ^ (-2 * γ) + R ^ (D + 4 * s) =
      2 * h ^ (D + 2 * β) := by
    rw [show D + 4 * s = D + 2 * (2 * s) by ring]
    exact hbalance
  obtain ⟨hfR, hweak, hlocal⟩ := hvpatch x hx R hR hRsmall
  obtain ⟨hheight, htail, hbudget⟩ := hlocal 0
  let U : SpaceTime d → ℝ := fun z => v z.2
  let Q := centeredCylinder s univ 0 x h
  let F := (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal
  let H := M + (tailTimeNorm ⊤ (backwardInterval s 0 R) s R x U).toReal + R ^ (2 * s) * F
  have hH : 0 ≤ H := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hW : 0 ≤ W := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hHL : H ≤ L * W := hbudget.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hFparent : F ≤ (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal :=
    (ENNReal.toReal_le_toReal hfR.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
      (eLpNorm_mono_measure f (Measure.restrict_mono_set _ (seed_ball_subset hx (by linarith))))
  have hFL : F ≤ L * W := hFparent.trans <|
    (le_add_of_nonneg_left (add_nonneg hM ENNReal.toReal_nonneg)).trans <|
      le_mul_of_one_le_left hW (le_max_right _ _)
  have hQ : (∫ z in Q, (U z - cylinderAverage s univ 0 x h U) ^ 2) ≤
      C * W ^ 2 * h ^ (D + 2 * β) := calc
    _ ≤ C₀ * (H ^ 2 * R ^ (-2 * γ) * h ^ (D + 2 * γ) + F ^ 2 * R ^ (D + 4 * s)) :=
      (hosc K₀ hK htrans x R hR f hfR v hweak 0 M hM hheight htail h hh hsmall).2
    _ ≤ C₀ * ((L * W) ^ 2 * R ^ (-2 * γ) * h ^ (D + 2 * γ) +
        (L * W) ^ 2 * R ^ (D + 4 * s)) := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH hHL _) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg hh.le _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF hFL _) (Real.rpow_nonneg hR.le _))
    _ = C₀ * ((L * W) ^ 2 * (h ^ (D + 2 * γ) * R ^ (-2 * γ) + R ^ (D + 4 * s))) := by ring
    _ = _ := by rw [hbalance']; dsimp only [C]; ring
  have hvh : MemLp v 2 (volume.restrict (ball x h)) := by
    let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x h)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    apply MemLp.of_bound hv.aestronglyMeasurable M
    simpa only [Real.norm_eq_abs] using
      ae_restrict_of_ae_restrict_of_subset (seed_ball_subset hx
        (hhr.trans ((min_le_right r₁ (1 / 2)).trans (by norm_num)))) hvM
  rw [(stationary_cylinder_quadratic_oscillation s 0 x h hh v hvh).2.2.2] at hQ
  have hpow : h ^ (2 * s) * h ^ ((d : ℝ) + 2 * β) = h ^ (D + 2 * β) := by
    rw [← Real.rpow_add hh]
    congr 1
    dsimp only [D]
    ring
  have hSpatial : (∫ y in ball x h, (v y - (⨍ z in ball x h, v z)) ^ 2) ≤
      (Real.sqrt C * W) ^ 2 * h ^ ((d : ℝ) + 2 * β) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hh (2 * s))
    calc
      _ ≤ C * W ^ 2 * h ^ (D + 2 * β) := hQ
      _ = _ := by rw [← hpow, mul_pow, Real.sq_sqrt hC.le]; ring
  calc
    _ ≤ V ^ (1 / 2 : ℝ) * (Real.sqrt C * W) * h ^ ((d : ℝ) + β) :=
      spatial_l1_oscillation_le_of_quadratic hd x hh
        (mul_nonneg (Real.sqrt_nonneg _) hW) v hvh hSpatial
    _ = _ := by rw [← mul_assoc]

/-- A bounded stationary forced weak solution has a genuine spatial Hölder
representative on the half ball. Its seminorm depends linearly on the
original height, global weighted tail, and restricted forcing. -/
theorem stationary_bounded_holder_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (γ : ℝ) (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1) :
    let D := (d : ℝ) + 2 * s
    let β := γ * (1 - (D + 2 * γ) / (D + 2 * (2 * s) + 2 * γ))
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ) (M : ℝ), 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
        MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball (0 : Space d) 2) (fun z => u z.2) (fun z => f z.2)) →
      ∃ w : ball (0 : Space d) (1 / 2) → ℝ, Continuous w ∧
        (∀ᵐ y : ball (0 : Space d) (1 / 2) ∂volume.comap Subtype.val, u y.val = w y) ∧
        weightedTailNorm s u < ⊤ ∧
        ∀ x y, |w x - w y| ≤ C * (M + (weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) * ‖x.val - y.val‖ ^ β := by
  intro D β
  have hm : 0 < 2 * s := mul_pos (by norm_num) hs
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hm
  obtain ⟨ha, ha₁⟩ := campanato_scale_exponent_bounds D (2 * s) γ hD hm hγ
  have hβ : 0 < β := mul_pos hγ (sub_pos.mpr ha₁)
  have hβγ : β < γ := by
    change γ * (1 - (D + 2 * γ) / (D + 2 * (2 * s) + 2 * γ)) < γ
    simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 ha) hγ
  have hβone : β < 1 := hβγ.trans (hγmax.trans_le (min_le_right _ _))
  obtain ⟨C₀, r₀, hC₀, hr₀, hr₀le, hseed⟩ :=
    stationary_bounded_seed_l1_oscillation_exists hd hs hs₁ hlower hupper γ hγ hγmax
  obtain ⟨C, hC, hembed⟩ := bounded_spatial_campanato_linear_representative hd β hβ hβone
    (R := 2) (by norm_num) hr₀ (by norm_num at hr₀le ⊢; exact hr₀le)
  refine ⟨C * (1 + C₀), mul_pos hC (by linarith), ?_⟩
  intro K₀ hK htrans u f M hM huM hf hu
  obtain ⟨v, hv, huv, hvM, hvTail, hosc⟩ := hseed K₀ hK htrans u f M hM huM hf hu
  let W := M + (weightedTailNorm s v).toReal +
    (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
  have hMW : M ≤ W := by
    dsimp only [W]
    have hTail : 0 ≤ (weightedTailNorm s v).toReal := ENNReal.toReal_nonneg
    have hForce : 0 ≤ (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal :=
      ENNReal.toReal_nonneg
    linarith only [hTail, hForce]
  have hvW : ∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |v y| ≤ W := by
    filter_upwards [hvM] with y hy using hy.trans hMW
  have hwitness := hembed 0 v hv W C₀ (hM.trans hMW) hC₀.le hvW
    (by simpa only [div_self (show (2 : ℝ) ≠ 0 by norm_num)] using hosc)
  have hhalf : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  rw [hhalf] at hwitness
  obtain ⟨w, hw, hvw, hpair⟩ := hwitness
  have huSubtype : ∀ᵐ y : ball (0 : Space d) (1 / 2) ∂volume.comap Subtype.val,
      u y.val = v y.val := by
    exact (ae_restrict_iff_subtype measurableSet_ball (p := fun y => u y = v y)).mp
      (ae_restrict_of_ae huv)
  have hWt := weightedTailNorm_congr_ae s huv
  refine ⟨w, hw, ?_, by rwa [hWt], ?_⟩
  · filter_upwards [huSubtype, hvw] with y hy hz
    exact hy.trans hz
  · intro x y
    rw [hWt]
    exact hpair x y

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
