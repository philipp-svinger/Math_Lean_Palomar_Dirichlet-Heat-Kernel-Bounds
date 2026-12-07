/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryInteriorHolderFromMassTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryMassTailDecay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMeanTailExcess

/-! Decay of the original signed profile after subtraction of its
continuous interior value. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On a unit interior ball the continuous representative's center value
gives decay at the interior exponent for both mass and ordinary tail. -/
theorem stationary_homogeneous_unit_point_centered_decay_exists
    {d : ℕ} (hd : 0 < d) {s lower upper β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : 0 < β) (hβmax : β < min (2 * s) 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ u : Space d → ℝ, AEMeasurable u volume → weightedTailNorm s u < ∞ →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ => K) (Ioo a b) (ball (0 : Space d) 1)
          (fun z => u z.2) 0) →
        ∃ a : ℝ, ∀ r : ℝ, 0 < r → r ≤ ρ →
          stationaryMassTail s (fun x => u x - a) 0 r ≤
            C * stationaryMassTail s u 0 1 * r ^ ((d : ℝ) + β) := by
  obtain ⟨ρ, H, hρ, hρsmall, hH, hHolder⟩ :=
    stationary_homogeneous_interior_holder_mass_tail_exists hd hs hs₁ hds hlower hupper hβ hβmax
  have hρ₁ : ρ ≤ 1 := hρsmall.trans (by norm_num)
  obtain ⟨P, hP, hConst⟩ := stationaryMassTail_const_le_exists hd hs
  obtain ⟨L, hL, hDecay⟩ := stationary_unit_mass_tail_decay_of_local_power_exists
    hd hs hβ.le (hβmax.trans_le (min_le_left _ _)) hρ hρ₁
  let T := (ρ ^ d)⁻¹ * (2 + P * H)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨ρ, L * (H + T), hρ, hρsmall, by positivity, ?_⟩
  intro K hK hTrans u hu hW hWeak
  obtain ⟨v, _, hAE, hBound, hPair⟩ := hHolder K hK hTrans 0 1 one_pos u hu hW hWeak
  simp only [one_pow, inv_one, one_mul, div_one] at hBound hPair
  let x₀ : ball (0 : Space d) (ρ * 1) := ⟨0, mem_ball_self (by simpa only [mul_one] using hρ)⟩
  let a := v x₀
  let w : Space d → ℝ := fun x => u x - a
  let M := stationaryMassTail s u 0 1
  have hM : 0 ≤ M := stationaryMassTail_nonneg s u 0 zero_le_one
  have ha : |a| ≤ H * M := hBound x₀
  have hw : AEMeasurable w volume := hu.sub aemeasurable_const
  have hwW := stationary_weightedTail_sub_const_lt_top hd hs u hu hW a
  have hAEHeight : ∀ᵐ x ∂volume.restrict (ball (0 : Space d) ρ), |w x| ≤ H * M * ‖x‖ ^ β := by
    have hFilter : ae ((volume : Measure (Space d)).restrict (ball 0 ρ)) ≤
        ae (volume.restrict (ball 0 (ρ * 1))) := by rw [mul_one]
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) ρ)),
      hAE.filter_mono hFilter] with x hx he
    have hx' : x ∈ ball (0 : Space d) (ρ * 1) := by simpa only [mul_one] using hx
    have h := hPair ⟨x, hx'⟩ x₀
    change |v ⟨x, hx'⟩ - a| ≤ H * M * ‖x - 0‖ ^ β at h
    rw [← he hx', sub_zero] at h
    exact h
  have hwEq : w = u + fun _ => -a := by
    ext x
    exact sub_eq_add_neg (u x) a
  have hMass := stationaryMassTail_add_le_of_weighted hd hs u (fun _ => -a) hu aemeasurable_const hW
    (stationary_weightedTail_const_lt_top hd hs (-a)) 0 hρ
  have hMassW : stationaryMassTail s w 0 ρ ≤ (2 + P * H) * M := by
    rw [hwEq]
    calc
      _ ≤ stationaryMassTail s u 0 ρ + stationaryMassTail s (fun _ => -a) 0 ρ := hMass
      _ ≤ 2 * M + P * ρ ^ d * |a| := by
        rw [← abs_neg a]
        exact add_le_add (stationaryMassTail_le_twice_of_le hd hs u hu hW 0 hρ hρ₁)
          (hConst (-a) 0 ρ hρ)
      _ ≤ 2 * M + P * (H * M) :=
        add_le_add le_rfl (mul_le_mul (mul_le_of_le_one_right hP.le (pow_le_one₀ hρ.le hρ₁))
          ha (abs_nonneg _) hP.le)
      _ = _ := by ring
  have hTailW : (tail s ρ 0 (fun z : SpaceTime d => w z.2) 0).toReal ≤ T * M := by
    have hLocal : 0 ≤ ∫ x in ball (0 : Space d) ρ, |w x| :=
      setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
    have h := (le_add_of_nonneg_left hLocal :
      ρ ^ d * (tail s ρ 0 (fun z : SpaceTime d => w z.2) 0).toReal ≤
        stationaryMassTail s w 0 ρ).trans hMassW
    have hp := pow_pos hρ d
    refine ((le_div_iff₀ hp).2 (by simpa only [mul_comm (ρ ^ d)] using h)).trans_eq ?_
    dsimp only [T]
    ring
  refine ⟨a, ?_⟩
  intro r hr hrρ
  have h := hDecay w hw hwW (H * M) (mul_nonneg hH.le hM) hAEHeight r hr hrρ
  change stationaryMassTail s w 0 r ≤
    L * (H * M + (tail s ρ 0 (fun z : SpaceTime d => w z.2) 0).toReal) * r ^ ((d : ℝ) + β) at h
  calc
    _ ≤ L * (H * M + T * M) * r ^ ((d : ℝ) + β) :=
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hTailW) hL.le) (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
