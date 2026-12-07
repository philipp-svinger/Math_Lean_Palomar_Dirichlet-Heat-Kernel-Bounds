/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierInteriorMeanTailRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailPowerIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The all-radius interior excess bound for the difference of exact
stationary barriers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

/-- The original centered oscillation and ordinary tail of the barrier
difference have the interior power estimate from their actual data at
the larger radius. -/
theorem barrier_interior_mean_tail_power_bound_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hDb : Bornology.IsBounded D) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ 0 < C ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a : Space d, K₁ (x + a) (y + a) = K₁ x y) →
        (∀ x y a : Space d, K₂ (x + a) (y + a) = K₂ x y) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ → Continuous u₁ →
        (∀ z ∈ frontier D, u₁ z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u₁ x| ≤ M) → (∀ x y, |u₁ x - u₁ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ (z : Space d) (R : ℝ), 0 < R → R ≤ R₀ → ball z R ⊆ D →
        ∀ r : ℝ, 0 < r → r ≤ R →
        stationaryMeanTail s (u₁ - u₂) z r ≤
          C * (stationaryMeanTail s (u₁ - u₂) z R / R ^ ((d : ℝ) + (s - ε)) +
            γ * (H + M)) * r ^ ((d : ℝ) + (s - ε)) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  let β := s - ε / 2
  let p := (d : ℝ) + (s - ε)
  have hβ : 0 < β := by dsimp only [β]; linarith only [hεs, hs]
  have hβmax : β < min (2 * s) 1 := by
    dsimp only [β]
    exact lt_min (by linarith only [hs, hε]) (by linarith only [hs₁, hε])
  have hp : 0 < p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (sub_pos.mpr hεs)
  have hpGap : p < (d : ℝ) + β := by dsimp only [p, β]; linarith only [hε]
  obtain ⟨R₀, ρ, A, B, hR₀, hR₀₁, hρ, hρ₁, hA, hB, hRec⟩ :=
    barrier_interior_mean_tail_recurrence_exists hs hs₁ hds hlower hupper hβ hβmax hε hεs D hD hDb
  let θ := ρ⁻¹
  have hθ : 1 < θ := (one_lt_inv₀ hρ).2 (hρ₁.trans_lt (by norm_num))
  obtain ⟨S, hS, hMean⟩ := stationary_mean_tail_le_shift_exists hd hs
  obtain ⟨P, hP, hIter⟩ := stationary_excess_power_iteration_exists (θ := θ) (Q := 2 * S)
    hA hp hpGap hθ (by positivity)
  let C := P * max 1 B
  refine ⟨R₀, C, hR₀, hR₀₁, by dsimp only [C]; positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hClose u₁ u₂ hu₁ hu₂ huC huZero huEq₁ huEq₂
    H M hH hM hBound hHolder x₀ R hR hRR₀ hBall r hr hrR
  let u : Space d → ℝ := u₁ - u₂
  let Φ := stationaryMeanTail s u x₀
  let F := B * γ * (H + M)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hu : MemHs s u := hu₁.sub s hu₂
  obtain ⟨Q, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hTail := (hWeight u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  have hPos (a : ℝ) (ha : 0 < a) : 0 ≤ Φ a := stationaryMeanTail_nonneg s u x₀ ha.le
  have hMono (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : Φ a ≤ (2 * S) * Φ b := by
    let c := ⨍ y in ball x₀ b, u y
    let w (y : Space d) := u y - c
    have hw : AEMeasurable w volume := hu.1.aemeasurable.sub aemeasurable_const
    have hwW := stationary_weightedTail_sub_const_lt_top hd hs u hu.1.aemeasurable hTail c
    calc
      _ ≤ S * stationaryMassTail s w x₀ a := hMean u hu.1.aemeasurable hTail c x₀ a ha
      _ ≤ S * (2 * stationaryMassTail s w x₀ b) :=
        mul_le_mul_of_nonneg_left
          (stationaryMassTail_le_twice_of_le hd hs w hw hwW x₀ ha hab) hS.le
      _ = _ := by change S * (2 * Φ b) = _; ring
  have hStep (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hbR : b ≤ R) (hab : a ≤ b / θ) :
      Φ a ≤ A * (a / b) ^ ((d : ℝ) + β) * Φ b + F * b ^ p := by
    have hFit : a ≤ ρ * b := by
      have hEq : b / θ = ρ * b := by dsimp only [θ]; rw [div_inv_eq_mul, mul_comm]
      rwa [hEq] at hab
    apply (hRec K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hClose u₁ u₂ hu₁ hu₂ huC huZero
      huEq₁ huEq₂ H M hH hM hBound hHolder x₀ b hb (hbR.trans hRR₀)
      ((ball_subset_ball hbR).trans hBall) a ha hFit).trans
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hb
      (hbR.trans (hRR₀.trans hR₀₁)) (by dsimp only [p]; linarith only [hε])) hF
  have hB' : Φ R / R ^ p + F ≤ max 1 B * (Φ R / R ^ p + γ * (H + M)) := by
    rw [mul_add]
    have hΦ : 0 ≤ Φ R / R ^ p := div_nonneg (hPos R hR) (Real.rpow_nonneg hR.le _)
    have hγHM : 0 ≤ γ * (H + M) := by positivity
    exact add_le_add (le_mul_of_one_le_left hΦ (le_max_left _ _))
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hγHM))
  calc
    _ ≤ P * (Φ R / R ^ p + F) * r ^ p := hIter F R Φ hF hR hPos hMono hStep r R hr hrR le_rfl
    _ ≤ P * (max 1 B * (Φ R / R ^ p + γ * (H + M))) * r ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' hP.le) (Real.rpow_nonneg hr.le _)
    _ = _ := by dsimp only [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
