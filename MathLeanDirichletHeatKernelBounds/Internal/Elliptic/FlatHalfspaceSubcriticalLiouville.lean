/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceBoundaryPower
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DilatedSubcriticalTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Signed subcritical Liouville for stationary natural-energy profiles in a half-space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- On large dilates of a global homogeneous profile, the sharp boundary
power separates the depth from the growth factor `R^(β-s)`. -/
theorem flat_halfspace_growth_boundary_power_exists {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 → ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
      (∀ x, inner ℝ x ν ≤ 0 → u x = 0) →
      (∀ R : ℝ, 0 < R → ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ A : ℝ, 0 ≤ A → (∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) →
      ∀ (R : ℝ), 1 ≤ R → ∀ x : Space d, 8 * ‖x‖ < R → 0 < inner ℝ x ν →
        |u x| ≤ C * A * (inner ℝ x ν) ^ s * R ^ (β - s) := by
  refine Exists.elim (natural_stationary_forced_flat_halfspace_boundary_power_exists
    hd hs hs₁ hlower hupper) ?_
  intro C hCData
  have hC := hCData.1
  have hPower := hCData.2
  obtain ⟨T, hT, hTail⟩ := weightedTailNorm_dilation_le_of_subcritical_growth_exists hd hs hβ₀ hβ₂
  refine ⟨C * T, mul_pos hC hT, ?_⟩
  intro K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth R hR₁ x hR hx
  have hTail₁ := hTail u A hA hGrowth 1 le_rfl
  simp only [one_smul] at hTail₁
  have huTail : weightedTailNorm s u < ⊤ := hTail₁.trans_lt ENNReal.ofReal_lt_top
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  let Kᵣ : Space d → Space d → ℝ≥0∞ := fun y z =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • y) (R • z)
  let v : Space d → ℝ := fun y => u (R • y)
  let y : Space d := R⁻¹ • x
  have hPull := natural_stationary_halfspace_dilation_data hd hs hlower hupper K₀ hK htrans
    ν R hR₀ u hu huLocal huTail (fun z hz => huZero z (le_of_not_gt hz.2)) (huForm R hR₀)
  rcases hPull with ⟨hKᵣ, hᵣTrans, hv, hvLocal, hvTail, hvZero, hvForm⟩
  have hyH : 0 < inner ℝ y ν := by
    dsimp only [y]
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hR₀) hx
  have hyBall : y ∈ ball (0 : Space d) (1 / 8) := by
    have hNorm : ‖x‖ < R / 8 := by linarith only [hR]
    rw [mem_ball, dist_zero_right, show ‖y‖ = R⁻¹ * ‖x‖ by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR₀.le)]]
    rw [inv_mul_eq_div, div_lt_iff₀ hR₀]
    linarith only [hNorm]
  have hF (p : HsZero d s ({z | 0 < inner ℝ z ν} ∩ ball (0 : Space d) 1)) :
      energyForm (fun _ : ℝ => Kᵣ) 0 v (Hs.toL2 s (p : Hs d s)) =
        ∫ z in {z | 0 < inner ℝ z ν} ∩ ball (0 : Space d) 1,
          (0 : ℝ) * (Hs.toL2 s (p : Hs d s)) z := by
    simp only [zero_mul, integral_zero]
    exact hvForm p
  have hp := hPower Kᵣ hKᵣ hᵣTrans ν hν v hv hvLocal hvTail hvZero 0 MemLp.zero hF y hyBall hyH
  have hy : v y = u x := by
    change u (R • (R⁻¹ • x)) = u x
    rw [smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
  simp only [hy, eLpNorm_zero, ENNReal.toReal_zero, add_zero, y, real_inner_smul_left] at hp
  have hBudget : (weightedTailNorm s v).toReal ≤ T * A * R ^ β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail u A hA hGrowth R hR₁)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  calc
    |u x| ≤ C * (weightedTailNorm s v).toReal * (R⁻¹ * inner ℝ x ν) ^ s := hp
    _ ≤ C * (T * A * R ^ β) * (R⁻¹ * inner ℝ x ν) ^ s := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hR₀.le) hx.le, Real.inv_rpow hR₀.le,
        Real.rpow_sub hR₀]
      ring

/-- A signed stationary natural-energy profile vanishing on the exterior of
the half-space is zero if its global growth order is below `s`. -/
theorem flat_halfspace_subcritical_liouville {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ : β < s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) : u = 0 := by
  have hβ₂ : β < 2 * s := by linarith only [hβ, hs]
  obtain ⟨C, _, hBound⟩ :=
    flat_halfspace_growth_boundary_power_exists hd hs hs₁ hlower hupper hβ₀ hβ₂
  funext x
  change u x = 0
  by_cases hx : 0 < inner ℝ x ν
  · let Q := C * A * (inner ℝ x ν) ^ s
    have hEvent : ∀ᶠ R : ℝ in atTop, |u x| ≤ Q * R ^ (β - s) := by
      filter_upwards [eventually_gt_atTop (max 1 (8 * ‖x‖))] with R hR
      exact hBound K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth
        R ((le_max_left _ _).trans hR.le) x ((le_max_right _ _).trans_lt hR) hx
    have hDecay : Tendsto (fun R : ℝ => R ^ (β - s)) atTop (𝓝 0) := by
      rw [show β - s = -(s - β) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
    have hCon : Tendsto (fun R : ℝ => Q * R ^ (β - s)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Q)).mul hDecay
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hCon hEvent) (abs_nonneg _))
  · exact huZero x (le_of_not_gt hx)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
