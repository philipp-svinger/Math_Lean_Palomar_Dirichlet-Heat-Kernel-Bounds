/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceSubcriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceHomogeneousHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceTangentialDifference
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DilatedSubcriticalTail
import Mathlib.Analysis.MeanInequalitiesPow

/-! Tangential reduction of the signed half-space Liouville problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- The sharp homogeneous half-space estimate lowers the polynomial growth
order of each fixed increment by exactly `s`. -/
theorem flat_halfspace_increment_growth_exists {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβs : s ≤ β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (huGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β))
    (a : Space d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |u (x + a) - u x| ≤ M * (1 + ‖x‖ ^ (β - s)) := by
  refine Exists.elim (flat_halfspace_homogeneous_holder_exists hd hs hs₁ hlower hupper) ?_
  intro C hCData
  have hC := hCData.1
  have hHolder := hCData.2
  refine Exists.elim (weightedTailNorm_dilation_le_of_subcritical_growth_exists hd hs
    (hs.le.trans hβs) hβ₂) ?_
  intro T hTData
  have hT := hTData.1
  have hTail := hTData.2
  have hTail₁ := hTail u A hA huGrowth 1 le_rfl
  simp only [one_smul] at hTail₁
  have huTail := hTail₁.trans_lt ENNReal.ofReal_lt_top
  let γ := β - s
  have hγ : 0 ≤ γ := sub_nonneg.mpr hβs
  have hγ₁ : γ ≤ 1 := by dsimp only [γ]; linarith only [hβ₂, hs₁]
  let B := 16 * (1 + ‖a‖)
  let N := C * T * A * ‖a‖ ^ s
  have hB : 0 < B := by positivity
  have hN : 0 ≤ N := by positivity
  refine ⟨N * B ^ γ, by positivity, ?_⟩
  intro x
  let R := 16 * (1 + ‖x‖ + ‖a‖)
  have hR₁ : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg x, norm_nonneg a]
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let Kᵣ : Space d → Space d → ℝ≥0∞ := fun y z =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • y) (R • z)
  let v : Space d → ℝ := fun y => u (R • y)
  have hPull := natural_stationary_halfspace_dilation_data hd hs hlower hupper K₀ hK htrans
    ν R hR u hu huLocal huTail (fun y hy => huZero y (le_of_not_gt hy.2)) (huForm R hR)
  rcases hPull with ⟨hKᵣ, hKᵣtr, hv, hvLocal, hvTail, hvZero, hvForm⟩
  have hLift (y : Space d) (hy : ‖y‖ ≤ ‖x‖ + ‖a‖) :
      R⁻¹ • y ∈ ball (0 : Space d) (3 / 40) := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_eq_div, div_lt_iff₀ hR]
    dsimp only [R]
    linarith [norm_nonneg x, norm_nonneg a]
  have hV (y : Space d) : v (R⁻¹ • y) = u y := by
    change u (R • (R⁻¹ • y)) = u y
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hDiff : ‖R⁻¹ • (x + a) - R⁻¹ • x‖ ^ s = (R⁻¹) ^ s * ‖a‖ ^ s := by
    rw [← smul_sub, show x + a - x = a by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _)]
  have hPair := hHolder Kᵣ hKᵣ hKᵣtr ν hν v hv hvLocal hvTail hvZero hvForm
    (R⁻¹ • (x + a)) (hLift (x + a) (norm_add_le _ _)) (R⁻¹ • x)
    (hLift x (le_add_of_nonneg_right (norm_nonneg a)))
  rw [hV, hV, hDiff] at hPair
  have hTailBudget : (weightedTailNorm s v).toReal ≤ T * A * R ^ β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail u A hA huGrowth R hR₁)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hRupper : R ≤ B * (1 + ‖x‖) := by
    dsimp only [R, B]
    nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg x)]
  have hPower := Real.rpow_le_rpow hR.le hRupper hγ
  rw [Real.mul_rpow hB.le (by positivity)] at hPower
  have hSum : (1 + ‖x‖) ^ γ ≤ 1 + ‖x‖ ^ γ := by
    simpa only [Real.one_rpow] using
      Real.rpow_add_le_add_rpow zero_le_one (norm_nonneg x) hγ hγ₁
  calc
    _ ≤ C * (weightedTailNorm s v).toReal * ((R⁻¹) ^ s * ‖a‖ ^ s) := hPair
    _ ≤ C * (T * A * R ^ β) * ((R⁻¹) ^ s * ‖a‖ ^ s) := by gcongr
    _ = N * R ^ γ := by
      dsimp only [N, γ]
      rw [Real.inv_rpow hR.le, Real.rpow_sub hR]
      ring
    _ ≤ N * (B ^ γ * ((1 + ‖x‖) ^ γ)) := mul_le_mul_of_nonneg_left hPower hN
    _ ≤ N * (B ^ γ * (1 + ‖x‖ ^ γ)) := by gcongr
    _ = _ := by ring

/-- An entire natural-energy half-space solution with growth below `2s`
is constant in the tangential directions. The first increment has growth
below `s`, so the checked signed subcritical Liouville theorem annihilates it. -/
theorem flat_halfspace_normal_dependence {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβs : s ≤ β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (huGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) :
    ∀ x : Space d, u x = u ((inner ℝ x ν) • ν) := by
  obtain ⟨T, _, hTail⟩ := weightedTailNorm_dilation_le_of_subcritical_growth_exists hd hs
    (hs.le.trans hβs) hβ₂
  have hTail₁ := hTail u A hA huGrowth 1 le_rfl
  simp only [one_smul] at hTail₁
  have huTail := hTail₁.trans_lt ENNReal.ofReal_lt_top
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  have huEq (R : ℝ) (hR : 0 < R) (p : HsZero d s (ball (0 : Space d) R ∩ H)) :
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0 :=
    energyForm_harmonic_on_subdomain
      (show ball (0 : Space d) R ∩ H ⊆ H ∩ ball 0 R from fun _ hy => ⟨hy.2, hy.1⟩)
      (huForm R hR) p
  have hInvariant (a : Space d) (ha : inner ℝ a ν = 0) (x : Space d) : u (x + a) = u x := by
    let v : Space d → ℝ := fun y => 1 * (u (y + a) - u y)
    have hData := natural_halfspace_tangential_increment_data hd hs hlower hupper K₀ hK htrans
      ν hν u hu huZero huLocal huTail huEq a ha 1
    rcases hData with ⟨hv, hvZero, hvLocal, _, hvForm⟩
    obtain ⟨M, hM, hMbound⟩ := flat_halfspace_increment_growth_exists hd hs hs₁ hlower hupper
      hβs hβ₂ K₀ hK htrans ν hν u hu huLocal huZero huForm A hA huGrowth a
    have hvEq (R : ℝ) (hR : 0 < R) (p : HsZero d s (H ∩ ball (0 : Space d) R)) :
        energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 :=
      energyForm_harmonic_on_subdomain
        (show H ∩ ball (0 : Space d) R ⊆ ball 0 R ∩ H from fun _ hy => ⟨hy.2, hy.1⟩)
        (hvForm R hR) p
    have hGrowth : ∀ y, |v y| ≤ M * (1 + ‖y‖ ^ (β - s)) := by
      intro y
      simpa only [v, one_mul] using hMbound y
    have hz := flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper (sub_nonneg.mpr hβs)
      (by linarith only [hβ₂]) K₀ hK htrans ν hν v hv hvLocal hvZero hvEq M hM hGrowth
    have hx := congrFun hz x
    exact sub_eq_zero.mp (by simpa only [v, one_mul, Pi.zero_apply] using hx)
  intro x
  let z : Space d := (inner ℝ x ν) • ν
  have hz : inner ℝ (x - z) ν = 0 := by
    simp [z, inner_sub_left, real_inner_smul_left, hν]
  have hy := hInvariant (x - z) hz z
  rwa [show z + (x - z) = x by abel] at hy

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
