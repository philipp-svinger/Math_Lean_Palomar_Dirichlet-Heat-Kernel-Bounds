/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceBoundarySupersolution
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryBufferedCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalEllipticMaximumPrinciple
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity

/-! The stationary forced boundary power estimate in a flat half-space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set MeasureTheory
open scoped ENNReal

/-- Signed natural energy solutions in the unit half-ball, with bounded
forcing and zero local exterior data, have the sharp pointwise boundary
power on `B₁⁄₈` in every positive dimension. -/
theorem natural_stationary_forced_flat_halfspace_boundary_power_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x : Space d | 0 < inner ℝ x ν}
      let U := H ∩ ball (0 : Space d) 1
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) 1 \ H, u x = 0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict U) →
        (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in U, f y * (Hs.toL2 s (p : Hs d s)) y) →
      ∀ x ∈ ball (0 : Space d) (1 / 8), x ∈ H →
        |u x| ≤ C * ((weightedTailNorm s u).toReal + (eLpNorm f ⊤ (volume.restrict U)).toReal) *
          (inner ℝ x ν) ^ s := by
  refine Exists.elim (halfspace_stationary_boundary_supersolution_exists
    hd hs hs₁ hlower hupper) ?_
  intro A hAData
  rcases hAData with ⟨B, C, hA, hB, hC, hSuper⟩
  refine Exists.elim (stationary_forced_boundary_buffered_cutoff_exists
    hd hs hs₁ hlower hupper) ?_
  intro M hMData
  rcases hMData with ⟨S, hM, hS, hCutoff⟩
  let k := M / A + S / B + 1
  have hk : 0 < k := by dsimp only [k]; positivity
  have hkM : M ≤ k * A := by
    apply (div_le_iff₀ hA).mp
    dsimp only [k]
    have h := div_nonneg hS.le hB.le
    linarith
  have hkS : S ≤ k * B := by
    apply (div_le_iff₀ hB).mp
    dsimp only [k]
    have h := div_nonneg hM.le hA.le
    linarith
  refine ⟨k * C, mul_pos hk hC, ?_⟩
  intro K₀ hK htrans ν hν H U u hu huLoc huTail huZero f hf hForm
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let D := ball (0 : Space d) (1 / 4) ∩ H
  have hD : IsOpen D := isOpen_ball.inter hH
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
  let L := (weightedTailNorm s u).toReal + (eLpNorm f ⊤ (volume.restrict U)).toReal
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let a := k * L
  have ha : 0 ≤ a := mul_nonneg hk.le hL
  refine Exists.elim (hSuper K₀ hK htrans ν hν) ?_
  intro w hwData
  rcases hwData with ⟨hw, hw0, hwLoc, hwTail, hwShell, hwPower, hwForce⟩
  refine Exists.elim (hCutoff H hH K₀ hK u hu huLoc huTail huZero f hf hForm) ?_
  intro v hvData
  rcases hvData with ⟨hv, hvHs, hvNear, hvZero, hvFar, hvBound, hvForce⟩
  have hvEnergy := natural_carrier_of_memHs hd hs v hvHs
  rcases hvEnergy with ⟨hvLoc, hvTail⟩
  have hBudget : M * L ≤ a * A := by
    exact (mul_le_mul_of_nonneg_right hkM hL).trans_eq (by dsimp only [a]; ring)
  have hCompare (σ : ℝ) (hσ : |σ| = 1) (x : Space d) : σ * v x ≤ a * w x := by
    let g : Space d → ℝ := fun y => σ * v y + (-a) * w y
    have hgData := natural_local_energy_linear_combination v w
      hv hw hvLoc hwLoc hvTail hwTail σ (-a)
    rcases hgData with ⟨hg, hgLoc, hgTail⟩
    have hSign (t : ℝ) : σ * t ≤ |t| := by
      simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ * t)
    have hgExterior : ∀ᵐ y ∂volume.restrict Dᶜ, g y ≤ 0 := by
      filter_upwards [ae_restrict_mem hD.measurableSet.compl] with y hy
      have hComparison : σ * v y ≤ a * w y := by
        by_cases hyB : y ∈ ball (0 : Space d) (3 / 4)
        · by_cases hyH : y ∈ H
          · have hyOutside : y ∉ ball (0 : Space d) (1 / 4) := fun hy' => hy ⟨hy', hyH⟩
            exact (hSign _).trans ((hvBound y).trans
              (hBudget.trans (mul_le_mul_of_nonneg_left (hwShell y hyB hyOutside) ha)))
          · rw [hvZero y hyH, mul_zero]
            exact mul_nonneg ha (hw0 y)
        · rw [hvFar y hyB, mul_zero]
          exact mul_nonneg ha (hw0 y)
      simpa only [g, neg_mul, ← sub_eq_add_neg] using sub_nonpos.mpr hComparison
    have hgTest (p : HsZero d s D)
        (hp : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ)) :
        energyForm (fun _ : ℝ => K₀) 0 g (Hs.toL2 s (p : Hs d s)) ≤ 0 := by
      let E := fun y : Space d → ℝ => energyForm (fun _ : ℝ => K₀) 0 y (Hs.toL2 s (p : Hs d s))
      let P := ∫ y in D, (Hs.toL2 s (p : Hs d s)) y
      have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hp)
      have hV : σ * E v ≤ S * L * P := (hSign _).trans (hvForce p hp)
      have hW : B * P ≤ E w := hwForce p hp
      have hgEq : E g = σ * E v + (-a) * E w := natural_energyForm_linear_combination
        hd hs hK hlower hupper 0 v w hv hw hvLoc hwLoc hvTail hwTail D hDb hD.measurableSet p σ (-a)
      have hBudget' : S * L * P ≤ a * (B * P) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkS hL) hP
        exact h.trans_eq (by dsimp only [a]; ring)
      change E g ≤ 0
      rw [hgEq]
      have hParts := add_le_add (hV.trans hBudget')
        (mul_le_mul_of_nonpos_left hW (neg_nonpos.mpr ha))
      exact hParts.trans_eq (by ring)
    have hgNonpos := natural_elliptic_subsolution_nonpos_of_exterior_nonpos
      hd hs hs₁ hlower hupper K₀ hK g hg hgLoc hgTail D hD hDb hgExterior hgTest x
    exact sub_nonpos.mp (by simpa only [g, neg_mul, ← sub_eq_add_neg] using hgNonpos)
  intro x hx hxH
  have hvEq := hvNear x (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) hx)
  have hPlus := hCompare 1 (by norm_num) x
  have hMinus := hCompare (-1) (by norm_num) x
  rw [hvEq, one_mul] at hPlus
  rw [hvEq, neg_one_mul] at hMinus
  have hAbs : |u x| ≤ a * w x := abs_le.mpr ⟨neg_le.mp hMinus, hPlus⟩
  calc
    _ ≤ a * w x := hAbs
    _ ≤ a * (C * (inner ℝ x ν) ^ s) := mul_le_mul_of_nonneg_left (hwPower x hx hxH) ha
    _ = _ := by dsimp only [a, L]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
