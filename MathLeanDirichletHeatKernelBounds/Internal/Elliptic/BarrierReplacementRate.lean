/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBarrierLocalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CapHardyL1
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.GraphBoundaryDistanceMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.GraphBoundaryExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.LocalDefiningGraph

/-! The radius rate for barrier replacement on a bounded set with a regular boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Regular local defining data on the auxiliary set supply the distance
moment in the local energy estimate, even when that set is disconnected. -/
theorem stationary_harmonic_barrier_local_energy_bound_of_defining_data
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (hDef : ∀ z ∈ frontier D, ∃ R > 0, ∃ φ : Space d → ℝ,
      ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
        ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space d → ℝ), MemHs s u → Continuous u →
        (∀ z ∈ frontier D, u z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u x| ≤ M) → (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x ∈ D, ∀ R : ℝ, 0 < R → R ≤ r →
        (fractionalEnergy s (D ∩ ball x R) univ u).toReal ≤
          C * (H + M) ^ 2 * R ^ ((d : ℝ) - ε) := by
  have hne := boundedDomain_compl_nonempty hd hDb
  have hGraph (z : Space d) (hz : z ∈ frontier D) :
      ∃ (c : LipschitzGraphChart D z) (L : ℝ≥0), LipschitzOnWith L c.graph (ball 0 c.radius) := by
    obtain ⟨R, hR, φ, hφ, hz₀, hreg, hside⟩ := hDef z hz
    obtain ⟨c⟩ := exists_lipschitzGraphChart_of_local_defining_function z hR φ hφ hz₀ hreg hside
    exact ⟨c, c.graph_lipschitz⟩
  obtain ⟨r, A, hr, hr₁, hA, hDistance⟩ := integral_boundaryDistance_neg_rpow_of_graph_charts
    hd D hD hDb hne hGraph ε ⟨hε, hεs.trans hs₁⟩
  obtain ⟨C, hC, hEnergy⟩ := stationary_harmonic_barrier_local_energy_bound_exists
    hd hs hs₁ hlower hupper hε hεs
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨r, C * (V + A), hr, hr₁, by positivity, ?_⟩
  intro K₀ hK htrans u hu huCont hZero hForm H M hH hM hBound hGlobal x hx R hR hRr
  obtain ⟨hInt, hMoment⟩ := hDistance x hx R hR hRr
  exact hEnergy K₀ hK htrans D hD hne u hu huCont hZero hForm H M hH hM hBound hGlobal
    x R A hR (hRr.trans hr₁) hInt hMoment

/-- An energy bound at the replacement rate controls the weighted `L¹`
error with the distance to the actual cap boundary. -/
theorem cap_hardy_error_rate_exists {d : ℕ} (hd : 0 < d)
    {s ε : ℝ} (hs : 0 < s) (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDef : ∀ z ∈ frontier D, ∃ R > 0, ∃ φ : Space d → ℝ,
      ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
        ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ (x : Space d) (R : ℝ), 0 < R → ∀ w : Space d → ℝ, MemHs s w →
      w =ᵐ[volume.restrict (D ∩ ball x R)ᶜ] 0 → ∀ E : ℝ,
      Real.sqrt (fractionalEnergy s univ univ w).toReal ≤ E * R ^ (((d : ℝ) - ε) / 2) →
      let U := D ∩ ball x R
      IntegrableOn (fun y => |w y| / boundaryDistance U y ^ s) U volume ∧
      (∫ y in U, |w y| / boundaryDistance U y ^ s) ≤ T * E * R ^ ((d : ℝ) - ε / 2) := by
  obtain ⟨c, hDen⟩ := exteriorMeasureDensityAllScales_of_local_defining_functions hd D hD hDb hDef
  obtain ⟨T, hT, hHardy⟩ := hardy_zeroExterior_cap_l1_exists hd hs hDen.1
  refine ⟨T, hT, ?_⟩
  intro x R hR w hw hwExt E hEnergy U
  obtain ⟨hHardyInt, hHardyBound⟩ := hHardy D hD hDen x R hR w hw hwExt
  refine ⟨hHardyInt, hHardyBound.trans ?_⟩
  calc
    _ ≤ T * R ^ ((d : ℝ) / 2) * (E * R ^ (((d : ℝ) - ε) / 2)) :=
      mul_le_mul_of_nonneg_left hEnergy (by positivity)
    _ = T * E * (R ^ ((d : ℝ) / 2) * R ^ (((d : ℝ) - ε) / 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hR]
      congr 2
      ring

/-- The local harmonic replacement of the difference of two barriers has the
loss `ε/2` in its energy and ball `L¹` scaling. The regularity inputs come
from the first barrier's bounded global `C^s` control and its weak equation. -/
theorem harmonic_barrier_local_replacement_with_rate_exists
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (hDef : ∀ z ∈ frontier D, ∃ R > 0, ∃ φ : Space d → ℝ,
      ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
        ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0) :
    ∃ r C₁ C₂ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a : Space d, K₁ (x + a) (y + a) = K₁ x y) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ → Continuous u₁ →
        (∀ z ∈ frontier D, u₁ z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u₁ x| ≤ M) → (∀ x y, |u₁ x - u₁ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x ∈ D, ∀ R : ℝ, 0 < R → R ≤ r →
        let U := D ∩ ball x R
        ∃ v : Space d → ℝ, MemHs s v ∧ v =ᵐ[volume.restrict Uᶜ] u₁ - u₂ ∧
          (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₂) 0 v (Hs.toL2 s (p : Hs d s)) = 0) ∧
          let w := u₁ - u₂ - v
          MemHs s w ∧ w =ᵐ[volume.restrict Uᶜ] 0 ∧
          (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₂) 0 w (Hs.toL2 s (p : Hs d s)) =
            energyForm (fun _ : ℝ => K₂) 0 u₁ (Hs.toL2 s (p : Hs d s)) -
              energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s))) ∧
          Real.sqrt (fractionalEnergy s univ univ w).toReal ≤
            C₁ * γ * (H + M) * R ^ (((d : ℝ) - ε) / 2) ∧
          (∫ y in ball x R, |w y|) ≤ C₂ * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
  obtain ⟨r, C, hr, hr₁, hC, hEnergy⟩ :=
    stationary_harmonic_barrier_local_energy_bound_of_defining_data
      hd hs hs₁ hlower hupper hε hεs D hD hDb hDef
  obtain ⟨P, hP, hReplace⟩ := harmonic_difference_local_replacement_exists hd hs hs₁ hlower hupper
  have hS : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  refine ⟨r, Real.sqrt C / lower, P * Real.sqrt C, hr, hr₁, by positivity, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ htrans γ hγ hclose u₁ u₂ hu₁ hu₂ huCont hZero hForm₁ hForm₂
    H M hH hM hBound hGlobal x hx R hR hRr U
  let Q := H + M
  have hQ : 0 ≤ Q := add_nonneg hH hM
  have h := hEnergy K₁ hK₁ htrans u₁ hu₁ huCont hZero hForm₁ H M hH hM hBound hGlobal x hx R hR hRr
  have hE : Real.sqrt (fractionalEnergy s U univ u₁).toReal ≤
      Real.sqrt C * Q * R ^ (((d : ℝ) - ε) / 2) := by
    apply (Real.sqrt_le_sqrt h).trans_eq
    change Real.sqrt (C * Q ^ 2 * R ^ ((d : ℝ) - ε)) = _
    rw [Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg _)), Real.sqrt_mul hC.le,
      Real.sqrt_sq hQ, Real.sqrt_eq_rpow (R ^ _), ← Real.rpow_mul hR.le]
    congr 2
    ring
  obtain ⟨v, hv, hvExt, hvForm, hw, hwExt, hwForm, hwEnergy, hwL1⟩ := hReplace γ hγ
    (fun _ => K₁) (fun _ => K₂) hK₁ hK₂ 0 hclose D U (hD.inter isOpen_ball) inter_subset_left
    x R hR inter_subset_right u₁ u₂ hu₁ hu₂ hForm₁ hForm₂
  refine ⟨v, hv, hvExt, hvForm, hw, hwExt, hwForm, ?_, ?_⟩
  · apply hwEnergy.trans
    calc
      _ ≤ (γ / lower) * (Real.sqrt C * Q * R ^ (((d : ℝ) - ε) / 2)) :=
        mul_le_mul_of_nonneg_left hE (div_nonneg hγ hlower.le)
      _ = _ := by ring
  · apply hwL1.trans
    calc
      _ ≤ P * R ^ ((d : ℝ) / 2 + s) * γ * (Real.sqrt C * Q * R ^ (((d : ℝ) - ε) / 2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = P * Real.sqrt C * γ * Q *
          (R ^ ((d : ℝ) / 2 + s) * R ^ (((d : ℝ) - ε) / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR]
        congr 2
        ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
