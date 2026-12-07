/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierReplacementRate
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError

/-! Kim's replacement estimate on the original ball when the center is
on the frontier or elsewhere outside the cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Enlarge a ball from a center in its intersection with the domain.
The local energy rate is retained at every original center. -/
theorem stationary_harmonic_barrier_energy_on_all_small_balls_exists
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
      ∀ (x : Space d) (R : ℝ), 0 < R → R ≤ r →
        (fractionalEnergy s (D ∩ ball x R) univ u).toReal ≤
          C * (H + M) ^ 2 * R ^ ((d : ℝ) - ε) := by
  obtain ⟨r, C, hr, hr₁, hC, hLocal⟩ :=
    stationary_harmonic_barrier_local_energy_bound_of_defining_data
      hd hs hs₁ hlower hupper hε hεs D hD hDb hDef
  let p : ℝ := (d : ℝ) - ε
  let C₁ := C * (2 : ℝ) ^ p
  have hC₁ : 0 < C₁ := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨r / 2, C₁, half_pos hr, (half_le_self hr.le).trans hr₁, hC₁, ?_⟩
  intro K hK hTrans u hu huC hZero huForm H M hH hM hBound hGlobal x R hR hRr
  let U := D ∩ ball x R
  by_cases hU : U.Nonempty
  · obtain ⟨y, hyD, hyB⟩ := hU
    have hSub : U ⊆ D ∩ ball y (2 * R) := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have hwx := mem_ball.mp hw.2
      have hyx := mem_ball.mp hyB
      have h := dist_triangle_right w y x
      exact mem_ball.mpr (by linarith only [hwx, hyx, h])
    have hMon := fractionalEnergy_mono s u hSub (Subset.rfl : (univ : Set (Space d)) ⊆ univ)
    have hFin := (fractionalEnergy_mono s u (subset_univ (D ∩ ball y (2 * R)))
      (Subset.rfl : (univ : Set (Space d)) ⊆ univ)).trans_lt hu.2
    have hRfit : 2 * R ≤ r := by linarith only [hRr]
    have hEnergy := hLocal K hK hTrans u hu huC hZero huForm H M hH hM hBound hGlobal
      y hyD (2 * R) (by positivity) hRfit
    refine (ENNReal.toReal_mono hFin.ne hMon).trans (hEnergy.trans_eq ?_)
    change C * (H + M) ^ 2 * (2 * R) ^ p = C₁ * (H + M) ^ 2 * R ^ p
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
    dsimp only [C₁]
    ring
  · have hEmpty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
    change (fractionalEnergy s U univ u).toReal ≤ C₁ * (H + M) ^ 2 * R ^ p
    rw [hEmpty]
    simp only [fractionalEnergy, compl_empty, Set.sdiff_self, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.toReal_zero]
    positivity

/-- The actual harmonic replacement on a frontier-centered or interior ball
has the same linear L¹ error with the original kernel difference. -/
theorem harmonic_barrier_local_replacement_l1_at_centers_exists
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (hDef : ∀ z ∈ frontier D, ∃ R > 0, ∃ φ : Space d → ℝ,
      ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
        ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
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
      ∀ (x : Space d) (R : ℝ), 0 < R → R ≤ r →
        let U := D ∩ ball x R
        ∃ v : Space d → ℝ, MemHs s v ∧ v =ᵐ[volume.restrict Uᶜ] u₁ - u₂ ∧
          (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₂) 0 v (Hs.toL2 s (p : Hs d s)) = 0) ∧
          let w := u₁ - u₂ - v
          MemHs s w ∧ w =ᵐ[volume.restrict Uᶜ] 0 ∧
          (∫ y in ball x R, |w y|) ≤ C * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
  obtain ⟨r, C, hr, hr₁, hC, hEnergy⟩ :=
    stationary_harmonic_barrier_energy_on_all_small_balls_exists
      hd hs hs₁ hlower hupper hε hεs D hD hDb hDef
  obtain ⟨P, hP, hReplace⟩ := harmonic_difference_local_replacement_exists hd hs hs₁ hlower hupper
  have hS : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  refine ⟨r, P * Real.sqrt C, hr, hr₁, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans γ hγ hclose u₁ u₂ hu₁ hu₂ huCont hZero hForm₁ hForm₂
    H M hH hM hBound hGlobal x R hR hRr U
  let Q := H + M
  have hQ : 0 ≤ Q := add_nonneg hH hM
  have h := hEnergy K₁ hK₁ hTrans u₁ hu₁ huCont hZero hForm₁ H M hH hM hBound hGlobal x R hR hRr
  have hE : Real.sqrt (fractionalEnergy s U univ u₁).toReal ≤
      Real.sqrt C * Q * R ^ (((d : ℝ) - ε) / 2) := by
    apply (Real.sqrt_le_sqrt h).trans_eq
    change Real.sqrt (C * Q ^ 2 * R ^ ((d : ℝ) - ε)) = _
    rw [Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg _)), Real.sqrt_mul hC.le,
      Real.sqrt_sq hQ, Real.sqrt_eq_rpow (R ^ _), ← Real.rpow_mul hR.le]
    congr 2
    ring
  obtain ⟨v, hv, hvExt, hvForm, hw, hwExt, _, _, hwL1⟩ := hReplace γ hγ
    (fun _ => K₁) (fun _ => K₂) hK₁ hK₂ 0 hclose D U (hD.inter isOpen_ball) inter_subset_left
    x R hR inter_subset_right u₁ u₂ hu₁ hu₂ hForm₁ hForm₂
  refine ⟨v, hv, hvExt, hvForm, hw, hwExt, hwL1.trans ?_⟩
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
