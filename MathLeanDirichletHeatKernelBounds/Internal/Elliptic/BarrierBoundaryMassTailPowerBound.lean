/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierBoundaryMassTailRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierDifferenceInitialBudget
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailPowerIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The boundary part of the linear Morrey bound for barrier differences. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

/-- The difference of the two exact exterior solutions has the full
boundary mass-tail decay with linear dependence on the kernel difference. -/
theorem barrier_boundary_mass_tail_power_bound_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : MemHs s g) :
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
        u₁ =ᵐ[volume.restrict Dᶜ] g → u₂ =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u₁ x| ≤ M) → (∀ x y, |u₁ x - u₁ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ z ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ R₀ →
        stationaryMassTail s (u₁ - u₂) z r ≤
          C * γ * (1 + H + M) * r ^ ((d : ℝ) + (s - ε)) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  let β := s - ε / 2
  let p := (d : ℝ) + (s - ε)
  have hβ : 0 < β := by dsimp only [β]; linarith only [hεs, hs]
  have hβs : β < s := by dsimp only [β]; linarith only [hε]
  have hp : 0 < p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (sub_pos.mpr hεs)
  have hpGap : p < (d : ℝ) + β := by dsimp only [p, β]; linarith only [hε]
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  obtain ⟨R₀, A, B, hR₀, hR₀₁, hA, hB, hRec⟩ := barrier_boundary_mass_tail_recurrence_exists
    hs hs₁ hds hlower hupper hα hβ hβs hε hεs D hD hDb
  obtain ⟨P, hP, hIter⟩ := stationary_mass_tail_power_iteration_exists hA hp hpGap
  obtain ⟨S, hS, hInit⟩ := barrier_difference_initial_mass_tail_bound_exists
    hd hs hlower hupper D hSmall g hg
  let G := S / R₀ ^ p + B
  have hFirst : 0 < S / R₀ ^ p := div_pos hS (Real.rpow_pos_of_pos hR₀ _)
  have hG : 0 < G := add_pos hFirst hB
  refine ⟨R₀, P * G, hR₀, hR₀₁, mul_pos hP hG, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC hZero hg₁ hg₂ hEq₁ hEq₂
    H M hH hM hBound hHolder z hz r hr hrR₀
  let u : Space d → ℝ := u₁ - u₂
  let Φ := stationaryMassTail s u z
  let F := B * γ * (H + M)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hu : MemHs s u := hu₁.sub s hu₂
  obtain ⟨_, _, hBase⟩ := hInit K₁ K₂ hK₁ hK₂ γ hγ hclose u₁ u₂ hu₁ hu₂ hg₁ hg₂ hEq₁ hEq₂
  obtain ⟨P₀, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hTail := (hWeight u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  have hPos (R : ℝ) (hR : 0 < R) : 0 ≤ Φ R := stationaryMassTail_nonneg s u z hR.le
  have hMono (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) : Φ r ≤ 2 * Φ R :=
    stationaryMassTail_le_twice_of_le hd hs u hu.1.aemeasurable hTail z hr hrR
  have hStep (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hrR : r ≤ R / 256) :
      Φ r ≤ A * (r / R) ^ ((d : ℝ) + β) * Φ R + F * R ^ p := by
    apply (hRec K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC hZero
      (hg₁.trans hg₂.symm) hEq₁ hEq₂ H M hH hM hBound hHolder z hz R hR hRR₀ r hr hrR).trans
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hR (hRR₀.trans hR₀₁)
      (by dsimp only [p]; linarith only [hε])) hF
  have hB₀ : Φ R₀ ≤ S * γ := hBase z R₀ hR₀
  have hBudget : Φ R₀ / R₀ ^ p + F ≤ G * γ * (1 + H + M) := by
    have hOne : 1 ≤ 1 + H + M := by linarith only [hH, hM]
    calc
      _ ≤ (S * γ) / R₀ ^ p + B * γ * (H + M) :=
        add_le_add (div_le_div_of_nonneg_right hB₀ (Real.rpow_nonneg hR₀.le _)) le_rfl
      _ = (S / R₀ ^ p) * γ + B * γ * (H + M) := by ring
      _ ≤ (S / R₀ ^ p) * γ * (1 + H + M) + B * γ * (1 + H + M) :=
        add_le_add (le_mul_of_one_le_right (mul_nonneg hFirst.le hγ) hOne)
          (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB.le hγ))
      _ = _ := by dsimp only [G]; ring
  calc
    _ ≤ P * (Φ R₀ / R₀ ^ p + F) * r ^ p :=
      hIter F R₀ Φ hF hR₀ hPos hMono hStep r R₀ hr hrR₀ le_rfl
    _ ≤ P * (G * γ * (1 + H + M)) * r ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget hP.le)
        (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
