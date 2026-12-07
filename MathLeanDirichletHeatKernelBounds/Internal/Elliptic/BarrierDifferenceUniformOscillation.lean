/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryInteriorOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierBoundaryMassTailPowerBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierInteriorMeanTailPowerBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierDifferenceInitialBudget
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The linear Campanato bound on the actual difference of auxiliary
stationary barriers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

/-- Boundary and interior decay supply the exact local oscillation of the
stationary barrier difference at every ambient center. -/
theorem barrier_difference_global_l1_oscillation_bound_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : MemHs s g) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < C ∧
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
      let u := u₁ - u₂
      Integrable u volume ∧
        (∫ x : Space d, |u x|) ≤ C * γ * (1 + H + M) ∧
      ∀ (x : Space d) (r : ℝ), 0 < r → r ≤ r₀ →
        (∫ y in ball x r, |u y - (⨍ z in ball x r, u z)|) ≤
          C * γ * (1 + H + M) * r ^ ((d : ℝ) + (s - ε)) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hne := boundedDomain_compl_nonempty hd hDb
  let p := (d : ℝ) + (s - ε)
  have hp : 0 < p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (sub_pos.mpr hεs)
  obtain ⟨A, hA, hInitial⟩ := barrier_difference_initial_mass_tail_bound_exists hd hs hlower hupper
    D hSmall g hg
  obtain ⟨Rb, B, hRb, _, hB, hBoundary⟩ := barrier_boundary_mass_tail_power_bound_exists
    hs hs₁ hds hlower hupper hα hε hεs D hD hSmall g hg
  obtain ⟨Ri, I, hRi, _, hI, hInterior⟩ := barrier_interior_mean_tail_power_bound_exists
    hs hs₁ hds hlower hupper hε hεs D hD hDb
  obtain ⟨r₀, C, hr₀, hr₀₁, hC, hGlue⟩ :=
    stationary_global_oscillation_of_boundary_and_interior_exists
    hd hs hp hRb hRi hI D hD.1 hne
  let F := max 1 (max A B)
  have hF : 0 < F := one_pos.trans_le (le_max_left _ _)
  have hAF : A ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hBF : B ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r₀, F + C * F, hr₀, hr₀₁, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC huZero hg₁ hg₂ hEq₁ hEq₂
    H M hH hM hBound hHolder u
  have hu : MemHs s u := hu₁.sub s hu₂
  have huZero' : u =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [hg₁.trans hg₂.symm] with y hy
    change u₁ y - u₂ y = 0
    rw [hy, sub_self]
  obtain ⟨_, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hTail := (hWeight u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  obtain ⟨hInt, hMass, hInit⟩ :=
    hInitial K₁ K₂ hK₁ hK₂ γ hγ hclose u₁ u₂ hu₁ hu₂ hg₁ hg₂ hEq₁ hEq₂
  have hOne : 1 ≤ 1 + H + M := by linarith only [hH, hM]
  let W := F * γ * (1 + H + M)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hAW : A * γ ≤ W := (mul_le_mul_of_nonneg_right hAF hγ).trans
    (le_mul_of_one_le_right (by positivity) hOne)
  have hBW : B * γ * (1 + H + M) ≤ W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBF hγ) (by positivity)
  have hIW : γ * (H + M) ≤ W := by
    have h1 : 1 ≤ F := le_max_left _ _
    calc
      _ ≤ γ * (1 + H + M) := mul_le_mul_of_nonneg_left (by linarith only) hγ
      _ ≤ F * (γ * (1 + H + M)) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by dsimp only [W]; ring
  have hB' (z : Space d) (hz : z ∈ frontier D) (r : ℝ) (hr : 0 < r) (hrRb : r ≤ Rb) :
      stationaryMassTail s u z r ≤ W * r ^ p := by
    have h := hBoundary K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC huZero
      hg₁ hg₂ hEq₁ hEq₂ H M hH hM hBound hHolder z hz r hr hrRb
    exact h.trans (mul_le_mul_of_nonneg_right hBW (Real.rpow_nonneg hr.le _))
  have hI' (x : Space d) (R : ℝ) (hR : 0 < R) (hRRi : R ≤ Ri) (hBall : ball x R ⊆ D)
      (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      stationaryMeanTail s u x r ≤ I * (stationaryMeanTail s u x R / R ^ p + W) * r ^ p := by
    have h := hInterior K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC huZero
      hEq₁ hEq₂ H M hH hM hBound hHolder x R hR hRRi hBall r hr hrR
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hIW) hI.le) (Real.rpow_nonneg hr.le _))
  have hBig : W ≤ (F + C * F) * γ * (1 + H + M) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hC.le hF.le)) hγ) (by positivity)
  refine ⟨hInt, hMass.trans (hAW.trans hBig), ?_⟩
  intro x r hr hrSmall
  have h := hGlue u hu.1.aemeasurable hTail huZero' W hW
    (fun y t ht => (hInit y t ht).trans hAW) hB' hI' x r hr hrSmall
  refine h.trans ?_
  have hCoef : C * W ≤ (F + C * F) * γ * (1 + H + M) := by
    calc
      _ = (C * F) * γ * (1 + H + M) := by dsimp only [W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hF.le) hγ) (by positivity)
  exact mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg hr.le _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
