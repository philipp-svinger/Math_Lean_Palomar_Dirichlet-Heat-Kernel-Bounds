/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierReplacementArbitraryCenter
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHomogeneousBoundaryMassTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity

/-! The boundary recurrence for the difference of two stationary auxiliary
profiles with the same exterior datum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

/-- The homogeneous replacement and its linear correction yield the
ordinary mass-tail recurrence on the actual frontier-centered ball. -/
theorem barrier_boundary_mass_tail_recurrence_exists
    {d : ℕ} {s lower upper α β ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hβ : 0 < β) (hβs : β < s) (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hDb : Bornology.IsBounded D) :
    ∃ R₀ A B : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ 0 < A ∧ 0 < B ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a : Space d, K₁ (x + a) (y + a) = K₁ x y) →
        (∀ x y a : Space d, K₂ (x + a) (y + a) = K₂ x y) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ → Continuous u₁ →
        (∀ z ∈ frontier D, u₁ z = 0) → u₁ =ᵐ[volume.restrict Dᶜ] u₂ →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u₁ x| ≤ M) → (∀ x y, |u₁ x - u₁ y| ≤ H * ‖x - y‖ ^ s) →
      ∀ z ∈ frontier D, ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ r : ℝ, 0 < r → r ≤ R / 256 →
        stationaryMassTail s (u₁ - u₂) z r ≤
          A * (r / R) ^ ((d : ℝ) + β) * stationaryMassTail s (u₁ - u₂) z R +
            B * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hE : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hDef (z : Space d) (hz : z ∈ frontier D) :
      ∃ R > 0, ∃ φ : Space d → ℝ,
        ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
          ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0 := by
    obtain ⟨R, hR, φ, hC, h0, hReg, _, hSide⟩ := hD.2.2 z hz
    exact ⟨R, hR, φ, hC, h0, hReg, hSide⟩
  obtain ⟨R₁, C, hR₁, hR₁₁, hC, hHom⟩ := stationary_homogeneous_boundary_mass_tail_decay_exists
    hs hs₁ hds hlower hupper hα hβ hβs D (frontier D) hD hE Subset.rfl
  obtain ⟨R₂, P, hR₂, _, hP, hReplacement⟩ :=
    harmonic_barrier_local_replacement_l1_at_centers_exists
      hd hs hs₁ hlower hupper hε hεs D hD.1 hDb hDef
  let R₀ := min R₁ R₂
  let B := (C + 2) * P
  refine ⟨R₀, C, B, lt_min hR₁ hR₂, (min_le_left _ _).trans hR₁₁, hC, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hclose u₁ u₂ hu₁ hu₂ huC huZ huSame hEq₁ hEq₂
    H M hH hM hBound hHolder z hz R hR hR₀ r hr hrR
  let u : Space d → ℝ := u₁ - u₂
  let U := D ∩ ball z R
  have hu : MemHs s u := hu₁.sub s hu₂
  have huExt : u =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [huSame] with x hx
    change u₁ x - u₂ x = 0
    rw [hx, sub_self]
  obtain ⟨v, hv, hvExt, hvForm, hw, hwExt, hwMass⟩ :=
    hReplacement K₁ K₂ hK₁ hK₂ hTrans₁ γ hγ hclose u₁ u₂ hu₁ hu₂ huC huZ hEq₁ hEq₂
      H M hH hM hBound hHolder z R hR (hR₀.trans (min_le_right _ _))
  let w : Space d → ℝ := u - v
  have hExt₁ : ball z R \ D ⊆ Uᶜ :=
    fun _ hx hy => hx.2 hy.1
  have hvExt' : v =ᵐ[volume.restrict (ball z R \ D)] u :=
    ae_restrict_of_ae_restrict_of_subset hExt₁ hvExt
  have hvZero : v =ᵐ[volume.restrict (ball z R \ D)] 0 :=
    hvExt'.trans (ae_restrict_of_ae_restrict_of_subset (fun _ hx => hx.2) huExt)
  have hwBall : w =ᵐ[volume.restrict (ball z R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr inter_subset_right) hwExt
  have hWR : stationaryMassTail s w z R ≤ P * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
    rw [stationaryMassTail_of_zero_exterior _ _ _ hwBall]
    exact hwMass
  obtain ⟨_, _, hWeighted⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hwFin : weightedTailNorm s w < ∞ :=
    (hWeighted w hw.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.1.eLpNorm_lt_top)
  have hrR' : r ≤ R := hrR.trans (by linarith only [hR])
  have hWr := stationaryMassTail_le_twice_of_le hd hs w hw.1.aemeasurable hwFin z hr hrR'
  have hUEq : v + w = u := by dsimp only [w]; abel
  have hVEq : u + -w = v := by dsimp only [w]; abel
  have hUle := stationaryMassTail_add_le hd hs v w hv hw z hr
  rw [hUEq] at hUle
  have hwNeg : MemHs s (-w) := by
    simpa only [neg_one_smul] using hw.smul s (-1)
  have hVle := stationaryMassTail_add_le hd hs u (-w) hu hwNeg z hR
  rw [hVEq, stationaryMassTail_neg] at hVle
  have hVDecay := hHom z hz R hR (hR₀.trans (min_le_left _ _)) K₂ hK₂ hTrans₂
    v hv hvZero hvForm r hr hrR
  let q := (r / R) ^ ((d : ℝ) + β)
  have hq : 0 ≤ q := Real.rpow_nonneg (div_nonneg hr.le hR.le) _
  have hq₁ : q ≤ 1 := Real.rpow_le_one (div_nonneg hr.le hR.le)
    ((div_le_one hR).mpr hrR') (by positivity)
  have hWNonneg : 0 ≤ stationaryMassTail s w z R := stationaryMassTail_nonneg s w z hR.le
  have hCq : 0 ≤ C * q := mul_nonneg hC.le hq
  have hCq₂ : C * q + 2 ≤ C + 2 := add_le_add (mul_le_of_le_one_right hC.le hq₁) le_rfl
  change stationaryMassTail s u z r ≤ C * q * stationaryMassTail s u z R +
    B * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2)
  calc
    _ ≤ C * q * (stationaryMassTail s u z R + stationaryMassTail s w z R) +
          2 * stationaryMassTail s w z R :=
      hUle.trans (add_le_add (hVDecay.trans (mul_le_mul_of_nonneg_left hVle hCq)) hWr)
    _ = C * q * stationaryMassTail s u z R + (C * q + 2) * stationaryMassTail s w z R := by ring
    _ ≤ C * q * stationaryMassTail s u z R +
          (C + 2) * (P * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2)) :=
      add_le_add le_rfl (mul_le_mul hCq₂ hWR hWNonneg (by positivity))
    _ = _ := by dsimp only [B]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
