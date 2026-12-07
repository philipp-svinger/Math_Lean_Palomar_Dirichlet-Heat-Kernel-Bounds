/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMeanTailExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierReplacementArbitraryCenter
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHomogeneousInteriorMeanTailDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Kim's interior replacement recurrence for the actual ball mean and tail. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal NNReal

/-- Inside a genuine interior ball, the difference of two barriers obeys
the mean-centered mass-tail recurrence with the original replacement error. -/
theorem barrier_interior_mean_tail_recurrence_exists
    {d : ℕ} {s lower upper α β ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : 0 < β) (hβmax : β < min (2 * s) 1) (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hDb : Bornology.IsBounded D) :
    ∃ R₀ ρ A B : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < A ∧ 0 < B ∧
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
        ∀ r : ℝ, 0 < r → r ≤ ρ * R →
        stationaryMeanTail s (u₁ - u₂) z r ≤
          A * (r / R) ^ ((d : ℝ) + β) * stationaryMeanTail s (u₁ - u₂) z R +
            B * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDef (z : Space d) (hz : z ∈ frontier D) :
      ∃ R > 0, ∃ φ : Space d → ℝ,
        ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
          ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0 := by
    obtain ⟨R, hR, φ, hC, h0, hReg, _, hSide⟩ := hD.2.2 z hz
    exact ⟨R, hR, φ, hC, h0, hReg, hSide⟩
  obtain ⟨ρ, C, hρ, hρ₁, hC, hHom⟩ := stationary_homogeneous_interior_mean_tail_decay_exists
    hd hs hs₁ hds hlower hupper hβ hβmax
  obtain ⟨R₀, P, hR₀, hR₀₁, hP, hReplace⟩ :=
    harmonic_barrier_local_replacement_l1_at_centers_exists
      hd hs hs₁ hlower hupper hε hεs D hD.1 hDb hDef
  obtain ⟨S, hS, hShift⟩ := stationary_mean_tail_le_shift_exists hd hs
  let B := (C + 2) * S * P
  refine ⟨R₀, ρ, C, B, hR₀, hR₀₁, hρ, hρ₁, hC, by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hClose u₁ u₂ hu₁ hu₂ huC huZero huEq₁ huEq₂
    H M hH hM hBound hHolder x₀ R hR hRR₀ hBall r hr hrR
  let u : Space d → ℝ := u₁ - u₂
  let U := D ∩ ball x₀ R
  have hu : MemHs s u := hu₁.sub s hu₂
  obtain ⟨v, hv, _, hvForm, hw, hwExt, hwMass⟩ := hReplace K₁ K₂ hK₁ hK₂ hTrans₁ γ hγ
    hClose u₁ u₂ hu₁ hu₂ huC huZero huEq₁ huEq₂ H M hH hM hBound hHolder x₀ R hR hRR₀
  let w : Space d → ℝ := u - v
  have hU : U = ball x₀ R := inter_eq_right.mpr hBall
  have hVForm (p : HsZero d s (ball x₀ R)) :
      energyForm (fun _ : ℝ => K₂) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    change ∀ q : HsZero d s U,
      energyForm (fun _ : ℝ => K₂) 0 v (Hs.toL2 s (q : Hs d s)) = 0 at hvForm
    rw [hU] at hvForm
    exact hvForm p
  have hwBall : w =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr inter_subset_right) hwExt
  have hWR : stationaryMassTail s w x₀ R ≤ P * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2) := by
    rw [stationaryMassTail_of_zero_exterior _ _ _ hwBall]
    exact hwMass
  obtain ⟨_, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hFinite (w : Space d → ℝ) (hw : MemHs s w) : weightedTailNorm s w < ∞ :=
    (hWeight w hw.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.1.eLpNorm_lt_top)
  have hw' : MemHs s w := hw
  have hρOne : ρ ≤ 1 := hρ₁.trans (by norm_num)
  have hrR' : r ≤ R := hrR.trans (mul_le_of_le_one_left hR.le hρOne)
  have hWr := stationaryMassTail_le_twice_of_le hd hs w hw'.1.aemeasurable
    (hFinite w hw') x₀ hr hrR'
  have hShiftA (p : Space d → ℝ) (hp : MemHs s p) (a : ℝ) (ha : 0 < a) :
      stationaryMeanTail s p x₀ a ≤ S * stationaryMassTail s p x₀ a := by
    simpa only [sub_zero] using hShift p hp.1.aemeasurable (hFinite p hp) 0 x₀ a ha
  have hUEq : v + w = u := by dsimp only [w]; abel
  have hVEq : u + -w = v := by dsimp only [w]; abel
  have hwNeg : MemHs s (-w) := by simpa only [neg_one_smul] using hw'.smul s (-1)
  have hUle := stationaryMeanTail_add_le hd hs v w hv.1.aemeasurable hw'.1.aemeasurable
    (hFinite v hv) (hFinite w hw') x₀ hr
  rw [hUEq] at hUle
  have hVle := stationaryMeanTail_add_le hd hs u (-w) hu.1.aemeasurable hwNeg.1.aemeasurable
    (hFinite u hu) (hFinite (-w) hwNeg) x₀ hR
  rw [hVEq] at hVle
  have hWNeg := hShiftA (-w) hwNeg R hR
  rw [stationaryMassTail_neg] at hWNeg
  have hVParent := hVle.trans (add_le_add le_rfl hWNeg)
  have hWChild := (hShiftA w hw' r hr).trans (mul_le_mul_of_nonneg_left hWr hS.le)
  have hVDecay := hHom K₂ hK₂ hTrans₂ x₀ R hR v hv hVForm r hr hrR
  let q := (r / R) ^ ((d : ℝ) + β)
  have hq : 0 ≤ q := Real.rpow_nonneg (div_nonneg hr.le hR.le) _
  have hq₁ : q ≤ 1 := Real.rpow_le_one (div_nonneg hr.le hR.le)
    ((div_le_one hR).mpr hrR') (by positivity)
  have hCq : 0 ≤ C * q := mul_nonneg hC.le hq
  have hCq₂ : C * q + 2 ≤ C + 2 := add_le_add (mul_le_of_le_one_right hC.le hq₁) le_rfl
  have hWNonneg := stationaryMassTail_nonneg s w x₀ hR.le
  change stationaryMeanTail s u x₀ r ≤ C * q * stationaryMeanTail s u x₀ R +
    B * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2)
  calc
    _ ≤ C * q * (stationaryMeanTail s u x₀ R + S * stationaryMassTail s w x₀ R) +
          S * (2 * stationaryMassTail s w x₀ R) :=
      hUle.trans (add_le_add (hVDecay.trans (mul_le_mul_of_nonneg_left hVParent hCq)) hWChild)
    _ = C * q * stationaryMeanTail s u x₀ R + (C * q + 2) * S * stationaryMassTail s w x₀ R := by
      ring
    _ ≤ C * q * stationaryMeanTail s u x₀ R +
          (C + 2) * S * (P * γ * (H + M) * R ^ ((d : ℝ) + s - ε / 2)) :=
      add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right hCq₂ hS.le) hWR
        hWNonneg (by positivity))
    _ = _ := by dsimp only [B]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
