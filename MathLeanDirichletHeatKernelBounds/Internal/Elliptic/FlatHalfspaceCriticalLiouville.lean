/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceSubcriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceRigidity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DilatedSubcriticalTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity

/-! Critical-growth signed rigidity using the same-kernel positive profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- A signed natural-energy solution with growth of order exactly `s` is
a multiple of the normalized same-kernel half-space barrier. -/
theorem flat_halfspace_critical_liouville {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ s)) :
    ∃ (b : Space 1 → ℝ) (k : ℝ),
      let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B ν = 1 ∧ (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
      weightedTailNorm s B < ⊤ ∧
      (∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧ u = k • B := by
  have hs₂ : s < 2 * s := by linarith only [hs]
  obtain ⟨T, _, hTail⟩ := weightedTailNorm_dilation_le_of_subcritical_growth_exists hd hs hs.le hs₂
  have huTail₁ := hTail u A hA hGrowth 1 le_rfl
  simp only [one_smul] at huTail₁
  have huTail := huTail₁.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨C, hC, hPower⟩ := flat_halfspace_growth_boundary_power_exists hd hs hs₁ hlower hupper
    hs.le hs₂
  refine Exists.elim (exists_normalized_unique_natural_normal_barrier_uniform_dimension
    hs hs₁ hlower hupper) ?_
  intro c hData
  rcases hData with ⟨_, hc, _, hBarrier⟩
  refine Exists.elim (hBarrier d hd K₀ hK htrans ν hν) ?_
  intro b hb
  rcases hb with ⟨hB, hB₀, hBZero, _, hBPow, _, hBTail, hBLocal, hBEq, hBν, _⟩
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  let m := C * A / c
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hC.le hA) hc.le
  let v : Space d → ℝ := fun x => 1 * u x + m * B x
  have hVC := natural_local_energy_linear_combination u B hu hB huLocal hBLocal huTail hBTail 1 m
  rcases hVC with ⟨hv, hvLocal, hvTail⟩
  have hvZero (x : Space d) (hx : inner ℝ x ν ≤ 0) : v x = 0 := by
    have hBx : B x = 0 := hBZero x hx
    simp only [v, huZero x hx, hBx, mul_zero, add_zero]
  have hvNonneg (x : Space d) : 0 ≤ v x := by
    by_cases hx : 0 < inner ℝ x ν
    · let R := 8 * ‖x‖ + 1
      have hR₁ : 1 ≤ R := le_add_of_nonneg_left (mul_nonneg (by norm_num) (norm_nonneg x))
      have hRₓ : 8 * ‖x‖ < R := lt_add_of_pos_right _ one_pos
      have hU := hPower K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth R hR₁ x hRₓ hx
      simp only [sub_self, Real.rpow_zero, mul_one] at hU
      have hLower : c * (inner ℝ x ν) ^ s ≤ B x := (hBPow x hx).1
      have hCtrl : |u x| ≤ m * B x := by
        calc
          _ ≤ C * A * (inner ℝ x ν) ^ s := hU
          _ = m * (c * (inner ℝ x ν) ^ s) := by dsimp only [m]; field_simp [hc.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hLower hm
      change 0 ≤ 1 * u x + m * B x
      rw [one_mul]
      have h := (neg_le_abs (u x)).trans hCtrl
      linarith only [h]
    · exact (hvZero x (le_of_not_gt hx)).ge
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hBForm (R : ℝ) (hR : 0 < R) (p : HsZero d s (H ∩ ball (0 : Space d) R)) :
      energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hSub : H ∩ ball (0 : Space d) R ⊆ ball 0 R ∩ H := fun _ h => ⟨h.2, h.1⟩
    exact energyForm_harmonic_on_subdomain hSub (hBEq R hR) p
  have hvForm (R : ℝ) (hR : 0 < R) (p : HsZero d s (H ∩ ball (0 : Space d) R)) :
      energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    have h := natural_energyForm_linear_combination hd hs hK hlower hupper 0
      u B hu hB huLocal hBLocal huTail hBTail (H ∩ ball (0 : Space d) R)
      (isBounded_ball.subset inter_subset_right) (hH.measurableSet.inter measurableSet_ball) p 1 m
    rw [huForm R hR p, hBForm R hR p, mul_zero, mul_zero, add_zero] at h
    exact h
  have hBνpos : 0 < B ν := by
    have he : B ν = 1 := hBν
    rw [he]
    exact one_pos
  obtain ⟨j, _, hj⟩ := natural_halfspace_nonnegative_profiles_proportional hd hs hs₁
    hlower hupper ν hν K₀ hK htrans v B hv hB hvNonneg hB₀ hvLocal hBLocal hvTail hBTail
    hvZero hBZero hvForm hBForm hBνpos
  refine ⟨b, j - m, hB, hB₀, hBν, hBZero, hBLocal, hBTail, hBForm, ?_⟩
  funext x
  have hx := congrFun hj x
  change 1 * u x + m * B x = j * B x at hx
  change u x = (j - m) * B x
  rw [one_mul] at hx
  exact (eq_sub_of_add_eq hx).trans (sub_mul _ _ _).symm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
