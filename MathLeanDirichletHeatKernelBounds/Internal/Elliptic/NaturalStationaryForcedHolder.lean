/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryForcedPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior Hölder estimates for forced natural-energy stationary
solutions, including the weighted bound with the local height derived. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A forced natural-energy stationary solution on a physical double ball
has the corresponding physical interior Hölder estimate. -/
theorem natural_stationary_forced_physical_interior_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (α : ℝ) (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict (ball x₀ (2 * R))) →
        (∀ p : HsZero d s (ball x₀ (2 * R)),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
            ∫ y in ball x₀ (2 * R), f y * (Hs.toL2 s (p : Hs d s)) y) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball x₀ (2 * R)), |u y| ≤ M) →
      tail s R x₀ (fun z => u z.2) 0 < ⊤ ∧
        ∀ x ∈ ball x₀ (ρ * R), ∀ y ∈ ball x₀ (ρ * R),
          |u x - u y| ≤ C * (M + (tail s R x₀ (fun z => u z.2) 0).toReal +
            R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * R)))).toReal) *
            (‖x - y‖ / R) ^ α := by
  obtain ⟨ρ, C, hρ, hρhalf, hC, hHolder⟩ :=
    stationary_publicWeak_forced_physical_interior_holder_exists hd hs hs₁ hlower hupper α hα hαmax
  refine ⟨ρ, C, hρ, hρhalf, hC, ?_⟩
  intro K₀ hK htrans x₀ R hR u hu huLocal huTail f hf hform M hM huM
  have hweak := natural_stationary_isWeakSolution_of_energyForm_eq_source hd hs hs₁
    hlower hupper K₀ hK u hu huLocal huTail (ball x₀ (2 * R)) isOpen_ball isBounded_ball f hf hform
  exact hHolder K₀ hK htrans x₀ R hR u f hu hf hweak M hM huM

/-- A bounded source in a stationary natural-energy equation gives the
strict-range interior Hölder estimate on the whole half ball, with a budget
consisting of the original linear weighted tail and restricted forcing. -/
theorem natural_stationary_forced_interior_holder_weighted_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (α : ℝ) (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict (ball (0 : Space d) 1)) →
        (∀ p : HsZero d s (ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
            ∫ y in ball (0 : Space d) 1, f y * (Hs.toL2 s (p : Hs d s)) y) →
      ∀ x ∈ ball (0 : Space d) (1 / 2), ∀ y ∈ ball (0 : Space d) (1 / 2),
        |u x - u y| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 1))).toReal) * ‖x - y‖ ^ α := by
  obtain ⟨B, hB, hlocal⟩ :=
    elliptic_natural_stationary_forced_signed_dirichlet_weighted_pointwise_bound_exists
      hd hs hs₁ hlower hupper
  obtain ⟨ρ, H, hρ, _, hH, hHolder⟩ :=
    stationary_publicWeak_forced_physical_interior_holder_exists hd hs hs₁ hlower hupper α hα hαmax
  obtain ⟨T, hT, htailCompare⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  let R : ℝ := 1 / 8
  have hR : 0 < R := by norm_num [R]
  have hRone : R ≤ 1 := by norm_num [R]
  let G : ℝ := B + T * R ^ (-(d : ℝ)) + R ^ (2 * s)
  let Cnear := H * G * (R⁻¹) ^ α
  let Cfar := 2 * B / (ρ * R) ^ α
  have hG : 0 < G := by dsimp only [G]; positivity
  have hCnear : 0 < Cnear := mul_pos (mul_pos hH hG)
    (Real.rpow_pos_of_pos (inv_pos.mpr hR) _)
  have hgap : 0 < (ρ * R) ^ α := Real.rpow_pos_of_pos (mul_pos hρ hR) _
  have hCfar : 0 < Cfar := div_pos (mul_pos (by norm_num) hB) hgap
  refine ⟨max Cnear Cfar, hCnear.trans_le (le_max_left _ _), ?_⟩
  intro K₀ hK htrans u hu huLocal huTail f hf hform x hx y hy
  let Wt := (weightedTailNorm s u).toReal
  let F := (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 1))).toReal
  let W := Wt + F
  have hWt : 0 ≤ Wt := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := add_nonneg hWt hF
  have hheight : ∀ z ∈ ball (0 : Space d) (3 / 4), |u z| ≤ B * W := by
    have hform' (D : Set (Space d)) (hD : D = ball 0 1) (p : HsZero d s D) :
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in D, f y * (Hs.toL2 s (p : Hs d s)) y := by
      subst D
      exact hform p
    have h := hlocal univ isOpen_univ K₀ hK u hu huLocal huTail f
      (by rwa [univ_inter]) (hform' _ (univ_inter _))
      (by simp only [sdiff_univ, Measure.restrict_empty, ae_zero, Filter.EventuallyEq,
        Filter.eventually_bot])
    simpa only [univ_inter] using h
  have hdist0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hdistPow : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg hdist0 _
  by_cases hclose : ‖x - y‖ < ρ * R
  · have hsub : ball x (2 * R) ⊆ ball (0 : Space d) (3 / 4) := by
      intro z hz
      simp only [mem_ball] at hx hz ⊢
      exact (dist_triangle z x 0).trans_lt (by dsimp only [R] at hz; linarith)
    have hsub₁ := hsub.trans (ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1))
    have hmeasure := Measure.restrict_mono_set (volume : Measure (Space d)) hsub₁
    have hfR := hf.mono_measure hmeasure
    have hweak := natural_stationary_isWeakSolution_of_energyForm_eq_source hd hs hs₁
      hlower hupper K₀ hK u hu huLocal huTail (ball 0 1) isOpen_ball isBounded_ball f hf hform
    have hweakR (a b : ℝ) (hab : a < b) :
        IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) (ball x (2 * R))
          (fun z => u z.2) (fun z => f z.2) :=
      IsWeakSolution.restrict_space s (fun _ => K₀) _ _ _ _ _ (hweak a b hab) isOpen_ball hsub₁
    have hheightR : ∀ᵐ z ∂volume.restrict (ball x (2 * R)), |u z| ≤ B * W := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact hheight z (hsub hz)
    have hxNorm : ‖x‖ ≤ 1 := by
      have h : ‖x‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hx
      linarith
    have htail := (htailCompare u hu.measurable.aemeasurable huTail).2.2 x hxNorm R hR hRone
    have htailW : (tail s R x (fun z => u z.2) 0).toReal ≤ T * R ^ (-(d : ℝ)) * W :=
      htail.2.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF)
        (mul_nonneg hT.le (Real.rpow_nonneg hR.le _)))
    have hFL : (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal ≤ W :=
      ((ENNReal.toReal_le_toReal hfR.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
        (eLpNorm_mono_measure f hmeasure)).trans (le_add_of_nonneg_left hWt)
    have hbudget : B * W + (tail s R x (fun z => u z.2) 0).toReal + R ^ (2 * s) *
        (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal ≤ G * W := calc
      _ ≤ B * W + T * R ^ (-(d : ℝ)) * W + R ^ (2 * s) * W :=
        add_le_add (add_le_add le_rfl htailW)
          (mul_le_mul_of_nonneg_left hFL (Real.rpow_nonneg hR.le _))
      _ = _ := by dsimp only [G]; ring
    have hyR : y ∈ ball x (ρ * R) := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact hclose
    have h := (hHolder K₀ hK htrans x R hR u f hu hfR hweakR (B * W)
      (mul_nonneg hB.le hW) hheightR).2 x (mem_ball_self (mul_pos hρ hR)) y hyR
    rw [div_eq_mul_inv, Real.mul_rpow hdist0 (inv_nonneg.mpr hR.le)] at h
    calc
      _ ≤ H * (G * W) * (‖x - y‖ ^ α * (R⁻¹) ^ α) := h.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hH.le) (by positivity))
      _ = Cnear * W * ‖x - y‖ ^ α := by dsimp only [Cnear]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hW) hdistPow
  · have hx34 := (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)) hx
    have hy34 := (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)) hy
    have hlarge : (ρ * R) ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow (mul_nonneg hρ.le hR.le) (le_of_not_gt hclose) hα.le
    have hcancel : Cfar * (ρ * R) ^ α = 2 * B := div_mul_cancel₀ _ hgap.ne'
    calc
      |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
      _ ≤ (2 * B) * W := by linarith only [hheight x hx34, hheight y hy34]
      _ = (Cfar * (ρ * R) ^ α) * W := by rw [hcancel]
      _ = Cfar * W * (ρ * R) ^ α := by ring
      _ ≤ Cfar * W * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hlarge (mul_nonneg hCfar.le hW)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hW) hdistPow

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
