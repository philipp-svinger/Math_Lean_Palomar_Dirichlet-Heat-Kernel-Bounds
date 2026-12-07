/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryProjectionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual distance comparison near the origin and bounded exterior
barrier give the profile budgets for every physical projection radius. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set

/-- A single small interior mass set supplies the lower bound on all
larger physical balls. The upper bound there uses the original global
barrier bound. Constants precede the barrier and the radius. -/
theorem parabolic_projection_profile_budgets_exists
    {d : ℕ} (hd : 0 < d) {s α p P₀ : ℝ} (hs : 0 < s) (hp : 0 < p) (hP₀ : 0 < P₀)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ P m a : ℝ, 0 < P ∧ 0 < m ∧ 0 < a ∧
      ∀ ψ : Space d → ℝ,
      (∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ 1) →
      (∀ x ∈ ball (0 : Space d) 1, x ∉ Ω → ψ x = 0) →
      (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 2),
        p * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ P₀ * boundaryDistance Ω x ^ s) →
      ∀ r : ℝ, 0 < r → r < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)), |ψ x| ≤ P * r ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
          a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x := by
  obtain ⟨r₀, hr₀, hr₀₂, θ, a₀, hθ, ha₀, hGeo⟩ := boundary_projection_mass_exists hd hΩ h₀
  have hr₀₁ : r₀ ≤ 1 := hr₀₂.trans (by norm_num)
  let b := r₀ ^ s
  let A₀ := r₀ ^ (d : ℝ)
  let P := P₀ + b⁻¹
  let m₀ := p * θ ^ s
  let m := m₀ * b
  let a := a₀ * A₀
  have hb : 0 < b := Real.rpow_pos_of_pos hr₀ _
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos hr₀ _
  have hb₁ : b ≤ 1 := Real.rpow_le_one hr₀.le hr₀₁ hs.le
  have hA₀₁ : A₀ ≤ 1 := Real.rpow_le_one hr₀.le hr₀₁ (Nat.cast_nonneg _)
  have hP : 0 < P := add_pos hP₀ (inv_pos.mpr hb)
  have hm₀ : 0 < m₀ := mul_pos hp (Real.rpow_pos_of_pos hθ _)
  have hm : 0 < m := mul_pos hm₀ hb
  have ha : 0 < a := mul_pos ha₀ hA₀
  refine ⟨P, m, a, hP, hm, ha, ?_⟩
  intro ψ hGlobal hZero hCompare
  have hSample (R : ℝ) (hR : 0 < R) (hR₀ : R ≤ r₀) :
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) R ∧
        a₀ * R ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m₀ * R ^ s ≤ ψ x := by
    obtain ⟨A, hA, hSub, hVol, hDepth⟩ := hGeo R hR hR₀
    refine ⟨A, hA, fun _ hx => (hSub hx).2, hVol, ?_⟩
    filter_upwards [ae_restrict_mem hA] with x hx
    have hxInside := hSub hx
    have hDepthPow := Real.rpow_le_rpow (mul_nonneg hθ.le hR.le) (hDepth x hx) hs.le
    rw [Real.mul_rpow hθ.le hR.le] at hDepthPow
    calc
      _ = p * (θ ^ s * R ^ s) := mul_assoc _ _ _
      _ ≤ p * boundaryDistance Ω x ^ s := mul_le_mul_of_nonneg_left hDepthPow hp.le
      _ ≤ ψ x := (hCompare x ⟨hxInside.1, ball_subset_ball (hR₀.trans hr₀₂) hxInside.2⟩).1
  intro r hr hR
  by_cases hrSmall : r ≤ r₀
  · obtain ⟨A, hA, hSub, hVol, hLow⟩ := hSample r hr hrSmall
    have haLe : a ≤ a₀ := mul_le_of_le_one_right ha₀.le hA₀₁
    have hmLe : m ≤ m₀ := mul_le_of_le_one_right hm₀.le hb₁
    have hPLe : P₀ ≤ P := le_add_of_nonneg_right (inv_nonneg.mpr hb.le)
    refine ⟨?_, A, hA, hSub,
      (mul_le_mul_of_nonneg_right haLe (Real.rpow_nonneg hr.le _)).trans hVol, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) r))]
        with x hx
      by_cases hxΩ : x ∈ Ω
      · obtain ⟨hLowx, hUpx⟩ := hCompare x ⟨hxΩ, ball_subset_ball (hrSmall.trans hr₀₂) hx⟩
        have hD : 0 ≤ boundaryDistance Ω x := boundaryDistance_nonneg Ω x
        have hNonneg : 0 ≤ ψ x := (mul_nonneg hp.le (Real.rpow_nonneg hD _)).trans hLowx
        rw [abs_of_nonneg hNonneg]
        exact hUpx.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD
          (boundaryDistance_near_boundary h₀ hr hx).le hs.le) hP₀.le).trans
            (mul_le_mul_of_nonneg_right hPLe (Real.rpow_nonneg hr.le _)))
      · rw [hZero x (ball_subset_ball hR.le hx) hxΩ, abs_zero]
        exact mul_nonneg hP.le (Real.rpow_nonneg hr.le _)
    · exact hLow.mono fun _ hx => (mul_le_mul_of_nonneg_right hmLe
        (Real.rpow_nonneg hr.le _)).trans hx
  · have hle : r₀ ≤ r := le_of_not_ge hrSmall
    obtain ⟨A, hA, hSub, hVol, hLow⟩ := hSample r₀ hr₀ le_rfl
    have hVol' : a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A :=
      (mul_le_of_le_one_right ha.le (Real.rpow_le_one hr.le hR.le (Nat.cast_nonneg _))).trans hVol
    refine ⟨?_, A, hA, hSub.trans (ball_subset_ball hle), hVol', ?_⟩
    · have hLower : 1 ≤ P * r ^ s := by
        have hbr : b ≤ r ^ s := Real.rpow_le_rpow hr₀.le hle hs.le
        calc
          _ = b⁻¹ * b := (inv_mul_cancel₀ hb.ne').symm
          _ ≤ b⁻¹ * r ^ s := mul_le_mul_of_nonneg_left hbr (inv_nonneg.mpr hb.le)
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP₀.le)
            (Real.rpow_nonneg hr.le _)
      exact (ae_restrict_of_ae hGlobal).mono fun _ hx => hx.trans hLower
    · exact hLow.mono fun _ hx => (mul_le_of_le_one_right hm.le
        (Real.rpow_le_one hr.le hR.le hs.le)).trans hx

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
