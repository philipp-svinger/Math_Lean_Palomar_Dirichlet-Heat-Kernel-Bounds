/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionCoefficientLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryProjectionMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicExpansionPointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passage to the limit in the coefficients of a parabolic expansion for translation-invariant
kernels. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- A uniform error bound for the literal projections implies the
fixed-coefficient expansion. The interior mass and the lower and upper
projection profile budgets follow from the public domain and the
barrier's distance comparison. -/
theorem parabolic_expansion_of_uniform_projection_residual_exists
    {d : ℕ} (hd : 0 < d) {s ε α p P : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (_hεs : ε < s) (hp : 0 < p) (hP : 0 < P)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < C ∧
      let Q (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
      ∀ (ψ : Space d → ℝ), Continuous ψ →
      (∀ x ∈ ball (0 : Space d) 1, |ψ x| ≤ P) →
      (∀ x ∈ ball (0 : Space d) 1, x ∉ Ω → ψ x = 0) →
      (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 2),
        p * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ P * boundaryDistance Ω x ^ s) →
      ∀ (u : SpaceTime d → ℝ), ContinuousOn u (Q 1) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q 1)), |u z| ≤ N) →
      let q (r : ℝ) :=
        (∫ t in Ioo (-(r ^ (2 * s))) 0, ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
          (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r)),
          |u z - q r * ψ z.2| ≤ M * r ^ (s + ε)) →
      ∃ q₀ : ℝ, |q₀| ≤ C * (N + M) ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ → |q r - q₀| ≤ C * M * r ^ ε) ∧
        ∀ z ∈ Q 1, |u z - q₀ * ψ z.2| ≤ C * (N + M) *
          (‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s))) := by
  obtain ⟨r₀, hr₀, hr₀₂, θ, a, hθ, ha, hMass⟩ := boundary_projection_mass_exists hd hΩ h₀
  have hr₀₁ : r₀ ≤ 1 := hr₀₂.trans (by norm_num)
  let m := p * θ ^ s
  have hm : 0 < m := mul_pos hp (Real.rpow_pos_of_pos hθ _)
  obtain ⟨C₀, hC₀, hClose⟩ :=
    parabolic_fixed_projection_coefficient_exists hd hs hε hr₀ hr₀₁ hP hm ha
  obtain ⟨D, hD, hPoint⟩ := parabolic_pointwise_power_of_cylinder_bounds_exists (d := d)
    hs (γ := s + ε) (add_pos hs hε) hr₀ hr₀₁
  let C := C₀ + D * ((1 + C₀ * P) + C₀)
  have hOuter : 0 < D * ((1 + C₀ * P) + C₀) := by positivity
  have hC₀C : C₀ ≤ C := le_add_of_nonneg_right hOuter.le
  refine ⟨r₀, C, hr₀, hr₀₂, add_pos hC₀ hOuter, ?_⟩
  intro Q ψ hψ hψOrig hψZero hψCompare u hu N M hN hM hU q hResidual
  let B := ball (0 : Space d) r₀
  have hB : B ⊆ ball (0 : Space d) 1 := ball_subset_ball hr₀₁
  have hT : r₀ ^ (2 * s) ≤ (1 : ℝ) ^ (2 * s) := Real.rpow_le_rpow hr₀.le hr₀₁
    (mul_nonneg (by norm_num) hs.le)
  have hSub : Q r₀ ⊆ Q 1 := prod_mono (Ioo_subset_Ioo_left (neg_le_neg hT)) hB
  have hU₀ := ae_restrict_of_ae_restrict_of_subset hSub hU
  have hQ₀ : IsOpen (Q r₀) := isOpen_Ioo.prod isOpen_ball
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Q r₀)) := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-(r₀ ^ (2 * s))) 0 ×ˢ B))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have huLp : MemLp u 2 (volume.restrict (Q r₀)) :=
    MemLp.of_bound ((hu.mono hSub).aestronglyMeasurable hQ₀.measurableSet) N
      (by simpa only [Real.norm_eq_abs] using hU₀)
  have hψLp : MemLp ψ 2 (volume.restrict B) := by
    apply MemLp.of_bound hψ.aestronglyMeasurable.restrict P
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet B)] with x hx
    simpa only [Real.norm_eq_abs] using hψOrig x (hB hx)
  have hMassLower (r : ℝ) (hr : 0 < r) (hrle : r ≤ r₀) :
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
        a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x := by
    obtain ⟨A, hA, hAΩ, hVol, hDepth⟩ := hMass r hr hrle
    refine ⟨A, hA, fun x hx => (hAΩ hx).2, hVol, ?_⟩
    filter_upwards [ae_restrict_mem hA] with x hx
    obtain ⟨hxΩ, hxr⟩ := hAΩ hx
    have hDepthPow := Real.rpow_le_rpow (mul_nonneg hθ.le hr.le) (hDepth x hx) hs.le
    rw [Real.mul_rpow hθ.le hr.le] at hDepthPow
    calc
      m * r ^ s = p * (θ ^ s * r ^ s) := mul_assoc _ _ _
      _ ≤ p * boundaryDistance Ω x ^ s := mul_le_mul_of_nonneg_left hDepthPow hp.le
      _ ≤ ψ x := (hψCompare x ⟨hxΩ, ball_subset_ball (hrle.trans hr₀₂) hxr⟩).1
  have hSmallUpper (r : ℝ) (hr : 0 < r) (hrle : r ≤ r₀) :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball 0 r)), |ψ x| ≤ P * r ^ s := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet :
      MeasurableSet (ball (0 : Space d) r))] with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨hLow, hUp⟩ := hψCompare x ⟨hxΩ, ball_subset_ball (hrle.trans hr₀₂) hx⟩
      have hψx : 0 ≤ ψ x := (mul_nonneg hp.le
        (Real.rpow_nonneg (boundaryDistance_nonneg Ω x) _)).trans hLow
      rw [abs_of_nonneg hψx]
      exact hUp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (boundaryDistance_nonneg Ω x) (boundaryDistance_near_boundary h₀ hr hx).le hs.le) hP.le)
    · rw [hψZero x (ball_subset_ball (hrle.trans hr₀₁) hx) hxΩ, abs_zero]
      exact mul_nonneg hP.le (Real.rpow_nonneg hr.le _)
  obtain ⟨q₀, hq₀, _, hRate, hFine⟩ := hClose u ψ huLp hψLp hMassLower hSmallUpper
    N M hN hM hU₀ hResidual
  have hNM : 0 ≤ N + M := add_nonneg hN hM
  refine ⟨q₀, hq₀.trans (mul_le_mul_of_nonneg_right hC₀C hNM), ?_, ?_⟩
  · intro r hr hrle
    exact (hRate r hr hrle).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀C hM) (Real.rpow_nonneg hr.le _))
  let f : SpaceTime d → ℝ := fun z => u z - q₀ * ψ z.2
  let N' := (1 + C₀ * P) * (N + M)
  let M' := C₀ * M
  have hN' : 0 ≤ N' := by positivity
  have hM' : 0 ≤ M' := mul_nonneg hC₀.le hM
  have hfCont : ContinuousOn f (Q 1) :=
    hu.sub (continuous_const.mul (hψ.comp continuous_snd)).continuousOn
  have hOrig : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q 1)), |f z| ≤ N' := by
    have hQ₁ : IsOpen (Q 1) := isOpen_Ioo.prod isOpen_ball
    filter_upwards [hU, ae_restrict_mem hQ₁.measurableSet] with z hz hQz
    calc
      |f z| ≤ |u z| + |q₀ * ψ z.2| := abs_sub _ _
      _ = |u z| + |q₀| * |ψ z.2| := by rw [abs_mul]
      _ ≤ N + (C₀ * (N + M)) * P := add_le_add hz
        (mul_le_mul hq₀ (hψOrig z.2 hQz.2) (abs_nonneg _) (mul_nonneg hC₀.le hNM))
      _ ≤ (N + M) + (C₀ * (N + M)) * P :=
        add_le_add (le_add_of_nonneg_right hM) le_rfl
      _ = N' := by dsimp only [N']; ring
  have hPowerBound := hPoint f hfCont N' M' hN' hM' hOrig hFine
  have hBudget : N' + M' ≤ ((1 + C₀ * P) + C₀) * (N + M) := by
    calc
      _ ≤ N' + C₀ * (N + M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hC₀.le)
      _ = _ := by dsimp only [N']; ring
  have hFinal : D * (N' + M') ≤ C * (N + M) := by
    calc
      _ ≤ D * (((1 + C₀ * P) + C₀) * (N + M)) := mul_le_mul_of_nonneg_left hBudget hD.le
      _ = (D * ((1 + C₀ * P) + C₀)) * (N + M) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hNM
  exact fun z hz => (hPowerBound z hz).trans (mul_le_mul_of_nonneg_right hFinal (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
