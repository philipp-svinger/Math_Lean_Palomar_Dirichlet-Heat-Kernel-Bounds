/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionCoefficientClosure
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicDilatedResidualHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionResidualScore
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryProjectionMass

import Mathlib.Topology.Order.Lattice

/-! Passing the fixed coefficient to the original closed-top
representative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Cylinder bounds for the same continuous function yield its exact
pointwise parabolic power bound, including the terminal face. -/
theorem parabolic_closed_top_pointwise_power_of_ae_cylinders
    {d : ℕ} {s γ R M : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : ContinuousOn u (Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R))
    (h : ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ᵐ z ∂(volume.restrict (Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r)),
      |u z| ≤ M * r ^ γ) :
    ∀ z ∈ Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R,
      |u z| ≤ M * (max ‖z.2‖ (|z.1| ^ (2 * s)⁻¹)) ^ γ := by
  let Q (r : ℝ) := Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  have hs₂ : 0 < 2 * s := by positivity
  have hInside (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      ∀ z ∈ Q r, |u z| ≤ M * r ^ γ := by
    let f (z : SpaceTime d) := |u z|
    let g (z : SpaceTime d) := min (f z) (M * r ^ γ)
    have hSub : Q r ⊆ Q R := prod_mono
      (Ioc_subset_Ioc_left (neg_le_neg (Real.rpow_le_rpow hr.le hrR hs₂.le)))
      (ball_subset_ball hrR)
    have hf : ContinuousOn f (Q r) := (hu.mono hSub).abs
    have hg : ContinuousOn g (Q r) := hf.inf continuousOn_const
    have hAE : f =ᵐ[volume.restrict (Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r)] g := by
      filter_upwards [h r hr hrR] with z hz
      exact (min_eq_left hz).symm
    have hEq := eqOn_closed_top_cap_of_ae_eq_on_open
      (neg_lt_zero.mpr (Real.rpow_pos_of_pos hr _)) isOpen_ball hf hg hAE
    intro z hz
    exact (hEq hz).trans_le (min_le_right _ _)
  intro z hz
  let b := max ‖z.2‖ (|z.1| ^ (2 * s)⁻¹)
  have hb : 0 ≤ b := (norm_nonneg _).trans (le_max_left _ _)
  have htAbs : |z.1| < R ^ (2 * s) := by
    rw [abs_of_nonpos hz.1.2]
    have hLower := hz.1.1
    linarith only [hLower]
  have hbR : b < R := by
    apply max_lt (mem_ball_zero_iff.mp hz.2)
    have h' := Real.rpow_lt_rpow (abs_nonneg _) htAbs (inv_pos.mpr hs₂)
    rwa [Real.rpow_rpow_inv hR.le hs₂.ne'] at h'
  let r (n : ℕ) := b + (R - b) * (1 / ((n : ℝ) + 1))
  have hrB (n : ℕ) : b < r n := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hbR) (by positivity))
  have hr (n : ℕ) : 0 < r n := hb.trans_lt (hrB n)
  have hrR (n : ℕ) : r n ≤ R := by
    have hOne : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hMul := mul_le_of_le_one_right (sub_nonneg.mpr hbR.le) hOne
    dsimp only [r]
    linarith only [hMul]
  have hRcap (n : ℕ) : z ∈ Q (r n) := by
    have hx : ‖z.2‖ < r n := (le_max_left _ _).trans_lt (hrB n)
    have ht : |z.1| ^ (2 * s)⁻¹ < r n := (le_max_right _ _).trans_lt (hrB n)
    have hClock := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) _) ht hs₂
    rw [Real.rpow_inv_rpow (abs_nonneg _) hs₂.ne', abs_of_nonpos hz.1.2] at hClock
    exact ⟨⟨by linarith only [hClock], hz.1.2⟩, mem_ball_zero_iff.mpr hx⟩
  have hrLim : Tendsto r atTop (𝓝 b) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R - b)).const_add b
  have hRate : Tendsto (fun n => M * r n ^ γ) atTop (𝓝 (M * b ^ γ)) :=
    ((Real.continuous_rpow_const hγ.le).continuousAt.tendsto.comp hrLim).const_mul M
  exact ge_of_tendsto hRate (Eventually.of_forall fun n => hInside (r n) (hr n) (hrR n) z (hRcap n))

/-- The literal projection coefficient converges uniformly from structural
projection bounds. The estimate holds through the original terminal face. -/
theorem parabolic_closed_top_expansion_of_projection_mass_exists
    {d : ℕ} (hd : 0 < d) {s ε δ P m b : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hP : 0 < P) (hm : 0 < m) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : Space d → ℝ), Continuous ψ →
      MemLp ψ 2 (volume.restrict (ball (0 : Space d) δ)) →
      (∀ r : ℝ, 0 < r → r ≤ δ →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
          |ψ x| ≤ P * r ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
          b * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x) →
      ∀ (u : SpaceTime d → ℝ), ContinuousOn u (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      (∀ᵐ z ∂(volume.restrict (cylinder s univ 1)), |u z| ≤ N) →
      (∀ r : ℝ, 0 < r → r < 1 → ∀ᵐ z ∂(volume.restrict (cylinder s univ r)),
        |parabolicProjectionResidual s r u ψ z| ≤ M * r ^ (s + ε)) →
      ∃ q₀ : ℝ, |q₀| ≤ C * (N + M) ∧
        ∀ z ∈ Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ,
          |u z - q₀ * ψ z.2| ≤ C * M * (‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s))) := by
  have hδlt : δ < 1 := hδ₁.trans_lt (by norm_num)
  obtain ⟨C, hC, hClose⟩ :=
    parabolic_fixed_projection_coefficient_exists hd hs hε hδ hδlt.le hP hm hb
  refine ⟨C, hC, ?_⟩
  intro ψ hψ hΨlp hGeom u hu N M hN hM hU hResidual
  let D := ball (0 : Space d) δ
  let Q (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  let S := Ioc (-(δ ^ (2 * s))) 0 ×ˢ D
  have hSub : Q δ ⊆ cylinder s univ 1 := by
    simp only [Q, cylinder, Real.one_rpow, univ_inter]
    exact prod_mono (Ioo_subset_Ioo_left (neg_le_neg
      (Real.rpow_le_one hδ.le hδlt.le (by positivity)))) (ball_subset_ball hδlt.le)
  have hU₀ := ae_restrict_of_ae_restrict_of_subset hSub hU
  have hQ : IsOpen (Q δ) := isOpen_Ioo.prod isOpen_ball
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Q δ)) := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-(δ ^ (2 * s))) 0 ×ˢ D))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hQS : Q δ ⊆ S := prod_mono_left Ioo_subset_Ioc_self
  have hUlp : MemLp u 2 (volume.restrict (Q δ)) :=
    MemLp.of_bound ((hu.mono hQS).aestronglyMeasurable
      hQ.measurableSet) N (by simpa only [Real.norm_eq_abs] using hU₀)
  obtain ⟨q₀, hq, _, _, hFine⟩ := hClose u ψ hUlp hΨlp
    (fun r hr hrr => (hGeom r hr hrr).2) (fun r hr hrr => (hGeom r hr hrr).1)
    N M hN hM hU₀ (fun r hr hrr => by
      simpa only [cylinder, univ_inter, parabolicProjectionResidual, parabolicProjectionCoefficient]
        using hResidual r hr (hrr.trans_lt hδlt))
  let v (z : SpaceTime d) := u z - q₀ * ψ z.2
  have hv : ContinuousOn v S := hu.sub
    (continuous_const.mul (hψ.comp continuous_snd)).continuousOn
  have hPt := parabolic_closed_top_pointwise_power_of_ae_cylinders hs (add_pos hs hε) hδ v hv hFine
  refine ⟨q₀, hq, ?_⟩
  intro z hz
  have hBound : (max ‖z.2‖ (|z.1| ^ (2 * s)⁻¹)) ^ (s + ε) ≤
      ‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s)) := by
    have ht : (|z.1| ^ (2 * s)⁻¹) ^ (s + ε) = |z.1| ^ ((s + ε) / (2 * s)) := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rcases le_total ‖z.2‖ (|z.1| ^ (2 * s)⁻¹) with h | h
    · rw [max_eq_right h, ht]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  exact (hPt z hz).trans (mul_le_mul_of_nonneg_left hBound (mul_nonneg hC.le hM))

/-- The checked least squares coefficient limit on the small closed-top
cap of the actual weak solution. Its radius precedes the bounded data. -/
theorem parabolic_closed_top_expansion_of_uniform_residual_exists
    {d : ℕ} (hd : 0 < d) {s ε α c P δ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hc : 0 < c) (hP : 0 < P)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ δ ∧ r₀ ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (ψ : Space d → ℝ), Continuous ψ →
      (∀ x ∈ ball (0 : Space d) 1, |ψ x| ≤ P) →
      (∀ x ∈ ball (0 : Space d) 1, x ∉ Ω → ψ x = 0) →
      (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 2),
        c * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ P * boundaryDistance Ω x ^ s) →
      ∀ (u : SpaceTime d → ℝ), ContinuousOn u (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      (∀ᵐ z ∂(volume.restrict (cylinder s univ 1)), |u z| ≤ N) →
      (∀ r : ℝ, 0 < r → r < 1 → ∀ᵐ z ∂(volume.restrict (cylinder s univ r)),
        |parabolicProjectionResidual s r u ψ z| ≤ M * r ^ (s + ε)) →
      ∃ q₀ : ℝ, |q₀| ≤ C * (N + M) ∧
        ∀ z ∈ Ioc (-(r₀ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r₀,
          |u z - q₀ * ψ z.2| ≤ C * M * (‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s))) := by
  obtain ⟨R, hR, hR₂, θ, a, hθ, ha, hMass⟩ := boundary_projection_mass_exists hd hΩ h₀
  let r₀ := min R δ
  have hr₀ : 0 < r₀ := lt_min hR hδ
  have hrδ : r₀ ≤ δ := min_le_right _ _
  have hrR : r₀ ≤ R := min_le_left _ _
  have hr₀₂ : r₀ ≤ 1 / 2 := hrδ.trans hδ₁
  have hr₀₁ : r₀ < 1 := hr₀₂.trans_lt (by norm_num)
  let m := c * θ ^ s
  have hm : 0 < m := mul_pos hc (Real.rpow_pos_of_pos hθ _)
  obtain ⟨C, hC, hClose⟩ :=
    parabolic_closed_top_expansion_of_projection_mass_exists hd hs hε hr₀ hr₀₂ hP hm ha
  refine ⟨r₀, C, hr₀, hrδ, hr₀₂, hC, ?_⟩
  intro ψ hψ hψOrig hψZero hCompare u hu N M hN hM hU hResidual
  let D := ball (0 : Space d) r₀
  have hS :
      Ioc (-(r₀ ^ (2 * s))) 0 ×ˢ D ⊆ Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ :=
    prod_mono (Ioc_subset_Ioc_left (neg_le_neg
      (Real.rpow_le_rpow hr₀.le hrδ (by positivity)))) (ball_subset_ball hrδ)
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hΨlp : MemLp ψ 2 (volume.restrict D) := by
    apply MemLp.of_bound hψ.aestronglyMeasurable.restrict P
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D)] with x hx
    simpa only [Real.norm_eq_abs] using hψOrig x (ball_subset_ball hr₀₁.le hx)
  have hMassLower (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
        a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x := by
    obtain ⟨A, hA, hAΩ, hVol, hDepth⟩ := hMass r hr (hrr.trans hrR)
    refine ⟨A, hA, fun x hx => (hAΩ hx).2, hVol, ?_⟩
    filter_upwards [ae_restrict_mem hA] with x hx
    obtain ⟨hxΩ, hxr⟩ := hAΩ hx
    have hDepthPow := Real.rpow_le_rpow (mul_nonneg hθ.le hr.le) (hDepth x hx) hs.le
    rw [Real.mul_rpow hθ.le hr.le] at hDepthPow
    calc
      m * r ^ s = c * (θ ^ s * r ^ s) := mul_assoc _ _ _
      _ ≤ c * boundaryDistance Ω x ^ s := mul_le_mul_of_nonneg_left hDepthPow hc.le
      _ ≤ ψ x := (hCompare x ⟨hxΩ, ball_subset_ball (hrr.trans hr₀₂) hxr⟩).1
  have hProfileUpper (r : ℝ) (hr : 0 < r) (hrr : r ≤ r₀) :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)), |ψ x| ≤ P * r ^ s := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) r))]
      with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨hLow, hUp⟩ := hCompare x ⟨hxΩ, ball_subset_ball (hrr.trans hr₀₂) hx⟩
      have hψx : 0 ≤ ψ x := (mul_nonneg hc.le
        (Real.rpow_nonneg (boundaryDistance_nonneg Ω x) _)).trans hLow
      rw [abs_of_nonneg hψx]
      exact hUp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (boundaryDistance_nonneg Ω x) (boundaryDistance_near_boundary h₀ hr hx).le hs.le) hP.le)
    · rw [hψZero x (ball_subset_ball (hrr.trans hr₀₁.le) hx) hxΩ, abs_zero]
      exact mul_nonneg hP.le (Real.rpow_nonneg hr.le _)
  exact hClose ψ hψ hΨlp (fun r hr hrr => ⟨hProfileUpper r hr hrr, hMassLower r hr hrr⟩)
    u (hu.mono hS) N M hN hM hU hResidual

/-- Extend a local remainder estimate to the ambient unit cylinder, preserving
the representative on the smaller closed-top cap. -/
theorem extend_closed_top_boundary_expansion_of_unit_bound {d : ℕ} {s γ r L H : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ)
    (hψ : ∀ x ∈ ball (0 : Space d) 1, |ψ x| ≤ H) (hq : |q| ≤ L)
    (hu : ContinuousOn u (Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r))
    (hAu : ∀ᵐ z ∂(volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)), |u z| ≤ 1)
    (hRem : ∀ z ∈ Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r,
      |u z - q * ψ z.2| ≤ L * (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s)))) :
    ∃ U : SpaceTime d → ℝ,
      u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)] U ∧
      EqOn U u (Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r) ∧
      ∀ z ∈ cylinder s univ 1,
        |U z - q * ψ z.2| ≤ (L + (1 + L * H) / r ^ γ) *
          (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))) := by
  let J := Ioo (-1 : ℝ) 0
  let S := Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  let Q := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  let U := fun z => max (-1 : ℝ) (min 1 (u z))
  have hUCont : ContinuousOn U S := continuousOn_const.sup (continuousOn_const.inf hu)
  have hUAE : u =ᵐ[volume.restrict (J ×ˢ univ)] U := by
    filter_upwards [hAu] with z hz
    obtain ⟨hLeft, hRight⟩ := abs_le.mp hz
    exact (show U z = u z by dsimp only [U]; rw [min_eq_right hRight, max_eq_right hLeft]).symm
  have hSub : Q ⊆ J ×ˢ (univ : Set (Space d)) := by
    exact prod_mono (Ioo_subset_Ioo_left
      (neg_le_neg (Real.rpow_le_one hr.le hr₁ (by positivity)))) (subset_univ _)
  have hEq : EqOn U u S := (eqOn_closed_top_cap_of_ae_eq_on_open
    (neg_lt_zero.mpr (Real.rpow_pos_of_pos hr _)) isOpen_ball hu hUCont
    (ae_restrict_of_ae_restrict_of_subset hSub hUAE)).symm
  refine ⟨U, hUAE, hEq, ?_⟩
  intro z hz
  let P := ‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hRγ : 0 < r ^ γ := Real.rpow_pos_of_pos hr _
  have hOut : 0 ≤ (1 + L * H) / r ^ γ := div_nonneg (by positivity) hRγ.le
  by_cases hS : z ∈ S
  · rw [hEq hS]
    exact (hRem z hS).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hOut) hP)
  have hU : |U z| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hTime : z.1 ≤ 0 := hz.1.2.le
  have hLower : r ^ γ ≤ P := by
    by_cases hx : ‖z.2‖ < r
    · have ht : z.1 ≤ -(r ^ (2 * s)) :=
        le_of_not_gt fun h => hS ⟨⟨h, hTime⟩, mem_ball_zero_iff.mpr hx⟩
      have hAbs : r ^ (2 * s) ≤ |z.1| := by
        rw [abs_of_nonpos hTime]
        linarith only [ht]
      have hTimePow := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hAbs
        (div_nonneg hγ.le (by positivity : 0 ≤ 2 * s))
      rw [← Real.rpow_mul hr.le, mul_div_cancel₀ γ (by positivity : (2 * s : ℝ) ≠ 0)]
        at hTimePow
      exact hTimePow.trans (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
    · exact (Real.rpow_le_rpow hr.le (le_of_not_gt hx) hγ.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  calc
    |U z - q * ψ z.2| ≤ |U z| + |q * ψ z.2| := abs_sub _ _
    _ ≤ 1 + L * H := by
      rw [abs_mul]
      have hzB : z.2 ∈ ball (0 : Space d) 1 := hz.2.2
      have hProduct := mul_le_mul hq (hψ z.2 hzB) (abs_nonneg _) hL
      exact add_le_add hU hProduct
    _ = ((1 + L * H) / r ^ γ) * r ^ γ :=
      (div_mul_cancel₀ _ hRγ.ne').symm
    _ ≤ (L + (1 + L * H) / r ^ γ) * P :=
      mul_le_mul (le_add_of_nonneg_left hL) hLower hRγ.le (add_nonneg hL hOut)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
