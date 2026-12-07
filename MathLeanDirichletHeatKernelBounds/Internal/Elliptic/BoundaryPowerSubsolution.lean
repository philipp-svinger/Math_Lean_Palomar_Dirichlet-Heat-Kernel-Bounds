/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelLocalSmoothness
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryPowerSubsolutionCost
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryPowerSubsolutionShellMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDepthCorkscrewShells
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceSecondDifference
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The near-order-`2s` regularized-distance barrier for the Hopf argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-- Near the frontier, a power just below `2s` of the actual smooth
regularized distance has a strictly negative positive-sign operator.
A fixed finite collection of interior corkscrew shells provides the
negative part uniformly over the kernel and the exponent. -/
theorem exists_near_order_regularized_boundaryDistance_power_subsolution
    {d : ℕ} (hd : 0 < d) {s lower upper κ ρ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) :
    ∃ γ₀ η : ℝ, 0 < γ₀ ∧ γ₀ < s ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω → Ωᶜ.Nonempty →
        (∀ z ∈ frontier Ω, ∀ R : ℝ, 0 < R → R ≤ ρ →
          ∃ c : Space d, ball c (κ * R) ⊆ Ω ∩ ball z R) →
      ∃ δ : Space d → ℝ, LipschitzWith 2 δ ∧ ContDiffOn ℝ ∞ δ Ω ∧
        (∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y ∧ δ y ≤ 2 * boundaryDistance Ω y) ∧
        ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        ∀ (t γ : ℝ), 0 < γ → γ ≤ γ₀ → ∀ x ∈ Ω, boundaryDistance Ω x < η →
          let W (y : Space d) := δ y ^ (2 * s - γ)
          let G (y : Space d) := symmetricKernelIncrement W x y * (K t x y).toReal
          Integrable G ∧ (∫ y, G y) ≤ -(boundaryDistance Ω x ^ (-γ)) := by
  obtain ⟨C₀, hC₀, hRegularized⟩ :=
    exists_smooth_regularized_boundaryDistance_with_secondDifference d
  obtain ⟨C, hC, hCost⟩ :=
    boundaryPower_operator_upper_add_far_mass_exists hd hs hs₁ hlower hupper hC₀.le
  obtain ⟨m, hm, hMass⟩ :=
    boundaryPower_kernel_mass_on_corkscrew_exists hd hs hlower hupper hκ hκ₁
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (C + 1)) / m)
  have hSpend : C + 1 ≤ (N : ℝ) * (m / 2) := by
    have h := (div_lt_iff₀ hm).mp hN
    linarith only [h]
  let a : ℝ := 16 / κ
  have ha : 1 ≤ a := (le_div_iff₀ hκ).2 (by linarith only [hκ₁])
  have haN : 0 < a ^ N := pow_pos (zero_lt_one.trans_le ha) _
  have hContinuous : Continuous (fun e : ℝ => (a ^ N) ^ (-e)) :=
    (Real.continuous_const_rpow (ne_of_gt haN)).comp continuous_neg
  have hEv : ∀ᶠ e : ℝ in 𝓝 0, 1 / 2 < (a ^ N) ^ (-e) := by
    apply (isOpen_lt continuous_const hContinuous).mem_nhds
    change (1 / 2 : ℝ) < (a ^ N) ^ (-(0 : ℝ))
    norm_num
  obtain ⟨ζ, hζ, hLimit⟩ := Metric.eventually_nhds_iff.mp hEv
  let γ₀ := min (s / 2) (ζ / 2)
  let η := min 1 (ρ / a ^ N)
  have hγ₀ : 0 < γ₀ := lt_min (half_pos hs) (half_pos hζ)
  have hγ₀s : γ₀ < s := (min_le_left _ _).trans_lt (by linarith only [hs])
  have hη : 0 < η := lt_min zero_lt_one (div_pos hρ haN)
  refine ⟨γ₀, η, hγ₀, hγ₀s, hη, min_le_left _ _, ?_⟩
  intro Ω hΩ hBound hExt hCork
  obtain ⟨δ, hLip, hSmooth, hCompare, hQuad⟩ := hRegularized Ω hΩ hExt
  refine ⟨δ, hLip, hSmooth, hCompare, ?_⟩
  intro K hK t γ hγ hγlim x hx hxNear W G
  let r := boundaryDistance Ω x
  let p := 2 * s - γ
  have hr : 0 < r := boundaryDistance_pos hΩ hExt hx
  have hp : 0 < p := by dsimp only [p]; linarith only [hs, hγlim.trans_lt hγ₀s]
  have hp₂ : p ≤ 2 := by dsimp only [p]; linarith only [hs₁, hγ]
  have hpShift : p - 2 * s = -γ := by dsimp only [p]; ring
  have hδ (y : Space d) : 0 ≤ δ y :=
    (mul_nonneg (by norm_num) (boundaryDistance_nonneg Ω y)).trans (hCompare y).1
  have hPositive (y : Space d) (hy : y ∈ Ω) : 0 < δ y :=
    (mul_pos (by norm_num) (boundaryDistance_pos hΩ hExt hy)).trans_le (hCompare y).1
  have hWcont : Continuous W := (Real.continuous_rpow_const hp.le).comp hLip.continuous
  have hW₂ : ContDiffOn ℝ 2 W Ω :=
    (hSmooth.rpow_const_of_ne (fun y hy => (hPositive y hy).ne')).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨z, hz⟩ := hExt
  have hExt : Ωᶜ.Nonempty := ⟨z, hz⟩
  obtain ⟨M, hM, hBall⟩ := hBound.subset_ball_lt 0 z
  have hWBound (y : Space d) : |W y| ≤ (2 * M) ^ p := by
    by_cases hy : y ∈ Ω
    · have hDy := boundaryDistance_le_add_dist Ω y z
      rw [boundaryDistance_zero_of_compl hz, zero_add] at hDy
      have hD : δ y ≤ 2 * M := (hCompare y).2.trans
        (mul_le_mul_of_nonneg_left (hDy.trans (mem_ball.mp (hBall hy)).le) (by norm_num))
      change |δ y ^ p| ≤ _
      rw [abs_of_nonneg (Real.rpow_nonneg (hδ y) _)]
      exact Real.rpow_le_rpow (hδ y) hD hp.le
    · have hZero : δ y = 0 :=
        le_antisymm (by simpa only [boundaryDistance_zero_of_compl hy, mul_zero] using (hCompare
          y).2)
          (hδ y)
      change |δ y ^ p| ≤ _
      rw [hZero, Real.zero_rpow hp.ne', abs_zero]
      positivity
  have hG : Integrable G := integrable_symmetricKernelIncrement_of_locally_contDiff
    hd hs hs₁ hlower hupper K hK t Ω hΩ W hWcont hW₂ _ hWBound x hx
  have hScale : a ^ N * r ≤ ρ := by
    have hh : r ≤ ρ / a ^ N := hxNear.le.trans (min_le_right _ _)
    rw [mul_comm]
    exact (le_div_iff₀ haN).mp hh
  let R (i : Fin N) := a ^ (i.val + 1) * r
  obtain ⟨centers, hDisjoint, hShells⟩ :=
    exists_disjoint_boundary_depth_corkscrew_shells hΩ hExt hκ hκ₁ hCork hx N hScale
  let E (i : Fin N) := ball (centers i) (κ * R i / 2)
  let F := (ball x (r / 6))ᶜ
  let f (y : Space d) := W y * (K t x y).toReal
  obtain ⟨hFint, hUpper⟩ :=
    hCost Ω hΩ hExt δ hLip hCompare hQuad K hK t p hp.le hp₂ x hx hG ⟨_, hWBound⟩
  have hFint' : IntegrableOn f F := hFint
  have hESub (i : Fin N) : E i ⊆ F := by
    intro y hy
    exact fun h => (not_lt_of_ge (hShells i y hy).2.2.1.le) (mem_ball.mp h)
  have hPower : (1 / 2 : ℝ) ≤ (a ^ N) ^ (-γ) := by
    have hγζ : γ < ζ := (hγlim.trans (min_le_right _ _)).trans_lt (by linarith)
    have hDist : dist γ 0 < ζ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hγ]
    exact (hLimit hDist).le
  have hOneShell (i : Fin N) : (m / 2) * r ^ (-γ) ≤ ∫ y in E i, f y := by
    have hRi : 0 < R i := mul_pos (pow_pos (zero_lt_one.trans_le ha) _) hr
    have hScaleR : R i ≤ a ^ N * r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.succ_le_of_lt i.isLt)) hr.le
    have hPowerR : (1 / 2 : ℝ) * r ^ (-γ) ≤ R i ^ (-γ) := calc
      _ ≤ (a ^ N) ^ (-γ) * r ^ (-γ) :=
        mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hr.le _)
      _ = (a ^ N * r) ^ (-γ) := (Real.mul_rpow haN.le hr.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hRi hScaleR (by linarith only [hγ])
    have hLower := hMass Ω δ (fun y => (hCompare y).1) K hK t p hp.le hp₂
      x (centers i) (R i) hRi (fun y hy =>
        ⟨(hShells i y hy).2.1, (div_pos hr (by norm_num)).trans (hShells i y hy).2.2.1,
          (hShells i y hy).2.2.2.2⟩) (hFint'.mono_set (hESub i))
    rw [hpShift] at hLower
    exact (show (m / 2) * r ^ (-γ) ≤ m * R i ^ (-γ) from calc
      _ = m * ((1 / 2 : ℝ) * r ^ (-γ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPowerR hm.le).trans hLower
  have hSub : (⋃ i, E i) ⊆ F := iUnion_subset hESub
  have hGain : (N : ℝ) * (m / 2) * r ^ (-γ) ≤ ∫ y in F, f y := by
    have hSum : ∑ i : Fin N, ((m / 2) * r ^ (-γ)) ≤ ∑ i : Fin N, ∫ y in E i, f y :=
      Finset.sum_le_sum (fun i _ => hOneShell i)
    have hIntegral := integral_iUnion_fintype (f := f) (fun i => (measurableSet_ball :
      MeasurableSet (E i)))
      hDisjoint (fun i => hFint'.mono_set (hESub i))
    have hLe := setIntegral_mono_set hFint' (Eventually.of_forall (fun y =>
      mul_nonneg (Real.rpow_nonneg (hδ y) _) ENNReal.toReal_nonneg))
      (Eventually.of_forall hSub)
    rw [hIntegral] at hLe
    have h := hSum.trans hLe
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using h
  have hGain' : (C + 1) * r ^ (-γ) ≤ ∫ y in F, f y :=
    (mul_le_mul_of_nonneg_right hSpend (Real.rpow_nonneg hr.le _)).trans hGain
  have hUpper' : (∫ y, G y) + (∫ y in F, f y) ≤ C * r ^ (-γ) := by
    rw [← hpShift]
    exact hUpper
  exact ⟨hG, by linarith only [hUpper', hGain']⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
