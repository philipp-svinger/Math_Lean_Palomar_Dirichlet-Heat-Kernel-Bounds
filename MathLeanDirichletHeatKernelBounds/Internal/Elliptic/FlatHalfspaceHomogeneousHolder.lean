/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceBoundaryPower
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryForcedBoundaryDistanceHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FlatHalfspaceDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! Sharp stationary Hölder control across the flat boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The sharp pointwise power and the interior estimate give the joint
`C^s` pair estimate for a homogeneous half-ball energy profile, including
pairs on opposite sides of the plane. -/
theorem flat_halfspace_homogeneous_holder_exists {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x : Space d | 0 < inner ℝ x ν}
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) 1 \ H, u x = 0) →
        (∀ p : HsZero d s (H ∩ ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ x ∈ ball (0 : Space d) (3 / 40), ∀ y ∈ ball (0 : Space d) (3 / 40),
        |u x - u y| ≤ C * (weightedTailNorm s u).toReal * ‖x - y‖ ^ s := by
  refine Exists.elim (natural_stationary_forced_flat_halfspace_boundary_power_exists
    hd hs hs₁ hlower hupper) ?_
  intro P hPData
  have hP := hPData.1
  have hPower := hPData.2
  refine Exists.elim (stationary_forced_boundary_holder_of_distance_power_exists
    hd hs hs₁ hlower hupper s hs (lt_min (by linarith) hs₁)) ?_
  intro G hGData
  have hG := hGData.1
  have hGlue := hGData.2
  let R : ℝ := 1 / 8
  have hR : 0 < R := by norm_num [R]
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let W := (R ^ d)⁻¹ * (1 + R) ^ ((d : ℝ) + 2 * s)
  have hW : 0 < W := by positivity
  refine ⟨G * (P * R ^ s + W) * (R⁻¹) ^ s, by positivity, ?_⟩
  intro K₀ hK htrans ν hν H u hu huLocal huTail huZero huForm x hx y hy
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH₀ : (0 : Space d) ∈ Hᶜ := by simp [H]
  have hShr : ball (0 : Space d) R ⊆ ball 0 1 := ball_subset_ball (by norm_num [R])
  have hEqR := energyForm_harmonic_on_subdomain (inter_subset_inter_right H hShr) huForm
  have hPull := natural_stationary_halfspace_dilation_data hd hs hlower hupper K₀ hK htrans
    ν R hR u hu huLocal huTail (fun z hz => huZero z ⟨hShr hz.1, hz.2⟩) hEqR
  rcases hPull with ⟨hKᵣ, hKᵣtr, hv, hvLoc, hvTail, hvZero, hvEq⟩
  let Kᵣ : Space d → Space d → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • a) (R • b)
  let v : Space d → ℝ := fun a => u (R • a)
  let N := (weightedTailNorm s u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hVp : ∀ z ∈ ball (0 : Space d) (3 / 4),
      |v z| ≤ (P * R ^ s * N) * boundaryDistance H z ^ s := by
    intro z hz
    by_cases hzH : z ∈ H
    · have hzPos : 0 < inner ℝ z ν := hzH
      have hRz : R • z ∈ ball (0 : Space d) (1 / 8) := by
        have hzn : ‖z‖ < 3 / 4 := by simpa only [mem_ball, dist_zero_right] using hz
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        dsimp only [R]
        linarith
      have hRzH : R • z ∈ H := by
        change 0 < inner ℝ (R • z) ν
        rw [real_inner_smul_left]
        exact mul_pos hR hzPos
      have hSourceZero (p : HsZero d s (H ∩ ball (0 : Space d) 1)) :
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
            ∫ a in H ∩ ball (0 : Space d) 1, (0 : ℝ) * (Hs.toL2 s (p : Hs d s)) a := by
        simpa only [zero_mul, integral_zero] using huForm p
      have hp := hPower K₀ hK htrans ν hν u hu huLocal huTail huZero 0 MemLp.zero hSourceZero
        (R • z) hRz hRzH
      simp only [eLpNorm_zero, ENNReal.toReal_zero, add_zero, real_inner_smul_left] at hp
      have hdist : boundaryDistance H z = max (inner ℝ z ν) 0 :=
        boundaryDistance_open_halfspace ν hν z
      rw [hdist, max_eq_left hzPos.le]
      exact hp.trans_eq (by rw [Real.mul_rpow hR.le hzPos.le]; dsimp only [N]; ring)
    · have hz₀ : v z = 0 := hvZero z
        ⟨ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1) hz, hzH⟩
      rw [hz₀, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (boundaryDistance_nonneg H z) _)
  have hVbudget : (weightedTailNorm s v).toReal ≤ W * N := by
    have h := weightedTailNorm_spatialAffine_le hd s hs u hu.measurable 0 R hR O
    have hS (a : Space d) : spatialAffine (0 : Space d) R hR O a = R • a := by
      change (0 : Space d) + R • a = R • a
      exact zero_add _
    simp only [hS, norm_zero, add_zero] at h
    have hFin : ENNReal.ofReal ((R ^ d)⁻¹) * ENNReal.ofReal ((1 + R) ^ ((d : ℝ) + 2 * s)) *
        weightedTailNorm s u ≠ ⊤ :=
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        huTail).ne
    have hr := ENNReal.toReal_mono hFin h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hr
    exact hr
  let D := ball (0 : Space d) 1 ∩ H
  have hD : IsOpen D := isOpen_ball.inter hH
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
  have hForm₀ (p : HsZero d s D) : energyForm (fun _ : ℝ => Kᵣ) 0 v (Hs.toL2 s (p : Hs d s)) =
      ∫ a in D, (0 : ℝ) * (Hs.toL2 s (p : Hs d s)) a := by
    simp only [zero_mul, integral_zero]
    have hsub : D ⊆ H ∩ ball 0 1 := fun _ h => ⟨h.2, h.1⟩
    exact energyForm_harmonic_on_subdomain hsub hvEq p
  have hWeak := natural_stationary_isWeakSolution_of_energyForm_eq_source
    hd hs hs₁ hlower hupper Kᵣ hKᵣ v hv hvLoc hvTail D hD hDb 0 MemLp.zero hForm₀
  have hLift (z : Space d) (hz : z ∈ ball (0 : Space d) (3 / 40)) :
      R⁻¹ • z ∈ ball (0 : Space d) (3 / 5) := by
    have hzn : ‖z‖ < 3 / 40 := by simpa only [mem_ball, dist_zero_right] using hz
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    dsimp only [R]
    norm_num at ⊢
    linarith
  have hp := hGlue Kᵣ hKᵣ hKᵣtr H hH hH₀ v 0 hv MemLp.zero hWeak
    (P * R ^ s * N) (by positivity) hVp (R⁻¹ • x) (hLift x hx) (R⁻¹ • y) (hLift y hy)
  have hVal (z : Space d) : v (R⁻¹ • z) = u z := by
    change u (R • (R⁻¹ • z)) = u z
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  simp only [hVal, eLpNorm_zero, ENNReal.toReal_zero, add_zero] at hp
  have hNorm : ‖R⁻¹ • x - R⁻¹ • y‖ ^ s = (R⁻¹) ^ s * ‖x - y‖ ^ s := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _)]
  rw [hNorm] at hp
  calc
    _ ≤ G * (P * R ^ s * N + (weightedTailNorm s v).toReal) * ((R⁻¹) ^ s * ‖x - y‖ ^ s) := hp
    _ ≤ G * (P * R ^ s * N + W * N) * ((R⁻¹) ^ s * ‖x - y‖ ^ s) := by gcongr
    _ = _ := by dsimp only [N]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
