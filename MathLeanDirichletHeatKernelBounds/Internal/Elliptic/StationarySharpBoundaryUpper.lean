/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedTangentExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryDistanceAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryForcedHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderDistanceGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Sharp upper boundary height and spatial Hölder gluing for separated data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The normalized stationary expansion gives the sharp upper depth bound
for bounded harmonic profiles with separated exterior values. -/
theorem bounded_stationary_harmonic_distance_height_s_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ u : Space d → ℝ, MemHs s u → Continuous u → (∀ x, |u x| ≤ 1) →
        (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ x ∈ D, |u x| ≤ A * boundaryDistance D x ^ s := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hCompl : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd (isBounded_ball.subset hSmall)
  let ε := α * s / 2
  have hε : 0 < ε := div_pos (mul_pos hα hs) (by norm_num)
  have hεα : ε < α * s := by dsimp only [ε]; linarith only [mul_pos hα hs]
  obtain ⟨R, M, c, P, C, -, -, -, -, hP, hC, hExpansion⟩ :=
    bounded_stationary_harmonic_tangent_expansion_exists hs hs₁ hds hlower hupper hα hαs
      hε hεα D hD hSmall
  refine ⟨C * (P + 1) + (2 : ℝ) ^ s, by positivity, ?_⟩
  intro K hK hTrans u hu hCont hBound hZero hForm x hx
  let δ := boundaryDistance D x
  have hδ : 0 < δ := boundaryDistance_pos hD.1 hCompl hx
  by_cases hNear : δ < 1 / 2
  · obtain ⟨z, hz, hDist⟩ := exists_nearest_frontier hx hCompl
    obtain ⟨chart, b, -, -, -, hbZero, -, hbHolder, -, -, -, q, hq, hError⟩ :=
      hExpansion K hK hTrans u hu hCont hBound hZero hForm z hz
    let B (y : Space d) := b (PiLp.single 2 (0 : Fin 1) (inner ℝ y chart.normal))
    have hDistNorm : ‖x - z‖ = δ := by rw [← dist_eq_norm, ← hDist]
    have hBall : x - z ∈ ball (0 : Space d) (1 / 2) :=
      mem_ball_zero_iff.mpr (hDistNorm.trans_lt hNear)
    have hBZero : B 0 = 0 := hbZero 0 (by simp)
    have hB : |B (x - z)| ≤ P * δ ^ s := by
      have h : |B (x - z) - B 0| ≤ P * ‖x - z - 0‖ ^ s := hbHolder (x - z) 0
      simpa only [hBZero, sub_zero, hDistNorm] using h
    have hRem : |u (z + (x - z)) - q * B (x - z)| ≤ C * ‖x - z‖ ^ (s + ε) :=
      hError (x - z) hBall
    rw [add_sub_cancel, hDistNorm] at hRem
    have hPow : δ ^ (s + ε) ≤ δ ^ s :=
      Real.rpow_le_rpow_of_exponent_ge hδ (hNear.le.trans (by norm_num)) (by linarith)
    calc
      |u x| ≤ |u x - q * B (x - z)| + |q * B (x - z)| := by
        simpa only [sub_add_cancel] using abs_add_le (u x - q * B (x - z)) (q * B (x - z))
      _ ≤ C * δ ^ s + C * (P * δ ^ s) := by
        rw [abs_mul]
        exact add_le_add (hRem.trans (mul_le_mul_of_nonneg_left hPow hC.le))
          (mul_le_mul hq hB (abs_nonneg _) hC.le)
      _ ≤ _ := by
        rw [show C * δ ^ s + C * (P * δ ^ s) = C * (P + 1) * δ ^ s by ring, add_mul]
        exact le_add_of_nonneg_right (by positivity)
  · have hTwo : 1 ≤ 2 * δ := by linarith only [le_of_not_gt hNear]
    have hPower : 1 ≤ (2 : ℝ) ^ s * δ ^ s := by
      rw [← Real.mul_rpow (by norm_num) hδ.le]
      exact Real.one_le_rpow hTwo hs.le
    exact (hBound x).trans (hPower.trans (by
      rw [add_mul]
      exact le_add_of_nonneg_left (by positivity)))

/-- An interior depth bound of order `s` and separated bounded exterior
values give a global `C^s` estimate after subtracting those exterior values. -/
theorem stationary_harmonic_separated_holder_of_depth_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (D : Set (Space d)), IsOpen D → D ⊆ ball (0 : Space d) 2 →
      ∀ u g : Space d → ℝ, MemHs s u → Continuous u → (∀ x, |u x| ≤ 1) →
        (∀ x ∉ D, u x = g x) → (∀ x ∈ ball (0 : Space d) 3, g x = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ A : ℝ, 0 ≤ A → (∀ x ∈ D, |u x| ≤ A * boundaryDistance D x ^ s) →
        ∀ x y, |(u x - g x) - (u y - g y)| ≤ C * (A + 1) * ‖x - y‖ ^ s := by
  have h2s : s < 2 * s := by linarith
  obtain ⟨ρ, P, hρ, hρsmall, hP, hInterior⟩ :=
    natural_stationary_forced_physical_interior_holder_exists hd hs hs₁ hlower hupper
      s hs (lt_min h2s hs₁)
  obtain ⟨Q, hQ, hTail⟩ := tail_le_of_exterior_power_exists hd (s := s) (κ := s) h2s
  let θ := ρ / 4
  let L : ℝ := (6 : ℝ) ^ s
  let B := P * (L + Q * ((5 : ℝ) ^ s + 1))
  have hθ : 0 < θ ∧ θ ≤ 1 := ⟨by dsimp only [θ]; positivity, by dsimp only [θ]; linarith⟩
  have hB : 0 < B := by dsimp only [B, L]; positivity
  refine ⟨B + 2 * (1 + θ⁻¹) ^ s, by positivity, ?_⟩
  intro K hK hTrans D hD hSmall u g hu huC huBound huExt hgZero hForm A hA hDepth
  let δ := boundaryDistance D
  let v (x : Space d) := u x - g x
  have hCompl : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd (isBounded_ball.subset hSmall)
  have hGZero (x : Space d) (hx : x ∈ D) : g x = 0 :=
    hgZero x (ball_subset_ball (by norm_num) (hSmall hx))
  have hLocal (R : ℝ) (_hR : 0 < R) : MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u :=
    ⟨hu.1.aemeasurable.restrict, hu.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s u (subset_univ _) (subset_univ _)).trans_lt hu.2⟩
  obtain ⟨C₀, -, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hWeighted := (hWeight u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  have hGrowth (x : Space d) : |v x| ≤ (A + 1) * δ x ^ s := by
    by_cases hx : x ∈ D
    · change |u x - g x| ≤ _
      rw [hGZero x hx, sub_zero]
      exact (hDepth x hx).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_nonneg (boundaryDistance_nonneg D x) _))
    · change |u x - g x| ≤ _
      rw [huExt x hx, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (boundaryDistance_nonneg D x) _)
  have hPair (x y : Space d) (hClose : dist x y < θ * δ x) :
      |v x - v y| ≤ B * (A + 1) * dist x y ^ s := by
    have hx : x ∈ D := by
      by_contra h
      have hz : δ x = 0 := boundaryDistance_zero_of_compl h
      rw [hz, mul_zero] at hClose
      exact dist_nonneg.not_gt hClose
    let r := δ x / 4
    have hδ : 0 < δ x := boundaryDistance_pos hD hCompl hx
    have hr : 0 < r := div_pos hδ (by norm_num)
    have hrδ : δ x = 4 * r := by dsimp only [r]; ring
    have hIn : ball x (2 * r) ⊆ D := (ball_subset_ball (by linarith only [hrδ, hr])).trans
      (ball_boundaryDistance_subset hx hD hCompl)
    have hRad : ρ * r = θ * δ x := by dsimp only [r, θ]; ring
    have hy : y ∈ ball x (ρ * r) := by
      rw [mem_ball, dist_comm, hRad]
      exact hClose
    have hyD : y ∈ D := hIn ((ball_subset_ball (by nlinarith only [hρsmall, hr])) hy)
    let M := L * A * r ^ s
    have hM : 0 ≤ M := by dsimp only [M, L]; positivity
    have hHeight (z : Space d) (hz : z ∈ ball x (2 * r)) : |u z| ≤ M := by
      have hDist := mem_ball.mp hz
      have hzδ : δ z ≤ 6 * r :=
        (boundaryDistance_le_add_dist D z x).trans (by linarith only [hDist, hrδ])
      calc
        _ ≤ A * δ z ^ s := hDepth z (hIn hz)
        _ ≤ A * (6 * r) ^ s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hzδ hs.le) hA
        _ = M := by rw [Real.mul_rpow (by norm_num) hr.le]; dsimp only [M, L]; ring
    let F := ((5 : ℝ) ^ s + 1) * (A + 1)
    have hF : 0 ≤ F := by dsimp only [F]; positivity
    have hFar (z : Space d) (hz : z ∉ ball x r) : |u z| ≤ F * ‖z - x‖ ^ s := by
      have hzNorm : r ≤ ‖z - x‖ := le_of_not_gt (by simpa only [mem_ball, dist_eq_norm] using hz)
      by_cases hzD : z ∈ D
      · have hzδ : δ z ≤ 5 * ‖z - x‖ := by
          have h := boundaryDistance_le_add_dist D z x
          rw [dist_eq_norm] at h
          linarith only [h, hzNorm, hrδ]
        calc
          |u z| ≤ A * δ z ^ s := hDepth z hzD
          _ ≤ A * (5 * ‖z - x‖) ^ s := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hzδ hs.le) hA
          _ = ((5 : ℝ) ^ s * A) * ‖z - x‖ ^ s := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
            dsimp only [F]
            nlinarith only [hA, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) s]
      · by_cases hzNear : z ∈ ball (0 : Space d) 3
        · rw [huExt z hzD, hgZero z hzNear, abs_zero]
          positivity
        · have hzBig : 3 ≤ ‖z‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hzNear)
          have hxSmall := mem_ball_zero_iff.mp (hSmall hx)
          have hOne : 1 ≤ ‖z - x‖ := by
            have h := norm_add_le (z - x) x
            rw [sub_add_cancel] at h
            linarith only [hzBig, hxSmall, h]
          have hFOne : 1 ≤ F := by
            dsimp only [F]
            nlinarith only [hA, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) s]
          exact (huBound z).trans (by
            simpa only [one_mul] using
              (mul_le_mul hFOne (Real.one_le_rpow hOne hs.le) zero_le_one hF))
    have hT := hTail u x r F hr hF hFar
    have hTReal := (ENNReal.toReal_le_toReal (hT.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hT
    rw [ENNReal.toReal_ofReal (by positivity)] at hTReal
    have hEq (p : HsZero d s (ball x (2 * r))) :
        energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ z in ball x (2 * r), (0 : ℝ) * (Hs.toL2 s (p : Hs d s)) z := by
      simp only [zero_mul, integral_zero]
      exact energyForm_harmonic_on_subdomain hIn hForm p
    have h := (hInterior K hK hTrans x r hr u huC hLocal hWeighted 0 MemLp.zero hEq
      M hM (ae_restrict_of_forall_mem measurableSet_ball hHeight)).2
      x (mem_ball_self (mul_pos hρ hr)) y hy
    simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at h
    have hBudget : M + (tail s r x (fun z => u z.2) 0).toReal ≤
        (L + Q * ((5 : ℝ) ^ s + 1)) * (A + 1) * r ^ s := by
      calc
        _ ≤ M + Q * F * r ^ s := add_le_add_right hTReal M
        _ ≤ _ := by
          have hM' : M ≤ L * (A + 1) * r ^ s := by
            dsimp only [M]
            gcongr
            exact le_add_of_nonneg_right zero_le_one
          dsimp only [F]
          convert add_le_add_left hM' (Q * (((5 : ℝ) ^ s + 1) * (A + 1)) * r ^ s) using 1; ring
    change |(u x - g x) - (u y - g y)| ≤ _
    rw [hGZero x hx, hGZero y hyD, sub_zero, sub_zero]
    calc
      _ ≤ P * (((L + Q * ((5 : ℝ) ^ s + 1)) * (A + 1)) * r ^ s) *
          (‖x - y‖ / r) ^ s := h.trans (by gcongr)
      _ = _ := by
        rw [Real.div_rpow (norm_nonneg _) hr.le, dist_eq_norm]
        dsimp only [B]
        field_simp [(Real.rpow_pos_of_pos hr s).ne']
  intro x y
  rw [← dist_eq_norm]
  have h := holder_distance_gluing univ v δ hs hθ (by positivity) (by positivity)
    (fun z _ => boundaryDistance_nonneg D z) (fun z _ => hGrowth z)
    (fun z w _ _ => (boundaryDistance_le_add_dist D w z).trans_eq (by rw [dist_comm]))
    (fun z w _ _ => hPair z w) x y (mem_univ _) (mem_univ _)
  exact h.trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
