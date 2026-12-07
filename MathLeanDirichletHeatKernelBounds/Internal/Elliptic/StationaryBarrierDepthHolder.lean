/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryForcedHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The boundary-depth scaled interior estimate for an energy harmonic profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A harmonic `C^s` profile vanishing along the frontier has a strengthened
interior oscillation estimate at the scale of its actual boundary depth. -/
theorem stationary_harmonic_boundary_depth_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : s < α) (hαmax : α < min (2 * s) 1) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (D : Set (Space d)), IsOpen D → Dᶜ.Nonempty →
      ∀ (u : Space d → ℝ), MemHs s u → Continuous u →
        (∀ z ∈ frontier D, u z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H : ℝ, 0 ≤ H → (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x ∈ D, ∀ y ∈ ball x (θ * boundaryDistance D x),
        |u x - u y| ≤ C * H * (θ * boundaryDistance D x) ^ (s - α) * ‖y - x‖ ^ α := by
  obtain ⟨ρ, P, hρ, hρsmall, hP, hInterior⟩ :=
    natural_stationary_forced_physical_interior_holder_exists
      hd hs hs₁ hlower hupper α (hs.trans hα) hαmax
  obtain ⟨Q, hQ, hTail⟩ := tail_le_of_exterior_power_exists hd (s := s) (κ := s) (by linarith)
  let θ := ρ / 4
  let A : ℝ := (6 : ℝ) ^ s
  let B : ℝ := Q * (1 + (4 : ℝ) ^ s)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := mul_pos hQ (by positivity)
  refine ⟨θ, P * (A + B), by dsimp [θ]; positivity, by dsimp [θ]; linarith, by positivity, ?_⟩
  intro K₀ hK htrans D hD hne u hu huCont hZero hForm H hH hGlobal x hx y hy
  have hDepth (z : Space d) (hz : z ∈ D) : |u z| ≤ H * boundaryDistance D z ^ s := by
    obtain ⟨z₀, hz₀, hdist⟩ := exists_nearest_frontier hz hne
    have h := hGlobal z z₀
    rwa [hZero z₀ hz₀, sub_zero, ← dist_eq_norm, ← hdist] at h
  let δ := boundaryDistance D x
  let R := δ / 4
  have hδ : 0 < δ := boundaryDistance_pos hD hne hx
  have hR : 0 < R := div_pos hδ (by norm_num)
  have hRδ : 4 * R = δ := by dsimp only [R]; ring
  have hScale : θ * δ = ρ * R := by dsimp only [θ, R]; ring
  have hDouble : ball x (2 * R) ⊆ D := (ball_subset_ball (by linarith only [hRδ, hR])).trans
    (ball_boundaryDistance_subset hx hD hne)
  have hLocal (L : ℝ) (_hL : 0 < L) : MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u :=
    ⟨hu.1.aemeasurable.restrict, hu.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s u (subset_univ _) (subset_univ _)).trans_lt hu.2⟩
  obtain ⟨C₀, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hWeighted := (hWeight u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  let M := A * H * R ^ s
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHeight (z : Space d) (hz : z ∈ ball x (2 * R)) : |u z| ≤ M := by
    have hdist : dist z x < 2 * R := mem_ball.mp hz
    have hδz := boundaryDistance_le_add_dist D z x
    have hδB : boundaryDistance D z ≤ 6 * R := by linarith only [hδz, hRδ, hdist]
    calc
      _ ≤ H * boundaryDistance D z ^ s := hDepth z (hDouble hz)
      _ ≤ H * (6 * R) ^ s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (boundaryDistance_nonneg D z) hδB hs.le) hH
      _ = M := by rw [Real.mul_rpow (by norm_num) hR.le]; dsimp only [M, A]; ring
  have hFar (z : Space d) (hz : z ∉ ball x R) : |u z| ≤ (H * (1 + (4 : ℝ) ^ s)) * ‖z - x‖ ^ s := by
    have hdist : R ≤ ‖z - x‖ := le_of_not_gt (by simpa only [mem_ball, dist_eq_norm] using hz)
    have hδZ : δ ≤ 4 * ‖z - x‖ := by linarith only [hRδ, hdist]
    have hU : |u x| ≤ H * (4 * ‖z - x‖) ^ s := (hDepth x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδZ hs.le) hH)
    calc
      |u z| ≤ |u z - u x| + |u x| := by
        simpa only [sub_add_cancel] using abs_add_le (u z - u x) (u x)
      _ ≤ H * ‖z - x‖ ^ s + H * (4 * ‖z - x‖) ^ s := add_le_add (hGlobal z x) hU
      _ = _ := by rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring
  have hTailBound := hTail u x R (H * (1 + (4 : ℝ) ^ s)) hR (by positivity) hFar
  have hTailFinite := hTailBound.trans_lt ENNReal.ofReal_lt_top
  have hTailReal := (ENNReal.toReal_le_toReal hTailFinite.ne ENNReal.ofReal_ne_top).mpr hTailBound
  rw [ENNReal.toReal_ofReal (by positivity)] at hTailReal
  have hT : (tail s R x (fun z => u z.2) 0).toReal ≤ B * H * R ^ s := by
    convert hTailReal using 1
    dsimp only [B]
    ring
  have hFormZero (p : HsZero d s (ball x (2 * R))) :
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ z in ball x (2 * R), (0 : ℝ) * (Hs.toL2 s (p : Hs d s)) z := by
    simp only [zero_mul, integral_zero]
    exact energyForm_harmonic_on_subdomain hDouble hForm p
  obtain ⟨_, hPair⟩ := hInterior K₀ hK htrans x R hR u huCont hLocal hWeighted 0
    MemLp.zero hFormZero M hM (ae_restrict_of_forall_mem measurableSet_ball hHeight)
  have hRad : 0 < ρ * R := mul_pos hρ hR
  have hy' : y ∈ ball x (ρ * R) := by rwa [hScale] at hy
  have h := hPair x (mem_ball_self hRad) y hy'
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero, norm_sub_rev x y] at h
  have hBudget : M + (tail s R x (fun z => u z.2) 0).toReal ≤ (A + B) * H * R ^ s := by
    calc
      _ ≤ M + B * H * R ^ s := add_le_add_right hT M
      _ = _ := by dsimp only [M]; ring
  have hRpow : R ^ (s - α) ≤ (ρ * R) ^ (s - α) :=
    Real.rpow_le_rpow_of_nonpos hRad (by nlinarith only [hρsmall, hR]) (sub_nonpos.mpr hα.le)
  rw [hScale]
  calc
    _ ≤ P * (M + (tail s R x (fun z => u z.2) 0).toReal) * (‖y - x‖ / R) ^ α := h
    _ ≤ P * ((A + B) * H * R ^ s) * (‖y - x‖ / R) ^ α := by gcongr
    _ = P * (A + B) * H * R ^ (s - α) * ‖y - x‖ ^ α := by
      rw [Real.div_rpow (norm_nonneg _) hR.le, Real.rpow_sub hR]
      ring
    _ ≤ _ := by gcongr

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
