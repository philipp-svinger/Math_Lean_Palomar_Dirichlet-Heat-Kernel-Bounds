/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryScaledPatchRadialLimit
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHalfspaceSmallScaleLiouville

/-! Uniform almost-order-(s) boundary height across the normalized caps of
one physical boundary patch. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private structure ScaledUnitStationaryBoundaryProblem
    {d : ℕ} (s lower upper : ℝ) (Ω : Set (Space d)) where
  kernel : Space d → Space d → ℝ≥0∞
  value : Space d → ℝ
  source : Space d → ℝ
  elliptic : IsEllipticKernel s lower upper (fun _ : ℝ => kernel)
  translation : ∀ x y a, kernel (x + a) (y + a) = kernel x y
  continuousOn_ball : ContinuousOn value (ball 0 1)
  bounded : ∀ x, |value x| ≤ 1
  weak : IsWeakSolution s (fun _ => kernel) (Ioo (-1 : ℝ) 0) (Ω ∩ ball 0 1)
    (fun z => value z.2) (fun z => source z.2)
  exterior : (fun z : SpaceTime d => value z.2) =ᵐ[
    volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0
  source_bound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
    (Ioo (-1 : ℝ) 0 ×ˢ (Ω ∩ ball 0 1)), |source z.2| ≤ 1

/-- The subcritical height constant is uniform over the entire physical
patch and over all positive first normalization scales at most one. -/
theorem stationary_scaled_patch_boundary_height_almost_s_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      let D := {x : Space d | z + ρ • x ∈ Ω}
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ), ContinuousOn u (ball (0 : Space d) 1) →
        (∀ x, |u x| ≤ 1) →
        IsWeakSolution s (fun _ => K₀) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1)
          (fun z => u z.2) (fun z => f z.2) →
        (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |f z.2| ≤ 1) →
        ∀ x ∈ ball (0 : Space d) 1, |u x| ≤ C * ‖x‖ ^ β := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  let D (z : Space d) (ρ : ℝ) := {x : Space d | z + ρ • x ∈ Ω}
  let P := Σ z : ↥E, Σ ρ : ↥(Ioc (0 : ℝ) 1),
    ScaledUnitStationaryBoundaryProblem s lower upper (D z ρ)
  let u (p : P) := p.2.2.value
  suffices hScore : ∃ C : ℝ, 0 < C ∧ ∀ (p : P) (r : ℝ), 0 < r → r < 1 →
      stationaryRadialHeight (u p) r / r ^ β ≤ C by
    obtain ⟨C, hC, hScore⟩ := hScore
    refine ⟨C, hC, ?_⟩
    intro z hz ρ hρ hρ₁ D₀ K₀ hK hTrans v f hv hBound hWeak hZero hSource x hx
    let p : P := ⟨⟨z, hz⟩, ⟨ρ, hρ, hρ₁⟩, K₀, v, f, hK, hTrans, hv, hBound, hWeak, hZero, hSource⟩
    have hAt (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hxr : x ∈ closedBall 0 r) :
        |v x| ≤ C * r ^ β :=
      (abs_le_stationaryRadialHeight (u p) hBound hxr).trans
        ((div_le_iff₀ (Real.rpow_pos_of_pos hr β)).mp (hScore p r hr hr₁))
    by_cases hNorm : ‖x‖ = 0
    · let r (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
      have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
      have hr₁ (n : ℕ) : r n < 1 := by
        have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
          (le_add_of_nonneg_left (Nat.cast_nonneg n))
        exact (mul_le_of_le_one_right (by norm_num) h).trans_lt (by norm_num)
      have hrLim : Tendsto r atTop (𝓝 0) := by
        simpa only [r, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      have hCLim : Tendsto (fun n => C * r n ^ β) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero hβ₀).const_mul C
      rw [hNorm, Real.zero_rpow hβ₀.ne', mul_zero]
      exact ge_of_tendsto hCLim (Eventually.of_forall fun n => hAt (r n) (hr n) (hr₁ n)
        (mem_closedBall_zero_iff.mpr (by rw [hNorm]; exact (hr n).le)))
    · exact hAt ‖x‖ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNorm))
        (mem_ball_zero_iff.mp hx) (mem_closedBall_zero_iff.mpr le_rfl)
  by_contra! hUnbounded
  have hBad (L : ℝ) : ∃ p : P, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      L < stationaryRadialHeight (u p) r / r ^ β := by
    obtain ⟨p, r, hr, hr₁, h⟩ := hUnbounded (max L 1) (zero_lt_one.trans_le (le_max_right _ _))
    exact ⟨p, r, hr, hr₁, (le_max_left _ _).trans_lt h⟩
  have hβ₂ : β < 2 * s := hβ.trans (by linarith only [hs])
  obtain ⟨k₀, r₀, hr₀, _, hr₀Lim, ha₀, hAt₀, hGrowth₀, he₀Lim⟩ :=
    exists_stationary_subcritical_radial_blowup hβ₀.le hβ₂ u
      (fun p => p.2.2.bounded) (fun p => p.2.2.continuousOn_ball) hBad
  let p (n : ℕ) := k₀ n
  obtain ⟨ν, Kinf, v, hν, hKinf, hTransInf, hv, hNZ, hGrowth, hZero, hEnergy, hForm⟩ :=
    exists_scaled_patch_stationary_radial_halfspace_limit hd hs hs₁ hds hlower hupper
      hα hβ₀.le hβ₂ (by norm_num : 0 ≤ (2 : ℝ)) Ω hΩ E hE hEfront
      (fun n => (p n).1) (fun n => (p n).1.property)
      (fun n => (p n).2.1) (fun n => (p n).2.1.property.1)
      (fun n => (p n).2.1.property.2)
      (fun n => (p n).2.2.kernel) (fun n => (p n).2.2.elliptic)
      (fun n => (p n).2.2.translation)
      (u ∘ p) (fun n => (p n).2.2.source) (fun n => (p n).2.2.continuousOn_ball)
      r₀ hr₀ hr₀Lim (fun n => (p n).2.2.weak)
      (fun n => (p n).2.2.exterior) (fun n => (p n).2.2.source_bound)
      ha₀ hAt₀ hGrowth₀ he₀Lim
  exact hNZ (flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper
    hβ₀.le hβ Kinf hKinf hTransInf ν hν v hv hEnergy hZero hForm 2 (by norm_num) hGrowth)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
