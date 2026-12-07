/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierDeepCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The deep quotient estimate for the barrier already chosen on the physical patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Once the barrier is fixed, the sharp distance bounds on the physical
patch give the deep estimate on any ball contained at its center's depth. -/
theorem homogeneous_barrier_inside_ball_campanato_exists
    {d : ℕ} {s lower upper ε b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ ψ : Space d → ℝ,
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → r ≤ boundaryDistance Ω x₀ →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ r
        let B := ball x₀ r
        let Q := I ×ˢ B
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let depth := boundaryDistance Ω x₀
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + depth ^ (-s) * r ^ p * T
        IsWeakSolution s (fun _ => K) I B u 0 →
        IsWeakSolution s (fun _ => K) I B (fun z => ψ z.2) 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (r / 4) x₀ U t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / r) ^ (p + ε) * X := by
  let L := b * (1 / 2 : ℝ) ^ s
  let J := H * (2 : ℝ) ^ s
  have hL : 0 < L := by dsimp only [L]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  obtain ⟨C, hC, hDeep⟩ := homogeneous_barrier_quotient_deep_campanato_exists (d := d)
    hs hs₁ hds hlower hupper hε hεs hL hJ hH.le
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK hTrans ψ hHold hPowers t₀ x₀ hx₀ r hr hr₈ hrDepth
    u T hT I B Q q c U depth p X hu hψWeak hq hTail ρ hρ hρr
  have hdDepth : 0 < depth := hr.trans_le hrDepth
  have hInside : B ⊆ Ω := (ball_subset_ball hrDepth).trans
    (ball_boundaryDistance_subset hx₀.1 hΩ hΩc)
  have hPatch : B ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hr₈]
  have hBounds (x : Space d) (hx : x ∈ B) : 0 < ψ x ∧ ψ x ≤ J * depth ^ s := by
    obtain ⟨hl, hu⟩ := hPowers x ⟨hInside hx, hPatch hx⟩
    have hPos := boundaryDistance_pos hΩ hΩc (hInside hx)
    have hDist : boundaryDistance Ω x ≤ 2 * depth := by
      have he := boundaryDistance_le_add_dist Ω x x₀
      change r ≤ depth at hrDepth
      linarith only [he, mem_ball.mp hx, hrDepth]
    refine ⟨(mul_pos hb (Real.rpow_pos_of_pos hPos _)).trans_le hl, hu.trans ?_⟩
    dsimp only [J]
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hdDepth.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hPos.le hDist hs.le) hH.le
  have hLow (x : Space d) (hx : x ∈ ball x₀ (r / 2)) : L * depth ^ s ≤ ψ x := by
    have hxB : x ∈ B := ball_subset_ball (by linarith only [hr]) hx
    have hDist : depth / 2 ≤ boundaryDistance Ω x := by
      have he := boundaryDistance_le_add_dist Ω x₀ x
      rw [dist_comm x₀ x] at he
      change r ≤ depth at hrDepth
      linarith only [he, mem_ball.mp hx, hrDepth]
    have hl := (hPowers x ⟨hInside hxB, hPatch hxB⟩).1
    refine le_trans ?_ hl
    dsimp only [L]
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hdDepth.le,
      show (1 / 2 : ℝ) * depth = depth / 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hDist hs.le) hb.le
  have hρIn : ball x₀ ρ ⊆ Ω :=
    (ball_subset_ball (hρr.trans (by linarith only [hr]))).trans hInside
  have hD : Ω ∩ ball x₀ ρ = ball x₀ ρ := inter_eq_right.mpr hρIn
  have hMean : cylinderAverage s Ω t₀ x₀ ρ q = cylinderAverage s univ t₀ x₀ ρ q := by
    simp only [cylinderAverage, centeredCylinder, hD, univ_inter]
  rw [hD, hMean]
  exact hDeep K hK hTrans t₀ x₀ r depth hr hrDepth u ψ T hT
    hu hψWeak hq hBounds hLow (fun x _ => hHold x x₀) hTail ρ hρ hρr

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
