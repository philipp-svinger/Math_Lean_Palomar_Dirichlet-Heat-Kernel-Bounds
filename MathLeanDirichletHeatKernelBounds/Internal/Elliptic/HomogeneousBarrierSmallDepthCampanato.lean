/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierSmallDepthBudget
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierInsideBallCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierNearCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierNearTransition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Campanato decay at every child scale when the positive depth is small. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At small positive depth, the controlled genuine depth cylinder gives
the deep child estimate. For children comparable to or larger than that
depth, use the near-boundary estimate and the actual child means. -/
theorem homogeneous_barrier_small_depth_campanato_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε a₀ A b₀ H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (hε : 0 < ε) (hεs : ε < s) (ha₀ : 0 < a₀) (hA : 0 < A) (hb₀ : 0 < b₀) (hH : 0 < H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b₀ * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
        HasPhysicalBoundaryExpansionOnPatch s ε a₀ A Ω (fun _ => K) ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let b := boundaryDistance Ω x₀
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        b ≤ κ * R / 4 →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  obtain ⟨κ, A₀, hκ, hκ₈, hA₀, hBudget⟩ := homogeneous_barrier_small_depth_budget_exists
    hd hs hs₁ hds hlower hupper hα hε hεs ha₀ hA hb₀ hH Ω hΩ hΩc
  obtain ⟨A₁, hA₁, hDeep⟩ := homogeneous_barrier_inside_ball_campanato_exists (d := d)
    hs hs₁ hds hlower hupper hε hεs hb₀ hH
  obtain ⟨A₂, hA₂, hNear⟩ := homogeneous_barrier_quotient_near_campanato_exists
    hd hs hs₁ hds hlower hupper hα hε ha₀ hA hb₀ hH Ω hΩ hΩc
  let A₃ := 2 * (16 : ℝ) ^ ((d : ℝ) + ε) * A₂
  let C := A₁ * A₀ + A₂ + A₃
  have hA₃ : 0 < A₃ := by dsimp only [A₃]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨κ, C, hκ, hκ₈, hC, ?_⟩
  intro K hK hTrans ψ hψ hHold hPowers hψZero hExpand t₀ x₀ hx₀ R hR hR₈ u T hT
    b I B Q q c U p X hu hψWeak hZero hq hTail hSmall ρ hρ hρR
  have hb : 0 < b := boundaryDistance_pos hΩ.1 hΩc hx₀.1
  have hbR₄ : b ≤ R / 4 := by
    have hh := mul_le_mul_of_nonneg_right hκ₈ hR.le
    linarith only [hSmall, hh, hR]
  have hbR : b ≤ R := hbR₄.trans (by linarith only [hR])
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hCost (A' : ℝ) (hA' : A' ≤ C) :
      A' * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X ≤
        C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA' (by positivity)) (by positivity)) hX
  have hNearAll := hNear K hK ψ hPowers hψZero hExpand t₀ x₀ hx₀ R hR hR₈ hbR₄
    u T hT hu hψWeak hZero hq hTail
  by_cases hDeepChild : ρ ≤ b / 16
  · obtain ⟨Tb, hTb, hDepthTail, hDepthBudget⟩ := hBudget K hK ψ hψ hHold hPowers hψZero hExpand
      t₀ x₀ hx₀ R hR hR₈ u T hT hu hψWeak hZero hq hTail hSmall
    let J := backwardInterval s t₀ b
    let D := ball x₀ b
    let Qb := J ×ˢ D
    let cb := ⨍ z in Qb, q z ∂volume
    let Xb := (∫ z in Qb, |q z - cb|) + b ^ (-s) * b ^ p * Tb
    have hJI : J ⊆ I := backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hb.le hbR (by positivity)) _) le_rfl
    have hD : D ⊆ Ω ∩ B := subset_inter
      (ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc) (ball_subset_ball hbR)
    have huB := IsWeakSolution.restrict s (fun _ => K) I J (Ω ∩ B) D u 0 hu
      isOpen_Ioo hJI isOpen_ball hD
    have hψB := IsWeakSolution.restrict s (fun _ => K) I J (Ω ∩ B) D (fun z => ψ z.2) 0
      hψWeak isOpen_Ioo hJI isOpen_ball hD
    have hDepth := hDeep Ω hΩ.1 hΩc K hK hTrans ψ hHold hPowers t₀ x₀ hx₀ b
      hb (hbR.trans hR₈) le_rfl u Tb hTb huB hψB (hq.mono_set (prod_mono hJI hD))
      hDepthTail ρ hρ hDeepChild
    have hScale : (ρ / b) ^ (p + ε) * (b / R) ^ (p + ε) = (ρ / R) ^ (p + ε) := by
      rw [← Real.mul_rpow (div_nonneg hρ.le hb.le) (div_nonneg hb.le hR.le)]
      congr 1
      field_simp [hb.ne', hR.ne']
    have hCoeff : A₁ * A₀ ≤ C :=
      (le_add_of_nonneg_right hA₂.le).trans (le_add_of_nonneg_right hA₃.le)
    filter_upwards [hDepth] with t ht
    calc
      _ ≤ A₁ * ρ ^ (-(2 * s)) * (ρ / b) ^ (p + ε) * Xb := ht
      _ ≤ A₁ * ρ ^ (-(2 * s)) * (ρ / b) ^ (p + ε) * (A₀ * (b / R) ^ (p + ε) * X) :=
        mul_le_mul_of_nonneg_left hDepthBudget (by positivity)
      _ = (A₁ * A₀) * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
        rw [← hScale]
        ring
      _ ≤ _ := hCost _ hCoeff
  · by_cases hDepthChild : b ≤ ρ
    · exact (hNearAll ρ hρ (hρR.trans (by linarith only [hR])) hDepthChild).mono fun _ ht =>
        ht.trans (hCost _ ((le_add_of_nonneg_left (mul_nonneg hA₁.le hA₀.le)).trans
          (le_add_of_nonneg_right hA₃.le)))
    · have hRel : b ≤ 16 * ρ := by linarith only [lt_of_not_ge hDeepChild]
      have h := ae_quotient_campanato_of_comparable_cap hs hε.le hR hρ
        (lt_of_not_ge hDepthChild).le hbR (show (0 : ℝ) ≤ 16 by norm_num) hRel hA₂.le hX
        Ω hΩ.1 x₀ hx₀.1 q hq (hNearAll b hb hbR₄ le_rfl)
      exact h.mono fun _ ht => ht.trans
        (hCost A₃ (le_add_of_nonneg_left (add_nonneg (mul_nonneg hA₁.le hA₀.le) hA₂.le)))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
