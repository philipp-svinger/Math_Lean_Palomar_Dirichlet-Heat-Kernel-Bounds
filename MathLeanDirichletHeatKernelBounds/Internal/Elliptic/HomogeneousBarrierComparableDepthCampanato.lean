/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierComparableDepthBudget
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierInsideBallCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierNearCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientSectionBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundedPatchDistanceMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Quotient decay when the positive depth is comparable to the parent radius. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A fixed fractional interior parent supplies the small child estimate.
For comparable child radii, the original cutoff height and the actual
inverse-distance moment give the same power. -/
theorem homogeneous_barrier_comparable_depth_campanato_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε b₀ H θ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (hε : 0 < ε) (hεs : ε < s) (hb₀ : 0 < b₀) (hH : 0 < H)
    (hθ : 0 < θ) (hθ₄ : θ ≤ 1 / 4)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b₀ * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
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
        θ * R ≤ b → b ≤ R →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  obtain ⟨A, hA, hBudget⟩ := homogeneous_barrier_comparable_depth_budget_exists
    hd hs hs₁ hds hlower hupper hb₀ hH hθ hθ₄
  obtain ⟨D, hD, hDeep⟩ := homogeneous_barrier_inside_ball_campanato_exists (d := d)
    hs hs₁ hds hlower hupper hε hεs hb₀ hH
  obtain ⟨P, hP, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
      hd hΩ hα hΩc (1 / 8) (1 / 8) s ⟨hs, hs₁⟩
  let p : ℝ := (d : ℝ) + 2 * s
  let γ := s + ε
  let C₀ := D * A * θ ^ (-(p + ε))
  let C₁ := 2 * (A / b₀) * P * (16 / θ) ^ γ
  let C := C₀ + C₁
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C, add_pos hC₀ hC₁, ?_⟩
  intro K hK hTrans ψ hψ hHold hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT
    b I B Q q c U p' X hrb hbR hu hψWeak hZero hq hTail ρ hρ hρR
  let r := θ * R
  let M := A * (R ^ (s - p) * X)
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hr : 0 < r := mul_pos hθ hR
  have hrR : r ≤ R := hrb.trans hbR
  have hCost (C' : ℝ) (hC' : C' ≤ C) :
      C' * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X ≤
        C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)) hX
  obtain ⟨hHeight, Tr, hTr, hTrTail, hTrBudget⟩ := hBudget Ω hΩ.1 hΩc K hK ψ hψ.measurable
    hHold hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT hrb hbR hu hψWeak hZero hq hTail
  have hTime {l L : ℝ} (hl : 0 < l) (h : l ≤ L) :
      backwardInterval s t₀ l ⊆ backwardInterval s t₀ L :=
    backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hl.le h (by positivity)) _) le_rfl
  by_cases hChild : ρ ≤ r / 16
  · let J := backwardInterval s t₀ r
    let E := ball x₀ r
    let Qr := J ×ˢ E
    let cr := ⨍ z in Qr, q z ∂volume
    let Xr := (∫ z in Qr, |q z - cr|) + b ^ (-s) * r ^ p * Tr
    have hJI : J ⊆ I := hTime hr hrR
    have hInside : E ⊆ Ω := (ball_subset_ball hrb).trans
      (ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc)
    have hCap : E ⊆ Ω ∩ B := subset_inter hInside (ball_subset_ball hrR)
    have huR := IsWeakSolution.restrict s (fun _ => K) I J (Ω ∩ B) E u 0 hu
      isOpen_Ioo hJI isOpen_ball hCap
    have hψR := IsWeakSolution.restrict s (fun _ => K) I J (Ω ∩ B) E (fun z => ψ z.2) 0
      hψWeak isOpen_Ioo hJI isOpen_ball hCap
    have h := hDeep Ω hΩ.1 hΩc K hK hTrans ψ hHold hPowers t₀ x₀ hx₀ r hr (hrR.trans hR₈)
      hrb u Tr hTr huR hψR (hq.mono_set (prod_mono hJI hCap)) hTrTail ρ hρ hChild
    have hRatio : (ρ / r) ^ (p + ε) = θ ^ (-(p + ε)) * (ρ / R) ^ (p + ε) := by
      rw [Real.rpow_neg hθ.le, ← Real.inv_rpow hθ.le,
        ← Real.mul_rpow (inv_nonneg.mpr hθ.le) (div_nonneg hρ.le hR.le)]
      congr 1
      dsimp only [r]
      field_simp [hθ.ne', hR.ne']
    filter_upwards [h] with t ht
    calc
      _ ≤ D * ρ ^ (-(2 * s)) * (ρ / r) ^ (p + ε) * Xr := ht
      _ ≤ D * ρ ^ (-(2 * s)) * (ρ / r) ^ (p + ε) * (A * X) :=
        mul_le_mul_of_nonneg_left hTrBudget (by positivity)
      _ = C₀ * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by rw [hRatio]; dsimp only [C₀]; ring
      _ ≤ _ := hCost _ (le_add_of_nonneg_right hC₁.le)
  · let J := backwardInterval s t₀ ρ
    let E := Ω ∩ ball x₀ ρ
    let Qρ := J ×ˢ E
    have hρR₁ : ρ ≤ R := hρR.trans (by linarith only [hR])
    have hρHalf : ρ ≤ R / 2 := hρR.trans (by linarith only [hR])
    have hSub : Qρ ⊆ centeredCylinder s Ω t₀ x₀ R := centeredCylinder_mono hs hρ hρR₁
    have hQψ : ∀ x ∈ E, b₀ * boundaryDistance Ω x ^ s ≤ ψ x := by
      have hBall : ball x₀ ρ ⊆ ball (0 : Space d) (1 / 4) := by
        apply ball_subset_of_center_distance
        rw [sub_zero]
        linarith only [mem_ball_zero_iff.mp hx₀.2, hρR₁, hR₈]
      exact fun x hx => (hPowers x ⟨hx.1, hBall hx.2⟩).1
    obtain ⟨hDistInt, hDistBound⟩ := hMoment x₀ hx₀.2 ρ hρ (hρR₁.trans hR₈)
    have h := ae_barrier_quotient_section_le_of_remainder hρ hb₀ hM Ω hΩ.1 hΩc x₀ hx₀.1 u ψ c
      (hq.mono_set hSub) hDistInt hQψ
      (ae_restrict_of_ae_restrict_of_subset (prod_mono (hTime hρ hρHalf)
        (inter_subset_right.trans (ball_subset_ball hρHalf))) hHeight)
    have hLower : 1 ≤ (16 / θ) * (ρ / R) := by
      have hh : θ / 16 ≤ ρ / R := (le_div_iff₀ hR).mpr (by
        have he : (θ / 16) * R = r / 16 := by dsimp only [r]; ring
        exact he.trans_le (lt_of_not_ge hChild).le)
      have he : (16 / θ) * (θ / 16) = 1 := by field_simp [hθ.ne']
      exact he.symm.trans_le (mul_le_mul_of_nonneg_left hh (by positivity))
    have hGain := Real.one_le_rpow hLower (add_nonneg hs.le hε.le)
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 / θ) (div_nonneg hρ.le hR.le)] at hGain
    filter_upwards [h] with t ht
    calc
      _ ≤ 2 * ((M / b₀) * ∫ x in E, boundaryDistance Ω x ^ (-s)) := ht
      _ ≤ 2 * ((M / b₀) * (P * ρ ^ ((d : ℝ) - s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDistBound (div_nonneg hM hb₀.le))
          (by norm_num)
      _ ≤ (2 * ((M / b₀) * (P * ρ ^ ((d : ℝ) - s)))) * ((16 / θ) ^ γ * (ρ / R) ^ γ) :=
        le_mul_of_one_le_right (by positivity) hGain
      _ = C₁ * (R ^ (s - p) * (ρ / R) ^ γ * ρ ^ ((d : ℝ) - s)) * X := by
        dsimp only [C₁, M]
        ring
      _ = C₁ * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
        rw [quotient_near_scale_eq (d := d) hR hρ]
        ring
      _ ≤ _ := hCost _ (le_add_of_nonneg_left hC₀.le)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
