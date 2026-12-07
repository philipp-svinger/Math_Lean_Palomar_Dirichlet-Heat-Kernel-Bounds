/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenBarrierQuotientComparison

/-! Quotient recurrence from the improved child-scale freezing error. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual child freezing bounds and the homogeneous quotient estimates
give the sharp additive Campanato recurrence at a boundary center. -/
theorem hopf_quotient_step_of_child_corrections_exists
    {d : ℕ} (hd : 0 < d) {s σ γ b H b₀ A C₀ Cw : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hγ : 0 < γ)
    (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀)
    (hA : 0 < A) (hC₀ : 0 < C₀) (hCw : 0 < Cw) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ frontier Ω →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ ε,
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball x₀ ε \ Ω, ψ x = 0) →
      ∀ (K₀ : Kernel d) (u : SpaceTime d → ℝ),
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let X (v : SpaceTime d → ℝ) (ρ a : ℝ) :=
          barrierQuotientExcess s Ω t₀ x₀ ψ v ρ a
        let T (v : SpaceTime d → ℝ) (ρ a : ℝ) :=
          barrierQuotientTailNorm s Ω t₀ x₀ ψ v ρ a
        AEStronglyMeasurable u (volume.restrict (I ε ×ˢ univ)) →
        u =ᵐ[volume.restrict (I ε ×ˢ (ball x₀ ε \ Ω))] 0 →
        IntegrableOn (fun z => u z / ψ z.2) (Q ε) volume →
        (∀ r : ℝ, 0 < r → r ≤ ε → T u r (r / 128) < ∞) →
        (∀ r : ℝ, 0 < r → r ≤ ε → b₀ * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r)) →
        (∀ a : ℝ, 0 < a → a ≤ ε / 8 → ∀ v : SpaceTime d → ℝ,
          let q (z : SpaceTime d) := v z / ψ z.2
          IsWeakSolution s K₀ (I a) (Ω ∩ ball x₀ a) v 0 →
          v =ᵐ[volume.restrict (I a ×ˢ (ball x₀ a \ Ω))] 0 →
          IntegrableOn q (Q a) volume → T v a (a / 4) < ∞ →
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 →
            ∀ᵐ t ∂volume.restrict (I ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                A * ρ ^ (-(2 * s)) * (ρ / a) ^ (p + γ) * X v a (a / 4)) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 → T v ρ (ρ / 4) < ∞ ∧
            X v ρ (ρ / 4) ≤ C₀ * (ρ / a) ^ (p + γ) * X v a (a / 4)) →
        (∀ a : ℝ, 0 < a → a ≤ ε / 8 →
          ∃ (w : SpaceTime d → ℝ) (L : ℝ),
            0 ≤ L ∧ IsWeakSolution s K₀ (I a) (Ω ∩ ball x₀ a) (fun z => u z - w z) 0 ∧
            (∀ t x, x ∉ Ω ∩ ball x₀ a → w (t, x) = 0) ∧
            AEStronglyMeasurable w (volume.restrict (I a ×ˢ univ)) ∧
            (∀ᵐ t ∂volume.restrict (I a),
              eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L) ∧
            IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (Q a) volume ∧
            (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) + a ^ ((d : ℝ) / 2 + s) * L ≤
              Cw * ε ^ (-s) * a ^ (p + σ)) →
        ∀ R : ℝ, 0 < R → R ≤ ε → ∀ m : ℕ,
          let q := ((128 : ℝ)⁻¹) ^ m
          let ρ := q * R
          X u ρ (ρ / 128) ≤ C * (q ^ (p + γ) * X u R (R / 128) + ε ^ (-s) * R ^ (p + σ)) := by
  obtain ⟨C₁, hC₁, hCompare⟩ :=
    frozen_barrier_quotient_excess_of_correction_at_center_exists hd hs hγ hb hH hb₀ hA hC₀
  let C := 1 + C₁ * (1 + Cw)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCge : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ hx₀ ε hε ψ hψ hHold hPowers hψZero K₀ u I Q p X T
    hu hZero hqu hTu hDen hHom hCorrection R hR hRε m q ρ
  have hX : 0 ≤ X u R (R / 128) := by
    have hDepth : 0 < max R (boundaryDistance Ω x₀) := hR.trans_le (le_max_left _ _)
    unfold X barrierQuotientExcess barrierQuotientMass
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hForcing : 0 ≤ ε ^ (-s) * R ^ (p + σ) := by positivity
  by_cases hm : m = 0
  · have hq : q = 1 := by simp only [q, hm, pow_zero]
    have hρ : ρ = R := by simp only [ρ, hq, one_mul]
    rw [hρ, hq, Real.one_rpow, one_mul]
    exact (le_mul_of_one_le_left hX hCge).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hForcing) hC.le)
  let a := R / 8
  have ha : 0 < a := by dsimp only [a]; positivity
  have haε : a ≤ ε / 8 := div_le_div_of_nonneg_right hRε (by norm_num)
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have haε' : a ≤ ε := haR.trans hRε
  have hI (l : ℝ) (hl : 0 < l) (hlε : l ≤ ε) : I l ⊆ I ε :=
    backwardInterval_subset (sub_le_sub_left (radius_two_mul_s_mono hs hl hlε) _) le_rfl
  have hUR : AEStronglyMeasurable u (volume.restrict (I R ×ˢ univ)) :=
    hu.mono_measure (Measure.restrict_mono (prod_mono_left (hI R hR hRε)) le_rfl)
  have hZeroR : u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono (hI R hR hRε) (sdiff_subset_sdiff_left (ball_subset_ball hRε))) hZero
  obtain ⟨w, L, hL, hwWeak, hwZero, hwMeas, hwSect, hwInt, hwBudget⟩ :=
    hCorrection a ha haε
  let v (z : SpaceTime d) := u z - w z
  have hvZero : v =ᵐ[volume.restrict (I a ×ˢ (ball x₀ a \ Ω))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono (hI a ha haε') (sdiff_subset_sdiff_left (ball_subset_ball haε'))) hZero,
      ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet))]
      with z hz hzMem
    change u z = 0 at hz
    change u z - w z = 0
    rw [hz, hwZero z.1 z.2 (fun hw => hzMem.2.2 hw.1), sub_zero]
  have hCorrectionMass : (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) +
      (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) * L ≤
        Cw * ε ^ (-s) * R ^ (p + σ) := by
    have hxComp : x₀ ∈ Ωᶜ := by
      rw [hΩ.frontier_eq] at hx₀
      exact hx₀.2
    have hDepth : boundaryDistance Ω x₀ = 0 := infDist_zero_of_mem hxComp
    have hFactor : (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) =
        a ^ ((d : ℝ) / 2 + s) := by
      rw [hDepth, max_eq_left ha.le, ← Real.rpow_add ha]
      congr 1
      ring
    rw [hFactor]
    exact hwBudget.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le haR (by dsimp only [p]; positivity)) (by positivity))
  have hqPos : 0 < q := pow_pos (by norm_num) _
  have hρ : 0 < ρ := mul_pos hqPos hR
  have hqLe : q ≤ 1 / 128 := by
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (128 : ℝ)⁻¹) (by norm_num)
      (show 1 ≤ m from Nat.pos_of_ne_zero hm)
    simpa only [pow_one, one_div] using h
  have hρFit : ρ ≤ R / 128 := by
    have h := mul_le_mul_of_nonneg_right hqLe hR.le
    exact h.trans_eq (by ring)
  have hqR : ρ / R = q := mul_div_cancel_right₀ q hR.ne'
  have hEst := (hCompare Ω hΩ hΩc t₀ x₀ R hR ψ hψ hHold
    (fun x hx => hPowers x ⟨hx.1, ball_subset_ball hRε hx.2⟩)
    (fun x hx => hψZero x ⟨ball_subset_ball hRε hx.1, hx.2⟩)
    u w L hL hUR hZeroR (hqu.mono_set (centeredCylinder_mono hs hR hRε))
    (hTu R hR hRε) (fun r hr hrR => hDen r hr (hrR.trans hRε)) hwMeas hwZero hwSect hwInt
    (hHom a ha haε v hwWeak hvZero) ρ hρ hρFit).2
  rw [hqR] at hEst
  let M := q ^ (p + γ) * X u R (R / 128)
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hqPos.le _) hX
  calc
    _ ≤ C₁ * (M + Cw * (ε ^ (-s) * R ^ (p + σ))) :=
      hEst.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hCorrectionMass.trans_eq (mul_assoc ..))) hC₁.le)
    _ ≤ C * (M + ε ^ (-s) * R ^ (p + σ)) := by
      dsimp only [C]
      nlinarith only [hM, hForcing, mul_nonneg hCw.le hM, mul_nonneg hC₁.le hForcing,
        mul_nonneg hC₁.le (mul_nonneg hCw.le hM)]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
