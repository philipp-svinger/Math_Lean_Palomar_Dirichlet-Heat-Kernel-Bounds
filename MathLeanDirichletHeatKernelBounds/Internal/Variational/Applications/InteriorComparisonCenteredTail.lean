/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderErrorCenteredTail

/-! A centered ordinary tail after replacing the solution on a ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The centered child tail is paid for by the actual Hölder comparison,
the original tail, and the spatial section norm of the same correction.
The correction only requires its spatial L² section on the support ball. -/
theorem interior_comparison_centered_tail_ratio_le_exists
    {d : ℕ} (hd : 0 < d) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hγs : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (u w : SpaceTime d → ℝ) (t R L r c E H T A : ℝ),
        0 < L → L ≤ R → 0 < r → r ≤ L → 0 ≤ E → 0 ≤ H → 0 ≤ T → 0 ≤ A →
        AEMeasurable (fun x => u (t, x)) volume →
        AEMeasurable (fun x => w (t, x)) volume →
        (∀ x ∉ ball x₀ R, w (t, x) = 0) →
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A →
        tail s L x₀ u t ≤ ENNReal.ofReal T →
        (∀ᵐ x ∂volume.restrict (ball x₀ L),
          |u (t, x) - w (t, x) - c| ≤ E + H * ‖x - x₀‖ ^ γ) →
        let V := (volume : Measure (Space d)).real (ball 0 1)
        let W := V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A
        tail s r x₀ (fun z => u z - c) t ≤ ENNReal.ofReal
          (C * (E + H * r ^ γ + (T + |c|) * (r / L) ^ (2 * s) +
            (L ^ (-(d : ℝ)) * (r / L) ^ (2 * s) + r ^ (-(d : ℝ))) * W)) := by
  obtain ⟨C₀, hC₀, hTail⟩ := tail_sub_const_le_holder_error_centered_ratio hd hs hγ hγs
  refine ⟨C₀ + 1, add_pos hC₀ one_pos, ?_⟩
  intro x₀ u w t R L r c E H T A hL hLR hr hrL hE hH hT hA hu hw hZero hTwo hTu hHolder V W
  have hR : 0 < R := hL.trans_le hLR
  have hW : 0 ≤ W := by dsimp only [W]; have hV : 0 ≤ V := ENNReal.toReal_nonneg; positivity
  let v (z : SpaceTime d) := u z - w z
  have hv : AEMeasurable (fun x => v (t, x)) volume := hu.sub hw
  have hn : tail s L x₀ (fun z => -w z) t = tail s L x₀ w t := by simp only [tail, abs_neg]
  have hvTail := tail_add_le_ae s L x₀ (u := u) (v := fun z => -w z) t hu hw.neg
  have hwL := compact_correction_tail_le_section_two hd hs hL hR hLR hA x₀ w t hZero hTwo
  have hParent : tail s L x₀ v t ≤ ENNReal.ofReal (T + L ^ (-(d : ℝ)) * W) := by
    change tail s L x₀ (fun z => u z + -w z) t ≤ _
    rw [hn] at hvTail
    rw [ENNReal.ofReal_add hT (by positivity)]
    exact hvTail.trans (add_le_add hTu hwL)
  have hVfin := hParent.trans_lt ENNReal.ofReal_lt_top
  have hVreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hParent
  rw [ENNReal.toReal_ofReal (by positivity)] at hVreal
  have h := hTail x₀ (fun x => v (t, x)) c E H L r hv.aestronglyMeasurable hE hH hL hr hrL
    hHolder (by simpa only [tail] using hVfin)
  have h' : tail s r x₀ (fun z => v z - c) t ≤
      ENNReal.ofReal (C₀ * (E + H * r ^ γ + ((tail s L x₀ v t).toReal + |c|) * (r / L) ^ (2 *
        s))) := by
    simpa only [tail] using h
  have hSum := tail_add_le_ae s r x₀ (u := fun z => v z - c) (v := w) t
    (hv.sub aemeasurable_const) hw
  have hEq : tail s r x₀ (fun z => (v z - c) + w z) t = tail s r x₀ (fun z => u z - c) t := by
    apply tail_congr_ae s r x₀ t
    exact Eventually.of_forall fun x => by dsimp only [v]; ring
  rw [hEq] at hSum
  have hwR := compact_correction_tail_le_section_two hd hs hr hR (hrL.trans hLR) hA x₀ w t hZero
    hTwo
  have hVC : tail s r x₀ (fun z => v z - c) t ≤
      ENNReal.ofReal (C₀ * (E + H * r ^ γ +
        (T + L ^ (-(d : ℝ)) * W + |c|) * (r / L) ^ (2 * s))) :=
    h'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hVreal le_rfl)
        (by positivity))) hC₀.le))
  refine (hSum.trans (add_le_add hVC hwR)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [W] at hW ⊢
  nlinarith only [hC₀.le, mul_nonneg hC₀.le (show 0 ≤ r ^ (-(d : ℝ)) *
    (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) by positivity),
    show 0 ≤ E + H * r ^ γ + (T + |c|) * (r / L) ^ (2 * s) +
      L ^ (-(d : ℝ)) * (r / L) ^ (2 * s) *
        (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) by positivity]

/-- The centered-tail estimate with a fixed ordinary tail radius. -/
theorem interior_comparison_centered_tail_le_exists
    {d : ℕ} (hd : 0 < d) {s γ L : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hγs : γ < 2 * s) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (u w : SpaceTime d → ℝ) (t R r c E H T A : ℝ),
        L ≤ R → 0 < r → r ≤ L → 0 ≤ E → 0 ≤ H → 0 ≤ T → 0 ≤ A →
        AEMeasurable (fun x => u (t, x)) volume →
        AEMeasurable (fun x => w (t, x)) volume →
        (∀ x ∉ ball x₀ R, w (t, x) = 0) →
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A →
        tail s L x₀ u t ≤ ENNReal.ofReal T →
        (∀ᵐ x ∂volume.restrict (ball x₀ L),
          |u (t, x) - w (t, x) - c| ≤ E + H * ‖x - x₀‖ ^ γ) →
        let V := (volume : Measure (Space d)).real (ball 0 1)
        let W := V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A
        tail s r x₀ (fun z => u z - c) t ≤ ENNReal.ofReal
          (C * (E + H * r ^ γ + (T + |c|) * r ^ (2 * s) +
            (L ^ (-(d : ℝ)) * r ^ (2 * s) + r ^ (-(d : ℝ))) * W)) := by
  obtain ⟨C, hC, hBound⟩ := interior_comparison_centered_tail_ratio_le_exists hd hs hγ hγs
  let B := max 1 (L ^ (-(2 * s)))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨C * B, mul_pos hC (zero_lt_one.trans_le hB), ?_⟩
  intro x₀ u w t R r c E H T A hLR hr hrL hE hH hT hA hu hw hZero hTwo hTu hHölder V W
  refine (hBound x₀ u w t R L r c E H T A hL hLR hr hrL hE hH hT hA hu hw hZero hTwo hTu
    hHölder).trans ?_
  rw [Real.div_rpow hr.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc C B]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hW : 0 ≤ W := by
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    have hR : 0 < R := hL.trans_le hLR
    dsimp only [W]
    positivity
  have hNear : E + H * r ^ γ + r ^ (-(d : ℝ)) * W ≤
      B * (E + H * r ^ γ + r ^ (-(d : ℝ)) * W) :=
    le_mul_of_one_le_left (by positivity) hB
  have hFar : (T + |c| + L ^ (-(d : ℝ)) * W) * r ^ (2 * s) * L ^ (-(2 * s)) ≤
      (T + |c| + L ^ (-(d : ℝ)) * W) * r ^ (2 * s) * B :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  change E + H * r ^ γ + (T + |c|) * (r ^ (2 * s) * L ^ (-(2 * s))) +
    (L ^ (-(d : ℝ)) * (r ^ (2 * s) * L ^ (-(2 * s))) + r ^ (-(d : ℝ))) * W ≤ _
  linarith only [hNear, hFar]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
