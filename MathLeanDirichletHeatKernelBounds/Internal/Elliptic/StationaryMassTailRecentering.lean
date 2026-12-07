/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit

/-! Recentering the physical ordinary mass-tail excess at a nearby point. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Two buffered half-radius conditions control the recentered excess by
the original excess with a single structural constant. -/
theorem stationary_mass_tail_recenter_le_exists {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space d → ℝ), AEMeasurable u volume → weightedTailNorm s u < ∞ →
      ∀ (z x : Space d) (r R : ℝ), 0 < r → r ≤ R / 2 → ‖x - z‖ ≤ R / 2 →
        stationaryMassTail s u x r ≤ C * stationaryMassTail s u z R := by
  let q := (d : ℝ) + 2 * s
  let P := (1 / 2 : ℝ) ^ (-q)
  have hP : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 + P, by positivity, ?_⟩
  intro u hu hW z x r R hr hrR hx
  have hR : 0 < R := by linarith only [hr, hrR]
  have hrR' : r ≤ R := by linarith only [hrR, hR]
  let B := ball z R
  let U := fun p : SpaceTime d => u p.2
  let M := ∫ y in B, |u y|
  let T := (tail s R z U 0).toReal
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hRfin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW z R hR
  have hrfin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW x r hr
  have hI := (weightedTailNorm_integrableOn_ball hd s hs hu hW z R hR).abs
  have hB : ball x r ⊆ B := by
    apply ball_subset_ball'
    rw [dist_eq_norm]
    linarith only [hrR, hx]
  have hMass : (∫ y in ball x r, |u y|) ≤ M :=
    setIntegral_mono_set hI (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hB hx)
  have h := tail_le_buffered_center_split_add_ball_mass s r R (R / 2) R hs hr hR
    (by positivity) hR (by linarith only [hR]) le_rfl z x hx U 0
  have hFrac : (R - R / 2) / R = 1 / 2 :=
    (div_eq_iff hR.ne').2 (by ring)
  rw [hFrac] at h
  let A := r ^ (2 * s) * P * R ^ (-2 * s)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  change tail s r x U 0 ≤ ENNReal.ofReal (r ^ (-(d : ℝ))) *
      (∫⁻ y in B, ENNReal.ofReal |u y|) + ENNReal.ofReal A * tail s R z U 0 at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => abs_nonneg _),
    show tail s R z U 0 = ENNReal.ofReal T from (ENNReal.ofReal_toReal hRfin.ne).symm] at h
  have hNonneg := Real.rpow_nonneg hr.le (-(d : ℝ))
  rw [← ENNReal.ofReal_mul hNonneg, ← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_add (mul_nonneg hNonneg hM) (mul_nonneg hA hT)] at h
  have hReal := (ENNReal.toReal_le_toReal hrfin.ne ENNReal.ofReal_ne_top).2 h
  rw [ENNReal.toReal_ofReal (by positivity)] at hReal
  have hCancel : r ^ d * r ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hScale : r ^ d * A ≤ P * R ^ d := by
    have hRat : r ^ (2 * s) * R ^ (-2 * s) ≤ 1 := by
      rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le, ← div_eq_mul_inv,
        ← Real.div_rpow hr.le hR.le]
      exact Real.rpow_le_one (div_nonneg hr.le hR.le) ((div_le_one hR).2 hrR') (by positivity)
    calc
      _ = P * (r ^ d * (r ^ (2 * s) * R ^ (-2 * s))) := by dsimp only [A]; ring
      _ ≤ P * (R ^ d * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hr.le hrR' d) hRat (by positivity) (by positivity)) hP.le
      _ = _ := by rw [mul_one]
  have hFar : r ^ d * (tail s r x U 0).toReal ≤ M + P * R ^ d * T := by
    calc
      _ ≤ r ^ d * (r ^ (-(d : ℝ)) * M + A * T) :=
        mul_le_mul_of_nonneg_left hReal (pow_nonneg hr.le _)
      _ = M + (r ^ d * A) * T := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hCancel, one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hScale hT)
  change (∫ y in ball x r, |u y|) + r ^ d * (tail s r x U 0).toReal ≤ (2 + P) * (M + R ^ d * T)
  refine (add_le_add hMass hFar).trans ?_
  nlinarith only [mul_nonneg hP.le hM, mul_nonneg (pow_nonneg hR.le d) hT]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
