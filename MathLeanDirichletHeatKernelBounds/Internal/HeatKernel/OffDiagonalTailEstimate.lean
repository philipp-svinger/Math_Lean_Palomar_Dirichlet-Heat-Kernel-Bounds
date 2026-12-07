/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TailRestrictedLower
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Integrating the near-diagonal donor bound in the fitted past window. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- The coefficient obtained from the volume of the donor ball, the window
length, and the two distance comparisons. -/
def offDiagonalTailCoefficient (d : ℕ) (s η m C : ℝ) : ℝ :=
  (3 / 8) * (1 / 8 : ℝ) ^ (2 * s) * m *
    (volume : Measure (Space d)).real (ball 0 1) * η ^ d * η ^ (2 * s) /
      ((2 : ℝ) ^ ((d : ℝ) + 2 * s) * C)

theorem offDiagonalTailCoefficient_pos {d : ℕ} (hd : 0 < d) {s η m C : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hC : 0 < C) :
    0 < offDiagonalTailCoefficient d s η m C := by
  unfold offDiagonalTailCoefficient
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _)) hm) (unit_ball_volume_real_pos hd))
      (pow_pos hη _)) (Real.rpow_pos_of_pos hη _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC)

/-- The separated donor ball contributes the off-diagonal order
(L^{2s}/|x-y|^{d+2s}) to the terminal value. The hypothesis on (w)
concerns only the donor ball in the actual Harnack window. -/
theorem off_diagonal_value_ge_of_tail_and_donor
    {d : ℕ} (hd : 0 < d) {s L η m C : ℝ} (hs : 0 < s)
    (hL : 0 < L) (hη : 0 < η) (hm : 0 < m) (hC : 0 < C)
    (b : ℝ) (x y : Space d) (w : SpaceTime d → ℝ) (hW : 0 ≤ w (b, y)) :
    let R := η * L
    let p := R ^ (2 * s)
    let J := Ioo (b - (19 / 16) * p) (b - (13 / 16) * p)
    2 * R ≤ dist x y →
    (∀ t ∈ J, ∀ z ∈ ball x R, m / L ^ d ≤ w (t, z)) →
    tailTimeNorm 1 J s (R / 8) y w ≤ ENNReal.ofReal (C * p * w (b, y)) →
    offDiagonalTailCoefficient d s η m C * L ^ (2 * s) /
      dist x y ^ ((d : ℝ) + 2 * s) ≤ w (b, y) := by
  intro R p J hsep hDonor hUpper
  have hR : 0 < R := mul_pos hη hL
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hδ : 0 < dist x y := (mul_pos (by norm_num) hR).trans_le hsep
  let q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hExterior : ball x R ⊆ (ball y (R / 8))ᶜ := by
    intro z hz
    change z ∉ ball y (R / 8)
    intro hzy
    have hxz : dist x z < R := by rwa [dist_comm, ← mem_ball]
    have hyz : dist z y < R / 8 := mem_ball.mp hzy
    linarith only [hsep, dist_triangle x z y, hxz, hyz, hR]
  have hDistance : ∀ z ∈ ball x R, ‖z - y‖ ≤ 2 * dist x y := by
    intro z hz
    rw [← dist_eq_norm]
    linarith only [dist_triangle z x y, mem_ball.mp hz, hsep, hR]
  have hLow := tailTimeNorm_one_ge_of_uniform_lower_on_set (r := R / 8)
    (E := ball x R) (I := J) (x := y) (m := m / L ^ d) (M := 2 * dist x y)
    measurableSet_Ioo measurableSet_ball (by positivity) hExterior
    (div_nonneg hm.le (pow_nonneg hL.le _)) (mul_pos (by norm_num) hδ)
    hq hDistance hDonor
  have hJ : (volume : Measure ℝ) J = ENNReal.ofReal ((3 / 8) * p) := by
    dsimp only [J]
    rw [Real.volume_Ioo]
    congr 1
    ring
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hVol : (volume : Measure (Space d)) (ball x R) = ENNReal.ofReal (R ^ d * V) := by
    rw [ball_volume_eq_radius_pow hd x hR, ENNReal.ofReal_mul (pow_nonneg hR.le _)]
    rw [show V = ((volume : Measure (Space d)) (ball 0 1)).toReal from rfl,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hReal :
      (R / 8) ^ (2 * s) * ((m / L ^ d / (2 * dist x y) ^ q) * (R ^ d * V)) *
        ((3 / 8) * p) ≤ C * p * w (b, y) := by
    have h := hLow.trans hUpper
    rw [hJ, hVol] at h
    have hM : 0 ≤ m / L ^ d / (2 * dist x y) ^ q := by positivity
    have hRvol : 0 ≤ R ^ d * V := by positivity
    have hRpow : 0 ≤ (R / 8) ^ (2 * s) := Real.rpow_nonneg (by positivity) _
    rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hRpow,
      ← ENNReal.ofReal_mul (mul_nonneg hRpow (mul_nonneg hM hRvol))] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le hp.le) hW)).mp h
  have hScale : (R / 8) ^ (2 * s) =
      (1 / 8 : ℝ) ^ (2 * s) * (η ^ (2 * s) * L ^ (2 * s)) := by
    rw [show R / 8 = (1 / 8 : ℝ) * R by ring, Real.mul_rpow (by norm_num) hR.le]
    dsimp only [R]
    rw [Real.mul_rpow hη.le hL.le]
  have hRnat : R ^ d = η ^ d * L ^ d := mul_pow η L d
  rw [hScale, hRnat, Real.mul_rpow (by norm_num) hδ.le] at hReal
  have hEq :
      ((1 / 8 : ℝ) ^ (2 * s) * (η ^ (2 * s) * L ^ (2 * s))) *
          ((m / L ^ d / ((2 : ℝ) ^ q * dist x y ^ q)) * (η ^ d * L ^ d * V)) *
          ((3 / 8) * p) =
        (offDiagonalTailCoefficient d s η m C * L ^ (2 * s) / dist x y ^ q) *
          (C * p) := by
    unfold offDiagonalTailCoefficient
    rw [show (d : ℝ) + 2 * s = q from rfl]
    field_simp [pow_ne_zero d hL.ne', (Real.rpow_pos_of_pos hδ q).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q).ne', hC.ne']
    ring
  rw [hEq] at hReal
  have hReal' : offDiagonalTailCoefficient d s η m C * L ^ (2 * s) /
        dist x y ^ q * (C * p) ≤ w (b, y) * (C * p) := by
    simpa only [mul_comm (C * p) (w (b, y))] using hReal
  exact le_of_mul_le_mul_right hReal' (mul_pos hC hp)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
