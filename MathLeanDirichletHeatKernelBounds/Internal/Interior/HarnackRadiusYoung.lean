/-
Copyright (c) 2026.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Young absorption with a radius loss

A weighted square-root Young inequality gives an absorption bound with an explicit radius power.
See Step 3 in `Kassmann2024-v2-main.tex`, lines 1177–1191.
-/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Weighted Young inequality for the square root of a product, proved by a
nonnegative square. -/
theorem harnack_radius_young_weighted_sqrt
    {a eta F L : ℝ} (heta : 0 < eta) (hF : 0 ≤ F) (hL : 0 ≤ L) :
    a * Real.sqrt (F * L) ≤ eta * F + (a ^ 2 / (4 * eta)) * L := by
  let x : ℝ := 2 * eta * Real.sqrt F
  let y : ℝ := a * Real.sqrt L
  have hx : x ^ 2 = 4 * eta ^ 2 * F := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt hF]
    ring
  have hy : y ^ 2 = a ^ 2 * L := by
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt hL]
  have hxy : 4 * eta * (a * (Real.sqrt F * Real.sqrt L)) = 2 * x * y := by
    dsimp [x, y]
    ring
  have hquadratic : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hquotient : 4 * eta * (a ^ 2 / (4 * eta) * L) = a ^ 2 * L := by
    field_simp [ne_of_gt heta]
  have hscaled :
      4 * eta * (a * Real.sqrt (F * L)) ≤
        4 * eta * (eta * F + a ^ 2 / (4 * eta) * L) := by
    rw [Real.sqrt_mul hF L]
    calc
      4 * eta * (a * (Real.sqrt F * Real.sqrt L)) = 2 * x * y := hxy
      _ ≤ x ^ 2 + y ^ 2 := hquadratic
      _ = 4 * eta ^ 2 * F + a ^ 2 * L := by rw [hx, hy]
      _ = 4 * eta * (eta * F + a ^ 2 / (4 * eta) * L) := by
        rw [mul_add, hquotient]
        ring
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4 * eta)).mp hscaled

/-- The radius factor contributes exactly the expected power of the gap. -/
theorem harnack_radius_young_radius_power
    {c gap beta q : ℝ} (hc : 0 < c) (hgap : 0 < gap) :
    (c * gap ^ beta) ^ (-q) = c ^ (-q) * gap ^ (-(beta * q)) := by
  calc
    (c * gap ^ beta) ^ (-q) = c ^ (-q) * (gap ^ beta) ^ (-q) :=
      Real.mul_rpow (le_of_lt hc) (Real.rpow_nonneg (le_of_lt hgap) beta)
    _ = c ^ (-q) * gap ^ (beta * (-q)) := by
      rw [← Real.rpow_mul (le_of_lt hgap) beta (-q)]
    _ = c ^ (-q) * gap ^ (-(beta * q)) := by
      rw [show beta * (-q) = -(beta * q) by ring]

/-- A scalar radius-loss estimate with the absorption parameter chosen after
the gap exponent and the data-only constant chosen before the geometry and
numeric inputs.  This statement is conditional on arbitrary numeric `F`,
`L`, and `T`; it is not a PDE recurrence or a height estimate. -/
theorem harnack_radius_young_exists
    {q c beta C0 : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hbeta : 1 ≤ beta) (hC0 : 0 < C0) :
    ∃ kappa : ℝ, kappa = beta * q ∧ 0 < kappa ∧
      ∀ eta : ℝ, 0 < eta →
        ∃ Ceta : ℝ, 0 < Ceta ∧
          ∀ rho sigma F L T : ℝ,
            (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
            0 ≤ F → 0 ≤ L → 0 ≤ T →
            C0 * (
              (c * (sigma - rho) ^ beta) ^ (-q / 2) * Real.sqrt (F * L) +
              (c * (sigma - rho) ^ beta) ^ (-q) * L +
              ((sigma - rho) / sigma) ^ (-q) * T) ≤
              eta * F + Ceta * (sigma - rho) ^ (-kappa) * (L + T) := by
  refine ⟨beta * q, rfl, ?_⟩
  constructor
  · exact mul_pos (lt_of_lt_of_le zero_lt_one hbeta) hq
  · intro eta heta
    let A : ℝ := C0 ^ 2 / (4 * eta) + C0
    let Ceta : ℝ := A * c ^ (-q) + C0 + 1
    have hA : 0 < A := by
      dsimp [A]
      positivity
    have hcPow : 0 < c ^ (-q) := Real.rpow_pos_of_pos hc (-q)
    have hCeta : 0 < Ceta := by
      dsimp [Ceta]
      positivity
    have hCoeffA : A * c ^ (-q) ≤ Ceta := by
      dsimp [Ceta]
      linarith
    have hCoeffC0 : C0 ≤ Ceta := by
      dsimp [Ceta]
      nlinarith [mul_nonneg (le_of_lt hA) (le_of_lt hcPow)]
    refine ⟨Ceta, hCeta, ?_⟩
    intro rho sigma F L T hrho hrhosigma hsigma hF hL hT
    let gap : ℝ := sigma - rho
    let R : ℝ := c * gap ^ beta
    let delta : ℝ := gap / sigma
    have hrhoPos : 0 < rho := by linarith
    have hsigmaPos : 0 < sigma := lt_trans hrhoPos hrhosigma
    have hgapPos : 0 < gap := by
      dsimp [gap]
      linarith
    have hgapLeOne : gap ≤ 1 := by
      dsimp [gap]
      linarith
    have hR : 0 < R := by
      dsimp [R]
      exact mul_pos hc (Real.rpow_pos_of_pos hgapPos beta)
    have hdeltaInv : delta⁻¹ = sigma / gap := by
      dsimp [delta]
      field_simp [ne_of_gt hgapPos, ne_of_gt hsigmaPos]
    have hdiv : sigma / gap ≤ gap⁻¹ := by
      calc
        sigma / gap = sigma * gap⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ 1 * gap⁻¹ :=
          mul_le_mul_of_nonneg_right hsigma (inv_nonneg.mpr (le_of_lt hgapPos))
        _ = gap⁻¹ := by rw [one_mul]
    have hdeltaPow : delta ^ (-q) ≤ gap ^ (-q) := by
      calc
        delta ^ (-q) = delta⁻¹ ^ q := Real.rpow_neg_eq_inv_rpow delta q
        _ = (sigma / gap) ^ q := by rw [hdeltaInv]
        _ ≤ (gap⁻¹) ^ q :=
          Real.rpow_le_rpow
            (div_nonneg (le_of_lt hsigmaPos) (le_of_lt hgapPos)) hdiv hq.le
        _ = gap ^ (-q) := (Real.rpow_neg_eq_inv_rpow gap q).symm
    have hqLeBetaQ : q ≤ beta * q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbeta) hq.le]
    have hgapLoss : gap ^ (-q) ≤ gap ^ (-(beta * q)) :=
      Real.rpow_le_rpow_of_exponent_ge hgapPos hgapLeOne (by linarith [hqLeBetaQ])
    have hgapWeight : 0 ≤ gap ^ (-(beta * q)) :=
      Real.rpow_nonneg (le_of_lt hgapPos) (-(beta * q))
    have hRpow : R ^ (-q) = c ^ (-q) * gap ^ (-(beta * q)) := by
      simpa only [R] using
        harnack_radius_young_radius_power
          (c := c) (gap := gap) (beta := beta) (q := q) hc hgapPos
    have hRhalf : (R ^ (-q / 2)) ^ 2 = R ^ (-q) := by
      calc
        (R ^ (-q / 2)) ^ 2 = (R ^ (-q / 2)) ^ (2 : ℝ) := by
          rw [← Real.rpow_two]
        _ = R ^ ((-q / 2) * (2 : ℝ)) :=
          (Real.rpow_mul (le_of_lt hR) (-q / 2) 2).symm
        _ = R ^ (-q) := by
          rw [show (-q / 2) * (2 : ℝ) = -q by ring]
    have hYoung :=
      harnack_radius_young_weighted_sqrt
        (a := C0 * R ^ (-q / 2)) heta hF hL
    have hFirst :
        C0 * (R ^ (-q / 2) * Real.sqrt (F * L)) ≤
          eta * F + (C0 ^ 2 / (4 * eta)) * R ^ (-q) * L := by
      calc
        C0 * (R ^ (-q / 2) * Real.sqrt (F * L)) =
            (C0 * R ^ (-q / 2)) * Real.sqrt (F * L) := by ring
        _ ≤ eta * F + ((C0 * R ^ (-q / 2)) ^ 2 / (4 * eta)) * L := hYoung
        _ = eta * F + (C0 ^ 2 / (4 * eta)) * R ^ (-q) * L := by
          rw [mul_pow, hRhalf]
          ring
    have hFirstFar :
        C0 * (R ^ (-q / 2) * Real.sqrt (F * L)) + C0 * (R ^ (-q) * L) ≤
          eta * F + A * R ^ (-q) * L := by
      calc
        _ ≤ (eta * F + (C0 ^ 2 / (4 * eta)) * R ^ (-q) * L) +
              C0 * (R ^ (-q) * L) := add_le_add hFirst le_rfl
        _ = eta * F + A * R ^ (-q) * L := by
          dsimp [A]
          ring
    have hTail :
        C0 * (delta ^ (-q) * T) ≤ C0 * (gap ^ (-(beta * q)) * T) := by
      apply mul_le_mul_of_nonneg_left _ hC0.le
      calc
        delta ^ (-q) * T ≤ gap ^ (-q) * T :=
          mul_le_mul_of_nonneg_right hdeltaPow hT
        _ ≤ gap ^ (-(beta * q)) * T := mul_le_mul_of_nonneg_right hgapLoss hT
    have hweighted :
        A * c ^ (-q) * gap ^ (-(beta * q)) * L +
          C0 * gap ^ (-(beta * q)) * T ≤
            Ceta * gap ^ (-(beta * q)) * (L + T) := by
      calc
        _ = (A * c ^ (-q) * gap ^ (-(beta * q))) * L +
              (C0 * gap ^ (-(beta * q))) * T := by ring
        _ ≤ (Ceta * gap ^ (-(beta * q))) * L +
              (Ceta * gap ^ (-(beta * q))) * T := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCoeffA hgapWeight) hL
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCoeffC0 hgapWeight) hT
        _ = Ceta * gap ^ (-(beta * q)) * (L + T) := by ring
    have hcombined :
        C0 * (R ^ (-q / 2) * Real.sqrt (F * L) + R ^ (-q) * L) +
          C0 * (delta ^ (-q) * T) ≤
            eta * F + A * c ^ (-q) * gap ^ (-(beta * q)) * L +
              C0 * gap ^ (-(beta * q)) * T := by
      calc
        _ = (C0 * (R ^ (-q / 2) * Real.sqrt (F * L)) +
              C0 * (R ^ (-q) * L)) + C0 * (delta ^ (-q) * T) := by ring
        _ ≤ (eta * F + A * R ^ (-q) * L) + C0 * (delta ^ (-q) * T) :=
          add_le_add hFirstFar le_rfl
        _ ≤ (eta * F + A * R ^ (-q) * L) +
              C0 * (gap ^ (-(beta * q)) * T) := add_le_add le_rfl hTail
        _ = eta * F + A * c ^ (-q) * gap ^ (-(beta * q)) * L +
              C0 * gap ^ (-(beta * q)) * T := by
          rw [hRpow]
          ring
    change
      C0 * (R ^ (-q / 2) * Real.sqrt (F * L) + R ^ (-q) * L +
        delta ^ (-q) * T) ≤
        eta * F + Ceta * gap ^ (-(beta * q)) * (L + T)
    calc
      C0 * (R ^ (-q / 2) * Real.sqrt (F * L) + R ^ (-q) * L +
          delta ^ (-q) * T) =
          C0 * (R ^ (-q / 2) * Real.sqrt (F * L) + R ^ (-q) * L) +
            C0 * (delta ^ (-q) * T) := by ring
      _ ≤ eta * F + A * c ^ (-q) * gap ^ (-(beta * q)) * L +
            C0 * gap ^ (-(beta * q)) * T := hcombined
      _ ≤ eta * F + Ceta * gap ^ (-(beta * q)) * (L + T) := by
        calc
          _ = eta * F +
              (A * c ^ (-q) * gap ^ (-(beta * q)) * L +
                C0 * gap ^ (-(beta * q)) * T) := by ring
          _ ≤ eta * F + Ceta * gap ^ (-(beta * q)) * (L + T) :=
            add_le_add le_rfl hweighted

end MathLeanDirichletHeatKernelBounds.Internal.Interior
