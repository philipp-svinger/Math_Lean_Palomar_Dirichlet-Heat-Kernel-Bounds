/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Bounded backward iteration and the algebraic interpolation step for local boundedness. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A bounded terminal value kills the remainder in a backward geometric iteration. -/
theorem bounded_backward_iteration (q b M : ℝ) (X : ℕ → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b) (_hM : 0 ≤ M)
    (hbound : ∀ n, X n ≤ M)
    (hstep : ∀ n, X n ≤ q * X (n + 1) + b) :
    X 0 ≤ b / (1 - q) := by
  have hd : 0 < 1 - q := by linarith
  have hc : b / (1 - q) = q * (b / (1 - q)) + b := by
    field_simp
    ring
  have hiter : ∀ k n : ℕ, X n ≤ b / (1 - q) + q ^ k * M := by
    intro k
    induction k with
    | zero =>
        intro n
        simpa using le_trans (hbound n) (by have : 0 ≤ b / (1 - q) := div_nonneg hb hd.le; linarith)
    | succ k ih =>
        intro n
        have h := hstep n
        have h' := mul_le_mul_of_nonneg_left (ih (n + 1)) hq0
        rw [pow_succ]
        nlinarith [hc]
  have hlim : Filter.Tendsto (fun k : ℕ => b / (1 - q) + q ^ k * M)
      Filter.atTop (nhds (b / (1 - q))) := by
    convert (tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M)) using 1; simp
  exact ge_of_tendsto' hlim (fun k => hiter k 0)

/-- A bounded sequence with geometrically growing errors still has a controlled initial value
when the contraction beats their growth. -/
theorem geometric_growth_backward (η a E B M : ℝ) (X : ℕ → ℝ)
    (hη : 0 ≤ η) (ha : 1 ≤ a) (hqa : η * a < 1)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hX : ∀ n, 0 ≤ X n) (hbound : ∀ n, X n ≤ M)
    (hstep : ∀ n, X n ≤ η * X (n + 1) + E * a ^ n + B) :
    X 0 ≤ (E + B) / (1 - η * a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let Y : ℕ → ℝ := fun n => X n / a ^ n
  have hY : ∀ n, 0 ≤ Y n := fun n => div_nonneg (hX n) (pow_nonneg ha0.le _)
  have hbY : ∀ n, Y n ≤ M := by
    intro n
    dsimp [Y]
    apply (div_le_iff₀ (pow_pos ha0 _)).2
    have han : 1 ≤ a ^ n := one_le_pow₀ ha
    nlinarith [hbound n, mul_nonneg hM (sub_nonneg.mpr han)]
  have hstepY : ∀ n, Y n ≤ (η * a) * Y (n + 1) + (E + B) := by
    intro n
    dsimp [Y]
    have han : 0 < a ^ n := pow_pos ha0 _
    have han1 : 0 < a ^ (n + 1) := pow_pos ha0 _
    have hpow : 1 ≤ a ^ n := one_le_pow₀ ha
    have hb := hstep n
    have hBn : B ≤ B * a ^ n := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
    apply (div_le_iff₀ han).2
    rw [pow_succ] at *
    field_simp
    nlinarith [hb, hBn]
  simpa [Y] using bounded_backward_iteration (η * a) (E + B) M Y
    (mul_nonneg hη ha0.le) hqa (add_nonneg hE hB) hM hbY hstepY

private def interpolationRadius (r R : ℝ) (n : ℕ) : ℝ :=
  R - (R - r) / (2 : ℝ) ^ n

private theorem interpolationRadius_zero (r R : ℝ) : interpolationRadius r R 0 = r := by
  simp [interpolationRadius]

private theorem interpolationRadius_lt_outer (r R : ℝ) (hrR : r < R) (n : ℕ) :
    interpolationRadius r R n < R := by
  dsimp [interpolationRadius]
  have hd : 0 < R - r := sub_pos.mpr hrR
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  exact sub_lt_self _ (div_pos hd hp)

private theorem interpolationRadius_lower (r R : ℝ) (hrR : r < R) (n : ℕ) :
    r ≤ interpolationRadius r R n := by
  dsimp [interpolationRadius]
  have hd : 0 ≤ R - r := sub_nonneg.mpr hrR.le
  have hp : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h := div_le_self hd hp
  linarith

private theorem interpolationRadius_gap (r R : ℝ) (n : ℕ) :
    interpolationRadius r R (n + 1) - interpolationRadius r R n =
      (R - r) / (2 : ℝ) ^ (n + 1) := by
  dsimp [interpolationRadius]
  rw [pow_succ]
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private theorem interpolationRadius_gap_power (r R κ : ℝ) (hrR : r < R)
    (n : ℕ) :
    (interpolationRadius r R (n + 1) - interpolationRadius r R n) ^ (-κ) =
      ((R - r) / 2) ^ (-κ) * ((2 : ℝ) ^ κ) ^ n := by
  rw [interpolationRadius_gap]
  have hd : 0 ≤ R - r := sub_nonneg.mpr hrR.le
  have h2 : 0 ≤ (2 : ℝ) ^ n := by positivity
  have heq : (R - r) / (2 : ℝ) ^ (n + 1) =
      ((R - r) / 2) * ((2 : ℝ)⁻¹) ^ n := by
    rw [pow_succ, inv_pow]
    field_simp
  rw [heq, Real.mul_rpow (div_nonneg hd (by norm_num)) (by positivity)]
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  rw [Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
  rw [← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  rw [show -(↑n * -κ) = κ * (n : ℝ) by ring]
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]


/-- Radius iteration on a fixed dyadic chain. The finite outer bound controls the
terminal remainder; the coefficient is chosen to beat the gap power. -/
theorem radius_interpolation_iteration (κ A B M r R η : ℝ) (F : ℝ → ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (_hr : 0 < r) (hrR : r < R)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / (2 * (2 : ℝ) ^ κ))
    (hF : ∀ t, r ≤ t → t < R → 0 ≤ F t)
    (hbound : ∀ t, r ≤ t → t < R → F t ≤ M)
    (hstep : ∀ x y, r ≤ x → x < y → y < R →
      F x ≤ η * F y + A * (y - x) ^ (-κ) + B) :
    F r ≤ 2 * (A * ((R - r) / 2) ^ (-κ) + B) := by
  let a : ℝ := (2 : ℝ) ^ κ
  let E : ℝ := A * ((R - r) / 2) ^ (-κ)
  let X : ℕ → ℝ := fun n => F (interpolationRadius r R n)
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) hκ
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hηa : η * a ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hηsmall ha0.le
    dsimp [a] at *
    have hne : (2 : ℝ) ^ κ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp at hh
    linarith
  have hqa : η * a < 1 := by linarith
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg hA (Real.rpow_nonneg (by linarith : 0 ≤ (R - r) / 2) _)
  have hX : ∀ n, 0 ≤ X n := by
    intro n
    exact hF _ (interpolationRadius_lower r R hrR n)
      (interpolationRadius_lt_outer r R hrR n)
  have hboundX : ∀ n, X n ≤ M := by
    intro n
    exact hbound _ (interpolationRadius_lower r R hrR n)
      (interpolationRadius_lt_outer r R hrR n)
  have hstepX : ∀ n, X n ≤ η * X (n + 1) + E * a ^ n + B := by
    intro n
    have hx : r ≤ interpolationRadius r R n := interpolationRadius_lower r R hrR n
    have hy : interpolationRadius r R (n + 1) < R := interpolationRadius_lt_outer r R hrR _
    have hxy : interpolationRadius r R n < interpolationRadius r R (n + 1) := by
      have hgap := interpolationRadius_gap r R n
      have hd : 0 < R - r := sub_pos.mpr hrR
      have hp : 0 < (2 : ℝ) ^ (n + 1) := by positivity
      linarith [div_pos hd hp]
    have hh := hstep _ _ hx hxy hy
    simpa [X, E, a, interpolationRadius_gap_power r R κ hrR n, mul_assoc] using hh
  have hmain := geometric_growth_backward η a E B M X hη ha hqa hE hB hM
    hX hboundX hstepX
  have hden : 0 < 1 - η * a := by linarith
  have hnum : 0 ≤ E + B := add_nonneg hE hB
  have hfinal : (E + B) / (1 - η * a) ≤ 2 * (E + B) := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hnum (by linarith : 0 ≤ 1 - 2 * η * a)]
  simpa [X, E, interpolationRadius_zero] using hmain.trans hfinal

/-- Young absorption for the square-root interpolation estimate, with the data term kept. -/
theorem sqrt_interpolation_absorb (F H L D C ε : ℝ)
    (_hF : 0 ≤ F) (hH : 0 ≤ H) (hL : 0 ≤ L) (_hD : 0 ≤ D)
    (_hC : 0 ≤ C) (hε : 0 < ε)
    (h : F ≤ C * (Real.sqrt (H * L) + D)) :
    F ≤ ε * H + C ^ 2 * L / (4 * ε) + C * D := by
  have hs : (Real.sqrt (H * L)) ^ 2 = H * L := Real.sq_sqrt (mul_nonneg hH hL)
  have hHs : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH
  have hLs : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL
  have hprod : Real.sqrt H * Real.sqrt L = Real.sqrt (H * L) :=
    (Real.sqrt_mul hH _).symm
  have hbase : 4 * ε * (C * Real.sqrt (H * L)) ≤
      4 * ε ^ 2 * H + C ^ 2 * L := by
    rw [← hprod]
    nlinarith [sq_nonneg (2 * ε * Real.sqrt H - C * Real.sqrt L)]
  have hyoung : C * Real.sqrt (H * L) ≤ ε * H + C ^ 2 * L / (4 * ε) := by
    calc
      C * Real.sqrt (H * L) ≤ (4 * ε ^ 2 * H + C ^ 2 * L) / (4 * ε) :=
        (le_div_iff₀ (by positivity : 0 < 4 * ε)).2 (by nlinarith [hbase])
      _ = ε * H + C ^ 2 * L / (4 * ε) := by field_simp
  nlinarith
/-- The abstract L²-to-L¹ upgrade: `G` is the L² quantity, `L` the
larger-cylinder L¹ quantity, `F` the L∞ quantity, and `D` the other data.
The scale exponent survives Young absorption and radius iteration. -/
theorem local_bound_L1_of_L2 (κ C D L M r R : ℝ)
    (F G : ℝ → ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hr : 0 < r) (hrR : r < R)
    (hF : ∀ t, r ≤ t → t < R → 0 ≤ F t)
    (hbound : ∀ t, r ≤ t → t < R → F t ≤ M)
    (hG : ∀ t, r ≤ t → t < R → 0 ≤ G t)
    (hinterp : ∀ t, r ≤ t → t < R → (G t) ^ 2 ≤ F t * L)
    (hestimate : ∀ x y, r ≤ x → x < y → y < R →
      F x ≤ C * ((y - x) ^ (-(κ / 2)) * G y + D)) :
    F r ≤ 2 * ((C ^ 2 * L / (4 * (1 / (2 * (2 : ℝ) ^ κ)))) *
      ((R - r) / 2) ^ (-κ) + C * D) := by
  let η : ℝ := 1 / (2 * (2 : ℝ) ^ κ)
  let A : ℝ := C ^ 2 * L / (4 * η)
  let B : ℝ := C * D
  have ha : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos (by norm_num) _
  have hη : 0 < η := by dsimp [η]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := mul_nonneg hC hD
  have hstep : ∀ x y, r ≤ x → x < y → y < R →
      F x ≤ η * F y + A * (y - x) ^ (-κ) + B := by
    intro x y hx hxy hy
    have hgap : 0 < y - x := sub_pos.mpr hxy
    have hp : 0 ≤ (y - x) ^ (-(κ / 2)) := Real.rpow_nonneg hgap.le _
    have hpow : ((y - x) ^ (-(κ / 2))) ^ 2 = (y - x) ^ (-κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgap.le]
      congr 1
      ring
    have hscale : (y - x) ^ (-(κ / 2)) * G y ≤
        Real.sqrt (F y * (L * (y - x) ^ (-κ))) := by
      apply (Real.le_sqrt (mul_nonneg hp (hG y (le_trans hx hxy.le) hy))
        (mul_nonneg (hF y (le_trans hx hxy.le) hy)
          (mul_nonneg hL (Real.rpow_nonneg hgap.le _)))).2
      calc
        ((y - x) ^ (-(κ / 2)) * G y) ^ 2 =
            ((y - x) ^ (-(κ / 2))) ^ 2 * (G y) ^ 2 := by ring
        _ ≤ ((y - x) ^ (-(κ / 2))) ^ 2 * (F y * L) :=
          mul_le_mul_of_nonneg_left (hinterp y (le_trans hx hxy.le) hy) (sq_nonneg _)
        _ = F y * (L * (y - x) ^ (-κ)) := by rw [hpow]; ring
    have hroot : F x ≤ C * (Real.sqrt (F y * (L * (y - x) ^ (-κ))) + D) :=
      (hestimate x y hx hxy hy).trans
        (mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_le_add_right hscale D) hC)
    have hyoung := sqrt_interpolation_absorb (F x) (F y)
      (L * (y - x) ^ (-κ)) D C η (hF x hx (hxy.trans hy))
      (hF y (le_trans hx hxy.le) hy)
      (mul_nonneg hL (Real.rpow_nonneg hgap.le _)) hD hC hη hroot
    convert hyoung using 1; dsimp [A, B]; ring
  simpa [A, B, η] using radius_interpolation_iteration κ A B M r R η F
    hκ hA hB hM hr hrR hη.le (le_refl _) hF hbound hstep

end MathLeanDirichletHeatKernelBounds.Internal
