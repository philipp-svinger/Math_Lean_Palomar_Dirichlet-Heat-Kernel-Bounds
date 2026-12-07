/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedPowerCoercivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar cutoff inequality for signed powers, including endpoint secants and cutoff errors. See
Step 2 in Byun2023. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem signed_power_cutoff_rpow_factor (x p : ℝ) (hx : 0 ≤ x) (hp : 0 < p) :
    x ^ p = x ^ (p - 1) * x := by
  calc
    x ^ p = x ^ ((p - 1) + 1) := by congr 1; ring
    _ = x ^ (p - 1) * x ^ (1 : ℝ) :=
      Real.rpow_add' hx (by linarith : (p - 1) + 1 ≠ 0)
    _ = x ^ (p - 1) * x := by rw [Real.rpow_one]

private theorem signed_power_cutoff_nonnegative_secant (p x y : ℝ)
    (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 * x ^ (p - 1) ≤ 2 * ((x - y) * (x ^ p - y ^ p)) := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hppos : 0 < p := by linarith
  rcases le_total y x with hyx | hxy
  · have hmono : y ^ (p - 1) ≤ x ^ (p - 1) :=
      Real.rpow_le_rpow hy hyx hp0
    have hgap : (x - y) * x ^ (p - 1) ≤ x ^ p - y ^ p := by
      rw [signed_power_cutoff_rpow_factor x p hx hppos,
        signed_power_cutoff_rpow_factor y p hy hppos]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr hmono)]
    have hprod : 0 ≤ (x - y) * (x ^ p - y ^ p) :=
      mul_nonneg (sub_nonneg.mpr hyx)
        (le_trans (mul_nonneg (sub_nonneg.mpr hyx) (Real.rpow_nonneg hx _)) hgap)
    calc
      (x - y) ^ 2 * x ^ (p - 1) =
          (x - y) * ((x - y) * x ^ (p - 1)) := by ring
      _ ≤ (x - y) * (x ^ p - y ^ p) :=
        mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hyx)
      _ ≤ 2 * ((x - y) * (x ^ p - y ^ p)) := by nlinarith only [hprod]
  · have hmono : x ^ (p - 1) ≤ y ^ (p - 1) :=
      Real.rpow_le_rpow hx hxy hp0
    have hgap : (y - x) * x ^ (p - 1) ≤ y ^ p - x ^ p := by
      rw [signed_power_cutoff_rpow_factor y p hy hppos,
        signed_power_cutoff_rpow_factor x p hx hppos]
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr hmono)]
    have hprod : 0 ≤ (y - x) * (y ^ p - x ^ p) :=
      mul_nonneg (sub_nonneg.mpr hxy)
        (le_trans (mul_nonneg (sub_nonneg.mpr hxy) (Real.rpow_nonneg hx _)) hgap)
    calc
      (x - y) ^ 2 * x ^ (p - 1) =
          (y - x) * ((y - x) * x ^ (p - 1)) := by ring
      _ ≤ (y - x) * (y ^ p - x ^ p) :=
        mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hxy)
      _ ≤ 2 * ((x - y) * (x ^ p - y ^ p)) := by
        have heq : (y - x) * (y ^ p - x ^ p) =
            (x - y) * (x ^ p - y ^ p) := by ring
        rw [← heq]
        nlinarith only [hprod]

private theorem signed_power_cutoff_opposite_secant (p x y : ℝ)
    (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 2 * x ^ (p - 1) ≤ 2 * ((x + y) * (x ^ p + y ^ p)) := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hppos : 0 < p := by linarith
  rcases le_total x y with hxy | hyx
  · have hmono : x ^ (p - 1) ≤ y ^ (p - 1) :=
      Real.rpow_le_rpow hx hxy hp0
    have hsum : x + y ≤ 2 * y := by linarith
    have hstep : (x + y) * x ^ (p - 1) ≤ 2 * y ^ p := by
      calc
        (x + y) * x ^ (p - 1) ≤ (2 * y) * x ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hx _)
        _ ≤ (2 * y) * y ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 * y ^ p := by
          rw [signed_power_cutoff_rpow_factor y p hy hppos]
          ring
    have hstep' : (x + y) * x ^ (p - 1) ≤ 2 * (x ^ p + y ^ p) :=
      le_trans hstep (by nlinarith [Real.rpow_nonneg hx p])
    calc
      (x + y) ^ 2 * x ^ (p - 1) =
          (x + y) * ((x + y) * x ^ (p - 1)) := by ring
      _ ≤ (x + y) * (2 * (x ^ p + y ^ p)) :=
        mul_le_mul_of_nonneg_left hstep' (add_nonneg hx hy)
      _ = 2 * ((x + y) * (x ^ p + y ^ p)) := by ring
  · have hsum : x + y ≤ 2 * x := by linarith
    have hstep : (x + y) * x ^ (p - 1) ≤ 2 * x ^ p := by
      calc
        (x + y) * x ^ (p - 1) ≤ (2 * x) * x ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hx _)
        _ = 2 * x ^ p := by
          rw [signed_power_cutoff_rpow_factor x p hx hppos]
          ring
    have hstep' : (x + y) * x ^ (p - 1) ≤ 2 * (x ^ p + y ^ p) :=
      le_trans hstep (by nlinarith [Real.rpow_nonneg hy p])
    calc
      (x + y) ^ 2 * x ^ (p - 1) =
          (x + y) * ((x + y) * x ^ (p - 1)) := by ring
      _ ≤ (x + y) * (2 * (x ^ p + y ^ p)) :=
        mul_le_mul_of_nonneg_left hstep' (add_nonneg hx hy)
      _ = 2 * ((x + y) * (x ^ p + y ^ p)) := by ring

private theorem signed_power_cutoff_G_nonnegative (p a : ℝ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) :
    |a| ^ (p - 1) * a = |a| ^ p := by
  rw [abs_of_nonneg ha]
  exact (signed_power_cutoff_rpow_factor a p ha (by linarith)).symm

private theorem signed_power_cutoff_G_nonpositive (p a : ℝ)
    (hp : 1 ≤ p) (ha : a ≤ 0) :
    |a| ^ (p - 1) * a = -|a| ^ p := by
  rw [abs_of_nonpos ha]
  have hfactor := signed_power_cutoff_rpow_factor (-a) p (neg_nonneg.mpr ha)
    (by linarith : 0 < p)
  calc
    (-a) ^ (p - 1) * a = -((-a) ^ (p - 1) * (-a)) := by ring
    _ = -((-a) ^ p) := by rw [← hfactor]

private theorem signed_power_cutoff_nonnegative_power_secant (p a b : ℝ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 * a ^ (p - 1) ≤ 2 * ((a - b) * (a ^ p - b ^ p)) :=
  signed_power_cutoff_nonnegative_secant p a b hp ha hb

private theorem signed_power_cutoff_endpoint_secant (p a b : ℝ) (hp : 1 ≤ p) :
    (a - b) ^ 2 * |a| ^ (p - 1) ≤
      2 * ((a - b) * (|a| ^ (p - 1) * a - |b| ^ (p - 1) * b)) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have h := signed_power_cutoff_nonnegative_power_secant p a b hp ha hb
      rw [signed_power_cutoff_G_nonnegative p a hp ha,
        signed_power_cutoff_G_nonnegative p b hp hb]
      simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using h
    · have hb' : b ≤ 0 := le_of_not_ge hb
      have h := signed_power_cutoff_opposite_secant p a (-b) hp ha
        (neg_nonneg.mpr hb')
      rw [signed_power_cutoff_G_nonnegative p a hp ha,
        signed_power_cutoff_G_nonpositive p b hp hb']
      convert h using 1 <;>
        simp only [abs_of_nonneg ha, abs_of_nonpos hb'] <;> ring
  · have ha' : a ≤ 0 := le_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have h := signed_power_cutoff_opposite_secant p (-a) b hp
        (neg_nonneg.mpr ha') hb
      rw [signed_power_cutoff_G_nonpositive p a hp ha',
        signed_power_cutoff_G_nonnegative p b hp hb]
      convert h using 1 <;>
        simp only [abs_of_nonpos ha', abs_of_nonneg hb] <;> ring
    · have hb' : b ≤ 0 := le_of_not_ge hb
      have h := signed_power_cutoff_nonnegative_secant p (-a) (-b) hp
        (neg_nonneg.mpr ha') (neg_nonneg.mpr hb')
      rw [signed_power_cutoff_G_nonpositive p a hp ha',
        signed_power_cutoff_G_nonpositive p b hp hb']
      convert h using 1 <;>
        simp only [abs_of_nonpos ha', abs_of_nonpos hb'] <;> ring

private theorem signed_power_cutoff_abs_G (p a : ℝ) (hp : 1 ≤ p) :
    |(|a| ^ (p - 1) * a)| = |a| ^ p := by
  have hnonneg : 0 ≤ |a| ^ (p - 1) :=
    Real.rpow_nonneg (abs_nonneg a) _
  calc
    |(|a| ^ (p - 1) * a)| = |a| ^ (p - 1) * |a| := by
      rw [abs_mul, abs_of_nonneg hnonneg]
    _ = |a| ^ p :=
      (signed_power_cutoff_rpow_factor |a| p (abs_nonneg a) (by linarith)).symm

private theorem signed_power_cutoff_abs_endpoint (p a b : ℝ) (hp : 1 ≤ p) :
    |(a - b) * (|a| ^ (p - 1) * a)| ≤
      2 * (|a| ^ (p + 1) + |b| ^ (p + 1)) := by
  let x : ℝ := |a|
  let y : ℝ := |b|
  have hx : 0 ≤ x := by dsimp [x]; exact abs_nonneg a
  have hy : 0 ≤ y := by dsimp [y]; exact abs_nonneg b
  have hppos : 0 < p := by linarith
  have hqpos : 0 < p + 1 := by linarith
  have hfactorX := signed_power_cutoff_rpow_factor x (p + 1) hx hqpos
  have hfactorY := signed_power_cutoff_rpow_factor y (p + 1) hy hqpos
  have hexpX : (p + 1) - 1 = p := by ring
  have hexpY : (p + 1) - 1 = p := by ring
  rw [hexpX] at hfactorX
  rw [hexpY] at hfactorY
  have haLower : -|a| ≤ a := by
    have h := neg_le_neg (le_abs_self (-a))
    simpa only [abs_neg, neg_neg] using h
  have hbLower : -|b| ≤ b := by
    have h := neg_le_neg (le_abs_self (-b))
    simpa only [abs_neg, neg_neg] using h
  have hsub : |a - b| ≤ x + y := by
    rw [abs_sub_le_iff]
    constructor <;> dsimp [x, y] <;> linarith [haLower, hbLower,
      le_abs_self a, le_abs_self b]
  have hpower : x ^ p * (x + y) ≤ 2 * (x ^ (p + 1) + y ^ (p + 1)) := by
    rcases le_total y x with hyx | hxy
    · have hsum : x + y ≤ 2 * x := by linarith
      calc
        x ^ p * (x + y) ≤ x ^ p * (2 * x) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hx _)
        _ = 2 * (x ^ p * x) := by ring
        _ = 2 * x ^ (p + 1) := by rw [← hfactorX]
        _ ≤ 2 * (x ^ (p + 1) + y ^ (p + 1)) :=
          by nlinarith [Real.rpow_nonneg hy (p + 1)]
    · have hmono : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hxy (by linarith)
      have hsum : x + y ≤ 2 * y := by linarith
      have hfirst : x ^ p * (x + y) ≤ y ^ p * (x + y) :=
        mul_le_mul_of_nonneg_right hmono (add_nonneg hx hy)
      have hsecond : y ^ p * (x + y) ≤ y ^ p * (2 * y) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hy _)
      calc
        x ^ p * (x + y) ≤ y ^ p * (2 * y) := le_trans hfirst hsecond
        _ = 2 * (y ^ p * y) := by ring
        _ = 2 * y ^ (p + 1) := by rw [← hfactorY]
        _ ≤ 2 * (x ^ (p + 1) + y ^ (p + 1)) :=
          by nlinarith [Real.rpow_nonneg hx (p + 1)]
  calc
    |(a - b) * (|a| ^ (p - 1) * a)| =
        |a - b| * |(|a| ^ (p - 1) * a)| := by rw [abs_mul]
    _ ≤ (x + y) * x ^ p := by
      rw [signed_power_cutoff_abs_G p a hp]
      dsimp [x, y]
      exact mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg (abs_nonneg a) p)
    _ = x ^ p * (x + y) := by ring
    _ ≤ 2 * (x ^ (p + 1) + y ^ (p + 1)) := hpower

private theorem signed_power_cutoff_V_sq (p a : ℝ) (hp : 1 ≤ p) :
    (|a| ^ ((p - 1) / 2) * a) ^ 2 = |a| ^ (p + 1) := by
  let z : ℝ := |a|
  let r : ℝ := (p - 1) / 2
  have hz : 0 ≤ z := by dsimp [z]; exact abs_nonneg a
  have ha2 : a ^ 2 = z ^ (2 : ℝ) := by
    simpa only [z, Real.rpow_two] using (sq_abs a).symm
  have hrpow : (z ^ r) ^ 2 = z ^ (r * 2) :=
    (Real.rpow_mul_natCast hz r 2).symm
  have hexp : r * 2 + 2 = p + 1 := by dsimp [r]; ring
  have hsum : r * 2 + 2 ≠ 0 := by rw [hexp]; linarith
  calc
    (z ^ r * a) ^ 2 = (z ^ r) ^ 2 * a ^ 2 := by ring
    _ = z ^ (r * 2) * z ^ (2 : ℝ) := by rw [hrpow, ha2]
    _ = z ^ (r * 2 + 2) := (Real.rpow_add' hz hsum).symm
    _ = z ^ (p + 1) := by rw [hexp]
    _ = |a| ^ (p + 1) := by rfl

private theorem signed_power_cutoff_G_sq (p a : ℝ) (hp : 1 ≤ p) :
    (|a| ^ (p - 1) * a) ^ 2 = |a| ^ (p - 1) * |a| ^ (p + 1) := by
  let z : ℝ := |a|
  have hz : 0 ≤ z := by dsimp [z]; exact abs_nonneg a
  have ha2 : a ^ 2 = z ^ (2 : ℝ) := by
    simpa only [z, Real.rpow_two] using (sq_abs a).symm
  have hexp : (p - 1) * 2 + 2 = 2 * p := by ring
  have hsum : (p - 1) * 2 + 2 ≠ 0 := by rw [hexp]; nlinarith only [hp]
  have hpowr : (z ^ (p - 1)) ^ 2 = z ^ ((p - 1) * 2) :=
    (Real.rpow_mul_natCast hz (p - 1) 2).symm
  have htwo : z ^ (2 * p) = z ^ (p - 1) * z ^ (p + 1) := by
    calc
      z ^ (2 * p) = z ^ ((p - 1) + (p + 1)) := by congr 1; ring
      _ = z ^ (p - 1) * z ^ (p + 1) :=
        Real.rpow_add' hz (by nlinarith only [hp] : (p - 1) + (p + 1) ≠ 0)
  calc
    (z ^ (p - 1) * a) ^ 2 = (z ^ (p - 1)) ^ 2 * a ^ 2 := by ring
    _ = z ^ ((p - 1) * 2) * z ^ (2 : ℝ) := by rw [hpowr, ha2]
    _ = z ^ ((p - 1) * 2 + 2) := (Real.rpow_add' hz hsum).symm
    _ = z ^ (2 * p) := by rw [hexp]
    _ = z ^ (p - 1) * z ^ (p + 1) := htwo
    _ = |a| ^ (p - 1) * |a| ^ (p + 1) := by rfl

private theorem signed_power_cutoff_young {E X t d K : ℝ}
    (hE : 0 ≤ E) (hX : 0 ≤ X) (_ht : 0 ≤ t) (_hd : 0 ≤ d)
    (hK : K ^ 2 ≤ 2 * E * X) :
    -(t ^ 2 * E / 2 + 4 * d ^ 2 * X) ≤ 2 * t * d * K := by
  have hscale : (2 * t * d * K) ^ 2 ≤ 8 * t ^ 2 * d ^ 2 * E * X := by
    have h := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 4 * t ^ 2 * d ^ 2)
    nlinarith only [h]
  have hAM : 8 * t ^ 2 * d ^ 2 * E * X ≤
      (t ^ 2 * E / 2 + 4 * d ^ 2 * X) ^ 2 := by
    nlinarith only [sq_nonneg (t ^ 2 * E / 2 - 4 * d ^ 2 * X)]
  have hsq : (2 * t * d * K) ^ 2 ≤ (t ^ 2 * E / 2 + 4 * d ^ 2 * X) ^ 2 :=
    hscale.trans hAM
  have hsum : 0 ≤ t ^ 2 * E / 2 + 4 * d ^ 2 * X := by positivity
  have habs : |2 * t * d * K| ≤ t ^ 2 * E / 2 + 4 * d ^ 2 * X := by
    apply (sq_le_sq₀ (abs_nonneg _) hsum).mp
    simpa only [sq_abs] using hsq
  have hlow : -|2 * t * d * K| ≤ 2 * t * d * K := neg_abs_le _
  linarith

private theorem signed_power_cutoff_ordered (p a b tauA tauB : ℝ)
    (hp : 1 ≤ p) (htauB : 0 ≤ tauB) (horder : tauB ≤ tauA) :
    (1 / (4 * (p + 1))) *
        (tauA * (|a| ^ ((p - 1) / 2) * a) -
          tauB * (|b| ^ ((p - 1) / 2) * b)) ^ 2 ≤
      (a - b) *
          (tauA ^ 2 * (|a| ^ (p - 1) * a) -
            tauB ^ 2 * (|b| ^ (p - 1) * b)) +
        16 * (tauA - tauB) ^ 2 * (|a| ^ (p + 1) + |b| ^ (p + 1)) := by
  let va : ℝ := |a| ^ ((p - 1) / 2) * a
  let vb : ℝ := |b| ^ ((p - 1) / 2) * b
  let ga : ℝ := |a| ^ (p - 1) * a
  let gb : ℝ := |b| ^ (p - 1) * b
  let e0 : ℝ := (a - b) * (ga - gb)
  let k : ℝ := (a - b) * ga
  let x : ℝ := |a| ^ (p + 1)
  let y : ℝ := |b| ^ (p + 1)
  let t : ℝ := tauB
  let d : ℝ := tauA - tauB
  let c : ℝ := 1 / (p + 1)
  change (1 / (4 * (p + 1))) * (tauA * va - tauB * vb) ^ 2 ≤
    (a - b) * (tauA ^ 2 * ga - tauB ^ 2 * gb) + 16 * d ^ 2 * (x + y)
  have ht : 0 ≤ t := by dsimp [t]; exact htauB
  have hd : 0 ≤ d := by dsimp [d]; exact sub_nonneg.mpr horder
  have hcpos : 0 < c := by
    dsimp [c]
    exact signed_power_coercivity_coefficient_pos p hp
  have hden : 0 < p + 1 := by linarith
  have hcoeff : 1 / (4 * (p + 1)) = c / 4 := by
    dsimp [c]
    field_simp [hden.ne']
  have hcle : c ≤ 1 / 2 := by
    dsimp [c]
    have hden : 0 < p + 1 := by linarith
    rw [div_le_iff₀ hden]
    nlinarith only [hp]
  have hbase : c * (va - vb) ^ 2 ≤ e0 := by
    dsimp [c, va, vb, e0, ga, gb]
    exact signed_power_coercivity p a b hp
  have he0 : 0 ≤ e0 :=
    le_trans (mul_nonneg hcpos.le (sq_nonneg (va - vb))) hbase
  have hx : 0 ≤ x := by dsimp [x]; exact Real.rpow_nonneg (abs_nonneg a) _
  have hy : 0 ≤ y := by dsimp [y]; exact Real.rpow_nonneg (abs_nonneg b) _
  have hsec : (a - b) ^ 2 * |a| ^ (p - 1) ≤ 2 * e0 := by
    simpa only [e0, ga, gb] using signed_power_cutoff_endpoint_secant p a b hp
  have hk2 : k ^ 2 ≤ 2 * e0 * x := by
    have hmul := mul_le_mul_of_nonneg_right hsec
      (Real.rpow_nonneg (abs_nonneg a) (p + 1))
    calc
      k ^ 2 = (a - b) ^ 2 * (|a| ^ (p - 1) * a) ^ 2 := by
        dsimp [k, ga]
        ring
      _ = ((a - b) ^ 2 * |a| ^ (p - 1)) * |a| ^ (p + 1) := by
        rw [signed_power_cutoff_G_sq p a hp]
        ring
      _ ≤ 2 * e0 * x := by
        dsimp [x, e0] at hmul ⊢
        nlinarith only [hmul]
  have hKabs : |k| ≤ 2 * (x + y) := by
    simpa only [k, x, y, ga] using signed_power_cutoff_abs_endpoint p a b hp
  have hklower : -2 * (x + y) ≤ k := by
    have hnegabs : -|k| ≤ k := by
      have h := neg_le_neg (le_abs_self (-k))
      simpa only [abs_neg, neg_neg] using h
    calc
      -2 * (x + y) ≤ -|k| := by linarith
      _ ≤ k := hnegabs
  have hyoung := signed_power_cutoff_young he0 hx ht hd hk2
  have hkscaled : -2 * d ^ 2 * (x + y) ≤ d ^ 2 * k := by
    calc
      -2 * d ^ 2 * (x + y) = d ^ 2 * (-2 * (x + y)) := by ring
      _ ≤ d ^ 2 * k := mul_le_mul_of_nonneg_left hklower (sq_nonneg d)
  have htau : tauA = t + d := by dsimp [t, d]; ring
  have hexpand : (a - b) * (tauA ^ 2 * ga - tauB ^ 2 * gb) =
      t ^ 2 * e0 + 2 * t * d * k + d ^ 2 * k := by
    rw [htau]
    dsimp [t, d, e0, k]
    ring
  have henergy : t ^ 2 * e0 / 2 - 6 * d ^ 2 * x - 2 * d ^ 2 * y ≤
      (a - b) * (tauA ^ 2 * ga - tauB ^ 2 * gb) := by
    rw [hexpand]
    nlinarith only [hyoung, hkscaled]
  have hwid :
      tauA * va - tauB * vb = t * (va - vb) + d * va := by
    rw [htau]
    dsimp [t, d]
    ring
  have hwsq : (tauA * va - tauB * vb) ^ 2 ≤
      2 * t ^ 2 * (va - vb) ^ 2 + 2 * d ^ 2 * x := by
    have hsq : (t * (va - vb) + d * va) ^ 2 ≤
        2 * (t * (va - vb)) ^ 2 + 2 * (d * va) ^ 2 := by
      nlinarith only [sq_nonneg (t * (va - vb) - d * va)]
    have hva := signed_power_cutoff_V_sq p a hp
    have hvscale := mul_le_mul_of_nonneg_left hva.le (sq_nonneg d)
    rw [hwid]
    nlinarith only [hsq, hvscale]
  have hbaseScaled : c * t ^ 2 * (va - vb) ^ 2 ≤ t ^ 2 * e0 := by
    have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg t)
    nlinarith only [hmul]
  have hwsqScaled :
      (1 / (4 * (p + 1))) * (tauA * va - tauB * vb) ^ 2 ≤
        (c / 2) * t ^ 2 * (va - vb) ^ 2 + (c / 2) * d ^ 2 * x := by
    rw [hcoeff]
    have hmul := mul_le_mul_of_nonneg_left hwsq (by positivity : 0 ≤ c / 4)
    nlinarith only [hmul]
  have hcHalf : c / 2 ≤ (1 : ℝ) / 4 := by nlinarith only [hcle]
  have hdx : 0 ≤ d ^ 2 * x := mul_nonneg (sq_nonneg d) hx
  have hcy : 0 ≤ d ^ 2 * y := mul_nonneg (sq_nonneg d) hy
  have herrorX : (c / 2) * d ^ 2 * x ≤ (1 / 4) * d ^ 2 * x := by
    calc
      (c / 2) * d ^ 2 * x = (c / 2) * (d ^ 2 * x) := by ring
      _ ≤ (1 / 4) * (d ^ 2 * x) :=
        mul_le_mul_of_nonneg_right hcHalf hdx
      _ = (1 / 4) * d ^ 2 * x := by ring
  have hbaseHalf :
      (c / 2) * t ^ 2 * (va - vb) ^ 2 ≤ t ^ 2 * e0 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg t)
    nlinarith only [hmul]
  calc
    (1 / (4 * (p + 1))) * (tauA * va - tauB * vb) ^ 2
        ≤ (c / 2) * t ^ 2 * (va - vb) ^ 2 + (c / 2) * d ^ 2 * x :=
      hwsqScaled
    _ ≤ t ^ 2 * e0 / 2 + (1 / 4) * d ^ 2 * x :=
      add_le_add hbaseHalf herrorX
    _ ≤ (t ^ 2 * e0 / 2 - 6 * d ^ 2 * x - 2 * d ^ 2 * y) +
          16 * d ^ 2 * (x + y) := by
      nlinarith only [hdx, hcy]
    _ ≤ (a - b) * (tauA ^ 2 * ga - tauB ^ 2 * gb) +
          16 * d ^ 2 * (x + y) := by
      nlinarith only [henergy]

/-- Signed-power coercivity with two nonnegative cutoff weights. For every
p ≥ 1 the cutoff-gradient loss is bounded by an explicit multiple of the
(p+1)-power endpoint masses; the theorem makes no upper-bound assumption on
either cutoff. -/
theorem signed_power_cutoff_coercivity (p a b tauA tauB : ℝ)
    (hp : 1 ≤ p) (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB) :
    (1 / (4 * (p + 1))) *
        (tauA * (|a| ^ ((p - 1) / 2) * a) -
          tauB * (|b| ^ ((p - 1) / 2) * b)) ^ 2 ≤
      (a - b) *
          (tauA ^ 2 * (|a| ^ (p - 1) * a) -
            tauB ^ 2 * (|b| ^ (p - 1) * b)) +
        16 * (tauA - tauB) ^ 2 * (|a| ^ (p + 1) + |b| ^ (p + 1)) := by
  rcases le_total tauB tauA with hBA | hAB
  · exact signed_power_cutoff_ordered p a b tauA tauB hp htauB hBA
  · have h := signed_power_cutoff_ordered p b a tauB tauA hp htauA hAB
    convert h using 1 <;> ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end

