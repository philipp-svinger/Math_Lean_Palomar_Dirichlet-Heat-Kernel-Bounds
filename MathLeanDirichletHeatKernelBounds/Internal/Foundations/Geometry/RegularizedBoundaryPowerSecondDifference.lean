/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local quadratic error of a regularized distance raised to a
bounded positive power. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set

private theorem rpow_unit_linear_error {p t : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (ht : |t - 1| ≤ 1 / 2) :
    |t ^ p - 1 - p * (t - 1)| ≤ 8 * |t - 1| ^ 2 := by
  let I := Icc (1 / 2 : ℝ) (3 / 2)
  let J := Icc (min 1 t) (max 1 t)
  have hJ : J ⊆ I := by
    intro v hv
    have hh := abs_le.mp ht
    exact ⟨(le_min (by norm_num) (by linarith only [hh.1])).trans hv.1,
      hv.2.trans (max_le (by norm_num) (by linarith only [hh.2]))⟩
  have hOne : (1 : ℝ) ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hT : t ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  let g (v : ℝ) := p * v ^ (p - 1)
  have hg (v : ℝ) (hv : v ∈ J) :
      HasDerivWithinAt g (p * ((p - 1) * v ^ (p - 2))) J v := by
    have hv₀ : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hJ hv).1
    have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hv₀.ne')).const_mul p
    simpa only [show p - 1 - 1 = p - 2 by ring, g] using h.hasDerivWithinAt (s := J)
  have hgBound (v : ℝ) (hv : v ∈ J) : ‖p * ((p - 1) * v ^ (p - 2))‖ ≤ 8 := by
    have hv₁ : (1 / 2 : ℝ) ≤ v := (hJ hv).1
    have hpow : v ^ (p - 2) ≤ 4 := by
      calc
        _ ≤ (1 / 2 : ℝ) ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hv₁ (sub_nonpos.mpr hp₂)
        _ ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 4 := by norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_two]
    have habs : |p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hv₁]) _)]
    calc
      _ ≤ 2 * (1 * 4) := mul_le_mul hp₂
        (mul_le_mul habs hpow (Real.rpow_nonneg (by linarith only [hv₁]) _) zero_le_one)
        (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hSlope (v : ℝ) (hv : v ∈ J) : |g v - p| ≤ 8 * |t - 1| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg hgBound (convex_Icc _ _) hOne hv
    have hgOne : g 1 = p := by simp [g]
    rw [hgOne, Real.norm_eq_abs, Real.norm_eq_abs] at h
    have hdist : |v - 1| ≤ |t - 1| := by
      rcases le_total 1 t with h | h
      · have hlow := hv.1
        have hupp := hv.2
        change min 1 t ≤ v at hlow
        change v ≤ max 1 t at hupp
        rw [min_eq_left h] at hlow
        rw [max_eq_right h] at hupp
        rw [abs_of_nonneg (sub_nonneg.mpr hlow), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      · have hlow := hv.1
        have hupp := hv.2
        change min 1 t ≤ v at hlow
        change v ≤ max 1 t at hupp
        rw [min_eq_right h] at hlow
        rw [max_eq_left h] at hupp
        rw [abs_of_nonpos (sub_nonpos.mpr hupp), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith
    exact h.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  let f (v : ℝ) := v ^ p - 1 - p * (v - 1)
  have hf (v : ℝ) (hv : v ∈ J) : HasDerivWithinAt f (g v - p) J v := by
    have hv₀ : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hJ hv).1
    have hLine := ((hasDerivAt_id v).sub_const 1).const_mul p
    have h := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hv₀.ne')).sub_const 1).sub hLine
    have hF := (h.hasDerivWithinAt (s := J)).congr_of_mem (f₁ := f) (fun _ _ => rfl) hv
    simpa only [id_eq, mul_one, g] using hF
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun v hv => by simpa only [Real.norm_eq_abs] using hSlope v hv)
    (convex_Icc _ _) hOne hT
  have hfOne : f 1 = 0 := by simp [f]
  rw [hfOne, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

private theorem rpow_linear_error {p a b : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 < a) (hb : 0 ≤ b) (hNear : |b - a| / a ≤ 1 / 2) :
    |b ^ p - a ^ p - a ^ p * p * ((b - a) / a)| ≤
      8 * a ^ p * (|b - a| / a) ^ 2 := by
  have hArg : b / a - 1 = (b - a) / a := by field_simp
  have habs : |b / a - 1| = |b - a| / a := by rw [hArg, abs_div, abs_of_pos ha]
  have h := rpow_unit_linear_error hp hp₂ (habs ▸ hNear)
  have hMul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le p)
  rw [habs, hArg, Real.div_rpow hb ha.le] at hMul
  have hEq : a ^ p * (b ^ p / a ^ p - 1 - p * ((b - a) / a)) =
      b ^ p - a ^ p - a ^ p * p * ((b - a) / a) := by
    field_simp [(Real.rpow_pos_of_pos ha p).ne']
  rw [← hEq, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le p)]
  exact hMul.trans_eq (by ring)

/-- For all powers in `[0,2]`, the regularized-distance quadratic estimate
retains the central height and the square of the relative displacement. -/
theorem regularized_boundaryDistance_power_secondDifference
    {d : ℕ} {Ω : Set (Space d)} {δ : Space d → ℝ} {C p : ℝ}
    (hΩ : IsOpen Ω) (hExt : Ωᶜ.Nonempty) (hC : 0 ≤ C)
    (hLip : LipschitzWith 2 δ)
    (hCompare : ∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y)
    (hQuad : ∀ x ∈ Ω, ∀ h : Space d, ‖h‖ ≤ boundaryDistance Ω x / 6 →
      |δ (x + h) + δ (x - h) - (δ x + δ x)| ≤ C * ‖h‖ ^ 2 / boundaryDistance Ω x)
    (hp : 0 ≤ p) (hp₂ : p ≤ 2) {x : Space d} (hx : x ∈ Ω)
    (h : Space d) (hh : ‖h‖ ≤ boundaryDistance Ω x / 6) :
    |δ (x + h) ^ p + δ (x - h) ^ p - (δ x ^ p + δ x ^ p)| ≤
      (3 * C + 144) * δ x ^ p * (‖h‖ / boundaryDistance Ω x) ^ 2 := by
  let D := boundaryDistance Ω x
  let a := δ x
  let b := δ (x + h)
  let c := δ (x - h)
  let V := a ^ p
  have hD : 0 < D := boundaryDistance_pos hΩ hExt hx
  have haD : (2 / 3 : ℝ) * D ≤ a := hCompare x
  have ha : 0 < a := (mul_pos (by norm_num) hD).trans_le haD
  have hV : 0 ≤ V := Real.rpow_nonneg ha.le _
  have hδ (y : Space d) : 0 ≤ δ y := (mul_nonneg (by norm_num)
    (boundaryDistance_nonneg Ω y)).trans (hCompare y)
  have hb : |b - a| ≤ 2 * ‖h‖ := by
    simpa [a, b, dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul (x + h) x
  have hc : |c - a| ≤ 2 * ‖h‖ := by
    simpa [a, c, dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul (x - h) x
  have hRelative {u : ℝ} (hu : |u - a| ≤ 2 * ‖h‖) : |u - a| / a ≤ 1 / 2 :=
    (div_le_iff₀ ha).2 (by linarith only [hu, hh, haD])
  have hScale {u : ℝ} (hu : |u - a| ≤ 2 * ‖h‖) :
      |u - a| / a ≤ 3 * (‖h‖ / D) := by
    apply (div_le_iff₀ ha).2
    have hMul := mul_le_mul_of_nonneg_left haD (by positivity : 0 ≤ 3 * (‖h‖ / D))
    calc
      _ ≤ 2 * ‖h‖ := hu
      _ = (3 * (‖h‖ / D)) * ((2 / 3 : ℝ) * D) := by field_simp
      _ ≤ _ := hMul
  have hSquare {u : ℝ} (hu : |u - a| ≤ 2 * ‖h‖) :
      8 * V * (|u - a| / a) ^ 2 ≤ 72 * V * (‖h‖ / D) ^ 2 := by
    have hpw := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) ha.le) (hScale hu) 2
    calc
      _ ≤ 8 * V * (3 * (‖h‖ / D)) ^ 2 := mul_le_mul_of_nonneg_left hpw (by positivity)
      _ = _ := by ring
  have hB := (rpow_linear_error hp hp₂ ha (hδ (x + h)) (hRelative hb)).trans (hSquare hb)
  have hR := (rpow_linear_error hp hp₂ ha (hδ (x - h)) (hRelative hc)).trans (hSquare hc)
  have hSum : |b + c - (a + a)| ≤ C * ‖h‖ ^ 2 / D := hQuad x hx h hh
  have hLin : |V * p * ((b + c - (a + a)) / a)| ≤
      3 * C * V * (‖h‖ / D) ^ 2 := by
    have hScaleD : 1 / a ≤ (3 / 2 : ℝ) / D := by
      apply (div_le_div_iff₀ ha hD).2
      linarith only [haD]
    rw [abs_mul, abs_mul, abs_of_nonneg hV, abs_of_nonneg hp, abs_div, abs_of_pos ha,
      div_eq_mul_inv]
    calc
      _ ≤ V * 2 * ((C * ‖h‖ ^ 2 / D) * ((3 / 2 : ℝ) / D)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp₂ hV)
          (mul_le_mul hSum (by simpa only [one_div] using hScaleD) (inv_nonneg.mpr ha.le)
            (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  let e₁ := b ^ p - V - V * p * ((b - a) / a)
  let e₂ := c ^ p - V - V * p * ((c - a) / a)
  change |b ^ p + c ^ p - (V + V)| ≤ _
  calc
    _ = |(e₁ + e₂) + V * p * ((b + c - (a + a)) / a)| := by
      congr 1
      dsimp only [e₁, e₂]
      ring
    _ ≤ |e₁| + |e₂| + |V * p * ((b + c - (a + a)) / a)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := (add_le_add (add_le_add hB hR) hLin).trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal
