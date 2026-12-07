/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ModifiedTailBallMasses
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.MorreyTailDepthScaling
import Mathlib.Analysis.SpecificLimits.Basic

/-! Sum the homogeneous and correction parts of the modified tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

private theorem rpow_nat_geometric {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) (a : ℝ) :
    (θ ^ j) ^ a = (θ ^ a) ^ j := by
  rw [← Real.rpow_natCast θ j, ← Real.rpow_mul hθ, mul_comm (j : ℝ) a,
    Real.rpow_mul hθ, Real.rpow_natCast]

/-- The weighted child modified tail is controlled by the actual annular
ball masses with the homogeneous Morrey power and the correction budget.
The parent tail is retained at its original cutoff radius. -/
theorem morrey_modified_tail_annuli_bound_exists
    {d : ℕ} (hd : 0 < d) {s σ ε θ C : ℝ} (hs : 0 < s)
    (hσ : 0 ≤ σ) (hσs : σ < s) (hε : 0 < ε) (hθ : 1 < θ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (P R ρ D H G T : ℝ), 0 < P → 0 < R → 0 < ρ → ρ ≤ R → ρ ≤ P →
        0 ≤ D → 0 ≤ H → 0 ≤ G → 0 ≤ T →
      ∀ (m : ℕ), θ ^ m * ρ = P →
      ∀ (B : Set (Space d)), MeasurableSet B → ∀ (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ),
        let p := (d : ℝ) + 2 * s
        let b (j : ℕ) := θ ^ j * ρ
        modifiedTail s σ B (P / θ) x₀ u t ≤ ENNReal.ofReal T →
        (∀ j < m, (∫⁻ x in ball x₀ (b j), ENNReal.ofReal |u (t, x)|) ≤
          ENNReal.ofReal (C * ((max (b j) D) ^ s * (b j) ^ (-2 * s) *
            ((b j) / P) ^ (p - ε) * H + (max R D) ^ s * R ^ (-2 * s) * G))) →
        ENNReal.ofReal ((max ρ D) ^ (-s) * ρ ^ p) *
          modifiedTail s σ B (ρ / θ) x₀ u t ≤
          ENNReal.ofReal (C' * ((ρ / P) ^ (p - ε) *
            (H + (max P D) ^ (-s) * P ^ p * T) + G)) := by
  let a := 2 * s - σ
  let hExp := σ - s - ε
  let gExp := -((d : ℝ) + a)
  let q₁ := θ ^ hExp
  let q₂ := θ ^ gExp
  have hθ₀ : 0 < θ := zero_lt_one.trans hθ
  have ha : 0 < a := by dsimp only [a]; linarith
  have he₁ : hExp < 0 := by dsimp only [hExp]; linarith
  have he₂ : gExp < 0 := by
    dsimp only [gExp]
    linarith only [ha, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hq₁ : 0 < q₁ := Real.rpow_pos_of_pos hθ₀ _
  have hq₂ : 0 < q₂ := Real.rpow_pos_of_pos hθ₀ _
  have hq₁' : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hθ he₁
  have hq₂' : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hθ he₂
  let c := C * θ ^ (d : ℝ)
  let C' := c * ((1 - q₁)⁻¹ + (1 - q₂)⁻¹) + 1
  have hc : 0 < c := mul_pos hC (Real.rpow_pos_of_pos hθ₀ _)
  have hC₁ : 0 ≤ (1 - q₁)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq₁'.le)
  have hC₂ : 0 ≤ (1 - q₂)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq₂'.le)
  have hC' : 0 < C' := add_pos_of_nonneg_of_pos (by dsimp only [c]; positivity) one_pos
  refine ⟨C', hC', ?_⟩
  intro P R ρ D H G T hP hR hρ hρR hρP hD hH hG hT m hm B hB x₀ u t p b hTail hMass
  let w := (max ρ D) ^ (-s) * ρ ^ p
  let X := (ρ / P) ^ (p - ε) * H
  let Y := (ρ / P) ^ (p - ε) * ((max P D) ^ (-s) * P ^ p * T)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hρdiv : 0 < ρ / θ := div_pos hρ hθ₀
  have hOuter : θ ^ m * (ρ / θ) = P / θ := by rw [← mul_div_assoc, hm]
  have hRatio : (ρ / θ) / (P / θ) = ρ / P := by field_simp [hθ₀.ne', hP.ne']
  have hScaleRatio : (ρ / P) ^ a * w ≤ (ρ / P) ^ (p - ε) * ((max P D) ^ (-s) * P ^ p) := by
    have he := morrey_depth_weight_radius_le (p := p) hs.le hρ hP hρP hD
    have he' := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (div_nonneg hρ.le hP.le) a)
    rw [← mul_assoc ((ρ / P) ^ a) ((ρ / P) ^ (p - s)),
      ← Real.rpow_add (div_pos hρ hP)] at he'
    exact he'.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hP) ((div_le_one hP).2 hρP)
        (by dsimp only [a]; linarith)) (by positivity))
  have hFar : ENNReal.ofReal w * (ENNReal.ofReal ((ρ / P) ^ a) *
      modifiedTail s σ B (P / θ) x₀ u t) ≤ ENNReal.ofReal Y := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTail bot_le) bot_le).trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal w), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hScaleRatio hT).trans_eq (by dsimp only [Y]; ring)
  let E (j : ℕ) := c * (q₁ ^ j * X + q₂ ^ j * G)
  have hE (j : ℕ) : 0 ≤ E j := by dsimp only [E]; positivity
  have hShell (j : ℕ) (hj : j ∈ Finset.range m) :
      ENNReal.ofReal w *
        (ENNReal.ofReal ((ρ / θ) ^ a * (θ ^ j * (ρ / θ)) ^ (-((d : ℝ) + a))) *
          ∫⁻ x in ball x₀ (θ ^ (j + 1) * (ρ / θ)), ENNReal.ofReal |u (t, x)|) ≤
        ENNReal.ofReal (E j) := by
    have hb : 0 < b j := mul_pos (pow_pos hθ₀ _) hρ
    have hbEq : θ ^ (j + 1) * (ρ / θ) = b j := by
      dsimp only [b]
      rw [pow_succ]
      field_simp [hθ₀.ne']
    have hcj : 1 ≤ θ ^ j := one_le_pow₀ hθ.le
    let A₁ := (max (b j) D) ^ s * (b j) ^ (-2 * s) * (b j / P) ^ (p - ε)
    let A₂ := (max R D) ^ s * R ^ (-2 * s)
    let K := ρ ^ a * (b j) ^ (-((d : ℝ) + a))
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
    have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
    have he₁' : w * K * A₁ ≤ q₁ ^ j * (ρ / P) ^ (p - ε) := by
      rw [← rpow_nat_geometric hθ₀.le j hExp, mul_comm ((θ ^ j) ^ hExp)]
      simpa only [w, K, A₁, mul_assoc] using
        morrey_homogeneous_annular_coefficient_le (s := s) (σ := σ) (ε := ε)
          (r := ρ) (R := P) (D := D) d hs.le hρ hP hcj hD
    have he₂' : w * K * A₂ ≤ q₂ ^ j := by
      rw [← rpow_nat_geometric hθ₀.le j gExp]
      simpa only [w, K, A₂, mul_assoc] using
        morrey_correction_annular_coefficient_le (s := s) (σ := σ)
          (r := ρ) (R := R) (D := D) d hs.le hρ hR hρR hcj hD
    rw [hbEq, morrey_annulus_inner_radius_factor d hρ hθ₀ j]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hMass j (Finset.mem_range.mp hj)) bot_le) bot_le).trans ?_
    rw [mul_assoc (θ ^ (d : ℝ)) (ρ ^ a)]
    change ENNReal.ofReal w * (ENNReal.ofReal (θ ^ (d : ℝ) * K) *
      ENNReal.ofReal (C * (A₁ * H + A₂ * G))) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ θ ^ (d : ℝ) * K), ← ENNReal.ofReal_mul hw]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = c * ((w * K * A₁) * H + (w * K * A₂) * G) := by dsimp only [c]; ring
      _ ≤ c * ((q₁ ^ j * (ρ / P) ^ (p - ε)) * H + q₂ ^ j * G) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right he₁' hH) (mul_le_mul_of_nonneg_right he₂' hG)) hc.le
      _ = E j := by dsimp only [E, X]; ring
  have hTailSplit := modifiedTail_le_geometric_ball_masses
    hd hs hσ hσs hρdiv hθ B hB x₀ m u t
  dsimp only at hTailSplit
  rw [hOuter, hRatio] at hTailSplit
  have hBefore : ENNReal.ofReal w * modifiedTail s σ B (ρ / θ) x₀ u t ≤
      (∑ j ∈ Finset.range m, ENNReal.ofReal (E j)) + ENNReal.ofReal Y := by
    refine (mul_le_mul_of_nonneg_left hTailSplit bot_le).trans ?_
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum hShell) hFar
  have hSum₁ : ∑ j ∈ Finset.range m, q₁ ^ j ≤ (1 - q₁)⁻¹ := by
    rw [← (hasSum_geometric_of_lt_one hq₁.le hq₁').tsum_eq]
    exact (summable_geometric_of_lt_one hq₁.le hq₁').sum_le_tsum _ fun j _ => pow_nonneg hq₁.le _
  have hSum₂ : ∑ j ∈ Finset.range m, q₂ ^ j ≤ (1 - q₂)⁻¹ := by
    rw [← (hasSum_geometric_of_lt_one hq₂.le hq₂').tsum_eq]
    exact (summable_geometric_of_lt_one hq₂.le hq₂').sum_le_tsum _ fun j _ => pow_nonneg hq₂.le _
  refine hBefore.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hE j),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hE j) hY]
  apply ENNReal.ofReal_le_ofReal
  have he : ∑ j ∈ Finset.range m, E j ≤ c * ((1 - q₁)⁻¹ * X + (1 - q₂)⁻¹ * G) := by
    dsimp only [E]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hSum₁ hX) (mul_le_mul_of_nonneg_right hSum₂ hG)) hc.le
  have hSum : 0 ≤ X + Y + G := by positivity
  calc
    _ ≤ c * ((1 - q₁)⁻¹ * X + (1 - q₂)⁻¹ * G) + Y := add_le_add he le_rfl
    _ ≤ c * ((1 - q₁)⁻¹ * (X + Y + G) + (1 - q₂)⁻¹ * (X + Y + G)) + (X + Y + G) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith) hC₁)
        (mul_le_mul_of_nonneg_left (by linarith) hC₂)) hc.le) (by linarith)
    _ = _ := by dsimp only [C', X, Y]; ring

end MathLeanDirichletHeatKernelBounds.Internal
