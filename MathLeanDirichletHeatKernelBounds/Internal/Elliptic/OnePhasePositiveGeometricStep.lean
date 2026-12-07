/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBufferedGeometricImprovement
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallNormalizedHeight
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.NearestPositiveBallZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pointwise geometric step assembled from the buffered improvement,
nearest-positive-ball, and normalized-height producers. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- Every positive point at the buffered scale has a nearby point with both
strict height growth and a quantitative distance growth bound. -/
theorem onePhase_positive_geometric_step_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ B : ℝ, 2 ≤ B ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ (u : Space d → ℝ) q ∧ (u : Space d → ℝ) q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D →
            (u : Space d → ℝ) 0 = 0 →
            ∀ r : ℝ, 0 < r → r ≤ 1 →
              ∀ x : Space d,
                ‖x‖ < r / (16 * (B + 2)) →
                0 < (u : Space d → ℝ) x →
                ∃ q : Space d, q ∈ ball (0 : Space d) (r / 16) ∧
                  (1 + ε) * (u : Space d → ℝ) x ≤ (u : Space d → ℝ) q ∧
                  c * (dist x q) ^ s ≤
                    (u : Space d → ℝ) q - (u : Space d → ℝ) x := by
  classical
  obtain ⟨B, hB, ε, hε, hbuffer⟩ :=
    onePhase_bounded_buffered_geometric_improvement_exists
      hd hs hs1 hlower hupper M hM
  obtain ⟨cH, hcH, hheight⟩ :=
    onePhase_positive_ball_normalized_height_exists
      hd hs hs1 hlower hupper M hM
  let c : ℝ := ε * cH / (B + 2) ^ s
  have hBplus : 0 < B + 2 := by linarith only [hB]
  have hpowB : 0 < (B + 2) ^ s := Real.rpow_pos_of_pos hBplus s
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos hε hcH) hpowB
  refine ⟨B, hB, ε, hε, c, hc, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange hcontinuous
    hzero r hr hrle x hx hxpos
  let a : ℝ := r / (16 * (B + 2))
  have hden : 0 < 16 * (B + 2) := by positivity
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos hr hden
  have hBa : (B + 2) * a = r / 16 := by
    dsimp [a]
    field_simp [ne_of_gt hBplus]
  have ha_le : a ≤ 1 / 64 := by
    dsimp [a]
    rw [div_le_iff₀ hden]
    nlinarith only [hB, hrle]
  have h2a : 2 * a < 1 / 8 := by
    calc
      2 * a ≤ (B + 2) * a := by nlinarith only [hB, ha]
      _ = r / 16 := hBa
      _ ≤ 1 / 16 := div_le_div_of_nonneg_right hrle (by norm_num)
      _ < 1 / 8 := by norm_num
  have hxsmall : ‖x‖ < a := by simpa only [a] using hx
  have hxnorm : ‖x‖ < 1 / 8 := by
    calc
      ‖x‖ < a := hxsmall
      _ ≤ 1 / 64 := ha_le
      _ < 1 / 8 := by norm_num
  have hxball : x ∈ ball (0 : Space d) (1 / 8 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hxnorm
  obtain ⟨y, hyzero, hδpos, hδle, hyNorm, hinner, hpositive, _, _⟩ :=
    exists_nearest_zero_positive_ball hd (u : Space d → ℝ)
      (hcontinuous.mono hDunit)
      (fun z => (hrange z).1) hzero x hxball hxpos
  let δ : ℝ := dist x y
  have hδpos' : 0 < δ := by simpa only [δ] using hδpos
  have hδnorm : δ ≤ ‖x‖ := by simpa only [δ] using hδle
  have hyball : y ∈ ball (0 : Space d) (1 / 8 : ℝ) := by
    have hx2 : 2 * ‖x‖ < 2 * a := mul_lt_mul_of_pos_left hxsmall (by norm_num)
    have hyNorm' : ‖y‖ < 1 / 8 := lt_of_le_of_lt hyNorm (lt_trans hx2 h2a)
    simpa only [mem_ball, dist_zero_right] using hyNorm'
  have hballD : ball x δ ⊆ D := by
    have hinner' : ball x δ ⊆ ball (0 : Space d) (1 / 4 : ℝ) := by
      simpa only [δ] using hinner
    intro q hq
    apply hDunit
    apply ball_subset_closedBall
    exact ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) (hinner' hq)
  have hpositive' : ∀ q ∈ ball x δ, 0 < (u : Space d → ℝ) q := by
    simpa only [δ] using hpositive
  have hbufferD : B * δ < 1 / 8 := by
    calc
      B * δ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_left hδnorm (le_of_lt (by linarith only [hB]))
      _ < B * a := mul_lt_mul_of_pos_left hxsmall (by linarith only [hB])
      _ ≤ (B + 2) * a := by nlinarith only [hB, ha]
      _ = r / 16 := hBa
      _ ≤ 1 / 16 := div_le_div_of_nonneg_right hrle (by norm_num)
      _ < 1 / 8 := by norm_num
  obtain ⟨q, hqball, hgrowth⟩ :=
    hbuffer K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
      hcontinuous y x hyball hyzero hδpos' hballD hpositive' hbufferD
  have hqdist : dist q y < B * δ := by
    change dist q y < B * δ at hqball
    exact hqball
  have hyqdist : dist y q < B * δ := by
    rw [dist_comm]
    exact hqdist
  have hqNorm : ‖q‖ < r / 16 := by
    have htri : dist q 0 ≤ dist q y + ‖y‖ := by
      have h := dist_triangle q y (0 : Space d)
      simpa only [dist_zero_right] using h
    calc
      ‖q‖ = dist q 0 := by rw [dist_zero_right]
      _ ≤ dist q y + ‖y‖ := htri
      _ < B * δ + 2 * ‖x‖ := add_lt_add_of_lt_of_le hqdist hyNorm
      _ ≤ B * ‖x‖ + 2 * ‖x‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hδnorm (le_of_lt (by linarith only [hB]))) le_rfl
      _ = (B + 2) * ‖x‖ := by ring
      _ < (B + 2) * a := mul_lt_mul_of_pos_left hxsmall hBplus
      _ = r / 16 := hBa
  have hqmem : q ∈ ball (0 : Space d) (r / 16) := by
    change dist q 0 < r / 16
    simpa only [dist_zero_right] using hqNorm
  have hheightRaw :=
    hheight K0 hK D hDopen hDbounded u hminimum
      (fun z => (hrange z).1) hcontinuous x δ hδpos' hballD hpositive'
  have hpow2δ : 0 < (2 * δ) ^ s :=
    Real.rpow_pos_of_pos (by positivity) s
  have hheightDiv : cH ≤ (u : Space d → ℝ) x / ((2 * δ) ^ s) := by
    calc
      cH ≤ ((2 * δ) ^ s)⁻¹ * (u : Space d → ℝ) x := hheightRaw
      _ = (u : Space d → ℝ) x / ((2 * δ) ^ s) := by
        rw [div_eq_mul_inv, mul_comm]
  have hheightMult : cH * (2 * δ) ^ s ≤ (u : Space d → ℝ) x :=
    (le_div_iff₀ hpow2δ).1 hheightDiv
  have hpowDelta : δ ^ s ≤ (2 * δ) ^ s :=
    Real.rpow_le_rpow (le_of_lt hδpos') (by nlinarith only [hδpos']) hs.le
  have hheightDelta : cH * δ ^ s ≤ (u : Space d → ℝ) x := by
    calc
      cH * δ ^ s ≤ cH * (2 * δ) ^ s :=
        mul_le_mul_of_nonneg_left hpowDelta (le_of_lt hcH)
      _ ≤ (u : Space d → ℝ) x := hheightMult
  have hgain : ε * (u : Space d → ℝ) x ≤
      (u : Space d → ℝ) q - (u : Space d → ℝ) x := by
    calc
      ε * (u : Space d → ℝ) x =
          (1 + ε) * (u : Space d → ℝ) x - (u : Space d → ℝ) x := by ring
      _ ≤ (u : Space d → ℝ) q - (u : Space d → ℝ) x :=
        sub_le_sub_right hgrowth _
  have hdistxq : dist x q ≤ (B + 2) * δ := by
    calc
      dist x q ≤ dist x y + dist y q := dist_triangle x y q
      _ ≤ δ + B * δ := add_le_add (le_of_eq rfl) hyqdist.le
      _ ≤ (B + 2) * δ := by nlinarith only [hδpos']
  have hpowxq : (dist x q) ^ s ≤ ((B + 2) * δ) ^ s :=
    Real.rpow_le_rpow (show 0 ≤ dist x q from dist_nonneg) hdistxq hs.le
  have hcancel : c * (B + 2) ^ s = ε * cH := by
    dsimp [c]
    field_simp [ne_of_gt hpowB]
  have hscale : c * (((B + 2) * δ) ^ s) = ε * cH * δ ^ s := by
    calc
      c * (((B + 2) * δ) ^ s) = c * ((B + 2) ^ s * δ ^ s) := by
        rw [Real.mul_rpow (le_of_lt hBplus) (le_of_lt hδpos')]
      _ = (c * (B + 2) ^ s) * δ ^ s := by ring
      _ = ε * cH * δ ^ s := by rw [hcancel]
  have hgeometric : c * (dist x q) ^ s ≤ ε * cH * δ ^ s := by
    calc
      c * (dist x q) ^ s ≤ c * (((B + 2) * δ) ^ s) :=
        mul_le_mul_of_nonneg_left hpowxq hc.le
      _ = ε * cH * δ ^ s := hscale
  refine ⟨q, hqmem, hgrowth, ?_⟩
  calc
    c * (dist x q) ^ s ≤ ε * cH * δ ^ s := hgeometric
    _ = ε * (cH * δ ^ s) := by ring
    _ ≤ ε * (u : Space d → ℝ) x := mul_le_mul_of_nonneg_left hheightDelta hε.le
    _ ≤ (u : Space d → ℝ) q - (u : Space d → ℝ) x := hgain

end MathLeanDirichletHeatKernelBounds.Internal
