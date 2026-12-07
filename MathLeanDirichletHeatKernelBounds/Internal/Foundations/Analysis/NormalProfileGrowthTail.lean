/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary properties of the literal normal-coordinate lift of an actual
one-dimensional profile.  The profile itself is supplied by the separate
one-dimensional barrier theorem. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Lift a one-dimensional halfline profile along a unit normal.  The same
one-dimensional constants give the power and Hölder bounds, and the actual
subcritical-growth theorem supplies the finite ambient weighted tail. -/
theorem normal_profile_lift_growth_tail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (b : Space 1 → ℝ) (c C : ℝ) (_hc : 0 < c) (hC : 0 < C)
    (hbcont : Continuous b)
    (hbnonneg : ∀ x, 0 ≤ b x)
    (hbzero : ∀ x, x (0 : Fin 1) ≤ 0 → b x = 0)
    (hbmono : ∀ x y : Space 1, x (0 : Fin 1) ≤ y (0 : Fin 1) → b x ≤ b y)
    (hbholder : ∀ x y : Space 1,
      |b x - b y| ≤ C * (dist x y) ^ s)
    (hbpower : ∀ x : Space 1, 0 < x (0 : Fin 1) →
      c * (x (0 : Fin 1)) ^ s ≤ b x ∧ b x ≤ C * (x (0 : Fin 1)) ^ s) :
    let B : Space d → ℝ := fun x =>
      b (PiLp.single 2 (0 : Fin 1) ⟪x, ν⟫_ℝ)
    Continuous B ∧
      (∀ x, 0 ≤ B x) ∧
      (∀ x, ⟪x, ν⟫_ℝ ≤ 0 → B x = 0) ∧
      (∀ x y, ⟪x, ν⟫_ℝ ≤ ⟪y, ν⟫_ℝ → B x ≤ B y) ∧
      (∀ x, 0 < ⟪x, ν⟫_ℝ →
        c * (⟪x, ν⟫_ℝ) ^ s ≤ B x ∧ B x ≤ C * (⟪x, ν⟫_ℝ) ^ s) ∧
      (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
      weightedTailNorm s B < ⊤ := by
  dsimp only
  let q : Space d → ℝ := fun x => ⟪x, ν⟫_ℝ
  let j : ℝ → Space 1 := fun t => PiLp.single 2 (0 : Fin 1) t
  let B : Space d → ℝ := fun x => b (j (q x))
  change Continuous B ∧
    (∀ x, 0 ≤ B x) ∧
    (∀ x, q x ≤ 0 → B x = 0) ∧
    (∀ x y, q x ≤ q y → B x ≤ B y) ∧
    (∀ x, 0 < q x → c * (q x) ^ s ≤ B x ∧ B x ≤ C * (q x) ^ s) ∧
    (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
    weightedTailNorm s B < ⊤
  have hqcont : Continuous q := by
    dsimp [q]
    exact continuous_id.inner continuous_const
  have hjcoord (t : ℝ) : j t (0 : Fin 1) = t := by
    dsimp [j]
    simp
  have hjnorm (t : ℝ) : ‖j t‖ = |t| := by
    dsimp [j]
    simp [PiLp.norm_single]
  have hjsub (t u : ℝ) : j t - j u = j (t - u) := by
    dsimp [j]
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  have hjdist (t u : ℝ) : dist (j t) (j u) = |t - u| := by
    rw [dist_eq_norm, hjsub t u, hjnorm]
  have hjlip : LipschitzWith 1 j := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [hjdist]
    simp [Real.dist_eq]
  have hjcont : Continuous j := hjlip.continuous
  have hBcont : Continuous B := by
    change Continuous (fun x => b (j (q x)))
    exact hbcont.comp (hjcont.comp hqcont)
  have hBnonneg : ∀ x, 0 ≤ B x := by
    intro x
    change 0 ≤ b (j (q x))
    exact hbnonneg _
  have hBzero : ∀ x, q x ≤ 0 → B x = 0 := by
    intro x hx
    change b (j (q x)) = 0
    apply hbzero
    simpa only [hjcoord] using hx
  have hBmono : ∀ x y, q x ≤ q y → B x ≤ B y := by
    intro x y hxy
    change b (j (q x)) ≤ b (j (q y))
    exact hbmono (j (q x)) (j (q y)) (by simpa only [hjcoord] using hxy)
  have hBpower : ∀ x, 0 < q x →
      c * (q x) ^ s ≤ B x ∧ B x ≤ C * (q x) ^ s := by
    intro x hx
    have hcoord : 0 < j (q x) (0 : Fin 1) := by
      simpa only [hjcoord] using hx
    have hp := hbpower (j (q x)) hcoord
    simpa only [B, hjcoord] using hp
  have hqsub (x y : Space d) : q x - q y = ⟪x - y, ν⟫_ℝ := by
    dsimp [q]
    have h := (innerSL ℝ ν).map_sub x y
    simpa only [innerSL_apply_apply, real_inner_comm] using h.symm
  have hqdiff (x y : Space d) : |q x - q y| ≤ ‖x - y‖ := by
    rw [hqsub]
    calc
      |⟪x - y, ν⟫_ℝ| ≤ ‖x - y‖ * ‖ν‖ := abs_real_inner_le_norm _ _
      _ = ‖x - y‖ := by rw [hν]; ring
  have hBholder : ∀ x y, |B x - B y| ≤ C * (dist x y) ^ s := by
    intro x y
    change |b (j (q x)) - b (j (q y))| ≤ C * (dist x y) ^ s
    calc
      |b (j (q x)) - b (j (q y))| ≤
          C * (dist (j (q x)) (j (q y))) ^ s := hbholder _ _
      _ = C * |q x - q y| ^ s := by rw [hjdist]
      _ ≤ C * (dist x y) ^ s := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [dist_eq_norm]
        exact Real.rpow_le_rpow (abs_nonneg _) (hqdiff x y) hs0.le
  have hqnorm (x : Space d) : q x ≤ ‖x‖ := by
    calc
      q x ≤ |q x| := le_abs_self _
      _ ≤ ‖x‖ * ‖ν‖ := by
        simpa only [q] using abs_real_inner_le_norm x ν
      _ = ‖x‖ := by rw [hν]; ring
  have hgrowthPoint : ∀ x, |B x| ≤ C * (1 + ‖x‖) ^ s := by
    intro x
    by_cases hx : 0 < q x
    · have hqpow : (q x) ^ s ≤ ‖x‖ ^ s :=
        Real.rpow_le_rpow hx.le (hqnorm x) hs0.le
      have hnormpow : ‖x‖ ^ s ≤ (1 + ‖x‖) ^ s :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith [norm_nonneg x]) hs0.le
      calc
        |B x| = B x := abs_of_nonneg (hBnonneg x)
        _ ≤ C * (q x) ^ s := (hBpower x hx).2
        _ ≤ C * ‖x‖ ^ s := mul_le_mul_of_nonneg_left hqpow hC.le
        _ ≤ C * (1 + ‖x‖) ^ s := mul_le_mul_of_nonneg_left hnormpow hC.le
    · have hx' : q x ≤ 0 := le_of_not_gt hx
      have hzero := hBzero x hx'
      have hnonneg : 0 ≤ C * (1 + ‖x‖) ^ s := by positivity
      simpa [hzero] using hnonneg
  have hBmeas : AEMeasurable B (volume : Measure (Space d)) :=
    hBcont.measurable.aemeasurable
  have hgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |B x| ≤ C * (1 + ‖x‖) ^ s :=
    Filter.Eventually.of_forall hgrowthPoint
  have hβ : s < 2 * s := by linarith [hs0]
  have htail := weightedTailNorm_lt_top_of_ae_subcritical_growth
    hd s s C hs0 (le_of_lt hs0) hβ hC.le hBmeas hgrowth
  exact ⟨hBcont, hBnonneg, hBzero, hBmono, hBpower, hBholder, htail⟩

end MathLeanDirichletHeatKernelBounds.Internal
