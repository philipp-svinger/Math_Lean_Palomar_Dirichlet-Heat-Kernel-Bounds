/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IterationGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact dyadic geometry between arbitrary two radii in `[1/2,7/8]`. -/

@[expose] public section
open Filter
open scoped Topology
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Nested radii starting at the midpoint and tending to the supplied inner
radius. The spatial gaps retain the original radius difference. Levels and
parabolic windows are literal functions, with no global carrier definitions. -/
theorem unit_nested_iteration_geometry (rho sigma N : ℝ)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 7 / 8) (hN : 0 < N) :
    let g : ℝ := sigma - rho
    let dyadic : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    let radius : ℕ → ℝ := fun n => rho + g * dyadic (n + 1)
    let mid : ℕ → ℝ := fun n => (radius n + radius (n + 1)) / 2
    let level : ℕ → ℝ := fun n => N + N * (1 - dyadic n)
    0 < g ∧ g ≤ 3 / 8 ∧ radius 0 = (rho + sigma) / 2 ∧
    (∀ n,
      rho < radius (n + 1) ∧ radius (n + 1) < mid n ∧ mid n < radius n ∧
      radius n < sigma ∧ sigma < 1 ∧
      radius n - radius (n + 1) = g * dyadic (n + 2) ∧
      radius n - mid n = g * dyadic (n + 3) ∧
      N ≤ level n ∧ level n < level (n + 1) ∧ level (n + 1) < 2 * N ∧
      level (n + 1) - level n = N * dyadic (n + 1)) ∧
    (∀ s : ℝ, 0 < s → ∀ n,
      Set.Ioo (-(rho ^ (2 * s))) 0 ⊆ Set.Ioo (-(radius n ^ (2 * s))) 0 ∧
      Set.Ioo (-(radius (n + 1) ^ (2 * s))) 0 ⊆ Set.Ioo (-(mid n ^ (2 * s))) 0 ∧
      Set.Ioo (-(mid n ^ (2 * s))) 0 ⊆ Set.Ioo (-(radius n ^ (2 * s))) 0 ∧
      Set.Ioo (-(radius n ^ (2 * s))) 0 ⊆ Set.Ioo (-(sigma ^ (2 * s))) 0 ∧
      Set.Ioo (-(sigma ^ (2 * s))) 0 ⊆ Set.Ioo (-1) 0) ∧
    Tendsto radius atTop (nhds rho) ∧ Tendsto level atTop (nhds (2 * N)) := by
  intro g dyadic radius mid level
  have hg : 0 < g := sub_pos.mpr hrs
  have hgThreeEighths : g ≤ 3 / 8 := by dsimp [g]; linarith only [hhalf, hsigma]
  have hdyadPos (n : ℕ) : 0 < dyadic n := by dsimp [dyadic]; positivity
  have hdyadOne (n : ℕ) : dyadic n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hstep (n : ℕ) : dyadic (n + 1) = dyadic n * (1 / 2 : ℝ) := pow_succ _ _
  have hdyadHalf (n : ℕ) : dyadic (n + 1) ≤ 1 / 2 := by
    rw [hstep]
    exact (mul_le_mul_of_nonneg_right (hdyadOne n) (by norm_num)).trans_eq (by ring)
  have hstart : radius 0 = (rho + sigma) / 2 := by
    dsimp [radius, dyadic, g]
    norm_num
    ring
  have hradiusLower (n : ℕ) : rho < radius n := by
    have hp := mul_pos hg (hdyadPos (n + 1))
    dsimp [radius]
    linarith only [hp]
  have hradiusUpper (n : ℕ) : radius n < sigma := by
    have hm := mul_le_mul_of_nonneg_left (hdyadHalf n) hg.le
    dsimp [radius, g]
    dsimp [g] at hm
    linarith only [hm, hrs]
  have hgap (n : ℕ) : radius n - radius (n + 1) = g * dyadic (n + 2) := by
    change (rho + g * dyadic (n + 1)) - (rho + g * dyadic ((n + 1) + 1)) =
      g * dyadic ((n + 1) + 1)
    rw [hstep (n + 1)]
    ring
  have hdecrease (n : ℕ) : radius (n + 1) < radius n := by
    have hp := mul_pos hg (hdyadPos (n + 2))
    have heq := hgap n
    linarith only [hp, heq]
  have hmidLower (n : ℕ) : radius (n + 1) < mid n := by
    dsimp [mid]
    linarith only [hdecrease n]
  have hmidUpper (n : ℕ) : mid n < radius n := by
    dsimp [mid]
    linarith only [hdecrease n]
  have hmidGap (n : ℕ) : radius n - mid n = g * dyadic (n + 3) := by
    calc
      radius n - mid n = (radius n - radius (n + 1)) / 2 := by dsimp [mid]; ring
      _ = (g * dyadic (n + 2)) / 2 := by rw [hgap]
      _ = g * dyadic (n + 3) := by rw [hstep (n + 2)]; ring
  have original := unit_iteration_geometry N hN
  have hgeometry : ∀ n,
      rho < radius (n + 1) ∧ radius (n + 1) < mid n ∧ mid n < radius n ∧
      radius n < sigma ∧ sigma < 1 ∧
      radius n - radius (n + 1) = g * dyadic (n + 2) ∧
      radius n - mid n = g * dyadic (n + 3) ∧
      N ≤ level n ∧ level n < level (n + 1) ∧ level (n + 1) < 2 * N ∧
      level (n + 1) - level n = N * dyadic (n + 1) := by
    intro n
    have ho := original.1 n
    exact ⟨hradiusLower _, hmidLower _, hmidUpper _, hradiusUpper _,
      hsigma.trans_lt (by norm_num), hgap _, hmidGap _,
      ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1,
      ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2⟩
  have htimeSubset {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (s : ℝ) (hs : 0 < s) :
      Set.Ioo (-(x ^ (2 * s))) 0 ⊆ Set.Ioo (-(y ^ (2 * s))) 0 :=
    Set.Ioo_subset_Ioo (neg_le_neg (Real.rpow_le_rpow hx hxy (by positivity))) le_rfl
  have htime : ∀ s : ℝ, 0 < s → ∀ n,
      Set.Ioo (-(rho ^ (2 * s))) 0 ⊆ Set.Ioo (-(radius n ^ (2 * s))) 0 ∧
      Set.Ioo (-(radius (n + 1) ^ (2 * s))) 0 ⊆ Set.Ioo (-(mid n ^ (2 * s))) 0 ∧
      Set.Ioo (-(mid n ^ (2 * s))) 0 ⊆ Set.Ioo (-(radius n ^ (2 * s))) 0 ∧
      Set.Ioo (-(radius n ^ (2 * s))) 0 ⊆ Set.Ioo (-(sigma ^ (2 * s))) 0 ∧
      Set.Ioo (-(sigma ^ (2 * s))) 0 ⊆ Set.Ioo (-1) 0 := by
    intro s hs n
    have hrho0 : 0 ≤ rho := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf
    have hrnext0 := hrho0.trans (hradiusLower (n + 1)).le
    have hmid0 := hrnext0.trans (hmidLower n).le
    have hrn0 := hrho0.trans (hradiusLower n).le
    have hsigma0 := hrn0.trans (hradiusUpper n).le
    exact ⟨htimeSubset hrho0 (hradiusLower n).le s hs,
      htimeSubset hrnext0 (hmidLower n).le s hs,
      htimeSubset hmid0 (hmidUpper n).le s hs,
      htimeSubset hrn0 (hradiusUpper n).le s hs,
      by simpa only [Real.one_rpow] using
        htimeSubset hsigma0 (hsigma.trans (by norm_num : (7 / 8 : ℝ) ≤ 1)) s hs⟩
  have hdyadLimit : Tendsto dyadic atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshiftLimit : Tendsto (fun n => dyadic (n + 1)) atTop (nhds (0 : ℝ)) := by
    have heq : (fun n => dyadic (n + 1)) = (fun n => dyadic n * (1 / 2 : ℝ)) := funext hstep
    rw [heq]
    simpa only [zero_mul] using hdyadLimit.mul_const (1 / 2 : ℝ)
  have hradiusLimit : Tendsto radius atTop (nhds rho) := by
    have hc : Tendsto (fun _ : ℕ => rho) atTop (nhds rho) := tendsto_const_nhds
    have hgconst : Tendsto (fun _ : ℕ => g) atTop (nhds g) := tendsto_const_nhds
    simpa only [mul_zero, add_zero] using hc.add (hgconst.mul hshiftLimit)
  exact ⟨hg, hgThreeEighths, hstart, hgeometry, htime, hradiusLimit, original.2.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
