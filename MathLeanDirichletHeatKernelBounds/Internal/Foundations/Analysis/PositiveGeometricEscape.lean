/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite positive-start stopping argument for a geometrically growing
metric iteration with a subadditive power cost.
-/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A positive start with geometric growth cannot remain in a bounded ball.
The stopped iteration records the first eligible successor at each step and
stays fixed after leaving the eligible set. -/
theorem exists_positive_geometric_escape
    {X : Type*} [MetricSpace X] (o : X)
    {s a b eps c U : ℝ} {u : X → ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps) (hc : 0 ≤ c)
    (hU : ∀ x ∈ Metric.ball o a, u x ≤ U)
    (x0 : X) (hx0 : x0 ∈ Metric.ball o (a / 2)) (hu0 : 0 < u x0)
    (hsucc : ∀ x ∈ Metric.ball o a, 0 < u x →
      ∃ y ∈ Metric.ball o b,
        (1 + eps) * u x ≤ u y ∧ c * (dist x y) ^ s ≤ u y - u x) :
    ∃ y ∈ Metric.ball o b, a ≤ dist y o ∧ c * (a / 2) ^ s ≤ u y := by
  classical
  let γ : ℝ := 1 + eps
  have hγ : 1 < γ := by
    dsimp [γ]
    linarith
  have hγpos : 0 < γ := lt_trans zero_lt_one hγ
  let successor : X → X := fun x =>
    if hx : x ∈ Metric.ball o a ∧ 0 < u x then
      Classical.choose (hsucc x hx.1 hx.2)
    else x
  have hsuccessor_spec (x : X) (hx : x ∈ Metric.ball o a) (hux : 0 < u x) :
      successor x ∈ Metric.ball o b ∧
        γ * u x ≤ u (successor x) ∧
        c * (dist x (successor x)) ^ s ≤ u (successor x) - u x := by
    dsimp [successor]
    rw [dite_eq_left ⟨hx, hux⟩]
    simpa [γ] using Classical.choose_spec (hsucc x hx hux)
  have hsuccessor_stop (x : X)
      (hnot : ¬ (x ∈ Metric.ball o a ∧ 0 < u x)) :
      successor x = x := by
    dsimp [successor]
    rw [dite_eq_right hnot]
  let z : ℕ → X := Nat.rec x0 (fun _ x => successor x)
  have hx0b : x0 ∈ Metric.ball o b := by
    apply Metric.mem_ball.mpr
    have hx0dist : dist x0 o < a / 2 := Metric.mem_ball.mp hx0
    have hhalf : a / 2 ≤ b := by
      linarith
    exact lt_of_lt_of_le hx0dist hhalf
  have hzstate : ∀ n, z n ∈ Metric.ball o b ∧ 0 < u (z n) := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa [z] using hx0b
        · simpa [z] using hu0
    | succ n ih =>
        change successor (z n) ∈ Metric.ball o b ∧ 0 < u (successor (z n))
        by_cases h : z n ∈ Metric.ball o a ∧ 0 < u (z n)
        · rcases hsuccessor_spec (z n) h.1 h.2 with ⟨hy, hgrow, _⟩
          refine ⟨hy, ?_⟩
          exact lt_of_lt_of_le (mul_pos hγpos h.2) (by simpa [γ] using hgrow)
        · rw [hsuccessor_stop (z n) h]
          exact ih
  have hgrowth_all :
      (∀ n, z n ∈ Metric.ball o a) → ∀ n, γ ^ n * u x0 ≤ u (z n) := by
    intro hinside n
    induction n with
    | zero =>
        simp [z]
    | succ n ih =>
        change γ ^ (n + 1) * u x0 ≤ u (successor (z n))
        have hspec := hsuccessor_spec (z n) (hinside n) (hzstate n).2
        calc
          γ ^ (n + 1) * u x0 = γ * (γ ^ n * u x0) := by
            rw [pow_succ]
            ring
          _ ≤ γ * u (z n) := mul_le_mul_of_nonneg_left ih hγpos.le
          _ ≤ u (successor (z n)) := by simpa [γ] using hspec.2.1
  have hexit : ∃ n, z n ∉ Metric.ball o a := by
    by_contra hNoExit
    have hinside : ∀ n, z n ∈ Metric.ball o a := by
      intro n
      by_contra hn
      exact hNoExit ⟨n, hn⟩
    have hlarge : ∀ᶠ n : ℕ in Filter.atTop, U / u x0 < γ ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt hγ).eventually_gt_atTop _
    obtain ⟨n, hlargeN⟩ := hlarge.exists
    have hpowlarge : U < γ ^ n * u x0 := (div_lt_iff₀ hu0).mp hlargeN
    have hlower := hgrowth_all hinside n
    have hupper := hU (z n) (hinside n)
    linarith
  have hvariation : ∀ n, c * (dist x0 (z n)) ^ s ≤ u (z n) - u x0 := by
    intro n
    induction n with
    | zero =>
        simp [z, ne_of_gt hs]
    | succ n ih =>
        change c * (dist x0 (successor (z n))) ^ s ≤
          u (successor (z n)) - u x0
        by_cases h : z n ∈ Metric.ball o a ∧ 0 < u (z n)
        · rcases hsuccessor_spec (z n) h.1 h.2 with ⟨_, _, hinc⟩
          have htriangle :
              dist x0 (successor (z n)) ≤
                dist x0 (z n) + dist (z n) (successor (z n)) :=
            dist_triangle x0 (z n) (successor (z n))
          calc
            c * (dist x0 (successor (z n))) ^ s ≤
                c * (dist x0 (z n) + dist (z n) (successor (z n))) ^ s := by
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (x := dist x0 (successor (z n)))
                  (y := dist x0 (z n) + dist (z n) (successor (z n))) (z := s)
                  dist_nonneg htriangle hs.le) hc
            _ ≤ c * ((dist x0 (z n)) ^ s +
                (dist (z n) (successor (z n))) ^ s) := by
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_add_le_add_rpow (p := s) (a := dist x0 (z n))
                  (b := dist (z n) (successor (z n))) dist_nonneg dist_nonneg hs.le hs1) hc
            _ = c * (dist x0 (z n)) ^ s +
                c * (dist (z n) (successor (z n))) ^ s := by ring
            _ ≤ (u (z n) - u x0) +
                (u (successor (z n)) - u (z n)) := add_le_add ih hinc
            _ = u (successor (z n)) - u x0 := by ring
        · rw [hsuccessor_stop (z n) h]
          exact ih
  obtain ⟨n, hnotin⟩ := hexit
  have houtside : a ≤ dist (z n) o := by
    have hnotlt : ¬ dist (z n) o < a := by
      simpa only [Metric.mem_ball] using hnotin
    exact le_of_not_gt hnotlt
  have hx0dist : dist x0 o < a / 2 := Metric.mem_ball.mp hx0
  have htriangle : dist (z n) o ≤ dist (z n) x0 + dist x0 o :=
    dist_triangle (z n) x0 o
  have hseparation : a / 2 ≤ dist x0 (z n) := by
    rw [← dist_comm (z n) x0]
    linarith
  have hhalf_nonneg : 0 ≤ a / 2 := by linarith
  have hpower : (a / 2) ^ s ≤ (dist x0 (z n)) ^ s :=
    Real.rpow_le_rpow (x := a / 2) (y := dist x0 (z n)) (z := s)
      hhalf_nonneg hseparation hs.le
  have hscaled : c * (a / 2) ^ s ≤ c * (dist x0 (z n)) ^ s :=
    mul_le_mul_of_nonneg_left hpower hc
  have hfinal : c * (a / 2) ^ s ≤ u (z n) := by
    linarith [hvariation n, hu0]
  exact ⟨z n, (hzstate n).1, houtside, hfinal⟩

end MathLeanDirichletHeatKernelBounds.Internal
