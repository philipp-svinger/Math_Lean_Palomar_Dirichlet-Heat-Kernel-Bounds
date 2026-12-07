/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar interpolation from geometric decay to a power bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter
open scoped Topology

/-- A geometric decay estimate on nested scales gives a power estimate at every
intermediate radius, with an exponent below the parabolic admissibility cap. -/
theorem exists_geometric_scale_interpolation
    (s theta q : ℝ) (hs : 0 < s)
    (htheta : 0 < theta) (htheta1 : theta < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ beta C : ℝ,
      0 < beta ∧
      beta < min 1 (2 * s) ∧
      0 < C ∧
      q ≤ theta ^ beta ∧
      C = theta ^ (-beta) ∧
      ∀ R r : ℝ, 0 < R → 0 < r → r ≤ R →
        ∃ n : ℕ,
          theta ^ (n + 1 : ℕ) * R < r ∧
          r ≤ theta ^ n * R ∧
          q ^ n ≤ C * (r / R) ^ beta := by
  have hlim : Tendsto (fun x : ℝ => theta ^ x) (𝓝 (0 : ℝ))
      (𝓝 (theta ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow htheta.ne').tendsto
  have htarget : Set.Ioi q ∈ 𝓝 (theta ^ (0 : ℝ)) := by
    simpa using (Ioi_mem_nhds hq1)
  have hnear : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), q < theta ^ x := by
    filter_upwards [hlim.eventually htarget] with x hx
    exact hx
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let cap : ℝ := min 1 (2 * s)
  have hcap : 0 < cap := by
    dsimp [cap]
    exact lt_min one_pos (mul_pos (by norm_num) hs)
  let beta : ℝ := min (cap / 2) (ε / 2)
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact lt_min (by positivity) (by positivity)
  have hbetaCap : beta < cap := by
    dsimp [beta]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hbetaEps : beta < ε := by
    dsimp [beta]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hdist : dist beta (0 : ℝ) < ε := by
    simpa [Real.dist_eq, abs_of_pos hbeta] using hbetaEps
  have hqbeta : q < theta ^ beta := hnear hdist
  let C : ℝ := theta ^ (-beta)
  have hC : 0 < C := by
    dsimp [C]
    exact Real.rpow_pos_of_pos htheta _
  refine ⟨beta, C, hbeta, ?_, hC, hqbeta.le, rfl, ?_⟩
  · simpa [cap] using hbetaCap
  · intro R r hR hr hrR
    have hx : 0 < r / R := div_pos hr hR
    have hx1 : r / R ≤ 1 :=
      (div_le_iff₀ hR).2 (by simpa using hrR)
    obtain ⟨n, hnlo, hnhi⟩ :=
      exists_nat_pow_near_of_lt_one hx hx1 htheta htheta1
    have hscaleLo : theta ^ (n + 1 : ℕ) * R < r :=
      (lt_div_iff₀ hR).mp hnlo
    have hscaleHi : r ≤ theta ^ n * R :=
      (div_le_iff₀ hR).mp hnhi
    have hthetaBeta : 0 < theta ^ beta := Real.rpow_pos_of_pos htheta beta
    have hpow : q ^ n ≤ (theta ^ beta) ^ n :=
      pow_le_pow_left₀ hq.le hqbeta.le n
    have hgeom :
        (theta ^ (n + 1 : ℕ)) ^ beta = (theta ^ beta) ^ n * theta ^ beta := by
      calc
        (theta ^ (n + 1 : ℕ)) ^ beta =
            theta ^ (((n + 1 : ℕ) : ℝ) * beta) := by
          exact (Real.rpow_natCast_mul htheta.le (n + 1) beta).symm
        _ = theta ^ (beta + beta * (n : ℝ)) := by
          congr 1
          rw [Nat.cast_add, Nat.cast_one]
          ring
        _ = theta ^ beta * theta ^ (beta * (n : ℝ)) :=
          Real.rpow_add htheta beta _
        _ = theta ^ beta * (theta ^ beta) ^ n := by
          rw [Real.rpow_mul_natCast htheta.le beta n]
        _ = (theta ^ beta) ^ n * theta ^ beta := by ring
    have hraised :
        (theta ^ (n + 1 : ℕ)) ^ beta < (r / R) ^ beta :=
      Real.rpow_lt_rpow (by positivity) hnlo hbeta
    have hprod : (theta ^ beta) ^ n * theta ^ beta < (r / R) ^ beta := by
      rw [← hgeom]
      exact hraised
    have hmul : q ^ n * (theta ^ beta) ≤ (r / R) ^ beta := by
      calc
        q ^ n * (theta ^ beta) ≤ (theta ^ beta) ^ n * (theta ^ beta) :=
          mul_le_mul_of_nonneg_right hpow hthetaBeta.le
        _ ≤ (r / R) ^ beta := hprod.le
    have hquot : q ^ n ≤ (r / R) ^ beta / (theta ^ beta) :=
      (le_div_iff₀ hthetaBeta).2 hmul
    refine ⟨n, hscaleLo, hscaleHi, ?_⟩
    calc
      q ^ n ≤ (r / R) ^ beta / (theta ^ beta) := hquot
      _ = C * (r / R) ^ beta := by
        dsimp [C]
        rw [div_eq_mul_inv, Real.rpow_neg htheta.le beta]
        ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
