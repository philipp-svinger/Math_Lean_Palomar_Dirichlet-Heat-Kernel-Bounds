/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limit and finite-chain steps of the ancient time-increment argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter Metric Set
open scoped InnerProductSpace Topology

private theorem ancient_continuous_space_section {d : ℕ}
    (u : SpaceTime d → ℝ)
    (hu : ContinuousOn u (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))))
    {t : ℝ} (ht : t < 0) :
    Continuous (fun x => u (t, x)) :=
  hu.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

/-- Constancy under all backward time increments in the unit window gives
an entire stationary profile by chaining finitely many equal increments. -/
theorem ancient_eq_stationary_of_time_increment_eq
    {d : ℕ} (u : SpaceTime d → ℝ)
    (hu : ContinuousOn u (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))))
    (hInc : ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ t < 0, ∀ x : Space d, u (t + τ, x) = u (t, x)) :
    ∃ v : Space d → ℝ, Continuous v ∧
      EqOn u (fun z => v z.2) (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))) := by
  have hSame (a b : ℝ) (hab : a < b) (hb : b < 0) (x : Space d) : u (a, x) = u (b, x) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
    have hnPos : 0 < (n : ℝ) := (sub_pos.mpr hab).trans hn
    let τ := (a - b) / (n : ℝ)
    have hτNeg : τ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hab) hnPos
    have hτ : τ ∈ Ioo (-1 : ℝ) 0 := by
      refine ⟨(lt_div_iff₀ hnPos).mpr ?_, hτNeg⟩
      linarith only [hn]
    have hChain (k : ℕ) : u (b + (k : ℝ) * τ, x) = u (b, x) := by
      induction k with
      | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
      | succ k hk =>
        have ht : b + (k : ℝ) * τ < 0 :=
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k)
            hτNeg.le)).trans_lt hb
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hInc τ hτ _ ht x, hk]
    have hEnd : b + (n : ℝ) * τ = a := by
      dsimp only [τ]
      rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hnPos.ne']
      ring
    simpa only [hEnd] using hChain n
  let v : Space d → ℝ := fun x => u (-1, x)
  refine ⟨v, ancient_continuous_space_section u hu (by norm_num : (-1 : ℝ) < 0), ?_⟩
  intro z hz
  have ht : z.1 < 0 := hz.1
  change u (z.1, z.2) = u (-1, z.2)
  rcases lt_trichotomy z.1 (-1 : ℝ) with h | h | h
  · exact hSame z.1 (-1) h (by norm_num) z.2
  · rw [h]
  · exact (hSame (-1) z.1 h ht z.2).symm

/-- The large-cylinder spatial pair bound for each backward time quotient
forces vanishing. The boundary value uses continuity of the full ancient
representative, so the estimate need only hold inside the half-space. -/
theorem ancient_eq_stationary_of_time_increment_pair_decay
    {d : ℕ} {s γ : ℝ} (hs : 0 < s) (hγ₂ : γ < 2 * s)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ) (hu : ContinuousOn u (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))))
    (hZero : ∀ t < 0, ∀ x : Space d, inner ℝ x ν ≤ 0 → u (t, x) = 0)
    (hPair : ∀ τ ∈ Ioo (-1 : ℝ) 0, ∃ A : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∀ t ∈ Ioo (-(R ^ (2 * s))) 0,
      ∀ x ∈ ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
      ∀ y ∈ ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        |(u (t + τ, x) - u (t, x)) / |τ| ^ (1 / 2 : ℝ) -
          (u (t + τ, y) - u (t, y)) / |τ| ^ (1 / 2 : ℝ)| ≤
          A * (R ^ (γ - 2 * s) + R ^ (-s)) * ‖x - y‖ ^ s) :
    ∃ v : Space d → ℝ, Continuous v ∧
      EqOn u (fun z => v z.2) (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))) := by
  apply ancient_eq_stationary_of_time_increment_eq u hu
  intro τ hτ t ht x
  have hT : t + τ < 0 := add_neg ht hτ.2
  by_cases hx : 0 < inner ℝ x ν
  · obtain ⟨A, hA⟩ := hPair τ hτ
    let w : Space d → ℝ := fun z => (u (t + τ, z) - u (t, z)) / |τ| ^ (1 / 2 : ℝ)
    have hw : Continuous w :=
      ((ancient_continuous_space_section u hu hT).sub
        (ancient_continuous_space_section u hu ht)).div_const _
    have hSpace (y : Space d) (hy : 0 < inner ℝ y ν) : w y = w x := by
      have hRTime : ∀ᶠ R : ℝ in atTop, -t < R ^ (2 * s) :=
        (tendsto_rpow_atTop (mul_pos (by norm_num) hs)).eventually (eventually_gt_atTop (-t))
      have hEvent : ∀ᶠ R : ℝ in atTop,
          |w y - w x| ≤ A * (R ^ (γ - 2 * s) + R ^ (-s)) * ‖y - x‖ ^ s := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop ‖x‖,
          eventually_gt_atTop ‖y‖, hRTime] with R hR hRx hRy hRt
        exact hA R hR t ⟨by linarith only [hRt], ht⟩ y
          ⟨hy, mem_ball.mpr (by rwa [dist_zero_right])⟩ x
          ⟨hx, mem_ball.mpr (by rwa [dist_zero_right])⟩
      have hL : Tendsto (fun R : ℝ => R ^ (γ - 2 * s)) atTop (𝓝 0) := by
        rw [show γ - 2 * s = -(2 * s - γ) by ring]
        exact tendsto_rpow_neg_atTop (sub_pos.mpr hγ₂)
      have hLimit := ((tendsto_const_nhds (x := A)).mul
        (hL.add (tendsto_rpow_neg_atTop hs))).mul (tendsto_const_nhds (x := ‖y - x‖ ^ s))
      have hNonpos : |w y - w x| ≤ 0 := by
        simpa only [add_zero, mul_zero, zero_mul] using ge_of_tendsto hLimit hEvent
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hNonpos (abs_nonneg _)))
    let H : Set (Space d) := {z | 0 < inner ℝ z ν}
    have h₀ : (0 : Space d) ∈ closure H := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨(ε / 2) • ν, ?_, ?_⟩
      · change 0 < inner ℝ ((ε / 2) • ν) ν
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
        exact div_pos hε (by norm_num)
      · rw [dist_zero_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ ε / 2), hν, mul_one]
        linarith only [hε]
    have hClose := closure_minimal (show H ⊆ {z | w z = w x} from fun y hy => hSpace y hy)
      (isClosed_eq hw continuous_const)
    have hw₀ : w 0 = 0 := by
      have hν₀ : inner ℝ (0 : Space d) ν ≤ 0 := by simp only [inner_zero_left, le_rfl]
      simp only [w, hZero (t + τ) hT 0 hν₀, hZero t ht 0 hν₀, sub_self, zero_div]
    have hwEq : w 0 = w x := hClose h₀
    have hq : (u (t + τ, x) - u (t, x)) / |τ| ^ (1 / 2 : ℝ) = 0 := hwEq.symm.trans hw₀
    have hDen : |τ| ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.mpr hτ.2.ne) _).ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right hDen)
  · rw [hZero (t + τ) hT x (le_of_not_gt hx), hZero t ht x (le_of_not_gt hx)]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
