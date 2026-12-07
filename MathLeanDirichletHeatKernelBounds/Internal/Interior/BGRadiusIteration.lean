/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The scalar radius iteration concluding Clément–Zacher (2004), Lemma 2.6,
via the geometric chain of Lemma 2.1. Source: the pinned official PostScript
`BGProof-Clement-Zacher-2004-04-30report.ps`, pp. 2 and 6–7; see
`bg-finite-exponent-source.md`. This is a generic analytic conditional.
It does not establish a PDE contraction, the full BG lemma, or Harnack.
-/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- A monotone real function obeying the actual two-radius BG contraction is
controlled at the inner radius. The constant precedes K and ψ. Only an interior
value of ψ is used to bound the constructed chain, so no bound near 1 is needed.
The function may have either sign, and θ need only be less than 1. -/
theorem bg_radius_iteration_exists (b θ : ℝ) (hb : 0 < b) (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ ψ : ℝ → ℝ,
      MonotoneOn ψ (Set.Ico θ 1) →
      (∀ r R : ℝ, θ ≤ r → r < R → R < 1 →
        ψ r ≤ (3 / 4 : ℝ) * ψ R + K * (R - r) ^ (-b)) →
      ψ θ ≤ C * K := by
  let ρ : ℝ := (7 / 8 : ℝ) ^ b⁻¹
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hb)
  have hρb : ρ ^ b = (7 / 8 : ℝ) := by
    dsimp [ρ]
    exact Real.rpow_inv_rpow (by norm_num) (ne_of_gt hb)
  let a : ℝ := ρ ^ (-b)
  have haeq : a = (8 / 7 : ℝ) := by
    dsimp [a]
    rw [Real.rpow_neg hρ0.le, hρb]
    norm_num
  have ha : 1 ≤ a := by rw [haeq]; norm_num
  have hqa : (3 / 4 : ℝ) * a < 1 := by rw [haeq]; norm_num
  have hden : 0 < 1 - (3 / 4 : ℝ) * a := sub_pos.mpr hqa
  let Rstar : ℝ := (1 + θ) / 2
  let d : ℝ := Rstar - θ
  have hθstar : θ < Rstar := by dsimp [Rstar]; linarith only [hθ]
  have hstar1 : Rstar < 1 := by dsimp [Rstar]; linarith only [hθ]
  have hd : 0 < d := sub_pos.mpr hθstar
  have hg : 0 < d * (1 - ρ) := mul_pos hd (sub_pos.mpr hρ1)
  let g : ℝ := (d * (1 - ρ)) ^ (-b)
  have hgpos : 0 < g := Real.rpow_pos_of_pos hg _
  let C : ℝ := g / (1 - (3 / 4 : ℝ) * a)
  refine ⟨C, div_pos hgpos hden, ?_⟩
  intro K hK ψ hmono hcontract
  let r : ℕ → ℝ := fun n => θ + d * (1 - ρ ^ n)
  have hr0 : r 0 = θ := by simp [r]
  have hrlower (n : ℕ) : θ ≤ r n := by
    have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hp))
  have hrstar (n : ℕ) : r n < Rstar := by
    have hp : 0 < d * ρ ^ n := mul_pos hd (pow_pos hρ0 n)
    dsimp [r, d] at *
    linarith only [hp]
  have hrmem (n : ℕ) : r n ∈ Set.Ico θ 1 :=
    ⟨hrlower n, (hrstar n).trans hstar1⟩
  have hgap (n : ℕ) : r (n + 1) - r n = d * (1 - ρ) * ρ ^ n := by
    dsimp [r]
    rw [pow_succ]
    ring
  have hrstep (n : ℕ) : r n < r (n + 1) := by
    apply sub_pos.mp
    rw [hgap]
    exact mul_pos hg (pow_pos hρ0 n)
  have hgapPow (n : ℕ) : (r (n + 1) - r n) ^ (-b) = g * a ^ n := by
    rw [hgap, Real.mul_rpow hg.le (pow_nonneg hρ0.le n)]
    change g * (ρ ^ n) ^ (-b) = g * (ρ ^ (-b)) ^ n
    rw [← Real.rpow_pow_comm hρ0.le (-b) n]
  let X : ℕ → ℝ := fun n => max (ψ (r n)) 0
  let M : ℝ := max (ψ Rstar) 0
  let E : ℝ := K * g
  have hX (n : ℕ) : 0 ≤ X n := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hE : 0 ≤ E := mul_nonneg hK hgpos.le
  have hbound (n : ℕ) : X n ≤ M := by
    exact max_le_max (hmono (hrmem n) ⟨hθstar.le, hstar1⟩ (hrstar n).le) le_rfl
  have hstep (n : ℕ) :
      X n ≤ (3 / 4 : ℝ) * X (n + 1) + E * a ^ n + 0 := by
    have hc := hcontract (r n) (r (n + 1)) (hrlower n) (hrstep n)
      (hrmem (n + 1)).2
    rw [hgapPow] at hc
    have hnext : ψ (r (n + 1)) ≤ X (n + 1) := le_max_left _ _
    have hmul : (3 / 4 : ℝ) * ψ (r (n + 1)) ≤
        (3 / 4 : ℝ) * X (n + 1) :=
      mul_le_mul_of_nonneg_left hnext (by norm_num)
    have herr : 0 ≤ E * a ^ n := mul_nonneg hE (pow_nonneg (by linarith only [ha]) n)
    apply max_le
    · calc
        ψ (r n) ≤ (3 / 4 : ℝ) * ψ (r (n + 1)) + K * (g * a ^ n) := hc
        _ ≤ (3 / 4 : ℝ) * X (n + 1) + K * (g * a ^ n) :=
          add_le_add hmul le_rfl
        _ = (3 / 4 : ℝ) * X (n + 1) + E * a ^ n + 0 := by
          dsimp [E]
          ring
    · have hxnext := hX (n + 1)
      linarith only [herr, hxnext]
  have hresult := MathLeanDirichletHeatKernelBounds.Internal.geometric_growth_backward
    (3 / 4 : ℝ) a E 0 M X (by norm_num) ha hqa hE (by norm_num) hM hX hbound hstep
  calc
    ψ θ ≤ X 0 := by rw [← hr0]; exact le_max_left _ _
    _ ≤ (E + 0) / (1 - (3 / 4 : ℝ) * a) := hresult
    _ = C * K := by dsimp [E, C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
