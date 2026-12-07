/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth temporal plateau with a quantitative gap bound. -/

public section

open Set
open scoped Topology ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- One numerical constant controls centered smooth temporal cutoffs, before
all centers and radii. The cutoff vanishes at both outer endpoints. -/
theorem exists_centered_time_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ center rho sigma : ℝ, 0 < rho → rho < sigma →
      ∃ chi : ℝ → ℝ,
        ContDiff ℝ ∞ chi ∧
        (∀ t, chi t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (center - rho) (center + rho), chi t = 1) ∧
        (∀ t ∉ Ioo (center - sigma) (center + sigma), chi t = 0) ∧
        (∀ t, |deriv chi t| ≤ C / (sigma - rho)) := by
  obtain ⟨B, hB, hderiv⟩ := Variational.risingTimeCutoff_deriv_bound
  refine ⟨2 * B, by positivity, ?_⟩
  intro center rho sigma _hrho hrs
  have hleft : center - sigma < center - rho := by linarith
  have hright : -center - sigma < -center - rho := by linarith
  let L : ℝ → ℝ := Variational.risingTimeCutoff (center - sigma) (center - rho) hleft
  let R : ℝ → ℝ := Variational.risingTimeCutoff (-center - sigma) (-center - rho) hright
  let chi : ℝ → ℝ := fun t => L t * R (-t)
  have hL : ContDiff ℝ ∞ L := Variational.risingTimeCutoff_contDiff _ _ hleft
  have hR : ContDiff ℝ ∞ R := Variational.risingTimeCutoff_contDiff _ _ hright
  have hLs (t : ℝ) : L t ∈ Icc (0 : ℝ) 1 :=
    Variational.risingTimeCutoff_mem_Icc _ _ hleft t
  have hRs (t : ℝ) : R t ∈ Icc (0 : ℝ) 1 :=
    Variational.risingTimeCutoff_mem_Icc _ _ hright t
  have hLd (t : ℝ) : |deriv L t| ≤ B / (sigma - rho) := by
    simpa only [L, show center - rho - (center - sigma) = sigma - rho by ring] using
      hderiv (center - sigma) (center - rho) hleft t
  have hRd (t : ℝ) : |deriv R t| ≤ B / (sigma - rho) := by
    simpa only [R, show -center - rho - (-center - sigma) = sigma - rho by ring] using
      hderiv (-center - sigma) (-center - rho) hright t
  refine ⟨chi, hL.mul (hR.comp contDiff_neg), ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨mul_nonneg (hLs t).1 (hRs (-t)).1,
      (mul_le_mul (hLs t).2 (hRs (-t)).2 (hRs (-t)).1 (by norm_num)).trans (by norm_num)⟩
  · intro t ht
    have hl : L t = 1 := Variational.risingTimeCutoff_one _ _ hleft ht.1
    have hr : R (-t) = 1 :=
      Variational.risingTimeCutoff_one _ _ hright (by linarith [ht.2])
    simp only [chi, hl, hr, one_mul]
  · intro t ht
    rcases not_and_or.mp ht with hl | hr
    · have hzero : L t = 0 := Variational.risingTimeCutoff_zero _ _ hleft
        (by exact le_of_not_gt hl)
      simp only [chi, hzero, zero_mul]
    · have hzero : R (-t) = 0 := Variational.risingTimeCutoff_zero _ _ hright
        (by have h := le_of_not_gt hr; linarith)
      simp only [chi, hzero, mul_zero]
  · intro t
    have hdL : HasDerivAt L (deriv L t) t :=
      (hL.differentiable (by norm_num) t).hasDerivAt
    have hdR : HasDerivAt R (deriv R (-t)) (-t) :=
      (hR.differentiable (by norm_num) (-t)).hasDerivAt
    have hdc : deriv chi t = deriv L t * R (-t) + L t * (deriv R (-t) * (-1)) :=
      (hdL.mul (hdR.comp t (hasDerivAt_neg t))).deriv
    calc
      |deriv chi t| ≤ |deriv L t| * R (-t) + L t * |deriv R (-t)| := by
        rw [hdc]
        calc
          _ ≤ |deriv L t * R (-t)| + |L t * (deriv R (-t) * (-1))| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (hRs (-t)).1, abs_of_nonneg (hLs t).1]; simp
      _ ≤ B / (sigma - rho) + B / (sigma - rho) := by
        apply add_le_add
        · calc
            |deriv L t| * R (-t) ≤ |deriv L t| * 1 :=
              mul_le_mul_of_nonneg_left (hRs (-t)).2 (abs_nonneg _)
            _ ≤ B / (sigma - rho) := by simpa using hLd t
        · calc
            L t * |deriv R (-t)| ≤ 1 * |deriv R (-t)| :=
              mul_le_mul_of_nonneg_right (hLs t).2 (abs_nonneg _)
            _ ≤ B / (sigma - rho) := by simpa using hRd (-t)
      _ = (2 * B) / (sigma - rho) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
