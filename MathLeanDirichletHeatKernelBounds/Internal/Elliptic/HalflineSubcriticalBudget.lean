/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar subcritical growth bound controls the actual local average and
fractional tail on the positive half-line. -/

@[expose] public section

open MeasureTheory Set

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- The local average plus the exterior tail grows at most as the subcritical power.
The only assumptions on the profile are measurability and its pointwise
subcritical scalar bound; no global energy hypothesis is used. -/
theorem halfline_subcritical_budget_bound {s β : ℝ}
    (hs : 0 < s) (hβ₀ : 0 ≤ β) (hβs : β < s)
    (v : ℝ → ℝ) (hv : Measurable v) (M : ℝ) (hM : 0 ≤ M)
    (hgrowth : ∀ t, |v t| ≤ M * (1 + |t| ^ β))
    (R : ℝ) (hR₁ : 1 ≤ R) :
    R⁻¹ * (∫ t in Ioo (0 : ℝ) R, |v t|) +
        R ^ (2 * s) * ∫ t in Ioi R, |v t| / |t| ^ (1 + 2 * s) ≤
      (2 + 2 / (2 * s - β)) * M * R ^ β := by
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hRβ : 1 ≤ R ^ β := Real.one_le_rpow hR₁ hβ₀
  let c : ℝ := M * (1 + R ^ β)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlocalBound : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) R)), |v t| ≤ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rcases ht with ⟨ht₀, htR⟩
    have htpow : t ^ β ≤ R ^ β := Real.rpow_le_rpow ht₀.le htR.le hβ₀
    calc
      |v t| ≤ M * (1 + |t| ^ β) := hgrowth t
      _ = M * (1 + t ^ β) := by rw [abs_of_pos ht₀]
      _ ≤ c := by
        dsimp [c]
        exact mul_le_mul_of_nonneg_left (by linarith) hM
  have hconstInt : IntegrableOn (fun _ : ℝ => c) (Ioo (0 : ℝ) R) volume := by
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hlocalInt : IntegrableOn (fun t : ℝ => |v t|) (Ioo (0 : ℝ) R) volume := by
    refine hconstInt.mono' ?_ ?_
    · exact ((continuous_abs.measurable.comp hv).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
    · filter_upwards [hlocalBound] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg hc] using ht
  have hlocalIntegral :
      (∫ t in Ioo (0 : ℝ) R, |v t|) ≤ c * R := by
    calc
      _ ≤ ∫ t in Ioo (0 : ℝ) R, c :=
        integral_mono_ae hlocalInt hconstInt hlocalBound
      _ = c * R := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hR.le]
        ring
  have hlocalBudget :
      R⁻¹ * (∫ t in Ioo (0 : ℝ) R, |v t|) ≤ 2 * M * R ^ β := by
    calc
      _ ≤ R⁻¹ * (c * R) :=
        mul_le_mul_of_nonneg_left hlocalIntegral (inv_nonneg.mpr hR.le)
      _ = c := by
        dsimp [c]
        field_simp [hR.ne']
      _ ≤ 2 * M * R ^ β := by
        dsimp [c]
        nlinarith [mul_nonneg hM (sub_nonneg.mpr hRβ)]
  let q : ℝ := 1 + 2 * s
  let a : ℝ := β - q
  let F : ℝ → ℝ := fun t => |v t| / |t| ^ q
  let G : ℝ → ℝ := fun t => 2 * M * t ^ a
  have ha : a < -1 := by dsimp [a, q]; linarith
  have hFmeas : Measurable F := by
    dsimp [F, q]
    exact (continuous_abs.measurable.comp hv).div
      ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).pow_const (1 + 2 * s))
  have htailPointwise : ∀ t ∈ Ioi R, F t ≤ G t := by
    intro t ht
    have ht₀ : 0 < t := hR.trans ht
    have htpow : 1 ≤ t ^ β := Real.one_le_rpow (hR₁.trans ht.le) hβ₀
    have hden : 0 < t ^ (1 + 2 * s) := Real.rpow_pos_of_pos ht₀ _
    have hgrowtht : |v t| ≤ M * (1 + t ^ β) := by
      simpa only [abs_of_pos ht₀] using hgrowth t
    have hnum : M * (1 + t ^ β) ≤ 2 * M * t ^ β := by
      nlinarith [mul_nonneg hM (sub_nonneg.mpr htpow)]
    change |v t| / |t| ^ q ≤ 2 * M * t ^ a
    rw [abs_of_pos ht₀]
    calc
      |v t| / t ^ (1 + 2 * s) ≤ M * (1 + t ^ β) / t ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right hgrowtht hden.le
      _ ≤ (2 * M * t ^ β) / t ^ (1 + 2 * s) :=
        div_le_div_of_nonneg_right hnum hden.le
      _ = 2 * M * (t ^ β / t ^ (1 + 2 * s)) := by ring
      _ = 2 * M * t ^ (β - (1 + 2 * s)) := by
        rw [← Real.rpow_sub ht₀]
      _ = 2 * M * t ^ a := by dsimp [a, q]
  have hmodelInt : IntegrableOn G (Ioi R) volume := by
    exact (integrableOn_Ioi_rpow_of_lt ha hR).const_mul (2 * M)
  have hFae : AEStronglyMeasurable F (volume.restrict (Ioi R)) :=
    hFmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have htailInt : IntegrableOn F (Ioi R) volume := by
    refine hmodelInt.mono' hFae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hFnonneg : 0 ≤ F t := by
      dsimp [F]
      exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hpoint := htailPointwise t ht
    rw [Real.norm_eq_abs, abs_of_nonneg hFnonneg]
    exact hpoint
  have htailIntegral :
      (∫ t in Ioi R, F t) ≤ ∫ t in Ioi R, G t :=
    setIntegral_mono_on htailInt hmodelInt measurableSet_Ioi htailPointwise
  have hmodelIntegral :
      (∫ t in Ioi R, G t) = 2 * M * (R ^ (β - 2 * s) / (2 * s - β)) := by
    dsimp only [G]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hR]
    dsimp only [a, q]
    have hexp : β - (1 + 2 * s) + 1 = β - 2 * s := by ring
    have hden : -(β - 2 * s) = 2 * s - β := by ring
    rw [hexp, ← hden, div_neg, neg_div]
  have hscale : R ^ (2 * s) * R ^ (β - 2 * s) = R ^ β := by
    calc
      _ = R ^ ((2 * s) + (β - 2 * s)) := by rw [← Real.rpow_add hR]
      _ = R ^ β := by congr 1; ring
  have htailBudget :
      R ^ (2 * s) * (∫ t in Ioi R, F t) ≤
        (2 * M / (2 * s - β)) * R ^ β := by
    calc
      _ ≤ R ^ (2 * s) * (2 * M * (R ^ (β - 2 * s) / (2 * s - β))) :=
        mul_le_mul_of_nonneg_left (htailIntegral.trans_eq hmodelIntegral) (Real.rpow_nonneg hR.le _)
      _ = (2 * M / (2 * s - β)) * R ^ β := by
        calc
          _ = (2 * M / (2 * s - β)) * (R ^ (2 * s) * R ^ (β - 2 * s)) := by ring
          _ = _ := by rw [hscale]
  calc
    _ ≤ 2 * M * R ^ β + (2 * M / (2 * s - β)) * R ^ β :=
      add_le_add hlocalBudget htailBudget
    _ = (2 + 2 / (2 * s - β)) * M * R ^ β := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
