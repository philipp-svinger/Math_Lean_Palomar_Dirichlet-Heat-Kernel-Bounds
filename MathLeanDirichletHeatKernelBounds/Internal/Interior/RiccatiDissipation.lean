/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Order.Monotone.Defs
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ClippedLogPotential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! The exact reciprocal dissipation identity for an absolutely continuous antitone mean. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval Topology
open MathLeanDirichletHeatKernelBounds.Internal.Variational

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The future reciprocal dissipation density based at the left endpoint. -/
def riccatiDissipationPlus (q a : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv W t / (q + (W a - W t)) ^ 2

/-- The past reciprocal dissipation density based at the right endpoint. -/
def riccatiDissipationMinus (q b : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv W t / (q + (W t - W b)) ^ 2

private theorem ae_deriv_clippedReciprocal_comp
    {a b q : ℝ} (hab : a < b) (hq : 0 < q) (r : ℝ → ℝ)
    (hr : AbsolutelyContinuousOnInterval r a b)
    (hr_nonneg : ∀ t, t ∈ Icc a b → 0 ≤ r t) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b →
      deriv (fun t => clippedLogGradient q (r t)) t =
        -deriv r t / (q + r t) ^ 2 := by
  filter_upwards [hr.ae_differentiableAt] with t hdiff ht
  have htcc : t ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hrt : DifferentiableAt ℝ r t := hdiff htcc
  have hr' : HasDerivAt r (deriv r t) t := hrt.hasDerivAt
  have hlinear : HasDerivAt (fun x => q + r x) (deriv r t) t := by
    exact hr'.const_add q
  have hden : 0 < q + r t :=
    add_pos_of_pos_of_nonneg hq (hr_nonneg t (Ioo_subset_Icc_self ht))
  have hrec : HasDerivAt (fun x => (q + r x)⁻¹)
      (-deriv r t / (q + r t) ^ 2) t := by
    simpa only [Pi.inv_def] using hlinear.inv (ne_of_gt hden)
  have hlocal : (fun x => clippedLogGradient q (r x)) =ᶠ[𝓝 t]
      (fun x => (q + r x)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    simp [clippedLogGradient, max_eq_left (hr_nonneg x (Ioo_subset_Icc_self hx))]
  exact (hrec.congr_of_eventuallyEq hlocal).deriv

/-- Both Riccati densities are interval integrable and have the exact reciprocal
dissipation integral, for every absolutely continuous antitone `W`. -/
theorem antitone_reciprocal_dissipation_identity
    {a b q : ℝ} (hab : a < b) (W : ℝ → ℝ)
    (hW : AbsolutelyContinuousOnInterval W a b)
    (hmono : AntitoneOn W (Icc a b)) (hq : 0 < q) :
    IntervalIntegrable (riccatiDissipationPlus q a W) volume a b ∧
    IntervalIntegrable (riccatiDissipationMinus q b W) volume a b ∧
    (∫ t in a..b, riccatiDissipationPlus q a W t) =
      1 / q - 1 / (q + (W a - W b)) ∧
    (∫ t in a..b, riccatiDissipationMinus q b W t) =
      1 / q - 1 / (q + (W a - W b)) ∧
    0 ≤ (∫ t in a..b, riccatiDissipationPlus q a W t) ∧
    (∫ t in a..b, riccatiDissipationPlus q a W t) ≤ 1 / q ∧
    0 ≤ (∫ t in a..b, riccatiDissipationMinus q b W t) ∧
    (∫ t in a..b, riccatiDissipationMinus q b W t) ≤ 1 / q := by
  let rPlus : ℝ → ℝ := fun t => W a - W t
  let rMinus : ℝ → ℝ := fun t => W t - W b
  let Pplus : ℝ → ℝ := fun t => clippedLogGradient q (rPlus t)
  let Pminus : ℝ → ℝ := fun t => clippedLogGradient q (rMinus t)
  let Fplus : ℝ → ℝ := riccatiDissipationPlus q a W
  let Fminus : ℝ → ℝ := riccatiDissipationMinus q b W
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hgap : W b ≤ W a := hmono haI hbI hab.le
  have hgap_nonneg : 0 ≤ W a - W b := sub_nonneg.mpr hgap
  have hconstA : AbsolutelyContinuousOnInterval (fun _ : ℝ => W a) a b := by
    exact ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ =>
      W a)).contDiffOn).absolutelyContinuousOnInterval
  have hconstB : AbsolutelyContinuousOnInterval (fun _ : ℝ => W b) a b := by
    exact ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ =>
      W b)).contDiffOn).absolutelyContinuousOnInterval
  have hrPlus : AbsolutelyContinuousOnInterval rPlus a b := by
    simpa only [rPlus, Pi.sub_def] using hconstA.sub hW
  have hrMinus : AbsolutelyContinuousOnInterval rMinus a b := by
    simpa only [rMinus, Pi.sub_def] using hW.sub hconstB
  have hrPlus_nonneg : ∀ t, t ∈ Icc a b → 0 ≤ rPlus t := by
    intro t ht
    have hWt : W t ≤ W a := hmono haI ht ht.1
    exact sub_nonneg.mpr hWt
  have hrMinus_nonneg : ∀ t, t ∈ Icc a b → 0 ≤ rMinus t := by
    intro t ht
    have hWb : W b ≤ W t := hmono ht hbI ht.2
    exact sub_nonneg.mpr hWb
  have hPplus : AbsolutelyContinuousOnInterval Pplus a b := by
    change AbsolutelyContinuousOnInterval (clippedLogGradient q ∘ rPlus) a b
    exact (clippedLogGradient_lipschitz hq).comp_absolutelyContinuousOnInterval hrPlus
  have hPminus : AbsolutelyContinuousOnInterval Pminus a b := by
    change AbsolutelyContinuousOnInterval (clippedLogGradient q ∘ rMinus) a b
    exact (clippedLogGradient_lipschitz hq).comp_absolutelyContinuousOnInterval hrMinus
  have hPplus_a : Pplus a = 1 / q := by
    simp [Pplus, rPlus, clippedLogGradient]
  have hPplus_b : Pplus b = 1 / (q + (W a - W b)) := by
    simp [Pplus, rPlus, clippedLogGradient, max_eq_left hgap_nonneg]
  have hPminus_a : Pminus a = 1 / (q + (W a - W b)) := by
    simp [Pminus, rMinus, clippedLogGradient, max_eq_left hgap_nonneg]
  have hPminus_b : Pminus b = 1 / q := by
    simp [Pminus, rMinus, clippedLogGradient]
  have hDplus := ae_deriv_clippedReciprocal_comp hab hq rPlus hrPlus hrPlus_nonneg
  have hDminus := ae_deriv_clippedReciprocal_comp hab hq rMinus hrMinus hrMinus_nonneg
  have hDplusOn : ∀ᵐ t ∂volume.restrict (Ι a b),
      deriv Pplus t = -deriv rPlus t / (q + rPlus t) ^ 2 := by
    rw [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    exact hDplus
  have hDminusOn : ∀ᵐ t ∂volume.restrict (Ι a b),
      deriv Pminus t = -deriv rMinus t / (q + rMinus t) ^ 2 := by
    rw [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    exact hDminus
  have hAePlus : (fun t => -deriv Pplus t) =ᵐ[volume.restrict (Ι a b)] Fplus := by
    filter_upwards [hDplusOn] with t hD
    have hr' : deriv rPlus t = -deriv W t := by
      simp [rPlus, deriv_const_sub]
    have hP' : deriv Pplus t = -deriv rPlus t / (q + rPlus t) ^ 2 := by
      simpa [Pplus] using hD
    rw [hP', hr']
    dsimp [Fplus, riccatiDissipationPlus, rPlus]
    ring
  have hAeMinus : (fun t => deriv Pminus t) =ᵐ[volume.restrict (Ι a b)] Fminus := by
    filter_upwards [hDminusOn] with t hD
    have hr' : deriv rMinus t = deriv W t := by
      simp [rMinus, deriv_sub_const]
    have hP' : deriv Pminus t = -deriv rMinus t / (q + rMinus t) ^ 2 := by
      simpa [Pminus] using hD
    rw [hP', hr']
    dsimp [Fminus, riccatiDissipationMinus, rMinus]
  have hFplus_int : IntervalIntegrable Fplus volume a b :=
    (hPplus.intervalIntegrable_deriv.neg).congr_ae hAePlus
  have hFminus_int : IntervalIntegrable Fminus volume a b :=
    hPminus.intervalIntegrable_deriv.congr_ae hAeMinus
  have hFplus_eq : (∫ t in a..b, Fplus t) =
      1 / q - 1 / (q + (W a - W b)) := by
    calc
      _ = ∫ t in a..b, -deriv Pplus t :=
        intervalIntegral.integral_congr_ae_restrict hAePlus.symm
      _ = -∫ t in a..b, deriv Pplus t := intervalIntegral.integral_neg
      _ = -(Pplus b - Pplus a) := by rw [hPplus.integral_deriv_eq_sub]
      _ = _ := by rw [hPplus_a, hPplus_b]; ring
  have hFminus_eq : (∫ t in a..b, Fminus t) =
      1 / q - 1 / (q + (W a - W b)) := by
    calc
      _ = ∫ t in a..b, deriv Pminus t :=
        intervalIntegral.integral_congr_ae_restrict hAeMinus.symm
      _ = Pminus b - Pminus a := hPminus.integral_deriv_eq_sub
      _ = _ := by rw [hPminus_b, hPminus_a]
  have hqgap : q ≤ q + (W a - W b) := le_add_of_nonneg_right hgap_nonneg
  have hrecip_order : 1 / (q + (W a - W b)) ≤ 1 / q :=
    one_div_le_one_div_of_le hq hqgap
  have hrecip_nonneg : 0 ≤ 1 / (q + (W a - W b)) := by
    positivity
  have hFplus_nonneg : 0 ≤ ∫ t in a..b, Fplus t := by
    rw [hFplus_eq]
    exact sub_nonneg.mpr hrecip_order
  have hFplus_le : (∫ t in a..b, Fplus t) ≤ 1 / q := by
    rw [hFplus_eq]
    exact sub_le_self _ hrecip_nonneg
  have hFminus_nonneg : 0 ≤ ∫ t in a..b, Fminus t := by
    rw [hFminus_eq]
    exact sub_nonneg.mpr hrecip_order
  have hFminus_le : (∫ t in a..b, Fminus t) ≤ 1 / q := by
    rw [hFminus_eq]
    exact sub_le_self _ hrecip_nonneg
  exact ⟨hFplus_int, hFminus_int, hFplus_eq, hFminus_eq,
    hFplus_nonneg, hFplus_le, hFminus_nonneg, hFminus_le⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
