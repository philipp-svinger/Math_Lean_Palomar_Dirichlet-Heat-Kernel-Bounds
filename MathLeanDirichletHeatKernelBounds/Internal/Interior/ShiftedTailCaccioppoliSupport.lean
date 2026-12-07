/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedTailMassCauchy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawRhs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual level masses and the scalar budget shared by the tail-shift Caccioppoli bounds. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem shiftedCaccioppoli_gap_power
    (gap p kappa : ℝ) (hg : 0 < gap) (hg1 : gap < 1) (hpk : p ≤ kappa) :
    gap ^ (-p) ≤ gap ^ (-kappa) := by
  have hinv : 1 ≤ gap⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hg1.le (inv_nonneg.mpr hg.le)
    simpa only [mul_inv_cancel₀ hg.ne', one_mul] using h
  calc
    gap ^ (-p) = (gap⁻¹) ^ p := by
      rw [Real.rpow_neg hg.le, Real.inv_rpow hg.le]
    _ ≤ (gap⁻¹) ^ kappa := Real.rpow_le_rpow_of_exponent_le hinv hpk
    _ = gap ^ (-kappa) := by
      rw [Real.rpow_neg hg.le, Real.inv_rpow hg.le]

/-- Bounded time weights preserve actual integrability; the order estimate
requires only an AE sign for the density. -/
private theorem shiftedCaccioppoli_weight
    (I : Set ℝ) (zeta : ℝ → ℝ) (hz : Continuous zeta)
    (hr : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict I))
    (hf0 : ∀ᵐ t ∂volume.restrict I, 0 ≤ f t) :
    Integrable (fun t => zeta t ^ 2 * f t) (volume.restrict I) ∧
      (∫ t in I, zeta t ^ 2 * f t) ≤ ∫ t in I, f t := by
  have hsq (t : ℝ) : zeta t ^ 2 ≤ 1 := by
    have hp := mul_nonneg (hr t).1 (sub_nonneg.mpr (hr t).2)
    nlinarith only [hp, (hr t).2]
  have hzm : AEStronglyMeasurable (fun t => zeta t ^ 2)
      (volume.restrict I) := (hz.pow 2).aestronglyMeasurable.restrict
  have hpt : ∀ᵐ t ∂volume.restrict I, zeta t ^ 2 * f t ≤ f t := by
    filter_upwards [hf0] with t ht
    exact mul_le_of_le_one_left ht (hsq t)
  have hint : Integrable (fun t => zeta t ^ 2 * f t) (volume.restrict I) := by
    apply hf.mono' (hzm.mul hf.aestronglyMeasurable)
    filter_upwards [hf0, hpt] with t ht hb
    change ‖zeta t ^ 2 * f t‖ ≤ f t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) ht)]
    exact hb
  exact ⟨hint, integral_mono_ae hint hf hpt⟩

/-- The three already-cleared terms have one radius exponent. This numerical
leaf is kept outside the PDE context. -/
private theorem shiftedCaccioppoli_budget
    (ct cs S g Y Z P M A : ℝ)
    (hct : 0 ≤ ct) (hcs : 0 ≤ cs) (hS : 0 ≤ S) (hg : 0 ≤ g)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hp : P ≤ (ct / 2) * g * Y)
    (hm : M ≤ Y) (ha : A ≤ S * Z)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hag : a ≤ g) (hbg : b ≤ g) :
    P + cs * a * M + cs * b * A ≤
      (ct / 2 + cs + cs * S) * g * (Y + Z) := by
  have hnear : cs * a * M ≤ cs * g * Y := by
    calc
      _ ≤ cs * a * Y := mul_le_mul_of_nonneg_left hm (mul_nonneg hcs ha0)
      _ ≤ cs * g * Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hag hcs) hY
  have hfar : cs * b * A ≤ cs * S * g * Z := by
    calc
      _ ≤ cs * b * (S * Z) :=
        mul_le_mul_of_nonneg_left ha (mul_nonneg hcs hb0)
      _ ≤ cs * g * (S * Z) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbg hcs) (mul_nonneg hS hZ)
      _ = _ := by ring
  have hmissing : 0 ≤ (ct / 2 + cs) * g * Z + cs * S * g * Y := by
    exact add_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg (div_nonneg hct (by norm_num)) hcs) hg) hZ)
      (mul_nonneg (mul_nonneg (mul_nonneg hcs hS) hg) hY)
  have hsum := add_le_add (add_le_add hp hnear) hfar
  nlinarith only [hsum, hmissing]

/-- The lambda/2 coefficient is consumed using its positive inverse. -/
private theorem shiftedCaccioppoli_energy_scalar
    (lambda D J : ℝ) (hl : 0 < lambda) (hJ : (lambda / 2) * J ≤ D) :
    2 * D + J ≤ (2 + 2 / lambda) * D := by
  have hhalf : 0 < lambda / 2 := div_pos hl (by norm_num)
  have hj : J ≤ D / (lambda / 2) :=
    (le_div_iff₀ hhalf).2 (by simpa only [mul_comm] using hJ)
  have hquot : D / (lambda / 2) = (2 / lambda) * D := by
    field_simp [hl.ne']
  rw [hquot] at hj
  calc
    _ ≤ 2 * D + (2 / lambda) * D := add_le_add le_rfl hj
    _ = _ := by ring

theorem shiftedCaccioppoli_level_data {d : ℕ} {s sigma k : ℝ} (hk : 0 ≤ k)
    (v : SpaceTime d → ℝ) :
    let I := Ioo (-sigma ^ (2 * s)) 0
    let Nset := Metric.ball (0 : Space d) sigma
    let w (z : SpaceTime d) := levelPositivePart k (v z)
    let M (t : ℝ) := ∫ x in Nset, w (t, x) ^ 2
    let lmass (t : ℝ) := ∫ x in Nset, w (t, x)
    let Y := ∫ z in I ×ˢ Nset, w z ^ 2
    let L := ∫ z in I ×ˢ Nset, w z
    I ⊆ Ioo (-1 : ℝ) 0 → Nset ⊆ Metric.ball (0 : Space d) 1 →
    AEStronglyMeasurable v (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)) →
    mixedLpNorm 2 2 (Ioo (-1 : ℝ) 0) (Metric.ball (0 : Space d) 1) v < ∞ →
    MemLp w 2 (volume.restrict (I ×ˢ Nset)) ∧
    Integrable (fun z => w z ^ 2) (volume.restrict (I ×ˢ Nset)) ∧
    Integrable w (volume.restrict (I ×ˢ Nset)) ∧
    Integrable M (volume.restrict I) ∧ Integrable lmass (volume.restrict I) ∧
    (∫ t in I, M t) = Y ∧ (∫ t in I, lmass t) = L ∧
    (∀ t, 0 ≤ M t) ∧ (∀ t, 0 ≤ lmass t) ∧ 0 ≤ Y ∧ 0 ≤ L ∧
    (∀ᵐ t ∂volume.restrict I, MemLp (fun x => w (t, x)) 2 (volume.restrict Nset)) := by
  intro I Nset w M lmass Y L hI hB hvmeas hvnorm
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) sigma)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  -- Natural shifted weak data give actual local L² before any estimate.
  have hvparent : MemLp v 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo (-1) 0)
      measure_Ioo_lt_top (Metric.ball 0 1) measure_ball_lt_top v
      (hvmeas.mono_measure (Measure.restrict_mono
        (prod_mono (Subset.refl _) (subset_univ _)) le_rfl))
      hvnorm
  have hvlocal : MemLp v 2 (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) :=
    hvparent.mono_measure (Measure.restrict_mono (prod_mono hI hB) le_rfl)
  have hvm : AEStronglyMeasurable v (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hvmeas.mono_measure (Measure.restrict_mono (prod_mono hI (Subset.refl _)) le_rfl)
  have hwm : AEStronglyMeasurable w (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable
      hvlocal.aestronglyMeasurable
  have hw2 : MemLp w 2 (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) := by
    apply MemLp.of_le_mul (c := 1) hvlocal hwm
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs k (v z) hk
  have hwsq := hw2.integrable_sq
  have hw1 : Integrable w (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hw2
  have hw0 (z : SpaceTime d) : 0 ≤ w z := le_max_right _ _
  have hsqprod : Integrable (fun z : SpaceTime d => w z ^ 2)
      ((volume.restrict I).prod (volume.restrict (Metric.ball (0 : Space d) sigma))) := by
    rw [← spacetime_restrict_eq_prod]
    exact hwsq
  have hwprod : Integrable w
      ((volume.restrict I).prod (volume.restrict (Metric.ball (0 : Space d) sigma))) := by
    rw [← spacetime_restrict_eq_prod]
    exact hw1
  have hMint : Integrable M (volume.restrict I) := hsqprod.integral_prod_left
  have hlmass : Integrable lmass (volume.restrict I) := hwprod.integral_prod_left
  have hMY : (∫ t in I, M t) = Y := by
    dsimp only [Y]
    rw [spacetime_restrict_eq_prod]
    exact (integral_prod _ hsqprod).symm
  have hlL : (∫ t in I, lmass t) = L := by
    dsimp only [L]
    rw [spacetime_restrict_eq_prod]
    exact (integral_prod _ hwprod).symm
  have hM0 (t : ℝ) : 0 ≤ M t := integral_nonneg fun x => sq_nonneg _
  have hl0 (t : ℝ) : 0 ≤ lmass t := integral_nonneg fun x => hw0 _
  have hY0 : 0 ≤ Y := integral_nonneg fun z => sq_nonneg _
  have hL0 : 0 ≤ L := integral_nonneg hw0
  have hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => levelPositivePart k (v (t, x))) 2
        (volume.restrict (Metric.ball (0 : Space d) sigma)) :=
    (regional_level_sections_of_spacetime_L2 I (Metric.ball 0 sigma) v hvm hvlocal k hk).mono
      (fun _ ht => ht.2.2)
  exact ⟨hw2, hwsq, hw1, hMint, hlmass, hMY, hlL, hM0, hl0, hY0, hL0, hlocal⟩

theorem shiftedCaccioppoli_parent_norm {d : ℕ}
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)))
    (hNparent : mixedLpNorm ∞ 2 (Ioo (-1 : ℝ) 0) (Metric.ball (0 : Space d) (16 / 7)) u < ∞)
    {I : Set ℝ} (hI : I ⊆ Ioo (-1 : ℝ) 0) :
    let B := Metric.ball (0 : Space d) 1
    let N := (mixedLpNorm ∞ 2 (Ioo (-1 : ℝ) 0) B u).toReal
    mixedLpNorm ∞ 2 (Ioo (-1 : ℝ) 0) B u < ∞ ∧ mixedLpNorm ∞ 2 I B u < ∞ ∧
      (mixedLpNorm ∞ 2 I B u).toReal ≤ N ∧ AEStronglyMeasurable u (volume.restrict (I ×ˢ B)) := by
  intro B N
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have huEq : u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))] U := hum.ae_eq_mk
  have hBparent : Metric.ball (0 : Space d) 1 ⊆ Metric.ball 0 (16 / 7) :=
    Metric.ball_subset_ball (by norm_num)
  have hNfin : mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u < ∞ := by
    have hsmall := ae_restrict_of_ae_restrict_of_subset
      (prod_mono (Subset.refl (Ioo (-1 : ℝ) 0)) (subset_univ (Metric.ball (0 : Space d) 1))) huEq
    have hparent := ae_restrict_of_ae_restrict_of_subset
      (prod_mono (Subset.refl (Ioo (-1 : ℝ) 0))
        (subset_univ (Metric.ball (0 : Space d) (16 / 7)))) huEq
    calc
      _ = mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball 0 1) U :=
        mixedLpNorm_congr_ae ∞ 2 _ _ hsmall
      _ ≤ mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) U :=
        mixedLpNorm_mono_space_two ∞ _ hBparent U hU
      _ = mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u :=
        (mixedLpNorm_congr_ae ∞ 2 _ _ hparent).symm
      _ < ∞ := hNparent
  have hNsub := mixedLpNorm_mono_time ∞ 2 hI (Metric.ball (0 : Space d) 1) u
  have hNlocal : mixedLpNorm ∞ 2 I (Metric.ball (0 : Space d) 1) u < ∞ := hNsub.trans_lt hNfin
  have hNreal : (mixedLpNorm ∞ 2 I (Metric.ball (0 : Space d) 1) u).toReal ≤ N :=
    ENNReal.toReal_mono hNfin.ne hNsub
  have humlocal : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ Metric.ball (0 : Space d) 1)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono hI (subset_univ _)) le_rfl)
  exact ⟨hNfin, hNlocal, hNreal, humlocal⟩

theorem shiftedCaccioppoli_parent_mass {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I)
    (u : SpaceTime d → ℝ) (lmass A : ℝ → ℝ) {N L : ℝ} :
    let B := Metric.ball (0 : Space d) 1
    let S := Real.sqrt ((volume : Measure (Space d)) B).toReal
    AEStronglyMeasurable u (volume.restrict (I ×ˢ B)) →
    mixedLpNorm ∞ 2 I B u < ∞ → (mixedLpNorm ∞ 2 I B u).toReal ≤ N →
    Integrable lmass (volume.restrict I) → (∀ t, 0 ≤ lmass t) →
    (∫ t in I, lmass t) = L → 0 ≤ L →
    ((fun t => (∫ x in B, |u (t, x)|) * lmass t) =ᵐ[volume.restrict I] A) →
    Integrable A (volume.restrict I) ∧ (∀ᵐ t ∂volume.restrict I, 0 ≤ A t) ∧
      (∫ t in I, A t) ≤ S * N * L := by
  intro B S humlocal hNlocal hNreal hlmass hl0 hlL hL0 hmassEq
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hmass := mixedTailMass_weighted_integrable_bound
    hI Metric.isOpen_ball.measurableSet measure_ball_lt_top
    u humlocal hNlocal lmass hlmass (Eventually.of_forall hl0)
  have hAint : Integrable A (volume.restrict I) := hmass.1.congr hmassEq
  have hA0 : ∀ᵐ t ∂volume.restrict I, 0 ≤ A t := by
    filter_upwards [hmassEq] with t ht
    rw [← ht]
    exact mul_nonneg (integral_nonneg fun x => abs_nonneg _) (hl0 t)
  have hAbound : (∫ t in I, A t) ≤ S * N * L := by
    calc
      _ = ∫ t in I, (∫ x in Metric.ball (0 : Space d) 1, |u (t, x)|) * lmass t :=
        (integral_congr_ae hmassEq).symm
      _ ≤ S * (mixedLpNorm ∞ 2 I (Metric.ball (0 : Space d) 1) u).toReal *
          (∫ t in I, lmass t) := hmass.2
      _ ≤ S * N * L := by
        rw [hlL]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNreal hS) hL0
  exact ⟨hAint, hA0, hAbound⟩

theorem shiftedCaccioppoli_gap_budget
    (d : ℕ) {s rho sigma Ctime Cstatic S Y N L : ℝ}
    (hs1 : s < 1) (hgap : 0 < sigma - rho) (hgap1 : sigma - rho < 1)
    (hCtime : 0 < Ctime) (hCstatic : 0 < Cstatic) (hS : 0 ≤ S)
    (hY0 : 0 ≤ Y) (hN0 : 0 ≤ N) (hL0 : 0 ≤ L)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzderiv : ∀ t, |deriv (fun t => zeta t ^ 2) t| ≤ Ctime / (sigma - rho) ^ 2)
    (potential M A : ℝ → ℝ)
    (hpotentialCont : ContinuousOn potential (Icc (-sigma ^ (2 * s)) 0))
    (hpotential0 : ∀ t, 0 ≤ potential t) :
    let I := Ioo (-sigma ^ (2 * s)) 0
    let kappa := (d : ℝ) + 2
    let Cbase := Ctime / 2 + Cstatic + Cstatic * S
    let D := (∫ t in I, |deriv (fun t => zeta t ^ 2) t| * potential t) +
      Cstatic * (sigma - rho) ^ (-2 * s) * (∫ t in I, zeta t ^ 2 * M t) +
      Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) * (∫ t in I, zeta t ^ 2 * A t)
    Integrable M (volume.restrict I) → (∀ t, 0 ≤ M t) →
    Integrable A (volume.restrict I) → (∀ᵐ t ∂volume.restrict I, 0 ≤ A t) →
    (∫ t in I, M t) = Y → (∫ t in I, A t) ≤ S * N * L →
    (∀ᵐ t ∂volume.restrict I, potential t ≤ (1 / 2 : ℝ) * M t) →
    D ≤ Cbase * (sigma - rho) ^ (-kappa) * (Y + N * L) := by
  intro I kappa Cbase D hMint hM0 hAint hA0 hMY hAbound hpot
  have hnear := shiftedCaccioppoli_weight I zeta hzeta.continuous hzrange M hMint
    (Eventually.of_forall hM0)
  have hfar := shiftedCaccioppoli_weight I zeta hzeta.continuous hzrange A hAint hA0
  have hnearY : (∫ t in I, zeta t ^ 2 * M t) ≤ Y := hnear.2.trans_eq hMY
  have hfarNL : (∫ t in I, zeta t ^ 2 * A t) ≤ S * (N * L) := by
    calc
      _ ≤ S * N * L := hfar.2.trans hAbound
      _ = _ := by ring
  have hz1 : ContDiff ℝ 1 zeta := hzeta.of_le (by simp)
  have hderivCont : Continuous (fun t => |deriv (fun t => zeta t ^ 2) t|) :=
    (hz1.pow 2).continuous_deriv_one.abs
  have hPint : Integrable (fun t => |deriv (fun t => zeta t ^ 2) t| *
      potential t) (volume.restrict I) :=
    ((hderivCont.continuousOn.mul hpotentialCont).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hPbound : (∫ t in I, |deriv (fun t => zeta t ^ 2) t| *
      potential t) ≤ (Ctime / (2 * (sigma - rho) ^ 2)) * Y := by
    have hc0 : 0 ≤ Ctime / (sigma - rho) ^ 2 :=
      div_nonneg hCtime.le (sq_nonneg _)
    have hpt : ∀ᵐ t ∂volume.restrict I,
        |deriv (fun t => zeta t ^ 2) t| * potential t ≤
          (Ctime / (2 * (sigma - rho) ^ 2)) * M t := by
      filter_upwards [hpot] with t ht
      calc
        _ ≤ (Ctime / (sigma - rho) ^ 2) * potential t :=
          mul_le_mul_of_nonneg_right (hzderiv t) (hpotential0 t)
        _ ≤ (Ctime / (sigma - rho) ^ 2) * ((1 / 2 : ℝ) * M t) :=
          mul_le_mul_of_nonneg_left ht hc0
        _ = _ := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    calc
      _ ≤ ∫ t in I, (Ctime / (2 * (sigma - rho) ^ 2)) * M t :=
        integral_mono_ae hPint (hMint.const_mul _) hpt
      _ = (Ctime / (2 * (sigma - rho) ^ 2)) * Y := by rw [integral_const_mul, hMY]
  have hg2 : (sigma - rho) ^ (-(2 : ℝ)) ≤ (sigma - rho) ^ (-kappa) :=
    shiftedCaccioppoli_gap_power _ _ _ hgap hgap1 (by
      dsimp only [kappa]
      exact le_add_of_nonneg_left (Nat.cast_nonneg d))
  have hgnear : (sigma - rho) ^ (-2 * s) ≤ (sigma - rho) ^ (-kappa) := by
    have hexp : 2 * s ≤ kappa := by
      dsimp only [kappa]
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith only [hs1, hd0]
    simpa only [neg_mul] using shiftedCaccioppoli_gap_power _ _ _ hgap hgap1 hexp
  have hgfar : (sigma - rho) ^ (-((d : ℝ) + 2 * s)) ≤ (sigma - rho) ^ (-kappa) :=
    shiftedCaccioppoli_gap_power _ _ _ hgap hgap1 (by
      dsimp only [kappa]
      linarith only [hs1])
  have hPscaled : (∫ t in I, |deriv (fun t => zeta t ^ 2) t| *
      potential t) ≤
      (Ctime / 2) * (sigma - rho) ^ (-kappa) * Y := by
    calc
      _ ≤ (Ctime / (2 * (sigma - rho) ^ 2)) * Y := hPbound
      _ = (Ctime / 2) * (sigma - rho) ^ (-(2 : ℝ)) * Y := by
        rw [Real.rpow_neg hgap.le, Real.rpow_two]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg2 (div_nonneg hCtime.le (by norm_num))) hY0
  have hDbound : D ≤ Cbase * (sigma - rho) ^ (-kappa) * (Y + N * L) := by
    exact shiftedCaccioppoli_budget Ctime Cstatic S ((sigma - rho) ^ (-kappa))
      Y (N * L) _ _ _ hCtime.le hCstatic.le hS
      (Real.rpow_nonneg hgap.le _) hY0 (mul_nonneg hN0 hL0) hPscaled hnearY hfarNL
      ((sigma - rho) ^ (-2 * s)) ((sigma - rho) ^ (-((d : ℝ) + 2 * s)))
      (Real.rpow_nonneg hgap.le _) (Real.rpow_nonneg hgap.le _) hgnear hgfar
  exact hDbound

theorem shiftedCaccioppoli_finish {d : ℕ} {s lambda D coarse : ℝ} {n : ℝ≥0∞}
    {I : Set ℝ} (hlambda : 0 < lambda) (hD0 : 0 ≤ D) (hcoarse : 0 ≤ coarse) (hDbound : D ≤ coarse)
    (zeta : ℝ → ℝ) (cut : SpaceTime d → ℝ) :
    let V (z : SpaceTime d) := zeta z.1 * cut z
    let energy := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))
    let B := (2 + 2 / lambda) * coarse
    (∀ᵐ t ∂volume.restrict I, fractionalEnergy s univ univ (fun x => cut (t, x)) < ∞) →
    Integrable (fun t => zeta t ^ 2 *
      (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal) (volume.restrict I) →
    (lambda / 2) * (∫ t in I, zeta t ^ 2 *
      (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal) ≤ D →
    n ^ 2 ≤ ENNReal.ofReal (2 * D) →
    n < ∞ ∧ energy < ∞ ∧ n ^ 2 + energy ≤ ENNReal.ofReal B ∧
      n ^ 2 ≤ ENNReal.ofReal B ∧ energy ≤ ENNReal.ofReal B ∧
      n.toReal ^ 2 ≤ B ∧ energy.toReal ≤ B := by
  intro V energy B hfinite henergyInt henergyD hnormD
  have hfac : 0 < 2 + 2 / lambda := add_pos (by norm_num) (div_pos (by norm_num) hlambda)
  have hB0 : 0 ≤ B := mul_nonneg hfac.le hcoarse
  let J : ℝ := ∫ t in I, zeta t ^ 2 *
    (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal
  have hJ0 : 0 ≤ J := integral_nonneg fun t =>
    mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have henergyEq : energy = ENNReal.ofReal J := by
    have hpoint : (fun t => fractionalEnergy s univ univ (fun x => V (t, x)))
        =ᵐ[volume.restrict I] (fun t => ENNReal.ofReal (zeta t ^ 2 *
          (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal)) := by
      filter_upwards [hfinite] with t ht
      change fractionalEnergy s univ univ (fun x => zeta t * cut (t, x)) = _
      rw [fractionalEnergy_smul, ENNReal.ofReal_mul (sq_nonneg (zeta t)),
        ENNReal.ofReal_toReal ht.ne]
    calc
      _ = ∫⁻ t in I, ENNReal.ofReal (zeta t ^ 2 *
          (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal) :=
        lintegral_congr_ae hpoint
      _ = ENNReal.ofReal J :=
        (ofReal_integral_eq_lintegral_ofReal henergyInt
          (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).symm
  have henergyFinite : energy < ∞ := by rw [henergyEq]; exact ENNReal.ofReal_lt_top
  have hJbound := shiftedCaccioppoli_energy_scalar lambda D J hlambda henergyD
  have hjoint : (n) ^ 2 + energy ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ENNReal.ofReal (2 * D) + ENNReal.ofReal J := by
        rw [henergyEq]
        exact add_le_add hnormD le_rfl
      _ = ENNReal.ofReal (2 * D + J) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hD0) hJ0).symm
      _ ≤ ENNReal.ofReal ((2 + 2 / lambda) * D) := ENNReal.ofReal_le_ofReal hJbound
      _ ≤ ENNReal.ofReal B := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (2 + 2 / lambda) * coarse :=
            mul_le_mul_of_nonneg_left hDbound hfac.le
          _ = B := by rfl
  have hnormB : (n) ^ 2 ≤ ENNReal.ofReal B :=
    (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ energy from bot_le)).trans hjoint
  have henergyB : energy ≤ ENNReal.ofReal B :=
    (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ (n) ^ 2 from bot_le)).trans
      hjoint
  have hnormPowFinite : (n) ^ 2 < ∞ :=
    hnormB.trans_lt ENNReal.ofReal_lt_top
  have hnormFinite : n < ∞ := by
    apply lt_top_iff_ne_top.mpr
    exact (ENNReal.pow_ne_top_iff.mp hnormPowFinite.ne).resolve_right (by norm_num)
  have hnormReal : (n).toReal ^ 2 ≤ B := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormB
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hB0] using hb
  have henergyReal : energy.toReal ≤ B := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top henergyB
    simpa only [ENNReal.toReal_ofReal hB0] using hb
  exact ⟨hnormFinite, henergyFinite, hjoint, hnormB, henergyB, hnormReal, henergyReal⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
