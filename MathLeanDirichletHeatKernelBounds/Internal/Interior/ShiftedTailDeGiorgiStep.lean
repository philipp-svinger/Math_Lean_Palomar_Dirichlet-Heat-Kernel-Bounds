/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveZRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicDiagonalGain
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveMassHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalTailPrimitiveShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-level mass estimate for a tail-shifted level. See `Kassmann2024-v2-main.tex`, lines
736–794, and `Kassmann2023-main.tex`, lines 477–533. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- No sign condition on the underlying scalar is used. -/
private theorem shiftedDG_level_mono (a k m : ℝ) (hkm : k ≤ m) :
    levelPositivePart m a ≤ levelPositivePart k a :=
  max_le_max (sub_le_sub_left hkm a) le_rfl

/-- The L1 budget must be estimated at a strictly intermediate level. -/
private theorem shiftedDG_middle_l1 (a k l : ℝ) (hkl : k < l) :
    levelPositivePart ((k + l) / 2) a ≤
      (2 / (l - k)) * levelPositivePart k a ^ 2 := by
  have hg : 0 < l - k := sub_pos.mpr hkl
  have hc : 0 ≤ 2 / (l - k) := div_nonneg (by norm_num) hg.le
  by_cases ha : (k + l) / 2 ≤ a
  · have hak : k ≤ a := by linarith only [hkl, ha]
    have hmid : levelPositivePart ((k + l) / 2) a = a - (k + l) / 2 :=
      max_eq_left (sub_nonneg.mpr ha)
    have hlow : levelPositivePart k a = a - k :=
      max_eq_left (sub_nonneg.mpr hak)
    rw [hmid, hlow]
    have hprod : 0 ≤ (a - k) * ((a - k) - (l - k) / 2) :=
      mul_nonneg (sub_nonneg.mpr hak) (by linarith only [ha])
    have hclear : (a - (k + l) / 2) * (l - k) ≤ 2 * (a - k) ^ 2 := by
      nlinarith only [hprod, sq_nonneg (l - k)]
    calc
      a - (k + l) / 2 ≤ (2 * (a - k) ^ 2) / (l - k) :=
        (le_div_iff₀ hg).2 hclear
      _ = (2 / (l - k)) * (a - k) ^ 2 := by ring
  · rw [show levelPositivePart ((k + l) / 2) a = 0 from
      max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))]
    exact mul_nonneg hc (sq_nonneg _)

private theorem shiftedDG_mixed_mono {d : ℕ} (p : ℝ≥0∞)
    (I : Set ℝ) (V W : SpaceTime d → ℝ) (hV : Measurable V)
    (h : ∀ z, ‖V z‖ ≤ ‖W z‖) :
    mixedLpNorm p p I univ V ≤ mixedLpNorm p p I univ W := by
  unfold mixedLpNorm
  apply eLpNorm_mono_eNorm
    (measurable_spatial_eLpNorm p univ V hV).aestronglyMeasurable
  intro t
  have ht : Measurable (fun x => V (t, x)) :=
    hV.comp (measurable_const.prodMk measurable_id)
  simpa only [eNorm_eq_self] using eLpNorm_mono ht.aestronglyMeasurable
    (fun x => h (t, x))

/-- Chebyshev on a measurable representative, returned for the original mass. -/
private theorem shiftedDG_active_measure {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (v vm : SpaceTime d → ℝ)
    (hvm : Measurable vm)
    (hrep : v =ᵐ[volume.restrict (I ×ˢ D)] vm)
    (k l : ℝ) (hkl : k < l) :
    (volume.restrict (I ×ˢ D)) {z | l < vm z} ≤
      (ENNReal.ofReal ((l - k) ^ 2))⁻¹ *
        (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (v z) ^ 2)) := by
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ D)
  let S : Set (SpaceTime d) := {z | l < vm z}
  let c : ℝ≥0∞ := ENNReal.ofReal ((l - k) ^ 2)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hvm
  have hc0 : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sub_pos.mpr hkl)))
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hpoint : ∀ z, S.indicator (fun _ => c) z ≤
      ENNReal.ofReal (levelPositivePart k (vm z) ^ 2) := by
    intro z
    by_cases hz : z ∈ S
    · have hgap : l - k ≤ levelPositivePart k (vm z) :=
        (sub_le_sub_right (show l ≤ vm z from (show l < vm z from hz).le) k).trans
          (le_max_left _ _)
      simpa only [indicator_of_mem hz, c] using ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (sub_pos.mpr hkl).le hgap 2)
    · simp only [indicator_of_notMem hz, zero_le]
  have hmass : (∫⁻ z, ENNReal.ofReal (levelPositivePart k (vm z) ^ 2) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (levelPositivePart k (v z) ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hrep] with z hz
    rw [hz]
  have hbound : c * μ S ≤ ∫⁻ z, ENNReal.ofReal (levelPositivePart k (v z) ^ 2) ∂μ := by
    calc
      _ = ∫⁻ z, S.indicator (fun _ => c) z ∂μ := (lintegral_indicator_const hS c).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (levelPositivePart k (vm z) ^ 2) ∂μ := lintegral_mono hpoint
      _ = _ := hmass
  calc
    μ S = (c⁻¹ * c) * μ S := by rw [ENNReal.inv_mul_cancel hc0 hcTop, one_mul]
    _ = c⁻¹ * (c * μ S) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_right hbound _

/-- Generic measure/Hölder leaf. Every analytic input is discharged by the
actual PDE wrapper below. The cutoff is at m, the active set is at l. -/
private theorem shiftedDG_holder {d : ℕ}
    (p a : ℝ≥0∞) (hpTop : p < ∞) (haTop : a < ∞)
    (hp1 : 1 ≤ p) (ha1 : 1 ≤ a) [ENNReal.HolderTriple p a 2]
    (delta : ℝ) (hdelta : 0 ≤ delta) (hdeltaEq : 2 / a.toReal = delta)
    (I J : Set ℝ) (D E : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (hJI : J ⊆ I) (hED : E ⊆ D)
    (v V : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)))
    (hV : AEStronglyMeasurable V (volume.restrict (I ×ˢ univ)))
    (k m l : ℝ) (hkl : k < l) (hml : m ≤ l)
    (hinner : ∀ z ∈ J ×ˢ E, V z = levelPositivePart m (v z))
    (hkInt : Integrable (fun z => levelPositivePart k (v z) ^ 2)
      (volume.restrict (I ×ˢ D)))
    (hlInt : Integrable (fun z => levelPositivePart l (v z) ^ 2)
      (volume.restrict (J ×ˢ E)))
    (F : ℝ) (hF : 0 ≤ F)
    (hVN : mixedLpNorm p p I univ V < ∞)
    (hVF : mixedLpNorm p p I univ V ^ 2 ≤ ENNReal.ofReal F) :
    (∫ z in J ×ˢ E, levelPositivePart l (v z) ^ 2) ≤
      F * ((∫ z in I ×ˢ D, levelPositivePart k (v z) ^ 2) / (l - k) ^ 2) ^ delta := by
  let vm : SpaceTime d → ℝ := hv.mk v
  let Vm : SpaceTime d → ℝ := hV.mk V
  let S : Set (SpaceTime d) := {z | l < vm z}
  let W : SpaceTime d → ℝ := S.indicator Vm
  have hvm : Measurable vm := hv.measurable_mk
  have hVm : Measurable Vm := hV.measurable_mk
  have hS : MeasurableSet S := measurableSet_lt measurable_const hvm
  have hW : Measurable W := hVm.indicator hS
  have hVNmodel : mixedLpNorm p p I univ Vm = mixedLpNorm p p I univ V :=
    (mixedLpNorm_congr_ae p p I univ hV.ae_eq_mk).symm
  have hWle : mixedLpNorm p p I univ W ≤ mixedLpNorm p p I univ V := by
    calc
      _ ≤ mixedLpNorm p p I univ Vm := by
        apply shiftedDG_mixed_mono p I W Vm hW
        intro z
        by_cases hz : z ∈ S
        · simp only [W, indicator_of_mem hz, le_refl]
        · simp only [W, indicator_of_notMem hz, norm_zero, norm_nonneg]
      _ = _ := hVNmodel
  have hWN : mixedLpNorm p p I univ W < ∞ := hWle.trans_lt hVN
  have hWF : mixedLpNorm p p I univ W ^ 2 ≤ ENNReal.ofReal F :=
    (pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ mixedLpNorm p p I univ W from bot_le) hWle 2).trans hVF
  have hsupport : S.indicator W =ᵐ[volume.restrict (I ×ˢ D)] W := by
    filter_upwards [] with z
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, W]
  have holder := active_mass_le_mixed_norm_sq_mul_measure_power p a hpTop haTop hp1 ha1
    I D hI hD S hS W hW.aestronglyMeasurable hWN hsupport
  rw [hdeltaEq] at holder
  have hvinner := ae_restrict_of_ae_restrict_of_subset (prod_mono hJI hED) hv.ae_eq_mk
  have hVinner := ae_restrict_of_ae_restrict_of_subset
    (prod_mono hJI (subset_univ E)) hV.ae_eq_mk
  have hmassInner : (∫⁻ z in J ×ˢ E, ENNReal.ofReal (levelPositivePart l (v z) ^ 2)) ≤
      ∫⁻ z in J ×ˢ E, ENNReal.ofReal (W z ^ 2) := by
    apply lintegral_mono_ae
    filter_upwards [hvinner, hVinner, ae_restrict_mem (hJ.prod hE)] with z hz hzV hzmem
    apply ENNReal.ofReal_le_ofReal
    by_cases hzS : z ∈ S
    · have hweq : W z = levelPositivePart m (v z) := by
        calc
          W z = Vm z := indicator_of_mem hzS Vm
          _ = V z := hzV.symm
          _ = levelPositivePart m (v z) := hinner z hzmem
      rw [hweq]
      exact pow_le_pow_left₀ (le_max_right _ _) (shiftedDG_level_mono _ _ _ hml) 2
    · have hzlow : v z ≤ l := by rw [hz]; exact le_of_not_gt hzS
      rw [show levelPositivePart l (v z) = 0 from max_eq_right (sub_nonpos.mpr hzlow)]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (W z)
  let Y : ℝ := ∫ z in I ×ˢ D, levelPositivePart k (v z) ^ 2
  have hY : 0 ≤ Y := integral_nonneg fun z => sq_nonneg _
  have hYeq : (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (v z) ^ 2)) =
      ENNReal.ofReal Y :=
    (ofReal_integral_eq_lintegral_ofReal hkInt (Eventually.of_forall fun z => sq_nonneg _)).symm
  have hmeasure := shiftedDG_active_measure I D v vm hvm hv.ae_eq_mk k l hkl
  have hgapSq : 0 < (l - k) ^ 2 := sq_pos_of_pos (sub_pos.mpr hkl)
  have hratio : 0 ≤ Y / (l - k) ^ 2 := div_nonneg hY hgapSq.le
  have hmeasure' : (volume.restrict (I ×ˢ D)) S ≤ ENNReal.ofReal (Y / (l - k) ^ 2) := by
    calc
      _ ≤ (ENNReal.ofReal ((l - k) ^ 2))⁻¹ * ENNReal.ofReal Y := by rw [← hYeq]; exact hmeasure
      _ = ENNReal.ofReal (((l - k) ^ 2)⁻¹ * Y) := by
        rw [← ENNReal.ofReal_inv_of_pos hgapSq,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hgapSq.le)]
      _ = _ := by congr 1; ring
  have hpower := ENNReal.rpow_le_rpow hmeasure' hdelta
  rw [ENNReal.ofReal_rpow_of_nonneg hratio hdelta] at hpower
  have hmass : (∫⁻ z in J ×ˢ E, ENNReal.ofReal (levelPositivePart l (v z) ^ 2)) ≤
      ENNReal.ofReal (F * (Y / (l - k) ^ 2) ^ delta) := by
    calc
      _ ≤ ∫⁻ z in I ×ˢ D, ENNReal.ofReal (W z ^ 2) :=
        hmassInner.trans (lintegral_mono_set (prod_mono hJI hED))
      _ ≤ mixedLpNorm p p I univ W ^ 2 * (volume.restrict (I ×ˢ D) S) ^ delta := holder
      _ ≤ ENNReal.ofReal F * ENNReal.ofReal ((Y / (l - k) ^ 2) ^ delta) :=
        mul_le_mul' hWF hpower
      _ = _ := (ENNReal.ofReal_mul hF).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hlInt
      (Eventually.of_forall fun z => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hF (Real.rpow_nonneg hratio _))] at hreal
  exact hreal

/-- Numerical budget clearing, isolated from the weak-solution context. -/
private theorem shiftedDG_clear_budget (N Y L Ym gap : ℝ)
    (hN : 0 ≤ N) (hY : 0 ≤ Y) (_hg : 0 < gap)
    (hYm : Ym ≤ Y) (hL : L ≤ (2 / gap) * Y) :
    Ym + N * L ≤ 2 * (1 + N / gap) * Y := by
  have hNL := mul_le_mul_of_nonneg_left hL hN
  have heq : N * ((2 / gap) * Y) = 2 * (N / gap) * Y := by ring
  rw [heq] at hNL
  nlinarith only [hYm, hNL, hY]

/-- Actual two-level De Giorgi mass step for the original natural weak class.
One data-only primitive coefficient serves every geometry and every level.
No energy response, recurrence, height, or shifted PDE is a public premise. -/
theorem publicWeak_original_shiftedTail_deGiorgi_mass_step_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cstatic : ℝ, 0 < Cstatic ∧ ∃ Cstep : ℝ, 0 < Cstep ∧
    ∃ delta : ℝ, delta = 2 * s / ((d : ℝ) + 2 * s) ∧ 0 < delta ∧ delta < 1 ∧
    ∃ kappa : ℝ, kappa = (d : ℝ) + 2 ∧ 0 ≤ kappa ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let H : ℝ → ℝ := fun t => Cstatic *
      ∫ τ in (-1 : ℝ)..t, (tail s 1 0 u τ).toReal
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    let N : ℝ := (mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u).toReal
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 3 / 4 →
    ∀ k l : ℝ, 0 ≤ k → k < l →
    let Qsigma := Ioo (-sigma ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) sigma
    let Qrho := Ioo (-rho ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) rho
    let Yk : ℝ := ∫ z in Qsigma, levelPositivePart k (v z) ^ 2
    let Yl : ℝ := ∫ z in Qrho, levelPositivePart l (v z) ^ 2
    ContinuousOn H (Icc (-1) 0) ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t) ∧
    mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u < ∞ ∧
    MemLp (fun z => levelPositivePart k (v z)) 2 (volume.restrict Qsigma) ∧
    MemLp (fun z => levelPositivePart l (v z)) 2 (volume.restrict Qrho) ∧
    Integrable (fun z => levelPositivePart k (v z) ^ 2) (volume.restrict Qsigma) ∧
    Integrable (fun z => levelPositivePart l (v z) ^ 2) (volume.restrict Qrho) ∧
    0 ≤ N ∧ 0 ≤ Yk ∧ 0 ≤ Yl ∧
    Yl ≤ Cstep * (sigma - rho) ^ (-kappa) * (1 + N / (l - k)) *
      (Yk / (l - k) ^ 2) ^ delta * Yk := by
  obtain ⟨Cchi, hCchi, Cstatic, hCstatic, Ctime, hCtime,
    Ce, hCe, kappa, hkappaEq, hkappa, hfactory⟩ :=
    publicWeak_original_shiftedTail_caccioppoli_exists hd hs0 hs1 hds hlambda hLambda
  obtain ⟨Cs, hCs, hSobolev⟩ := parabolic_mixed_energy_squared s ⟨hs0, hs1⟩ hds
  let delta : ℝ := 2 * s / ((d : ℝ) + 2 * s)
  let Cstep : ℝ := 2 * Cs * Ce
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum : 0 < (d : ℝ) + 2 * s := add_pos hdR (mul_pos zero_lt_two hs0)
  have hdelta : 0 < delta := div_pos (mul_pos zero_lt_two hs0) hsum
  have hdelta1 : delta < 1 := (div_lt_one hsum).2 (by linarith only [hdR])
  have hCstep : 0 < Cstep := mul_pos (mul_pos zero_lt_two hCs) hCe
  -- Critical diagonal exponents, exactly as in the existing mass recurrence.
  let q : ℝ := 2 * ((d : ℝ) + 2 * s) / (d : ℝ)
  let a0 : ℝ := ((d : ℝ) + 2 * s) / s
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let a : ℝ≥0∞ := ENNReal.ofReal a0
  have hq2 : 2 < q := by
    apply (lt_div_iff₀ hdR).2
    nlinarith only [hs0]
  have hq0 : 0 < q := zero_lt_two.trans hq2
  have ha2 : 2 < a0 := (lt_div_iff₀ hs0).2 (by linarith only [hdR])
  have ha0 : 0 < a0 := zero_lt_two.trans ha2
  have hpa : Real.HolderTriple q a0 2 := by
    refine ⟨?_, hq0, ha0⟩
    dsimp only [q, a0]
    field_simp [hdR.ne', hs0.ne', hsum.ne']
  let : ENNReal.HolderTriple p a 2 := by
    simpa only [p, a, ENNReal.ofReal_ofNat] using hpa.ennrealOfReal
  have hp2 : (2 : ℝ≥0∞) ≤ p := by
    simpa only [p, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq2.le
  have ha1 : (1 : ℝ≥0∞) ≤ a := by
    simpa only [a, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith only [ha2] : (1 : ℝ) ≤ a0)
  have hinv : invExponent p = 1 / q := by
    dsimp only [p, invExponent]
    rw [← ENNReal.ofReal_inv_of_pos hq0,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hq0.le)]
    exact (one_div q).symm
  have hcritical : (d : ℝ) * invExponent p + 2 * s * invExponent p = (d : ℝ) / 2 := by
    simp only [hinv]
    dsimp only [q]
    field_simp [hdR.ne', hsum.ne']
  have hdeltaEq : 2 / a.toReal = delta := by
    rw [show a.toReal = a0 from ENNReal.toReal_ofReal ha0.le]
    dsimp only [a0, delta]
    field_simp [hs0.ne', hsum.ne']
  refine ⟨Cstatic, hCstatic, Cstep, hCstep, delta, rfl, hdelta, hdelta1,
    kappa, hkappaEq, hkappa, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail H v N rho sigma hrho hrs hsigma k l hk hkl Qsigma Qrho Yk
    Yl
  obtain ⟨eta, zeta, heta, herange, heone, hecompact, hesupp, hesupp', helip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩ :=
    hfactory rho sigma hrho hrs hsigma
  obtain ⟨hHcont, hH0, htrace, htraceCont, htraceRep, hlevels⟩ :=
    hactual K hK u hu hu0 pTail hpTail htail
  let I : Set ℝ := Ioo (-sigma ^ (2 * s)) 0
  let J : Set ℝ := Ioo (-rho ^ (2 * s)) 0
  let D : Set (Space d) := Metric.ball 0 sigma
  let E : Set (Space d) := Metric.ball 0 rho
  let m : ℝ := (k + l) / 2
  let Vm : SpaceTime d → ℝ := fun z =>
    zeta z.1 * (eta z.2 * levelPositivePart m (v z))
  let Ym : ℝ := ∫ z in Qsigma, levelPositivePart m (v z) ^ 2
  let Lm : ℝ := ∫ z in Qsigma, levelPositivePart m (v z)
  let Bm : ℝ := Ce * (sigma - rho) ^ (-kappa) * (Ym + N * Lm)
  have hkm : k ≤ m := by dsimp only [m]; linarith only [hkl]
  have hml : m ≤ l := by dsimp only [m]; linarith only [hkl]
  have hm : 0 ≤ m := hk.trans hkm
  have hl : 0 ≤ l := hk.trans hkl.le
  -- All three levels are obtained from the SAME PDE trace and primitive.
  obtain ⟨ck, hklevel, _, _, _, _, hk2, hksq, hk1, hNfin, hYk0, _, hN0, _⟩ := hlevels k hk
  obtain ⟨cm, hmlevel, _, _, _, _, hm2, hmsq, hm1, _, hYm0, hLm0, _, _, _,
    hVmMeas, hVmInf, hEmFin, hVmEnergy, _⟩ := hlevels m hm
  obtain ⟨cl, hllevel, _, _, _, _, hl2, hlsq, _⟩ := hlevels l hl
  have hrho0 : 0 < rho := lt_of_lt_of_le (by norm_num) hrho
  have hsigma0 : 0 < sigma := hrho0.trans hrs
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  have hpows : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma1 (mul_nonneg zero_le_two hs0.le)
  have hIparent : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨lt_of_le_of_lt (neg_le_neg hpows) ht.1, ht.2⟩
  have hrpow : rho ^ (2 * s) ≤ sigma ^ (2 * s) :=
    Real.rpow_le_rpow hrho0.le hrs.le (mul_nonneg zero_le_two hs0.le)
  have hJI : J ⊆ I := by
    intro t ht
    exact ⟨lt_of_le_of_lt (neg_le_neg hrpow) ht.1, ht.2⟩
  have hED : E ⊆ D := Metric.ball_subset_ball hrs.le
  have hQ : Qrho ⊆ Qsigma := prod_mono hJI hED
  have hl2inner : MemLp (fun z => levelPositivePart l (v z)) 2 (volume.restrict Qrho) :=
    hl2.mono_measure (Measure.restrict_mono hQ le_rfl)
  have hlsqinner : Integrable (fun z => levelPositivePart l (v z) ^ 2)
      (volume.restrict Qrho) := hl2inner.integrable_sq
  have hYl0 : 0 ≤ Yl := integral_nonneg fun z => sq_nonneg _
  have hgap : 0 < l - k := sub_pos.mpr hkl
  have hradgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hYm : Ym ≤ Yk := by
    apply integral_mono hmsq hksq
    intro z
    exact pow_le_pow_left₀ (le_max_right _ _) (shiftedDG_level_mono _ _ _ hkm) 2
  have hLm : Lm ≤ (2 / (l - k)) * Yk := by
    calc
      _ ≤ ∫ z in Qsigma, (2 / (l - k)) * levelPositivePart k (v z) ^ 2 :=
        integral_mono hm1 (hksq.const_mul _) (fun z => shiftedDG_middle_l1 (v z) k l hkl)
      _ = _ := integral_const_mul _ _
  have hbudget : Ym + N * Lm ≤ 2 * (1 + N / (l - k)) * Yk :=
    shiftedDG_clear_budget N Yk Lm Ym (l - k) hN0 hYk0 hgap hYm hLm
  let F : ℝ := Cs * Ce * (sigma - rho) ^ (-kappa) *
    (2 * (1 + N / (l - k)) * Yk)
  have hc0 : 0 ≤ Cs * Ce * (sigma - rho) ^ (-kappa) :=
    mul_nonneg (mul_nonneg hCs.le hCe.le) (Real.rpow_nonneg hradgap.le _)
  have hF : 0 ≤ F := mul_nonneg hc0
    (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one (div_nonneg hN0 hgap.le))) hYk0)
  have hcriticalVm := hSobolev p p hp2 hp2 hcritical I Vm hVmMeas hVmInf hEmFin
  -- This is the actual joint critical norm, finite before any real conversion.
  have hdiagonal := mixedLpNorm_real_diagonal_eq_joint q hq0 I Vm hVmMeas
  have hJointFin : eLpNorm Vm p (volume.restrict (I ×ˢ univ)) < ∞ := by
    rw [← hdiagonal]
    exact hcriticalVm.1
  have hJointMemLp : MemLp Vm p (volume.restrict (I ×ˢ univ)) :=
      (memLp_iff_eLpNorm_of_ne_zero (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp2).ne')).2 hJointFin
  have hcriticalF : mixedLpNorm p p I univ Vm ^ 2 ≤ ENNReal.ofReal F := by
    calc
      _ ≤ ENNReal.ofReal Cs *
          ((mixedLpNorm ∞ 2 I univ Vm) ^ 2 +
            ∫⁻ t in I, fractionalEnergy s univ univ (fun x => Vm (t, x))) := hcriticalVm.2
      _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal Bm := mul_le_mul_right hVmEnergy _
      _ = ENNReal.ofReal (Cs * Bm) := (ENNReal.ofReal_mul hCs.le).symm
      _ ≤ ENNReal.ofReal F := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (Cs * Ce * (sigma - rho) ^ (-kappa)) * (Ym + N * Lm) := by
            dsimp only [Bm]; ring
          _ ≤ F := mul_le_mul_of_nonneg_left hbudget hc0
  have hJointBound : eLpNorm Vm p (volume.restrict (I ×ˢ univ)) ^ 2 ≤ ENNReal.ofReal F := by
    rw [← hdiagonal]
    exact hcriticalF
  have hshift := publicWeak_original_tailPrimitive_shift_data hd hs0 hs1
    Cstatic hCstatic.le K u hu hu0 pTail hpTail htail
  have hvweak : IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 1) v
      (fun z => -Cstatic * (tail s 1 0 u z.1).toReal) := hshift.2.2.2.2.2.2.1
  have hvmeas : AEStronglyMeasurable v (volume.restrict Qsigma) :=
    hvweak.2.2.2.1.mono_measure
      (Measure.restrict_mono (prod_mono hIparent (subset_univ D)) le_rfl)
  have hinner : ∀ z ∈ J ×ˢ E, Vm z = levelPositivePart m (v z) := by
    intro z hz
    have hx := Metric.ball_subset_closedBall hz.2
    have ht : -rho ^ (2 * s) ≤ z.1 := hz.1.1.le
    simp only [Vm, heone _ hx, hzone _ ht, one_mul]
  have hholder : Yl ≤ F * (Yk / (l - k) ^ 2) ^ delta :=
    shiftedDG_holder p a ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      (le_trans (by norm_num) hp2) ha1 delta hdelta.le hdeltaEq
      I J D E measure_Ioo_lt_top measure_ball_lt_top
      measurableSet_Ioo Metric.isOpen_ball.measurableSet hJI hED
      v Vm hvmeas hVmMeas k m l hkl hml hinner hksq hlsqinner
      F hF (by rw [hdiagonal]; exact hJointMemLp.eLpNorm_lt_top)
        (by rw [hdiagonal]; exact hJointBound)
  refine ⟨hHcont, hH0, hNfin, hk2, hl2inner, hksq, hlsqinner,
    hN0, hYk0, hYl0, ?_⟩
  calc
    Yl ≤ F * (Yk / (l - k) ^ 2) ^ delta := hholder
    _ = Cstep * (sigma - rho) ^ (-kappa) * (1 + N / (l - k)) *
        (Yk / (l - k) ^ 2) ^ delta * Yk := by
      dsimp only [F, Cstep]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
