/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AllDimensionDiagonalEnergySquared
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveMassHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Homogeneous two-level De Giorgi estimate in every positive dimension. See the Caccioppoli and
local boundedness estimates in `DirichletHeatKernelBounds.tex`, lines 579–647. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Positive truncations decrease as the threshold increases. -/
theorem positiveLevel_mono (a k m : ℝ) (hkm : k ≤ m) :
    levelPositivePart m a ≤ levelPositivePart k a :=
  max_le_max (sub_le_sub_left hkm a) le_rfl

/-- The positive part at the midpoint is bounded by the lower-level square. -/
theorem positiveLevel_midpoint_l1 (a k l : ℝ) (hkl : k < l) :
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

private theorem unitHomogeneousDG_mixed_mono {d : ℕ} (p : ℝ≥0∞)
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
private theorem unitHomogeneousDG_active_measure {d : ℕ}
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

/-- Generic measure/Hölder leaf. The public diagonal-energy and PDE wrappers
below discharge its analytic inputs. The cutoff is at m, the active set is at l. -/
private theorem unitHomogeneousDG_holder {d : ℕ}
    (p a : ℝ≥0∞) (hpTop : p < ∞) (haTop : a < ∞)
    (hp1 : 1 ≤ p) (ha1 : 1 ≤ a) [ENNReal.HolderTriple p a 2]
    (delta : ℝ) (hdelta : 0 ≤ delta) (hdeltaEq : 2 / a.toReal = delta)
    (I T J : Set ℝ) (D E : Set (Space d))
    (_hI : volume I < ∞) (hT : volume T < ∞) (hD : volume D < ∞)
    (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (hJT : J ⊆ T) (hTI : T ⊆ I) (hED : E ⊆ D)
    (v V : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)))
    (hV : AEStronglyMeasurable V (volume.restrict (T ×ˢ univ)))
    (k m l : ℝ) (hkl : k < l) (hml : m ≤ l)
    (hinner : ∀ z ∈ J ×ˢ E, V z = levelPositivePart m (v z))
    (hkInt : Integrable (fun z => levelPositivePart k (v z) ^ 2)
      (volume.restrict (I ×ˢ D)))
    (hlInt : Integrable (fun z => levelPositivePart l (v z) ^ 2)
      (volume.restrict (J ×ˢ E)))
    (F : ℝ) (hF : 0 ≤ F)
    (hVN : mixedLpNorm p p T univ V < ∞)
    (hVF : mixedLpNorm p p T univ V ^ 2 ≤ ENNReal.ofReal F) :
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
  have hVNmodel : mixedLpNorm p p T univ Vm = mixedLpNorm p p T univ V :=
    (mixedLpNorm_congr_ae p p T univ hV.ae_eq_mk).symm
  have hWle : mixedLpNorm p p T univ W ≤ mixedLpNorm p p T univ V := by
    calc
      _ ≤ mixedLpNorm p p T univ Vm := by
        apply unitHomogeneousDG_mixed_mono p T W Vm hW
        intro z
        by_cases hz : z ∈ S
        · simp only [W, indicator_of_mem hz, le_refl]
        · simp only [W, indicator_of_notMem hz, norm_zero, norm_nonneg]
      _ = _ := hVNmodel
  have hWN : mixedLpNorm p p T univ W < ∞ := hWle.trans_lt hVN
  have hWF : mixedLpNorm p p T univ W ^ 2 ≤ ENNReal.ofReal F :=
    (pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ mixedLpNorm p p T univ W from bot_le) hWle 2).trans hVF
  have hsupport : S.indicator W =ᵐ[volume.restrict (T ×ˢ D)] W := by
    filter_upwards [] with z
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, W]
  have holder := active_mass_le_mixed_norm_sq_mul_measure_power p a hpTop haTop hp1 ha1
    T D hT hD S hS W hW.aestronglyMeasurable hWN hsupport
  rw [hdeltaEq] at holder
  have hvinner := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (hJT.trans hTI) hED) hv.ae_eq_mk
  have hVinner := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono hJT (subset_univ E)) hV.ae_eq_mk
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
      exact pow_le_pow_left₀ (le_max_right _ _) (positiveLevel_mono _ _ _ hml) 2
    · have hzlow : v z ≤ l := by rw [hz]; exact le_of_not_gt hzS
      rw [show levelPositivePart l (v z) = 0 from max_eq_right (sub_nonpos.mpr hzlow)]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (W z)
  let Y : ℝ := ∫ z in I ×ˢ D, levelPositivePart k (v z) ^ 2
  have hY : 0 ≤ Y := integral_nonneg fun z => sq_nonneg _
  have hYeq : (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (v z) ^ 2)) =
      ENNReal.ofReal Y :=
    (ofReal_integral_eq_lintegral_ofReal hkInt (Eventually.of_forall fun z => sq_nonneg _)).symm
  have hmeasure := unitHomogeneousDG_active_measure I D v vm hvm hv.ae_eq_mk k l hkl
  have hgapSq : 0 < (l - k) ^ 2 := sq_pos_of_pos (sub_pos.mpr hkl)
  have hratio : 0 ≤ Y / (l - k) ^ 2 := div_nonneg hY hgapSq.le
  have hmeasure' : (volume.restrict (I ×ˢ D)) S ≤ ENNReal.ofReal (Y / (l - k) ^ 2) := by
    calc
      _ ≤ (ENNReal.ofReal ((l - k) ^ 2))⁻¹ * ENNReal.ofReal Y := by rw [← hYeq]; exact hmeasure
      _ = ENNReal.ofReal (((l - k) ^ 2)⁻¹ * Y) := by
        rw [← ENNReal.ofReal_inv_of_pos hgapSq,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hgapSq.le)]
      _ = _ := by congr 1; ring
  have hmeasureT : (volume.restrict (T ×ˢ D)) S ≤
      ENNReal.ofReal (Y / (l - k) ^ 2) := by
    calc
      _ ≤ (volume.restrict (I ×ˢ D)) S :=
        (Measure.restrict_mono
          (Set.prod_mono hTI (Subset.rfl : D ⊆ D)) le_rfl) S
      _ ≤ _ := hmeasure'
  have hpowerT := ENNReal.rpow_le_rpow hmeasureT hdelta
  rw [ENNReal.ofReal_rpow_of_nonneg hratio hdelta] at hpowerT
  have hmass : (∫⁻ z in J ×ˢ E, ENNReal.ofReal (levelPositivePart l (v z) ^ 2)) ≤
      ENNReal.ofReal (F * (Y / (l - k) ^ 2) ^ delta) := by
    calc
      _ ≤ ∫⁻ z in T ×ˢ D, ENNReal.ofReal (W z ^ 2) :=
        hmassInner.trans (lintegral_mono_set (Set.prod_mono hJT hED))
      _ ≤ mixedLpNorm p p T univ W ^ 2 * (volume.restrict (T ×ˢ D) S) ^ delta := holder
      _ ≤ ENNReal.ofReal F * ENNReal.ofReal ((Y / (l - k) ^ 2) ^ delta) :=
        mul_le_mul' hWF hpowerT
      _ = _ := (ENNReal.ofReal_mul hF).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hlInt
      (Eventually.of_forall fun z => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hF (Real.rpow_nonneg hratio _))] at hreal
  exact hreal

/-- A positive-level mass step from a cutoff's diagonal energy budget.  The
cutoff is controlled on `T`, between the outer data interval `I` and the
inner interval `J`; its exact midpoint value is only needed on `J × E`. -/
theorem positiveLevel_mass_step_of_diagonal_energy_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∃ delta : ℝ, delta = 2 * s / ((d : ℝ) + 2 * s) ∧
      0 < delta ∧ delta < 1 ∧
      ∀ (I T J : Set ℝ) (D E : Set (Space d)),
        (_hImeas : MeasurableSet I) → (_hTmeas : MeasurableSet T) →
        MeasurableSet J → (_hDmeas : MeasurableSet D) → MeasurableSet E →
        volume I < ∞ → volume T < ∞ → volume D < ∞ →
        J ⊆ T → T ⊆ I → E ⊆ D →
        ∀ (u V : SpaceTime d → ℝ),
          MemLp u 2 (volume.restrict (I ×ˢ D)) →
          AEStronglyMeasurable V (volume.restrict (T ×ˢ univ)) →
          ∀ (k l : ℝ), 0 ≤ k → k < l →
            (∀ z ∈ J ×ˢ E,
              V z = levelPositivePart ((k + l) / 2) (u z)) →
            ∀ B : ℝ, 0 ≤ B →
              (mixedLpNorm ∞ 2 T univ V) ^ 2 +
                (∫⁻ t in T, fractionalEnergy s univ univ
                  (fun x => V (t, x))) ≤ ENNReal.ofReal B →
              let Yk := ∫ z in I ×ˢ D, levelPositivePart k (u z) ^ 2
              (∫ z in J ×ˢ E, levelPositivePart l (u z) ^ 2) ≤
                C * B * (Yk / (l - k) ^ 2) ^ delta := by
  obtain ⟨Cs, hCs, hSobolev⟩ :=
    all_dimension_parabolic_diagonal_energy_squared_exists hd s hs0 hs1
  let delta : ℝ := 2 * s / ((d : ℝ) + 2 * s)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : 0 < (d : ℝ) + 2 * s :=
    add_pos hdR (mul_pos zero_lt_two hs0)
  have hdelta : 0 < delta :=
    div_pos (mul_pos zero_lt_two hs0) hsum
  have hdelta1 : delta < 1 := (div_lt_one hsum).2 (by linarith only [hdR])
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
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    simpa only [p, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith only [hq2] : (1 : ℝ) ≤ q)
  have ha1 : (1 : ℝ≥0∞) ≤ a := by
    simpa only [a, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith only [ha2] : (1 : ℝ) ≤ a0)
  have hdeltaEq : 2 / a.toReal = delta := by
    rw [show a.toReal = a0 from ENNReal.toReal_ofReal ha0.le]
    dsimp only [a0, delta]
    field_simp [hs0.ne', hsum.ne']
  have hqGain : q = 2 * (1 + 2 * s / (d : ℝ)) := by
    dsimp only [q]
    field_simp [hdR.ne']
  refine ⟨Cs, hCs, delta, rfl, hdelta, hdelta1, ?_⟩
  intro I T J D E _hImeas _hTmeas hJmeas _hDmeas hEmeas hIfin hTfin hDfin
    hJT hTI hED u V hu hV k l hk hkl hinner B hB hbudget Yk
  let j : ℝ := (k + l) / 2
  have hjl : j ≤ l := by dsimp only [j]; linarith only [hkl]
  have levelLp : ∀ b : ℝ, 0 ≤ b → MemLp (fun z => levelPositivePart b (u z)) 2
      (volume.restrict (I ×ˢ D)) := by
    intro b hb
    apply MemLp.of_le_mul (c := 1) hu
      ((levelPositivePart_lipschitz b).continuous.comp_aestronglyMeasurable
        hu.aestronglyMeasurable)
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs b (u z) hb
  have hksq : Integrable (fun z => levelPositivePart k (u z) ^ 2)
      (volume.restrict (I ×ˢ D)) := by
    have hlevel := levelLp k hk
    exact hlevel.integrable_sq
  have hl : 0 < l := lt_of_le_of_lt hk hkl
  have hlsq : Integrable (fun z => levelPositivePart l (u z) ^ 2)
      (volume.restrict (J ×ˢ E)) := by
    have hlevel := levelLp l hl.le
    exact (hlevel.mono_measure (Measure.restrict_mono
      (Set.prod_mono (hJT.trans hTI) hED) le_rfl)).integrable_sq
  let A : ℝ≥0∞ := mixedLpNorm ∞ 2 T univ V
  let Ecost : ℝ≥0∞ := ∫⁻ t in T, fractionalEnergy s univ univ
    (fun x => V (t, x))
  have hA2 : A ^ 2 ≤ ENNReal.ofReal B := by
    dsimp only [A, Ecost] at hbudget ⊢
    exact (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤
      ∫⁻ t in T, fractionalEnergy s univ univ (fun x => V (t, x)) from bot_le)).trans
      hbudget
  have hEcost : Ecost ≤ ENNReal.ofReal B := by
    dsimp only [A, Ecost] at hbudget ⊢
    exact (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤
      (mixedLpNorm ∞ 2 T univ V) ^ 2 from bot_le)).trans hbudget
  have hAfinite : A < ∞ := by
    have hA2finite : A ^ 2 < ∞ := hA2.trans_lt ENNReal.ofReal_lt_top
    apply lt_top_iff_ne_top.mpr
    exact (ENNReal.pow_ne_top_iff.mp hA2finite.ne).resolve_right (by norm_num)
  have hEfinite : Ecost < ∞ := hEcost.trans_lt ENNReal.ofReal_lt_top
  have hgain := hSobolev T V hV hAfinite (by simpa only [Ecost] using hEfinite)
  have hgainFin : mixedLpNorm p p T univ V < ∞ := by
    simpa only [p, hqGain] using hgain.1
  have hgainSq : mixedLpNorm p p T univ V ^ 2 ≤ ENNReal.ofReal Cs *
      (A ^ 2 + Ecost) := by
    simpa only [p, hqGain, A, Ecost] using hgain.2
  let F : ℝ := Cs * B
  have hF : 0 ≤ F := mul_nonneg hCs.le hB
  have hVF : mixedLpNorm p p T univ V ^ 2 ≤ ENNReal.ofReal F := by
    calc
      _ ≤ ENNReal.ofReal Cs * (A ^ 2 + Ecost) := hgainSq
      _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal B :=
        mul_le_mul_right hbudget (ENNReal.ofReal Cs)
      _ = ENNReal.ofReal F := by
        dsimp only [F]
        exact (ENNReal.ofReal_mul hCs.le).symm
  have hmass := unitHomogeneousDG_holder p a ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top hp1 ha1 delta hdelta.le hdeltaEq
    I T J D E hIfin hTfin hDfin hJmeas hEmeas hJT hTI hED
    u V hu.aestronglyMeasurable hV k j l hkl hjl hinner hksq hlsq
    F hF hgainFin hVF
  simpa only [Yk, F] using hmass

/-- Actual homogeneous original-PDE two-level mass step. The constants depend
only on d,s,lambda,Lambda, and precede the kernel, solution, geometry and levels.
There is no restriction relating 2s and d. -/
theorem publicWeak_unit_homogeneous_deGiorgi_mass_step_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cstep : ℝ, 0 < Cstep ∧
    ∃ delta : ℝ, delta = 2 * s / ((d : ℝ) + 2 * s) ∧ 0 < delta ∧ delta < 1 ∧
    ∃ m : ℝ, m = (d : ℝ) + 2 * s + 2 ∧ 0 ≤ m ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u
        (0 : SpaceTime d → ℝ) →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
    ∀ k l : ℝ, 0 < k → k < l →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
    let Qsigma := Ioo (-sigma ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) sigma
    let Qrho := Ioo (-rho ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) rho
    let Yk := ∫ z in Qsigma, levelPositivePart k (u z) ^ 2
    let Yl := ∫ z in Qrho, levelPositivePart l (u z) ^ 2
    Integrable (fun z => levelPositivePart k (u z) ^ 2) (volume.restrict Qsigma) ∧
    Integrable (fun z => levelPositivePart l (u z) ^ 2) (volume.restrict Qrho) ∧
    0 ≤ Yk ∧ 0 ≤ Yl ∧
    Yl ≤ Cstep * (sigma - rho) ^ (-m) * (l / (l - k)) *
      (Yk / (l - k) ^ 2) ^ delta * Yk := by
  classical
  obtain ⟨Ce, hCe, Cchi, hCchi, Ctime, hCtime, hfactory⟩ :=
    publicWeak_unit_homogeneous_positiveLevel_caccioppoli_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨Cs, hCs, delta, hdeltaEq, hdelta, hdelta1, hMassStep⟩ :=
    positiveLevel_mass_step_of_diagonal_energy_exists hd hs0 hs1
  let Cstep : ℝ := 2 * Cs * Ce
  let m : ℝ := (d : ℝ) + 2 * s + 2
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  refine ⟨Cstep, mul_pos (mul_pos zero_lt_two hCs) hCe,
    delta, hdeltaEq, hdelta, hdelta1, m, rfl, hm0, ?_⟩
  intro K hK Ω hΩ u hu hzero rho sigma hrho hrs hsigma k l hk hkl htail
    Qsigma Qrho Yk Yl
  let I : Set ℝ := Ioo (-sigma ^ (2 * s)) 0
  let J : Set ℝ := Ioo (-rho ^ (2 * s)) 0
  let N : Set (Space d) := Metric.ball 0 sigma
  let B : Set (Space d) := Metric.ball 0 rho
  let j : ℝ := (k + l) / 2
  have hkj : k ≤ j := by dsimp only [j]; linarith only [hkl]
  have hj : 0 < j := hk.trans_le hkj
  have hl : 0 < l := hk.trans hkl
  have hgap : 0 < l - k := sub_pos.mpr hkl
  have hradgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hrho0 : 0 < rho := lt_of_lt_of_le (by norm_num) hrho
  have hsigma0 : 0 < sigma := hrho0.trans hrs
  have hpows := Real.rpow_le_one hsigma0.le hsigma (mul_nonneg zero_le_two hs0.le)
  have hIparent : I ⊆ Ioo (-1 : ℝ) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hpows) ht.1, ht.2⟩
  have hrpow : rho ^ (2 * s) ≤ sigma ^ (2 * s) :=
    Real.rpow_le_rpow hrho0.le hrs.le (mul_nonneg zero_le_two hs0.le)
  have hJI : J ⊆ I := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hrpow) ht.1, ht.2⟩
  have hBN : B ⊆ N := Metric.ball_subset_ball hrs.le
  have hNunit : N ⊆ Metric.ball (0 : Space d) 1 := Metric.ball_subset_ball hsigma
  have huUnit : AEStronglyMeasurable u (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    hu.2.2.2.1
  have hzeroUnit : u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ
      (Metric.ball (0 : Space d) 1 \ (Ω ∩ Metric.ball (0 : Space d) 1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have hL2Unit : MemLp u 2 (volume.restrict
      (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) :=
    (publicWeak_localZero_regionalData hd hs0 (-1) 0 K
      (Ω ∩ Metric.ball (0 : Space d) 1) (Metric.ball 0 1) u
      (0 : SpaceTime d → ℝ) hu Metric.isOpen_ball.measurableSet hzeroUnit).1
  have huI : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    huUnit.mono_measure (Measure.restrict_mono (Set.prod_mono hIparent Subset.rfl) le_rfl)
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    hL2Unit.mono_measure (Measure.restrict_mono (Set.prod_mono hIparent hNunit) le_rfl)
  have levelLp : ∀ b : ℝ, 0 ≤ b →
      MemLp (fun z => levelPositivePart b (u z)) 2 (volume.restrict (I ×ˢ N)) := by
    intro b hb
    apply MemLp.of_le_mul (c := 1) hL2
      ((levelPositivePart_lipschitz b).continuous.comp_aestronglyMeasurable
        hL2.aestronglyMeasurable)
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs b (u z) hb
  have hksq := (levelLp k hk.le).integrable_sq
  have hjsq := (levelLp j hj.le).integrable_sq
  have hlsq : Integrable (fun z => levelPositivePart l (u z) ^ 2)
      (volume.restrict (J ×ˢ B)) :=
    ((levelLp l hl.le).mono_measure
      (Measure.restrict_mono (Set.prod_mono hJI hBN) le_rfl)).integrable_sq
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hj1 : Integrable (fun z => levelPositivePart j (u z))
      (volume.restrict (I ×ˢ N)) := by
    have hprod : MemLp (fun z => levelPositivePart j (u z)) 2
        ((volume.restrict I).prod (volume.restrict N)) := by
      rw [← spacetime_restrict_eq_prod]
      exact levelLp j hj.le
    have hint := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hprod
    rwa [← spacetime_restrict_eq_prod] at hint
  have hYk : 0 ≤ Yk := integral_nonneg fun z => sq_nonneg _
  have hYl : 0 ≤ Yl := integral_nonneg fun z => sq_nonneg _
  let Yj : ℝ := ∫ z in I ×ˢ N, levelPositivePart j (u z) ^ 2
  let Lj : ℝ := ∫ z in I ×ˢ N, |levelPositivePart j (u z)|
  have hYj : Yj ≤ Yk := by
    apply integral_mono hjsq hksq
    intro z
    exact pow_le_pow_left₀ (le_max_right _ _) (positiveLevel_mono _ _ _ hkj) 2
  have hLj : Lj ≤ (2 / (l - k)) * Yk := by
    have hnonneg : ∀ z : SpaceTime d, 0 ≤ levelPositivePart j (u z) :=
      fun z => le_max_right _ _
    calc
      Lj = ∫ z in I ×ˢ N, levelPositivePart j (u z) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => abs_of_nonneg (hnonneg z)
      _ ≤ ∫ z in I ×ˢ N, (2 / (l - k)) * levelPositivePart k (u z) ^ 2 :=
        integral_mono hj1 (hksq.const_mul _)
          (fun z => positiveLevel_midpoint_l1 (u z) k l hkl)
      _ = _ := integral_const_mul _ _
  have hbudget : Yj + j * Lj ≤ (2 * l / (l - k)) * Yk := by
    have hmul := mul_le_mul_of_nonneg_left hLj hj.le
    have hcoeffEq : 1 + j * (2 / (l - k)) = 2 * l / (l - k) := by
      dsimp only [j]
      field_simp [hgap.ne']; ring
    have hcoeff : 1 + j * (2 / (l - k)) ≤ 2 * l / (l - k) := hcoeffEq.le
    calc
      _ ≤ Yk + j * ((2 / (l - k)) * Yk) := add_le_add hYj hmul
      _ = (1 + j * (2 / (l - k))) * Yk := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hYk
  obtain ⟨eta, zeta, heta, herange, heone, hecompact, hesupp, helip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩ :=
    hfactory rho sigma hrho hrs hsigma
  let aTime : ℝ := -sigma ^ (2 * s)
  let E : Set (Space d) := Ω ∩ Metric.ball 0 ((rho + 3 * sigma) / 4)
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have htailj := htail.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hkj)
  -- Fold the complete dependent response before eliminating any witness.
  have actual :
    ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
      (P W : ParabolicEnergy d s E I),
      ContinuousOn hlevel (Icc aTime 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * (u (t, x) - j))) ∧
      ParabolicEnergy.Represents P
        (fun z => eta z.2 * levelPositivePart j (u z)) ∧
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
      ParabolicEnergy.Represents W
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z))) ∧
      mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z))) < ∞ ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => zeta t * (eta x * levelPositivePart j (u (t, x))))) < ∞ ∧
      (mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z)))) ^ 2 +
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart j (u (t, x))))) ≤
      ENNReal.ofReal (Ce * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) *
        ((∫ z in I ×ˢ N, levelPositivePart j (u z) ^ 2) +
          j * (∫ z in I ×ˢ N, |levelPositivePart j (u z)|))) :=
    hactual Ω hΩ K hK u hu hzero j hj htailj
  obtain ⟨hlevel, P, W, hcont, htrace, hP, hPdomain, hW, hA, hEnergyFinite,
    hEnergy⟩ := actual
  let V : SpaceTime d → ℝ := fun z =>
    zeta z.1 * (eta z.2 * levelPositivePart j (u z))
  have hV : AEStronglyMeasurable V (volume.restrict (I ×ˢ univ)) :=
    (hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
        ((levelPositivePart_lipschitz j).continuous.comp_aestronglyMeasurable huI))
  have hVbudget : mixedLpNorm ∞ 2 I univ V ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))) ≤
      ENNReal.ofReal (Ce * (sigma - rho) ^ (-m) * (Yj + j * Lj)) := hEnergy
  let F : ℝ := Ce * (sigma - rho) ^ (-m) * ((2 * l / (l - k)) * Yk)
  have hc0 : 0 ≤ Ce * (sigma - rho) ^ (-m) :=
    mul_nonneg hCe.le (Real.rpow_nonneg hradgap.le _)
  have hF : 0 ≤ F := mul_nonneg hc0
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hl.le) hgap.le) hYk)
  have hVF : mixedLpNorm ∞ 2 I univ V ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))) ≤ ENNReal.ofReal F :=
    hVbudget.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbudget hc0))
  have hinner : ∀ z ∈ J ×ˢ B, V z = levelPositivePart j (u z) := by
    intro z hz
    have hx := Metric.ball_subset_closedBall hz.2
    have ht : -rho ^ (2 * s) ≤ z.1 := hz.1.1.le
    simp only [V, heone _ hx, hzone _ ht, one_mul]
  have hholder : Yl ≤ Cs * F * (Yk / (l - k) ^ 2) ^ delta :=
    hMassStep I I J N B measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
      measure_Ioo_lt_top measure_Ioo_lt_top measure_ball_lt_top hJI Subset.rfl hBN
      u V hL2 hV k l hk.le hkl hinner F hF hVF
  refine ⟨hksq, hlsq, hYk, hYl, ?_⟩
  calc
    Yl ≤ Cs * F * (Yk / (l - k) ^ 2) ^ delta := hholder
    _ = Cstep * (sigma - rho) ^ (-m) * (l / (l - k)) *
        (Yk / (l - k) ^ 2) ^ delta * Yk := by
      dsimp only [F, Cstep]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
