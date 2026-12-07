/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveZRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveMassHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.IterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both actual unit-cylinder recurrences. The Y estimate uses a next-level
cutoff, the lower-level square mass to estimate its active measure, and the
common critical Sobolev exponent. No convergence or boundedness is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal NNReal

private theorem coupled_mixed_mono {d : ℕ} (Q P : ℝ≥0∞)
    (I : Set ℝ) (D : Set (Space d)) (v w : SpaceTime d → ℝ)
    (hv : Measurable v) (h : ∀ z, ‖v z‖ ≤ ‖w z‖) :
    mixedLpNorm Q P I D v ≤ mixedLpNorm Q P I D w := by
  unfold mixedLpNorm
  apply eLpNorm_mono_eNorm
    (measurable_spatial_eLpNorm P D v hv).aestronglyMeasurable
  intro t
  have hslice : Measurable (fun x => v (t, x)) :=
    hv.comp (measurable_const.prodMk measurable_id)
  simpa only [eNorm_eq_self] using eLpNorm_mono hslice.aestronglyMeasurable
    (fun x => h (t, x))

private theorem coupled_level_measure_le {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (u um : SpaceTime d → ℝ)
    (hum : Measurable um)
    (hrep : u =ᵐ[volume.restrict (I ×ˢ D)] um)
    (α β : ℝ) (hαβ : α < β) :
    (volume.restrict (I ×ˢ D)) {z | β < um z} ≤
      (ENNReal.ofReal ((β - α) ^ 2))⁻¹ *
        (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart α (u z) ^ 2)) := by
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ D)
  let S : Set (SpaceTime d) := {z | β < um z}
  let c : ℝ≥0∞ := ENNReal.ofReal ((β - α) ^ 2)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hc0 : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (sub_pos.mpr hαβ)))
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hpoint : ∀ z, S.indicator (fun _ => c) z ≤
      ENNReal.ofReal (levelPositivePart α (um z) ^ 2) := by
    intro z
    by_cases hz : z ∈ S
    · have hzlt : β < um z := hz
      have hgap : β - α ≤ levelPositivePart α (um z) :=
        (sub_le_sub_right hzlt.le α).trans (le_max_left _ _)
      have hsquare := pow_le_pow_left₀ (sub_pos.mpr hαβ).le hgap 2
      simpa only [indicator_of_mem hz, c] using ENNReal.ofReal_le_ofReal hsquare
    · simp only [indicator_of_notMem hz, zero_le]
  have hmass : (∫⁻ z, ENNReal.ofReal (levelPositivePart α (um z) ^ 2) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (levelPositivePart α (u z) ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hrep] with z hz
    rw [hz]
  have hbound : c * μ S ≤ ∫⁻ z, ENNReal.ofReal (levelPositivePart α (u z) ^ 2) ∂μ := by
    calc
      c * μ S = ∫⁻ z, S.indicator (fun _ => c) z ∂μ := (lintegral_indicator_const hS c).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (levelPositivePart α (um z) ^ 2) ∂μ := lintegral_mono hpoint
      _ = _ := hmass
  calc
    μ S = (c⁻¹ * c) * μ S := by rw [ENNReal.inv_mul_cancel hc0 hcTop, one_mul]
    _ = c⁻¹ * (c * μ S) := mul_assoc _ _ _
    _ ≤ c⁻¹ * (∫⁻ z, ENNReal.ofReal (levelPositivePart α (u z) ^ 2) ∂μ) :=
      mul_le_mul_right hbound _

private theorem coupled_dyadic_growth (D δ : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
        ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ =
      2 ^ (4 * D + 2 * δ) * (2 ^ (D + 2 * δ)) ^ n := by
  have hp (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  have hi : ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ =
      (2 : ℝ) ^ (2 * ((n : ℝ) + 1) * δ) := by
    rw [hp (n + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hp (n + 4), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hi,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (D + 2 * δ)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- The critical parabolic exponent and its square Hölder partner have
the same values in the unit and nested level recurrences. -/
theorem positiveLevel_critical_exponents {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) :
    let δ := 2 * s / ((d : ℝ) + 2 * s)
    let p0 : ℝ := 2 * (1 + 2 * s / (d : ℝ))
    let a0 : ℝ := ((d : ℝ) + 2 * s) / s
    let p : ℝ≥0∞ := ENNReal.ofReal p0
    let a : ℝ≥0∞ := ENNReal.ofReal a0
    0 < δ ∧ δ < 1 ∧ ENNReal.HolderTriple p a 2 ∧ 2 ≤ p ∧ 1 ≤ a ∧
      ((d : ℝ) * invExponent p + 2 * s * invExponent p = (d : ℝ) / 2) ∧
      2 / a.toReal = δ := by
  intro δ p0 a0 p a
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum0 : 0 < (d : ℝ) + 2 * s := by positivity
  have hδ : 0 < δ := div_pos (by positivity) hsum0
  have hδ1 : δ < 1 := (div_lt_one hsum0).2 (by linarith only [hd0])
  have hp0gt : 2 < p0 := by
    have hpos : 0 < 2 * s / (d : ℝ) := div_pos (by positivity) hd0
    dsimp [p0]
    linarith only [hpos]
  have ha0gt : 2 < a0 := (lt_div_iff₀ hs0).2 (by linarith only [hd0])
  have hp0 : 0 < p0 := zero_lt_two.trans hp0gt
  have ha0 : 0 < a0 := zero_lt_two.trans ha0gt
  have hpEq : p0 = 2 * ((d : ℝ) + 2 * s) / (d : ℝ) := by
    dsimp [p0]
    field_simp [hd0.ne']
  have hpaReal : Real.HolderTriple p0 a0 2 := by
    refine ⟨?_, hp0, ha0⟩
    rw [hpEq]
    dsimp [a0]
    field_simp [hd0.ne', hs0.ne', hsum0.ne']
  have hpa : ENNReal.HolderTriple p a 2 := by
    simpa only [p, a, ENNReal.ofReal_ofNat] using hpaReal.ennrealOfReal
  have hp2 : 2 ≤ p := by
    exact le_of_lt (by simpa only [p, ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp0gt)
  have ha1 : 1 ≤ a := by
    simpa only [a, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (by linarith only [ha0gt] : (1 : ℝ) ≤ a0)
  have hinv : invExponent p = 1 / p0 := by
    dsimp [p, invExponent]
    rw [← ENNReal.ofReal_inv_of_pos hp0,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hp0.le)]
    exact (one_div p0).symm
  have hcritical : (d : ℝ) * invExponent p + 2 * s * invExponent p = (d : ℝ) / 2 := by
    simp only [hinv, hpEq]
    field_simp [hd0.ne', hsum0.ne']
  have hdeltaEq : 2 / a.toReal = δ := by
    rw [show a.toReal = a0 from ENNReal.toReal_ofReal ha0.le]
    dsimp [a0, δ]
    field_simp [hs0.ne', hsum0.ne']
  exact ⟨hδ, hδ1, hpa, hp2, ha1, hcritical, hdeltaEq⟩

private theorem positiveLevel_y_step_toReal {n : ℕ} {κ δ N k l C : ℝ}
    {mass massNext indicator active : ℝ≥0∞}
    (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hN : 0 < N) (hl : 0 ≤ l) (hlevelUpper : l ≤ 2 * N)
    (hC : 0 ≤ C) (hGap : k < l) (hdeltaEq : l - k = N * (1 / 2 : ℝ) ^ (n + 1))
    (hmassFin : mass < ∞) (hindFin : indicator < ∞)
    (hActive : active ≤ (ENNReal.ofReal ((l - k) ^ 2))⁻¹ * mass)
    (hBound : massNext ≤ ENNReal.ofReal C *
      (mass + ENNReal.ofReal (l ^ 2) * indicator ^ (2 * (1 + κ))) * active ^ δ) :
    let Y := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass).toReal
    let Z := (indicator ^ (2 : ℕ)).toReal
    let YNext := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * massNext).toReal
    YNext ≤ (4 * C) * (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * Y) ^ δ) *
      (Y + Z ^ (1 + κ)) := by
  intro Y Z YNext
  have hMassEq (a : ℝ≥0∞) : a.toReal = N ^ 2 * ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * a).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hN.le]
    field_simp [hN.ne']
  have hGapSq := sq_pos_of_pos (sub_pos.mpr hGap)
  have hActiveRhsFin := ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr hGapSq))) hmassFin
  have hActiveFin := hActive.trans_lt hActiveRhsFin
  have hActiveReal := ENNReal.toReal_mono hActiveRhsFin.ne hActive
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hGapSq.le] at hActiveReal
  rw [hMassEq mass, hdeltaEq] at hActiveReal
  change active.toReal ≤ ((N * (1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * (N ^ 2 * Y) at hActiveReal
  have hdyadPos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hActiveNorm : active.toReal ≤ (((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * Y := by
    convert hActiveReal using 1
    field_simp [hN.ne', hdyadPos.ne']
  have hgainFin := ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ 2 * (1 + κ) by positivity) hindFin.ne
  have hsrcFin : ENNReal.ofReal (l ^ 2) * indicator ^ (2 * (1 + κ)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgainFin
  have hrightFin : ENNReal.ofReal C *
      (mass + ENNReal.ofReal (l ^ 2) * indicator ^ (2 * (1 + κ))) * active ^ δ < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hmassFin, hsrcFin⟩))
      (ENNReal.rpow_lt_top_of_nonneg hδ hActiveFin.ne)
  have hr := ENNReal.toReal_mono hrightFin.ne hBound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_add hmassFin.ne hsrcFin.ne,
    ENNReal.toReal_ofReal (sq_nonneg l), ← ENNReal.toReal_rpow] at hr
  have hgain : indicator.toReal ^ (2 * (1 + κ)) = Z ^ (1 + κ) := by
    dsimp [Z]
    rw [ENNReal.toReal_pow, Real.rpow_mul ENNReal.toReal_nonneg, Real.rpow_two]
  rw [hgain, hMassEq massNext, hMassEq mass] at hr
  have hlevelSq : l ^ 2 ≤ 4 * N ^ 2 := by
    calc
      _ ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hl hlevelUpper 2
      _ = _ := by ring
  have hY0 : 0 ≤ Y := ENNReal.toReal_nonneg
  have hZ0 : 0 ≤ Z ^ (1 + κ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hparent : N ^ 2 * Y + l ^ 2 * Z ^ (1 + κ) ≤ 4 * N ^ 2 * (Y + Z ^ (1 + κ)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlevelSq hZ0, mul_nonneg (sq_nonneg N) hY0]
  have hrParent := hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hparent hC) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hrAll := hrParent.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hActiveNorm hδ)
    (mul_nonneg hC (mul_nonneg (by positivity) (add_nonneg hY0 hZ0))))
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hN)).mp
  convert hrAll using 1
  ring

/-- A cutoff that agrees with the higher level on the child cylinder gives a
normalized bound for the child square mass from the parent's energy budget. -/
theorem positiveLevel_y_cutoff_step
    {d n : ℕ} {κ δ N k l C : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hN : 0 < N)
    (hl : 0 ≤ l) (hlevelUpper : l ≤ 2 * N) (hC : 0 ≤ C) (hGap : k < l)
    (hdeltaEq : l - k = N * (1 / 2 : ℝ) ^ (n + 1))
    {I J : Set ℝ} {D E : Set (Space d)}
    (hI : volume I < ∞) (hD : volume D < ∞) (hJ : MeasurableSet J) (hE : MeasurableSet E)
    (hJI : J ⊆ I) (hED : E ⊆ D)
    {p a Q P : ℝ≥0∞} (hpTop : p < ∞) (haTop : a < ∞)
    (hp : 1 ≤ p) (ha : 1 ≤ a) [ENNReal.HolderTriple p a 2] (hδEq : 2 / a.toReal = δ)
    {u um w : SpaceTime d → ℝ} (hum : Measurable um)
    (huEq : u =ᵐ[volume.restrict (I ×ˢ D)] um)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hwFin : mixedLpNorm p p I univ w < ∞)
    (hwzero : ∀ z, u z ≤ l → w z = 0)
    (hinner : ∀ z ∈ J ×ˢ E, w z = levelPositivePart l (u z)) :
    let mass := ∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)
    let massNext := ∫⁻ z in J ×ˢ E, ENNReal.ofReal (levelPositivePart l (u z) ^ 2)
    let indicator := mixedLpNorm Q P I D (fun z => if k < u z then (1 : ℝ) else 0)
    let Y := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass).toReal
    let Z := (indicator ^ (2 : ℕ)).toReal
    let YNext := ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * massNext).toReal
    mass < ∞ → indicator < ∞ →
    mixedLpNorm p p I univ w ^ 2 ≤ ENNReal.ofReal C *
      ((∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart l (u z) ^ 2)) +
        ENNReal.ofReal (l ^ 2) *
          mixedLpNorm Q P I D (fun z => if l < u z then (1 : ℝ) else 0) ^ (2 * (1 + κ))) →
    YNext ≤ (4 * C) * (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * Y) ^ δ) *
      (Y + Z ^ (1 + κ)) := by
  intro mass massNext indicator Y Z YNext hmassFin hindFin hBudget
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ D)
  let S : Set (SpaceTime d) := {z | l < um z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hActive : μ S ≤ (ENNReal.ofReal ((l - k) ^ 2))⁻¹ * mass :=
    coupled_level_measure_le I D u um hum huEq k l hGap
  have hsupport : S.indicator w =ᵐ[μ] w := by
    filter_upwards [huEq] with z hz
    by_cases hzs : z ∈ S
    · exact indicator_of_mem hzs w
    · have hzlow : u z ≤ l := by rw [hz]; exact le_of_not_gt hzs
      rw [indicator_of_notMem hzs, hwzero z hzlow]
  have hHolder := active_mass_le_mixed_norm_sq_mul_measure_power p a hpTop haTop hp ha
    I D hI hD S hS w hw hwFin hsupport
  rw [hδEq] at hHolder
  have hmassInner : massNext = ∫⁻ z in J ×ˢ E, ENNReal.ofReal (w z ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hJ.prod hE)] with z hz
    rw [hinner z hz]
  have hmassHolder : massNext ≤ mixedLpNorm p p I univ w ^ 2 * (μ S) ^ δ := by
    rw [hmassInner]
    exact (lintegral_mono_set (Set.prod_mono hJI hED)).trans hHolder
  have hmassMono : (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart l (u z) ^ 2)) ≤ mass := by
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hGap.le (u z)) le_rfl) 2
  have hnormEq (j : ℝ) : mixedLpNorm Q P I D (fun z => if j < u z then (1 : ℝ) else 0) =
      mixedLpNorm Q P I D (fun z => if j < um z then (1 : ℝ) else 0) :=
    mixedLpNorm_congr_ae Q P I D (huEq.fun_comp fun v => if j < v then (1 : ℝ) else 0)
  have hnormMono : mixedLpNorm Q P I D (fun z => if l < u z then (1 : ℝ) else 0) ≤ indicator := by
    rw [hnormEq l, show indicator = _ from hnormEq k]
    apply coupled_mixed_mono Q P I D
    · exact measurable_const.piecewise (measurableSet_lt measurable_const hum) measurable_const
    · intro z
      by_cases hz : l < um z
      · simp only [ite_eq_left hz, ite_eq_left (hGap.trans hz)]
        exact le_rfl
      · simp [hz]
  have hPower := ENNReal.rpow_le_rpow hnormMono (by positivity : 0 ≤ 2 * (1 + κ))
  have hBound : massNext ≤ ENNReal.ofReal C *
      (mass + ENNReal.ofReal (l ^ 2) * indicator ^ (2 * (1 + κ))) * (μ S) ^ δ :=
    hmassHolder.trans (mul_le_mul' (hBudget.trans
      (mul_le_mul_right (add_le_add hmassMono (mul_le_mul_right hPower _)) _)) le_rfl)
  exact positiveLevel_y_step_toReal hκ hδ hN hl hlevelUpper hC hGap hdeltaEq
    hmassFin hindFin hActive hBound

/-- The literal two-sequence recurrences derived from the original public weak
solution, with one uniform coefficient preceding all PDE data and the height.
Both the mass and mixed indicator are finite at every step. -/
theorem publicWeak_unit_positiveLevel_coupled_recurrences
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    let δ := 2 * s / ((d : ℝ) + 2 * s)
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ N : ℝ, 0 < N →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal N →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal N) →
      let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 2)
      let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
      let I : ℕ → Set ℝ := fun n => Ioo (-(rho n) ^ (2 * s)) 0
      let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (rho n)
      let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
        ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
      let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
        (fun z => if level n < u z then (1 : ℝ) else 0)
      let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
      let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
      (∀ n, mass n < ∞ ∧ indicatorNorm n < ∞) ∧
      (∀ n, Y (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ)) ∧
      ∀ n, Z (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n + Z n ^ (1 + κ)) := by
  intro κ Q P δ
  let p0 : ℝ := 2 * (1 + 2 * s / (d : ℝ))
  let a0 : ℝ := ((d : ℝ) + 2 * s) / s
  let p : ℝ≥0∞ := ENNReal.ofReal p0
  let a : ℝ≥0∞ := ENNReal.ofReal a0
  obtain ⟨hδ, hδ1, hpa, hp2, ha1, hcritical, hdeltaEq⟩ :=
    positiveLevel_critical_exponents hd hs0
  let : ENNReal.HolderTriple p a 2 := hpa
  have zproducer := publicWeak_unit_positiveLevel_z_recurrence hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine zproducer.elim ?_
  intro MZ hMZ
  have squared := parabolic_mixed_energy_squared s ⟨hs0, hs1⟩ hds
  refine squared.elim ?_
  intro Cs hCs
  have caccioppoli := publicWeak_unit_positiveLevel_caccioppoli_exists hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine caccioppoli.elim ?_
  intro C hC
  refine hC.2.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Ctime hCtime
  let D : ℝ := (d : ℝ) + 2
  let MY : ℝ := 4 * Cs * C * 2 ^ (4 * D + 2 * δ)
  let M : ℝ := max MZ (max 1 MY)
  have hMY0 : 0 ≤ MY := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.1.le) hC.1.le)
      (Real.rpow_nonneg (by norm_num) _)
  have hMZle : MZ ≤ M := le_max_left _ _
  have hMYle : MY ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, (le_max_left 1 MY).trans (le_max_right MZ (max 1 MY)), ?_⟩
  intro Ω hΩ K hK u f hu hzero N hN hfheight htailheight rho level I B mass indicatorNorm Y Z
  have zdata := hMZ.2 Ω hΩ K hK u f hu hzero N hN hfheight htailheight
  have hfinite : ∀ n, mass n < ∞ ∧ indicatorNorm n < ∞ := zdata.1
  have hY0 (n : ℕ) : 0 ≤ Y n := ENNReal.toReal_nonneg
  have hZ0 (n : ℕ) : 0 ≤ Z n := ENNReal.toReal_nonneg
  refine ⟨hfinite, ?_, ?_⟩
  · intro n
    let mid : ℝ := (rho n + rho (n + 1)) / 2
    have geom := unit_iteration_geometry N hN
    rcases geom.1 n with ⟨hrnext, hrmid, hmidrho, hrho1, _h34, _hrgap, hgapExact,
      hNlevel, hlevelNext, hlevelUpperNext, hdeltaExact⟩
    have ht := geom.2.1 s hs0 n
    have hIunit : I n ⊆ Ioo (-1) 0 := by simpa only [Real.one_rpow] using ht.2.2.2
    have hInext : I (n + 1) ⊆ I n := ht.2.1.trans ht.2.2.1
    have hBnext : B (n + 1) ⊆ B n := Metric.ball_subset_ball (hrmid.le.trans hmidrho.le)
    have huMeas := hu.2.2.2.1
    let um : SpaceTime d → ℝ := huMeas.mk u
    have hum : Measurable um := huMeas.measurable_mk
    have huEq : u =ᵐ[volume.restrict (I n ×ˢ B n)] um :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono hIunit (subset_univ (B n))) huMeas.ae_eq_mk
    have cutoff := hCtime.2 mid (rho n) (hrnext.le.trans hrmid.le)
      hmidrho (hrho1.trans (by norm_num))
    obtain ⟨eta, zeta, heta, _hetarange, hetaone, _hetacompact, _hetasupport, _hetaLip,
      hzeta, _hzetarange, _hzetazero, hzetaone, _hzetaderiv, hactual⟩ := cutoff
    have hheight : N ≤ level (n + 1) := hNlevel.trans hlevelNext.le
    have hk : 0 < level (n + 1) := hN.trans_le hheight
    have htailLevel : ∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal (level (n + 1)) := by
      filter_upwards [htailheight] with t ht
      exact ht.trans (ENNReal.ofReal_le_ofReal hheight)
    have energy := hactual Ω hΩ K hK u f hu hzero (level (n + 1)) hk
      (hfheight.trans (ENNReal.ofReal_le_ofReal hheight)) htailLevel
    let w : SpaceTime d → ℝ := fun z =>
      zeta z.1 * (eta z.2 * levelPositivePart (level (n + 1)) (u z))
    let massHigh : ℝ≥0∞ := ∫⁻ z in I n ×ˢ B n,
      ENNReal.ofReal (levelPositivePart (level (n + 1)) (u z) ^ 2)
    let Hhigh : ℝ≥0∞ := mixedLpNorm Q P (I n) (B n)
      (fun z => if level (n + 1) < u z then (1 : ℝ) else 0)
    change mixedLpNorm ∞ 2 (I n) univ w < ∞ ∧
      (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      (mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
        (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
      ENNReal.ofReal (C * (rho n - mid) ^ (-D)) *
        (massHigh + ENNReal.ofReal (level (n + 1) ^ 2) * Hhigh ^ (2 * (1 + κ))) at energy
    have huw : AEStronglyMeasurable w (volume.restrict (I n ×ˢ univ)) := by
      have huI := huMeas.mono_measure (Measure.restrict_mono
        (Set.prod_mono hIunit Subset.rfl) le_rfl)
      exact (hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
          ((levelPositivePart_lipschitz (level (n + 1))).continuous.comp_aestronglyMeasurable huI))
    have crit := hCs.2 p p hp2 hp2 hcritical (I n) w huw energy.1 energy.2.1
    have hκ : 0 < κ :=
      (strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds q r qprime rprime hgap).1
    have hinner (z : SpaceTime d) (hz : z ∈ I (n + 1) ×ˢ B (n + 1)) :
        w z = levelPositivePart (level (n + 1)) (u z) := by
      have hx := Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrmid.le) hz.2)
      have htinner := ht.2.1 hz.1
      simp only [w, hetaone _ hx, hzetaone _ htinner.1.le, one_mul]
    have hwzero (z : SpaceTime d) (hz : u z ≤ level (n + 1)) : w z = 0 := by
      simp only [w, levelPositivePart, max_eq_right (sub_nonpos.mpr hz), mul_zero]
    have hcoeff0 : 0 ≤ Cs * (C * (rho n - mid) ^ (-D)) :=
      mul_nonneg hCs.1.le (mul_nonneg hC.1.le (Real.rpow_nonneg (sub_pos.mpr hmidrho).le _))
    have hBudget : mixedLpNorm p p (I n) univ w ^ 2 ≤
        ENNReal.ofReal (Cs * (C * (rho n - mid) ^ (-D))) *
          (massHigh + ENNReal.ofReal (level (n + 1) ^ 2) * Hhigh ^ (2 * (1 + κ))) := by
      have hc := crit.2.trans (mul_le_mul_right energy.2.2 _)
      simpa only [← mul_assoc, ← ENNReal.ofReal_mul hCs.1.le] using hc
    have hnormalized : Y (n + 1) ≤
        (4 * Cs * C * (rho n - mid) ^ (-D)) *
          (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * Y n) ^ δ) *
          (Y n + Z n ^ (1 + κ)) := by
      simpa only [mul_assoc] using positiveLevel_y_cutoff_step hκ.le hδ.le hN hk.le
        hlevelUpperNext.le hcoeff0 hlevelNext hdeltaExact measure_Ioo_lt_top
        Metric.isBounded_ball.measure_lt_top measurableSet_Ioo Metric.isOpen_ball.measurableSet
        hInext hBnext ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (le_trans (by norm_num) hp2)
        ha1 hdeltaEq hum huEq huw crit.1 hwzero hinner (hfinite n).1 (hfinite n).2 hBudget
    have hZpow0 : 0 ≤ Z n ^ (1 + κ) := Real.rpow_nonneg (hZ0 n) _
    have hsplit : Y n ^ δ * (Y n + Z n ^ (1 + κ)) =
        Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ := by
      rw [Real.rpow_add_of_nonneg (hY0 n) zero_le_one hδ.le, Real.rpow_one]
      ring
    have hnormalized' : Y (n + 1) ≤ MY * ((2 : ℝ) ^ (D + 2 * δ)) ^ n *
        (Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ) := by
      calc
        Y (n + 1) ≤ _ := hnormalized
        _ = (4 * Cs * C *
            ((rho n - mid) ^ (-D) * (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ))) *
            (Y n ^ δ * (Y n + Z n ^ (1 + κ))) := by
          rw [Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (hY0 n)]
          ring
        _ = _ := by
          rw [hgapExact, coupled_dyadic_growth D δ n, hsplit]
          dsimp [MY]
          ring
    have hbase : (2 : ℝ) ^ (D + 2 * δ) ≤ (2 : ℝ) ^ ((d : ℝ) + 4) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [D]
      linarith only [hδ1]
    have hbasePow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hbase n
    have hsumPow : 0 ≤ Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ :=
      add_nonneg (Real.rpow_nonneg (hY0 n) _)
        (mul_nonneg hZpow0 (Real.rpow_nonneg (hY0 n) _))
    exact hnormalized'.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hbasePow hMY0).trans
        (mul_le_mul_of_nonneg_right hMYle (by positivity))) hsumPow)
  · intro n
    have hsum : 0 ≤ Y n + Z n ^ (1 + κ) :=
      add_nonneg (hY0 n) (Real.rpow_nonneg (hZ0 n) _)
    exact (zdata.2 n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMZle (by positivity)) hsum)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
