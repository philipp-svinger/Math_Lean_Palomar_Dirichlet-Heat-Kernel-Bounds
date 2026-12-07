/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpacetimeSourceNorm
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Quantitative weighted-tail control from genuine whole-space L² data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ENNReal

/-- A global spatial L² function has finite weighted tail, bounded by its L²
norm with a constant depending only on dimension and fractional order. -/
theorem weightedTailNorm_le_of_memLp_two {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space d → ℝ,
      MemLp u 2 (volume : Measure (Space d)) →
        weightedTailNorm s u ≤ ENNReal.ofReal C * eLpNorm u 2 volume := by
  let w : Space d → ℝ := fun x => 1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)
  have hp : 0 < (d : ℝ) + 2 * s := by
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hwmeas : Measurable w := by
    dsimp [w]
    fun_prop
  have hwpos (x : Space d) : 0 < w x := by
    dsimp [w]
    positivity
  have hwnonneg (x : Space d) : 0 ≤ w x := (hwpos x).le
  have hwleone (x : Space d) : w x ≤ 1 := by
    dsimp [w]
    apply (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).2
    exact Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hp.le
  have hwsq (x : Space d) : w x ^ 2 ≤ w x := by
    calc
      w x ^ 2 = w x * w x := by ring
      _ ≤ 1 * w x := mul_le_mul_of_nonneg_right (hwleone x) (hwnonneg x)
      _ = w x := one_mul _
  have hweightOne : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) =
      ∫⁻ x, ENNReal.ofReal (w x) := by
    unfold weightedTailNorm
    apply lintegral_congr
    intro x
    simp [w]
  have hweightOneFin : (∫⁻ x, ENNReal.ofReal (w x)) < ∞ := by
    rw [← hweightOne]
    exact weightedTailNorm_one_lt_top hd hs
  have hweightSqFin : (∫⁻ x, ENNReal.ofReal (w x ^ 2)) < ∞ := by
    apply (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hwsq x)).trans_lt
    exact hweightOneFin
  have hwSqMeas : Measurable (fun x => w x ^ 2) := by
    fun_prop
  have hwSqInt : Integrable (fun x => w x ^ 2) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hwSqMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => sq_nonneg (w x))).mp hweightSqFin.ne
  have hwMemLp : MemLp w 2 volume :=
    (memLp_two_iff_integrable_sq hwmeas.aestronglyMeasurable).2 hwSqInt
  let C : ℝ := 1 + (eLpNorm w 2 volume).toReal
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hwNormFin : eLpNorm w 2 volume ≠ ∞ := hwMemLp.eLpNorm_ne_top
  have hwNormBound : eLpNorm w 2 volume ≤ ENNReal.ofReal C := by
    calc
      _ = ENNReal.ofReal (eLpNorm w 2 volume).toReal :=
        (ENNReal.ofReal_toReal hwNormFin).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by
        dsimp [C]
        linarith)
  refine ⟨C, hC, ?_⟩
  intro u hu
  have huw : AEStronglyMeasurable (fun x => u x * w x) volume :=
    hu.aestronglyMeasurable.mul hwmeas.aestronglyMeasurable
  have htailEq : weightedTailNorm s u = eLpNorm (fun x => u x * w x) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm huw]
    unfold weightedTailNorm
    apply lintegral_congr
    intro x
    have hweight : |u x * w x| =
        |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
      calc
        |u x * w x| = |u x| * w x := by rw [abs_mul, abs_of_pos (hwpos x)]
        _ = _ := by dsimp [w]; ring
    rw [Real.eNorm_eq_ofReal_abs]
    exact congrArg ENNReal.ofReal hweight.symm
  have hholder : eLpNorm (fun x => u x * w x) 1 volume ≤
      eLpNorm u 2 volume * eLpNorm w 2 volume := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1
        continuous_mul hu.aestronglyMeasurable hwMemLp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          simp [norm_mul]) (p := 2) (q := 2) (r := 1))
  calc
    weightedTailNorm s u = eLpNorm (fun x => u x * w x) 1 volume := htailEq
    _ ≤ eLpNorm u 2 volume * eLpNorm w 2 volume := hholder
    _ ≤ eLpNorm u 2 volume * ENNReal.ofReal C :=
      mul_le_mul_of_nonneg_left hwNormBound bot_le
    _ = ENNReal.ofReal C * eLpNorm u 2 volume := mul_comm _ _

/-- A genuine product-space L² representative has a finite integrated global
weighted tail on every finite-measure time set. The constant depends only on
dimension and fractional order. -/
theorem weightedTailNorm_spacetime_lintegral_bound_exists {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ), (volume : Measure ℝ) I < ∞ →
      ∀ u : SpaceTime d → ℝ,
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
          (I ×ˢ (Set.univ : Set (Space d)))) →
        (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x)) : ℝ≥0∞) ≤
          ENNReal.ofReal C *
            eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
              (I ×ˢ (Set.univ : Set (Space d)))) *
            (volume I) ^ (1 / 2 : ℝ) ∧
        (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x)) : ℝ≥0∞) < ∞ := by
  obtain ⟨C, hC, hspatial⟩ := weightedTailNorm_le_of_memLp_two hd hs
  refine ⟨C, hC, ?_⟩
  intro I hIfin u hu
  obtain ⟨k, hk, hknorm⟩ :=
    spacetimeL2_domainSections_norm (D := Set.univ) MeasurableSet.univ hu
  have hsection : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal C * ‖k t‖ₑ := by
    filter_upwards [hk] with t hkt
    have hktu : (k t : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
      simpa only [Measure.restrict_univ] using hkt
    have hktMemLp : MemLp (k t : Space d → ℝ) 2 volume := by
      simpa only [Measure.restrict_univ] using Lp.memLp (k t)
    rw [weightedTailNorm_congr_ae s hktu.symm]
    simpa only [Lp.eNorm_def, Measure.restrict_univ] using hspatial (k t) hktMemLp
  have htimecmp : eLpNorm k 1 (volume.restrict I) ≤
      eLpNorm k 2 (volume.restrict I) * (volume I) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable k) using 1
    norm_num [Measure.restrict_apply_univ]
  have hnormENN : eLpNorm k 2 (volume.restrict I) =
      eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) := by
    apply (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top k)
      hu.eLpNorm_ne_top).mp
    simpa only [Lp.norm_def] using hknorm
  have hbound :
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x)) : ℝ≥0∞) ≤
        ENNReal.ofReal C *
          eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
            (I ×ˢ (Set.univ : Set (Space d)))) *
          (volume I) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal C * ‖k t‖ₑ := lintegral_mono_ae hsection
      _ = ENNReal.ofReal C * ∫⁻ t in I, ‖k t‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal C * eLpNorm k 1 (volume.restrict I) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable k)]
      _ ≤ ENNReal.ofReal C *
          (eLpNorm k 2 (volume.restrict I) * (volume I) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left htimecmp bot_le
      _ = ENNReal.ofReal C *
          eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
            (I ×ˢ (Set.univ : Set (Space d)))) *
          (volume I) ^ (1 / 2 : ℝ) := by
        rw [hnormENN]
        exact (mul_assoc _ _ _).symm
  refine ⟨hbound, ?_⟩
  apply lt_of_le_of_lt hbound
  have hvolume : (volume I) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hIfin.ne
  apply ENNReal.mul_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hu.eLpNorm_ne_top)
  · exact hvolume

end MathLeanDirichletHeatKernelBounds.Internal.Variational
