/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Finite-volume comparison for the positive phases of a multiplicative cutoff. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A cutoff equal to one on a measurable plateau removes that plateau from the positive phase,
while the positive phase outside it remains contained, almost everywhere, in the original positive
phase. The finite measure of `D` makes the resulting comparison valid for real-valued volumes. -/
theorem cutoff_phase_volume_drop
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {D S : Set X}
    (hD_meas : MeasurableSet D) (hS_meas : MeasurableSet S) (hSD : S ⊆ D)
    (hD_finite : μ D < ∞) {u v eta : X → ℝ}
    (hu_meas : AEMeasurable u μ) (hv_meas : AEMeasurable v μ)
    (heta_le_one : ∀ x, eta x ≤ 1) (heta_eq_one_on_S : ∀ x ∈ S, eta x = 1)
    (hv_cutoff : v =ᵐ[μ] fun x => (1 - eta x) * u x)
    (hu_pos_on_S : ∀ᵐ x ∂μ.restrict S, 0 < u x) :
    (μ (D ∩ {x | 0 < v x})).toReal + (μ S).toReal ≤
      (μ (D ∩ {x | 0 < u x})).toReal := by
  have hD_not_top : μ D ≠ ∞ := ne_of_lt hD_finite
  have hu_pos_on_S' : ∀ᵐ x ∂μ, x ∈ S → 0 < u x :=
    (ae_restrict_iff' hS_meas).1 hu_pos_on_S
  have hphase_u_null : NullMeasurableSet {x | 0 < u x} μ := by
    change NullMeasurableSet (u ⁻¹' Set.Ioi (0 : ℝ)) μ
    exact hu_meas.nullMeasurableSet_preimage measurableSet_Ioi
  have hphase_v_null : NullMeasurableSet {x | 0 < v x} μ := by
    change NullMeasurableSet (v ⁻¹' Set.Ioi (0 : ℝ)) μ
    exact hv_meas.nullMeasurableSet_preimage measurableSet_Ioi
  have hphase_u_in_D_null : NullMeasurableSet (D ∩ {x | 0 < u x}) μ :=
    hD_meas.nullMeasurableSet.inter hphase_u_null
  have hphase_v_in_D_null : NullMeasurableSet (D ∩ {x | 0 < v x}) μ :=
    hD_meas.nullMeasurableSet.inter hphase_v_null
  have hv_pos_subset_hu_pos : {x | 0 < v x} ≤ᵐ[μ] {x | 0 < u x} := by
    filter_upwards [hv_cutoff] with x hx_cutoff
    intro hx_v_pos
    have hx_product_pos : 0 < (1 - eta x) * u x := by
      simpa [hx_cutoff] using hx_v_pos
    have hx_factor_nonneg : 0 ≤ 1 - eta x := sub_nonneg.mpr (heta_le_one x)
    by_contra hx_u_not_pos
    have hx_u_nonpos : u x ≤ 0 := le_of_not_gt hx_u_not_pos
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos hx_factor_nonneg hx_u_nonpos)) hx_product_pos
  have hS_subset_hu_pos : S ≤ᵐ[μ] {x | 0 < u x} := by
    filter_upwards [hu_pos_on_S'] with x hx_u_pos
    intro hxS
    exact hx_u_pos hxS
  have hv_zero_on_S : ∀ᵐ x ∂μ, x ∈ S → v x = 0 := by
    filter_upwards [hv_cutoff] with x hx_cutoff
    intro hxS
    simpa [heta_eq_one_on_S x hxS] using hx_cutoff
  have hdisjoint : AEDisjoint μ (D ∩ {x | 0 < v x}) S := by
    apply measure_mono_null_ae (t := (∅ : Set X))
    · filter_upwards [hv_zero_on_S] with x hx_zero
      intro hx
      rcases hx with ⟨⟨_, hx_v_pos⟩, hxS⟩
      exact False.elim (by simp [hx_zero hxS] at hx_v_pos)
    · simp
  have hunion_subset :
      (D ∩ {x | 0 < v x}) ∪ S ≤ᵐ[μ] D ∩ {x | 0 < u x} := by
    filter_upwards [hv_pos_subset_hu_pos, hS_subset_hu_pos] with x hx_v_to_u hxS_to_u
    intro hx_union
    rcases hx_union with hx_v | hxS
    · exact ⟨hx_v.1, hx_v_to_u hx_v.2⟩
    · exact ⟨hSD hxS, hxS_to_u hxS⟩
  have hunion_measure :
      μ ((D ∩ {x | 0 < v x}) ∪ S) = μ (D ∩ {x | 0 < v x}) + μ S :=
    measure_union₀' hphase_v_in_D_null hdisjoint
  have hphase_u_not_top : μ (D ∩ {x | 0 < u x}) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hD_not_top
  have hphase_v_not_top : μ (D ∩ {x | 0 < v x}) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hD_not_top
  have hS_not_top : μ S ≠ ∞ := measure_ne_top_of_subset hSD hD_not_top
  have hphase_u_rep_ae :
      toMeasurable μ (D ∩ {x | 0 < u x}) =ᵐ[μ] D ∩ {x | 0 < u x} :=
    hphase_u_in_D_null.toMeasurable_ae_eq
  have hphase_u_rep_measure :
      μ (toMeasurable μ (D ∩ {x | 0 < u x})) = μ (D ∩ {x | 0 < u x}) :=
    measure_congr hphase_u_rep_ae
  have hphase_u_rep_not_top :
      μ (toMeasurable μ (D ∩ {x | 0 < u x})) ≠ ∞ := by
    rw [hphase_u_rep_measure]
    exact hphase_u_not_top
  have hmeasure_bound :
      μ (D ∩ {x | 0 < v x}) + μ S ≤
        μ (toMeasurable μ (D ∩ {x | 0 < u x})) := by
    calc
      μ (D ∩ {x | 0 < v x}) + μ S =
          μ ((D ∩ {x | 0 < v x}) ∪ S) := hunion_measure.symm
      _ ≤ μ (D ∩ {x | 0 < u x}) := measure_mono_ae hunion_subset
      _ = μ (toMeasurable μ (D ∩ {x | 0 < u x})) := hphase_u_rep_measure.symm
  calc
    (μ (D ∩ {x | 0 < v x})).toReal + (μ S).toReal =
        (μ (D ∩ {x | 0 < v x}) + μ S).toReal :=
          (ENNReal.toReal_add hphase_v_not_top hS_not_top).symm
    _ ≤ (μ (toMeasurable μ (D ∩ {x | 0 < u x}))).toReal :=
      ENNReal.toReal_mono hphase_u_rep_not_top hmeasure_bound
    _ = (μ (D ∩ {x | 0 < u x})).toReal :=
      congrArg ENNReal.toReal hphase_u_rep_measure

end MathLeanDirichletHeatKernelBounds.Internal
