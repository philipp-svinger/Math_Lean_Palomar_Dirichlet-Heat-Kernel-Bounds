/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import Mathlib.MeasureTheory.Integral.Average

/-! Integral means and comparison geometry for open backward domain cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The genuine integral average on a cylinder. -/
def cylinderAverage (s : ℝ) (D : Set (Space d)) (t₀ : ℝ)
    (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ) : ℝ :=
  ⨍ z in centeredCylinder s D t₀ x₀ R, u z ∂volume

/-- The genuine L¹ mean oscillation, normalized by cylinder volume. -/
def cylinderMeanOscillation (s : ℝ) (D : Set (Space d)) (t₀ : ℝ)
    (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ) : ℝ :=
  ⨍ z in centeredCylinder s D t₀ x₀ R,
    |u z - cylinderAverage s D t₀ x₀ R u| ∂volume

/-- Averages are controlled by the mean absolute error from any fixed scalar. -/
theorem abs_average_sub_le_average_abs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (u : α → ℝ) (hu : Integrable u μ) (c : ℝ) :
    |(⨍ z, u z ∂μ) - c| ≤ ⨍ z, |u z - c| ∂μ := by
  have hsub : Integrable (fun z => u z - c) μ := hu.sub (integrable_const c)
  have heq : (⨍ z, u z ∂μ) - c = ⨍ z, u z - c ∂μ := by
    simpa only [Pi.sub_apply, average_const] using
      (average_sub hu (integrable_const c)).symm
  rw [heq, average_eq μ (fun z => u z - c),
    average_eq μ (fun z => |u z - c|)]
  simp only [smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr measureReal_nonneg)

/-- The centered L¹ oscillation is at most twice the error about a fixed scalar. -/
theorem average_abs_sub_average_le_twice_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (u : α → ℝ) (hu : Integrable u μ) (c : ℝ) :
    (⨍ z, |u z - (⨍ y, u y ∂μ)| ∂μ) ≤
      2 * (⨍ z, |u z - c| ∂μ) := by
  let a := ⨍ z, u z ∂μ
  have h₁ : Integrable (fun z => |u z - a|) μ := (hu.sub (integrable_const a)).abs
  have h₂ : Integrable (fun z => |u z - c|) μ := (hu.sub (integrable_const c)).abs
  have hp : ∀ z, |u z - a| ≤ |u z - c| + |a - c| := by
    intro z
    calc
      |u z - a| = |(u z - c) - (a - c)| := by rw [sub_sub_sub_cancel_right]
      _ ≤ |u z - c| + |a - c| := abs_sub _ _
  have hi : (∫ z, |u z - a| ∂μ) ≤
      (∫ z, |u z - c| ∂μ) + μ.real univ * |a - c| := by
    calc
      _ ≤ ∫ z, (|u z - c| + |a - c|) ∂μ :=
        integral_mono h₁ (h₂.add (integrable_const _)) hp
      _ = _ := by rw [integral_add h₂ (integrable_const _), integral_const]; simp [smul_eq_mul]
  have ha := abs_average_sub_le_average_abs μ u hu c
  change (⨍ z, |u z - a| ∂μ) ≤ 2 * (⨍ z, |u z - c| ∂μ)
  rw [average_eq μ (fun z => |u z - c|)] at ha
  rw [average_eq μ (fun z => |u z - a|), average_eq μ (fun z => |u z - c|)]
  simp only [smul_eq_mul] at ha ⊢
  have hμ : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hfin : μ.real univ * (μ.real univ)⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  have hbound : (μ.real univ)⁻¹ * (∫ z, |u z - a| ∂μ) ≤
      (μ.real univ)⁻¹ * (∫ z, |u z - c| ∂μ) + |a - c| := by
    have := mul_le_mul_of_nonneg_left hi (le_of_lt (inv_pos.mpr hμ))
    convert this using 1; field_simp
  linarith

/-- A nested finite-measure set compares its average with the larger mean
 using the larger set's L¹ oscillation. The volume factors are left explicit. -/
theorem nested_average_difference_le_oscillation
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (hAB : A ⊆ B)
    (hApos : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    (u : α → ℝ) (hu : IntegrableOn u B μ) :
    μ.real A * |(⨍ z in A, u z ∂μ) - (⨍ z in B, u z ∂μ)| ≤
      μ.real B * (⨍ z in B, |u z - (⨍ y in B, u y ∂μ)| ∂μ) := by
  let μA := μ.restrict A
  let μB := μ.restrict B
  have : IsFiniteMeasure μA := isFiniteMeasure_restrict.mpr hAfin
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hBfin
  have : NeZero μA := ⟨by
    intro hzero
    have : μA Set.univ = 0 := by rw [hzero]; simp
    exact hApos (by simpa [μA] using this)⟩
  have huA : Integrable u μA := hu.mono_set hAB
  let c := ⨍ z, u z ∂μB
  have hdiff : |(⨍ z, u z ∂μA) - c| ≤ ⨍ z, |u z - c| ∂μA :=
    abs_average_sub_le_average_abs μA u huA c
  have hmono : (∫ z, |u z - c| ∂μA) ≤ (∫ z, |u z - c| ∂μB) := by
    exact setIntegral_mono_set (hu.sub (integrableOn_const hBfin)).abs
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z - c)) hAB.eventuallySubset
  have hAeq : μ.real A * (⨍ z, |u z - c| ∂μA) =
      ∫ z, |u z - c| ∂μA := by
    simpa [μA, smul_eq_mul] using
      (measure_smul_average μA (fun z => |u z - c|))
  have hBeq : μ.real B * (⨍ z, |u z - c| ∂μB) =
      ∫ z, |u z - c| ∂μB := by
    simpa [μB, smul_eq_mul] using
      (measure_smul_average μB (fun z => |u z - c|))
  change μ.real A * |(⨍ z, u z ∂μA) - c| ≤
    μ.real B * (⨍ z, |u z - c| ∂μB)
  calc
    _ ≤ μ.real A * (⨍ z, |u z - c| ∂μA) :=
      mul_le_mul_of_nonneg_left hdiff measureReal_nonneg
    _ = ∫ z, |u z - c| ∂μA := hAeq
    _ ≤ ∫ z, |u z - c| ∂μB := hmono
    _ = _ := hBeq.symm

/-- Mean oscillation on a nested set is controlled by that of the larger
 set, with the exact volume factors and no monotonicity claim for averages. -/
theorem nested_oscillation_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (hAB : A ⊆ B)
    (hApos : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    (hBfin : μ B ≠ ∞)
    (u : α → ℝ) (hu : IntegrableOn u B μ) :
    μ.real A * (⨍ z in A, |u z - (⨍ y in A, u y ∂μ)| ∂μ) ≤
      2 * μ.real B * (⨍ z in B, |u z - (⨍ y in B, u y ∂μ)| ∂μ) := by
  let μA := μ.restrict A
  let μB := μ.restrict B
  have : IsFiniteMeasure μA := isFiniteMeasure_restrict.mpr hAfin
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hBfin
  have : NeZero μA := ⟨by
    intro hzero
    have : μA Set.univ = 0 := by rw [hzero]; simp
    exact hApos (by simpa [μA] using this)⟩
  have huA : Integrable u μA := hu.mono_set hAB
  let a := ⨍ z, u z ∂μA
  let b := ⨍ z, u z ∂μB
  have htwice := average_abs_sub_average_le_twice_error μA u huA b
  have hmono : (∫ z, |u z - b| ∂μA) ≤ (∫ z, |u z - b| ∂μB) := by
    exact setIntegral_mono_set (hu.sub (integrableOn_const hBfin)).abs
      (Filter.Eventually.of_forall fun z => abs_nonneg (u z - b)) hAB.eventuallySubset
  have hAeq : μ.real A * (⨍ z, |u z - b| ∂μA) =
      ∫ z, |u z - b| ∂μA := by
    simpa [μA, smul_eq_mul] using measure_smul_average μA (fun z => |u z - b|)
  have hBeq : μ.real B * (⨍ z, |u z - b| ∂μB) =
      ∫ z, |u z - b| ∂μB := by
    simpa [μB, smul_eq_mul] using measure_smul_average μB (fun z => |u z - b|)
  change μ.real A * (⨍ z, |u z - a| ∂μA) ≤
    2 * μ.real B * (⨍ z, |u z - b| ∂μB)
  calc
    _ ≤ μ.real A * (2 * (⨍ z, |u z - b| ∂μA)) :=
      mul_le_mul_of_nonneg_left htwice measureReal_nonneg
    _ = 2 * (∫ z, |u z - b| ∂μA) := by rw [← hAeq]; ring
    _ ≤ 2 * (∫ z, |u z - b| ∂μB) := by gcongr
    _ = _ := by rw [← hBeq]; ring

/-- The mean oscillation on a positive finite domain cylinder is at most
 twice the L¹ error from any fixed space-time scalar. -/
theorem cylinderMeanOscillation_le_twice_error
    (s : ℝ) (D : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (u : SpaceTime d → ℝ)
    (hpos : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ R) ≠ 0)
    (hfin : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ R) ≠ ∞)
    (hu : IntegrableOn u (centeredCylinder s D t₀ x₀ R) volume)
    (c : ℝ) :
    cylinderMeanOscillation s D t₀ x₀ R u ≤
      2 * (⨍ z in centeredCylinder s D t₀ x₀ R, |u z - c| ∂volume) := by
  let μ : Measure (SpaceTime d) := volume.restrict (centeredCylinder s D t₀ x₀ R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have : NeZero μ := ⟨by
    intro hzero
    have : μ Set.univ = 0 := by rw [hzero]; simp
    exact hpos (by simpa [μ] using this)⟩
  exact average_abs_sub_average_le_twice_error μ u hu c

/-- Nested domain cylinders compare their averages through the larger
 cylinder's L¹ mean oscillation and the actual volume ratio. -/
theorem cylinderAverage_difference_le_oscillation
    (s : ℝ) (D : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (u : SpaceTime d → ℝ)
    (hrpos : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ r) ≠ 0)
    (hrfin : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ r) ≠ ∞)
    (hRfin : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ R) ≠ ∞)
    (hu : IntegrableOn u (centeredCylinder s D t₀ x₀ R) volume) :
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₀ x₀ r) *
      |cylinderAverage s D t₀ x₀ r u - cylinderAverage s D t₀ x₀ R u| ≤
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₀ x₀ R) *
      cylinderMeanOscillation s D t₀ x₀ R u := by
  exact nested_average_difference_le_oscillation volume
    (centeredCylinder s D t₀ x₀ r) (centeredCylinder s D t₀ x₀ R)
    (centeredCylinder_mono hs hr hrR) hrpos hrfin hRfin u hu

/-- The small-cylinder oscillation is bounded by the larger one
 times twice the ratio of their actual volumes. -/
theorem cylinderMeanOscillation_nested_le
    (s : ℝ) (D : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (u : SpaceTime d → ℝ)
    (hrpos : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ r) ≠ 0)
    (hrfin : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ r) ≠ ∞)
    (hRfin : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₀ x₀ R) ≠ ∞)
    (hu : IntegrableOn u (centeredCylinder s D t₀ x₀ R) volume) :
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₀ x₀ r) *
      cylinderMeanOscillation s D t₀ x₀ r u ≤
    2 * (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₀ x₀ R) *
      cylinderMeanOscillation s D t₀ x₀ R u := by
  exact nested_oscillation_le volume
    (centeredCylinder s D t₀ x₀ r) (centeredCylinder s D t₀ x₀ R)
    (centeredCylinder_mono hs hr hrR) hrpos hrfin hRfin u hu

/-- Every domain cylinder is bounded above by the full parabolic ball volume. -/
theorem centeredCylinder_volume_upper (hd : 0 < d) (s t₀ R : ℝ)
    (x₀ : Space d) (hR : 0 < R) (D : Set (Space d)) :
    (volume : Measure (SpaceTime d)) (centeredCylinder s D t₀ x₀ R) ≤
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1) := by
  rw [← centeredCylinder_volume hd t₀ x₀ R s hR]
  exact measure_mono (by
    intro z hz
    exact ⟨hz.1, ⟨Set.mem_univ _, hz.2.2⟩⟩)

/-- The chart density estimate and the full-cylinder formula give two-sided
 parabolic volume control at a chart center. -/
theorem LipschitzGraphChart.centeredCylinder_volume_bounds
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (s t₀ R : ℝ) (hR : 0 < R)
    (hRchart : R ≤ c.radius) :
    (volume : Measure ℝ) (backwardInterval s t₀ R) *
      (ENNReal.ofReal ((R / (16 * (2 + (K : ℝ)))) ^ d) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ z R) ∧
    (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ z R) ≤
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1) := by
  exact ⟨c.interior_cylinder_volume_lower K hK hd s t₀ R hR hRchart,
    centeredCylinder_volume_upper hd s t₀ R z hR Ω⟩

/-- Pointwise cylinder containment with exact time-endpoint and spatial conditions. -/
theorem centeredCylinder_comparison_subset {s t₁ t₀ r R : ℝ}
    {D : Set (Space d)} {x₁ x₀ : Space d}
    (hleft : t₀ - R ^ (2 * s) ≤ t₁ - r ^ (2 * s))
    (hright : t₁ ≤ t₀) (hspace : ‖x₁ - x₀‖ + r ≤ R) :
    centeredCylinder s D t₁ x₁ r ⊆ centeredCylinder s D t₀ x₀ R :=
  centeredCylinder_subset hleft hright hspace

/-- Either cylinder fits in a common one whose time endpoint is later. -/
theorem centeredCylinder_common_enlargement
    {s t₁ t₂ T r₁ r₂ R : ℝ} {D : Set (Space d)}
    {x₁ x₂ X : Space d}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T)
    (hl₁ : T - R ^ (2 * s) ≤ t₁ - r₁ ^ (2 * s))
    (hl₂ : T - R ^ (2 * s) ≤ t₂ - r₂ ^ (2 * s))
    (hx₁ : ‖x₁ - X‖ + r₁ ≤ R)
    (hx₂ : ‖x₂ - X‖ + r₂ ≤ R) :
    centeredCylinder s D t₁ x₁ r₁ ⊆ centeredCylinder s D T X R ∧
    centeredCylinder s D t₂ x₂ r₂ ⊆ centeredCylinder s D T X R :=
  ⟨centeredCylinder_subset hl₁ ht₁ hx₁,
   centeredCylinder_subset hl₂ ht₂ hx₂⟩

/-- The incidence relation between a center and points in its cylinder is measurable. -/
theorem measurableSet_centeredCylinder_incidence (s R : ℝ)
    {D : Set (Space d)} (hD : MeasurableSet D) :
    MeasurableSet {p : SpaceTime d × SpaceTime d |
      p.2 ∈ centeredCylinder s D p.1.1 p.1.2 R} := by
  change MeasurableSet
    ({p : SpaceTime d × SpaceTime d | p.1.1 - R ^ (2 * s) < p.2.1 ∧ p.2.1 < p.1.1} ∩
      {p : SpaceTime d × SpaceTime d | p.2.2 ∈ D ∧ dist p.2.2 p.1.2 < R})
  apply MeasurableSet.inter
  · exact (measurableSet_lt (f := fun p : SpaceTime d × SpaceTime d => p.1.1 - R ^ (2 * s))
      (g := fun p => p.2.1) (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (f := fun p : SpaceTime d × SpaceTime d => p.2.1)
          (g := fun p => p.1.1) (by fun_prop) (by fun_prop))
  · exact (hD.preimage (by fun_prop : Measurable (fun p : SpaceTime d × SpaceTime d =>
      p.2.2))).inter
      (measurableSet_lt (f := fun p : SpaceTime d × SpaceTime d => dist p.2.2 p.1.2)
        (g := fun _ => R) (by fun_prop) measurable_const)

/-- Parameter integration over moving cylinders preserves joint measurability. -/
theorem measurable_cylinderIntegral (s R : ℝ) {D : Set (Space d)}
    (hD : MeasurableSet D) (f : SpaceTime d × SpaceTime d → ℝ)
    (hf : Measurable f) :
    Measurable (fun z : SpaceTime d =>
      ∫ w in centeredCylinder s D z.1 z.2 R, f (z, w) ∂volume) := by
  have hi := (hf.indicator (measurableSet_centeredCylinder_incidence s R
    hD)).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (SpaceTime d)))
  convert hi.measurable using 1
  ext z
  have hm : MeasurableSet (centeredCylinder s D z.1 z.2 R) :=
    measurableSet_Ioo.prod (hD.inter measurableSet_ball)
  rw [← integral_indicator hm]
  rfl

/-- The real volume of a moving cylinder is a measurable function of its center. -/
theorem measurable_centeredCylinder_volume_real (s R : ℝ)
    {D : Set (Space d)} (hD : MeasurableSet D) :
    Measurable (fun z : SpaceTime d =>
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D z.1 z.2 R)) := by
  simpa using measurable_cylinderIntegral s R hD (fun _ => (1 : ℝ)) measurable_const

/-- Cylinder averages are measurable in both the time and spatial center. -/
theorem measurable_cylinderAverage (s R : ℝ) {D : Set (Space d)}
    (hD : MeasurableSet D) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun z : SpaceTime d => cylinderAverage s D z.1 z.2 R u) := by
  have hv := (measurable_centeredCylinder_volume_real s R hD).inv
  have hi := measurable_cylinderIntegral s R hD (fun p => u p.2) (hu.comp measurable_snd)
  simpa [cylinderAverage, average_eq, smul_eq_mul, measureReal_def, Pi.mul_def, Pi.inv_def] using
    hv.mul hi

/-- Genuine L¹ mean oscillations are measurable functions of the center. -/
theorem measurable_cylinderMeanOscillation (s R : ℝ) {D : Set (Space d)}
    (hD : MeasurableSet D) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun z : SpaceTime d => cylinderMeanOscillation s D z.1 z.2 R u) := by
  have ha := measurable_cylinderAverage s R hD u hu
  have hf : Measurable (fun p : SpaceTime d × SpaceTime d =>
      |u p.2 - cylinderAverage s D p.1.1 p.1.2 R u|) :=
    continuous_abs.measurable.comp ((hu.comp measurable_snd).sub (ha.comp measurable_fst))
  have hi := measurable_cylinderIntegral s R hD _ hf
  have hv := (measurable_centeredCylinder_volume_real s R hD).inv
  simpa [cylinderMeanOscillation, average_eq, smul_eq_mul, measureReal_def, Pi.mul_def,
    Pi.inv_def] using hv.mul hi

/-- Enlargement absorbs both a spatial gap `r` and a time gap `r^(2s)`. -/
def cylinderEnlargementFactor (s : ℝ) : ℝ := max 2 (2 ^ (2 * s)⁻¹)

theorem cylinderEnlargementFactor_bounds {s : ℝ} (hs : 0 < s) :
    2 ≤ cylinderEnlargementFactor s ∧ 2 ≤ (cylinderEnlargementFactor s) ^ (2 * s) := by
  refine ⟨le_max_left _ _, ?_⟩
  have hp : 0 < 2 * s := by positivity
  have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    (le_max_right 2 (2 ^ (2 * s)⁻¹)) hp.le
  simpa only [cylinderEnlargementFactor, Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.ne']
    using h

/-- For `s < 1/2`, a radius factor of four covers both the time and spatial enlargements. -/
theorem cylinderEnlargementFactor_quarter : cylinderEnlargementFactor (1 / 4) = 4 := by
  norm_num [cylinderEnlargementFactor, Real.rpow_two]

/-- Nearby backward cylinders fit in the cylinder based at the later endpoint.
The proof uses separate time and space inequalities, including when `s < 1/2`. -/
theorem centeredCylinder_nearby_union_subset
    {s t₁ t₂ r : ℝ} {D : Set (Space d)} {x₁ x₂ : Space d}
    (hs : 0 < s) (hr : 0 < r)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r) :
    centeredCylinder s D t₁ x₁ r ∪ centeredCylinder s D t₂ x₂ r ⊆
      centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r) := by
  obtain ⟨hk, hkp⟩ := cylinderEnlargementFactor_bounds hs
  have hk0 : 0 ≤ cylinderEnlargementFactor s := by linarith
  have hp0 := (Real.rpow_pos_of_pos hr (2 * s)).le
  have hp : 2 * r ^ (2 * s) ≤ (cylinderEnlargementFactor s * r) ^ (2 * s) := by
    rw [Real.mul_rpow hk0 hr.le]
    exact mul_le_mul_of_nonneg_right hkp hp0
  have ht₁ : max t₁ t₂ - t₁ ≤ r ^ (2 * s) := by
    rcases le_total t₁ t₂ with h | h
    · rw [max_eq_right h]
      have := (abs_le.mp ht).1
      linarith
    · rw [max_eq_left h]; linarith
  have ht₂ : max t₁ t₂ - t₂ ≤ r ^ (2 * s) := by
    rcases le_total t₁ t₂ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      exact (abs_le.mp ht).2
  have hkr : 2 * r ≤ cylinderEnlargementFactor s * r :=
    mul_le_mul_of_nonneg_right hk hr.le
  obtain ⟨h₁, h₂⟩ := centeredCylinder_common_enlargement
    (D := D) (x₁ := x₁) (x₂ := x₂) (X := x₁)
    (le_max_left t₁ t₂) (le_max_right t₁ t₂)
    (by linarith : max t₁ t₂ - (cylinderEnlargementFactor s * r) ^ (2 * s) ≤ t₁ - r ^ (2 * s))
    (by linarith : max t₁ t₂ - (cylinderEnlargementFactor s * r) ^ (2 * s) ≤ t₂ - r ^ (2 * s))
    (by simpa using (show r ≤ cylinderEnlargementFactor s * r by linarith))
    (by rw [norm_sub_rev]; linarith : ‖x₂ - x₁‖ + r ≤ cylinderEnlargementFactor s * r)
  exact union_subset h₁ h₂

/-- Explicit past-time and spatial margins put the common enlargement inside
 the region where the oscillation data are available. -/
theorem centeredCylinder_nearby_buffered
    {s t₁ t₂ t₀ r R : ℝ} {D : Set (Space d)} {x₁ x₂ x₀ : Space d}
    (hs : 0 < s) (hr : 0 < r)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r)
    (hpast : t₀ - R ^ (2 * s) ≤
      max t₁ t₂ - (cylinderEnlargementFactor s * r) ^ (2 * s))
    (hend : max t₁ t₂ ≤ t₀)
    (hspace : ‖x₁ - x₀‖ + cylinderEnlargementFactor s * r ≤ R) :
    (centeredCylinder s D t₁ x₁ r ∪ centeredCylinder s D t₂ x₂ r ⊆
      centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) ∧
    (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r) ⊆
      centeredCylinder s D t₀ x₀ R) :=
  ⟨centeredCylinder_nearby_union_subset hs hr ht hx,
    centeredCylinder_subset hpast hend hspace⟩

/-- Two sets compare their means through the oscillation on a common container. -/
theorem common_container_average_difference_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B E : Set α) (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hA : μ A ≠ 0) (hB : μ B ≠ 0) (hEfin : μ E ≠ ∞)
    (u : α → ℝ) (hu : IntegrableOn u E μ) :
    |(⨍ z in A, u z ∂μ) - (⨍ z in B, u z ∂μ)| ≤
      (μ.real E / μ.real A + μ.real E / μ.real B) *
        (⨍ z in E, |u z - (⨍ w in E, u w ∂μ)| ∂μ) := by
  have hAfin := ne_top_of_le_ne_top hEfin (measure_mono hAE)
  have hBfin := ne_top_of_le_ne_top hEfin (measure_mono hBE)
  have hAp : 0 < μ.real A := ENNReal.toReal_pos hA hAfin
  have hBp : 0 < μ.real B := ENNReal.toReal_pos hB hBfin
  have ha := nested_average_difference_le_oscillation μ A E hAE hA hAfin hEfin u hu
  have hb := nested_average_difference_le_oscillation μ B E hBE hB hBfin hEfin u hu
  have ha' : |(⨍ z in A, u z ∂μ) - (⨍ z in E, u z ∂μ)| ≤
      (μ.real E * (⨍ z in E, |u z - (⨍ w in E, u w ∂μ)| ∂μ)) / μ.real A :=
    (le_div_iff₀ hAp).2 (by simpa only [mul_comm] using ha)
  have hb' : |(⨍ z in B, u z ∂μ) - (⨍ z in E, u z ∂μ)| ≤
      (μ.real E * (⨍ z in E, |u z - (⨍ w in E, u w ∂μ)| ∂μ)) / μ.real B :=
    (le_div_iff₀ hBp).2 (by simpa only [mul_comm] using hb)
  calc
    _ ≤ |(⨍ z in A, u z ∂μ) - (⨍ z in E, u z ∂μ)| +
        |(⨍ z in B, u z ∂μ) - (⨍ z in E, u z ∂μ)| := by
      simpa only [abs_sub_comm] using
        (abs_sub_le (⨍ z in A, u z ∂μ) (⨍ z in E, u z ∂μ) (⨍ z in B, u z ∂μ))
    _ ≤ _ := by
      convert add_le_add ha' hb' using 1; ring

/-- Domain cylinders have finite volume without any domain regularity assumption. -/
theorem centeredCylinder_volume_ne_top (hd : 0 < d) (s t R : ℝ)
    (x : Space d) (hR : 0 < R) (D : Set (Space d)) :
    (volume : Measure (SpaceTime d)) (centeredCylinder s D t x R) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (centeredCylinder_volume_upper hd s t R x hR D)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top

/-- Homogeneous upper volume estimate in real units. -/
theorem centeredCylinder_volume_real_upper (hd : 0 < d) (s t R : ℝ)
    (x : Space d) (hR : 0 < R) (D : Set (Space d)) :
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x R) ≤
      (volume : Measure (Space d)).real (ball 0 1) * R ^ (d + 2 * s) := by
  have hfin : ENNReal.ofReal (R ^ (d + 2 * s)) *
      (volume : Measure (Space d)) (ball 0 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top
  have h := ENNReal.toReal_mono hfin (centeredCylinder_volume_upper hd s t R x hR D)
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hR _).le, mul_comm] using h

/-- Exact time length converts a spatial density coefficient into the
 homogeneous exponent `d + 2s`. -/
theorem cylinder_density_factorization (s t R a : ℝ) (hR : 0 < R) (ha : 0 < a) :
    ((volume : Measure ℝ) (backwardInterval s t R) *
      (ENNReal.ofReal ((R / a) ^ d) *
        (volume : Measure (Space d)) (ball 0 1))).toReal =
      ((volume : Measure (Space d)).real (ball 0 1) / a ^ d) *
        R ^ (d + 2 * s) := by
  have ht : (volume : Measure ℝ) (backwardInterval s t R) =
      ENNReal.ofReal (R ^ (2 * s)) := by
    simp [backwardInterval, Real.volume_Ioo]
  rw [ht, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hR _).le,
    ENNReal.toReal_ofReal (pow_nonneg (div_pos hR ha).le _),
    Real.rpow_add hR, Real.rpow_natCast, div_pow]
  simp only [measureReal_def]
  ring

/-- At closure centers with a nearest boundary chart, spatial density gives
 explicit two-sided homogeneous cylinder bounds at every admissible radius. -/
theorem LipschitzGraphChart.centeredCylinder_volume_real_bounds
    {Ω : Set (Space d)} {z : Space d} (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (x : Space d) (hx : x ∈ closure Ω)
    (hnearest : boundaryDistance Ω x = dist x z)
    (s t R : ℝ) (hR : 0 < R) (hRc : R / 2 ≤ c.radius) :
    ((volume : Measure (Space d)).real (ball 0 1) / (32 * (2 + (K : ℝ))) ^ d) *
        R ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x R) ∧
    (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x R) ≤
      (volume : Measure (Space d)).real (ball 0 1) * R ^ (d + 2 * s) := by
  refine ⟨?_, centeredCylinder_volume_real_upper hd s t R x hR Ω⟩
  have h := ENNReal.toReal_mono (centeredCylinder_volume_ne_top hd s t R x hR Ω)
    (c.interior_cylinder_volume_lower_closure_center K hK hd x hx hnearest s t R hR hRc)
  rw [cylinder_density_factorization s t R _ hR (by positivity)] at h
  exact h

/-- Positivity of the explicit density constant, including dimension one. -/
theorem cylinder_density_constant_pos (a : ℝ) (ha : 0 < a) :
    0 < (volume : Measure (Space d)).real (ball 0 1) / a ^ d := by
  apply div_pos _ (pow_pos ha _)
  exact ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0 : Space d) (by norm_num)))
    measure_ball_ne_top

/-- The oscillation on the common enlargement controls averages at both
 nearby centers; all cylinders are inside the input region by explicit margins. -/
theorem cylinderAverage_nearby_difference_le
    {s t₁ t₂ t₀ r R M β : ℝ} {D : Set (Space d)} {x₁ x₂ x₀ : Space d}
    (hd : 0 < d) (hs : 0 < s) (hr : 0 < r) (hR : 0 < R)
    (ht : |t₁ - t₂| ≤ r ^ (2 * s)) (hx : ‖x₁ - x₂‖ ≤ r)
    (hpast : t₀ - R ^ (2 * s) ≤
      max t₁ t₂ - (cylinderEnlargementFactor s * r) ^ (2 * s))
    (hend : max t₁ t₂ ≤ t₀)
    (hspace : ‖x₁ - x₀‖ + cylinderEnlargementFactor s * r ≤ R)
    (hpos₁ : (volume : Measure (SpaceTime d)) (centeredCylinder s D t₁ x₁ r) ≠ 0)
    (hpos₂ : (volume : Measure (SpaceTime d)) (centeredCylinder s D t₂ x₂ r) ≠ 0)
    (u : SpaceTime d → ℝ) (hu : IntegrableOn u (centeredCylinder s D t₀ x₀ R) volume)
    (A : Set (SpaceTime d)) (hcenter : (max t₁ t₂, x₁) ∈ A)
    (rStar : ℝ) (hscale : cylinderEnlargementFactor s * r ≤ rStar)
    (hosc : ∀ t x, (t, x) ∈ A → ∀ ρ, 0 < ρ → ρ ≤ rStar →
      centeredCylinder s D t x ρ ⊆ centeredCylinder s D t₀ x₀ R →
      cylinderMeanOscillation s D t x ρ u ≤ M * ρ ^ β) :
    |cylinderAverage s D t₁ x₁ r u - cylinderAverage s D t₂ x₂ r u| ≤
      ((volume : Measure (SpaceTime d)).real
          (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) /
        (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r) +
       (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D (max t₁ t₂) x₁ (cylinderEnlargementFactor s * r)) /
        (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r)) *
      (M * (cylinderEnlargementFactor s * r) ^ β) := by
  obtain ⟨hsmall, hlarge⟩ := centeredCylinder_nearby_buffered hs hr ht hx hpast hend hspace
  have hk : 0 < cylinderEnlargementFactor s :=
    lt_of_lt_of_le (by norm_num) (cylinderEnlargementFactor_bounds hs).1
  have hfin := ne_top_of_le_ne_top (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR D)
    (measure_mono hlarge)
  have hc := common_container_average_difference_le volume _ _ _
    (Set.Subset.trans Set.subset_union_left hsmall)
    (Set.Subset.trans Set.subset_union_right hsmall)
    hpos₁ hpos₂ hfin u (hu.mono_set hlarge)
  exact hc.trans (mul_le_mul_of_nonneg_left (hosc _ _ hcenter _ (mul_pos hk hr) hscale hlarge)
    (add_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_nonneg measureReal_nonneg measureReal_nonneg)))

/-- Mean oscillation is nonnegative. -/
theorem cylinderMeanOscillation_nonneg (s : ℝ) (D : Set (Space d))
    (t : ℝ) (x : Space d) (R : ℝ) (u : SpaceTime d → ℝ) :
    0 ≤ cylinderMeanOscillation s D t x R u :=
  average_nonneg (fun _ => abs_nonneg _)

/-- Multiplying the mean oscillation by the cylinder volume gives the unnormalized Campanato
integral. -/
theorem cylinderMeanOscillation_mul_volume
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d) (R : ℝ)
    (hfin : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x R) ≠ ∞)
    (u : SpaceTime d → ℝ) :
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x R) *
      cylinderMeanOscillation s D t x R u =
      ∫ z in centeredCylinder s D t x R, |u z - cylinderAverage s D t x R u| ∂volume := by
  let μ : Measure (SpaceTime d) := volume.restrict (centeredCylinder s D t x R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  simpa [μ, cylinderMeanOscillation, smul_eq_mul] using
    measure_smul_average μ (fun z => |u z - cylinderAverage s D t x R u|)

/-- Geometric radii bracket every positive radius below the base scale. -/
theorem exists_geometric_radius_bracket {θ r R : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ n : ℕ, r ≤ θ ^ n * R ∧ θ ^ n * R ≤ r / θ ∧ θ ^ n * R ≤ R := by
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hR) ((div_le_one hR).2 hrR) hθ hθ1
  refine ⟨n, (div_le_iff₀ hR).1 hn', ?_, ?_⟩
  · apply (le_div_iff₀ hθ).2
    have := (lt_div_iff₀ hR).1 hn
    rw [pow_succ] at this
    nlinarith
  · exact mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)

/-- Genuine Campanato integral estimates on geometric radii imply normalized
 oscillation estimates at every radius. Only nested absolute deviations are
 compared. The coefficient depends on density, dimension, order and ratio,
 and works also when the input constant is zero. -/
theorem cylinderMeanOscillation_geometric_bound
    (hd : 0 < d) {s θ R c M β : ℝ} (hs : 0 < s)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (D : Set (Space d)) (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : ∀ ρ, 0 < ρ → ρ ≤ R →
      c * ρ ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x ρ))
    (hosc : ∀ n : ℕ,
      (∫ z in centeredCylinder s D t x (θ ^ n * R),
        |u z - cylinderAverage s D t x (θ ^ n * R) u| ∂volume) ≤
          M * (θ ^ n * R) ^ (d + 2 * s + β)) :
    ∀ r, 0 < r → r ≤ R →
      cylinderMeanOscillation s D t x r u ≤
        (2 * M / (c * θ ^ (d + 2 * s + β))) * r ^ β := by
  intro r hr hrR
  obtain ⟨n, hrn, hnr, hnR⟩ := exists_geometric_radius_bracket hθ hθ1 hr hrR
  let q := θ ^ n * R
  have hq : 0 < q := mul_pos (pow_pos hθ _) hR
  have hrfin := centeredCylinder_volume_ne_top hd s t r x hr D
  have hqfin := centeredCylinder_volume_ne_top hd s t q x hq D
  have hlow := hlower r hr hrR
  have hvpos : 0 < (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x r) :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hr _)) hlow
  have hrpos : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x r) ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hvpos
  have hnested := cylinderMeanOscillation_nested_le s D t x r q hs hr hrn u
    hrpos hrfin hqfin (hu.mono_set (centeredCylinder_mono hs hq hnR))
  rw [mul_assoc, cylinderMeanOscillation_mul_volume s D t x q hqfin u] at hnested
  have hbound : (c * r ^ (d + 2 * s)) * cylinderMeanOscillation s D t x r u ≤
      2 * M * q ^ (d + 2 * s + β) := by
    calc
      _ ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x r) *
          cylinderMeanOscillation s D t x r u :=
        mul_le_mul_of_nonneg_right hlow (cylinderMeanOscillation_nonneg _ _ _ _ _ _)
      _ ≤ _ := hnested.trans (by
        simpa [q, mul_assoc] using
          mul_le_mul_of_nonneg_left (hosc n) (by norm_num : (0 : ℝ) ≤ 2))
  have he : 0 ≤ (d : ℝ) + 2 * s + β := by positivity
  have hpow := Real.rpow_le_rpow hq.le hnr he
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * M))
  have heq : 2 * M * (r / θ) ^ (d + 2 * s + β) =
      (c * r ^ (d + 2 * s)) *
        ((2 * M / (c * θ ^ (d + 2 * s + β))) * r ^ β) := by
    rw [Real.div_rpow hr.le hθ.le, Real.rpow_add hr]
    field_simp
  rw [heq] at hbound'
  exact (mul_le_mul_iff_right₀ (mul_pos hc (Real.rpow_pos_of_pos hr _))).1 hbound'

/-- Domain measurability gives measurable open backward cylinders. -/
theorem measurableSet_centeredCylinder (s : ℝ) {D : Set (Space d)}
    (hD : MeasurableSet D) (t : ℝ) (x : Space d) (R : ℝ) :
    MeasurableSet (centeredCylinder s D t x R) :=
  measurableSet_Ioo.prod (hD.inter measurableSet_ball)

/-- A lower density bound and the universal upper bound give the explicit
 homogeneous volume ratio for comparison cylinders, even at different centers. -/
theorem centeredCylinder_volume_ratio_le
    (hd : 0 < d) (s : ℝ) (D : Set (Space d)) (t₁ t₂ : ℝ) (x₁ x₂ : Space d)
    {r R c : ℝ} (hr : 0 < r) (hR : 0 < R) (hc : 0 < c)
    (hlower : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r)) :
    (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ R) /
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r) ≤
      ((volume : Measure (Space d)).real (ball 0 1) / c) *
        (R / r) ^ (d + 2 * s) := by
  have hu := centeredCylinder_volume_real_upper hd s t₂ R x₂ hR D
  calc
    _ ≤ ((volume : Measure (Space d)).real (ball 0 1) * R ^ (d + 2 * s)) /
        (c * r ^ (d + 2 * s)) := by
      exact div_le_div₀ (mul_nonneg measureReal_nonneg (Real.rpow_pos_of_pos hR _).le) hu
        (mul_pos hc (Real.rpow_pos_of_pos hr _)) hlower
    _ = _ := by rw [Real.div_rpow hR.le hr.le]; ring

end MathLeanDirichletHeatKernelBounds.Internal
