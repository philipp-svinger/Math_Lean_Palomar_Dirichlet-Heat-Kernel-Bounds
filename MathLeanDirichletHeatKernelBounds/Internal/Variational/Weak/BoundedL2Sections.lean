/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Support for localizing a public weak solution: a time-integrable spatial bound
produces genuine Bochner-integrable `L²` sections. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ENNReal

/-- A jointly a.e. strongly measurable scalar field with an integrable-in-time
spatial bound has genuine Bochner-integrable `L²` sections. The time majorant
is only required to be in `L¹`; no `L²`-in-time hypothesis is used. -/
theorem l2Sections_of_ae_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure ℝ} {ν : Measure X} [SFinite μ] [IsFiniteMeasure ν]
    [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (B : ℝ → ℝ)
    (hv : AEStronglyMeasurable v (μ.prod ν))
    (hB : Integrable B μ)
    (hbound : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖v (t, x)‖ ≤ ‖B t‖) :
    ∃ k : ℝ → Lp ℝ 2 ν,
      Integrable k μ ∧
      (∀ᵐ t ∂μ, (k t : X → ℝ) =ᵐ[ν] fun x => v (t, x)) ∧
      (∀ᵐ t ∂μ, ‖k t‖ ≤ Real.sqrt (ν Set.univ).toReal * ‖B t‖) ∧
      (∫ t, ‖k t‖ ∂μ) ≤
        Real.sqrt (ν Set.univ).toReal * (∫ t, ‖B t‖ ∂μ) := by
  let ψ := hv.mk v
  let k : ℝ → Lp ℝ 2 ν := l2Slice ν ψ
  have hψmeas : Measurable ψ := by
    dsimp [ψ]
    exact hv.measurable_mk
  have hkmeas : StronglyMeasurable k := by
    dsimp [k]
    exact stronglyMeasurable_l2Slice ν ψ hψmeas
  have hψslice : ∀ᵐ t ∂μ,
      (fun x => v (t, x)) =ᵐ[ν] fun x => ψ (t, x) :=
    Measure.ae_ae_of_ae_prod hv.ae_eq_mk
  have hsection : ∀ᵐ t ∂μ,
      (k t : X → ℝ) =ᵐ[ν] fun x => v (t, x) := by
    filter_upwards [hψslice, hbound] with t hvψ hbt
    have hψbound : ∀ᵐ x ∂ν, ‖ψ (t, x)‖ ≤ ‖B t‖ := by
      filter_upwards [hvψ, hbt] with x hvx hbx
      rw [← hvx]
      exact hbx
    have hψsection : AEStronglyMeasurable (fun x => ψ (t, x)) ν := by
      exact (hψmeas.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
    have hψmem : MemLp (fun x => ψ (t, x)) 2 ν :=
      MemLp.of_bound hψsection ‖B t‖ hψbound
    have hψfinite : eLpNorm (fun x => ψ (t, x)) 2 ν < ∞ :=
      hψmem.eLpNorm_lt_top
    exact (l2Slice_ae ν ψ t hψfinite).trans hvψ.symm
  let C : ℝ := Real.sqrt (ν Set.univ).toReal
  have hfactor :
      (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = C := by
    rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow]
    have hmeasure : (measureUnivNNReal ν : ℝ) = (ν Set.univ).toReal := by
      rfl
    dsimp [C]
    rw [hmeasure]
  have hnorm : ∀ᵐ t ∂μ, ‖k t‖ ≤ C * ‖B t‖ := by
    filter_upwards [hsection, hbound] with t hkt hbt
    have hboundLp : ∀ᵐ x ∂ν, ‖(k t : X → ℝ) x‖ ≤ ‖B t‖ := by
      filter_upwards [hkt, hbt] with x hx hbx
      rw [hx]
      exact hbx
    have hLp := Lp.norm_le_of_ae_bound (μ := ν) (p := (2 : ℝ≥0∞))
      (norm_nonneg (B t)) hboundLp
    calc
      ‖k t‖ ≤ (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ‖B t‖ := hLp
      _ = C * ‖B t‖ := by rw [hfactor]
  have hmajor : Integrable (fun t : ℝ => C * ‖B t‖) μ := hB.norm.const_mul C
  have hk : Integrable k μ := hmajor.mono' hkmeas.aestronglyMeasurable hnorm
  refine ⟨k, hk, hsection, ?_, ?_⟩
  · filter_upwards [hnorm] with t ht
    simpa only [C] using ht
  · calc
      (∫ t, ‖k t‖ ∂μ) ≤ ∫ t, C * ‖B t‖ ∂μ :=
        integral_mono_ae hk.norm hmajor hnorm
      _ = C * (∫ t, ‖B t‖ ∂μ) := by rw [integral_const_mul]

/-- Concrete finite-volume version for a restricted spatial domain. The
constant is exactly the square root of its Lebesgue volume; the statement also
covers zero-volume and empty domains. -/
theorem boundedL2Sections {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (hDfinite : (volume : Measure (Space d)) D < ∞)
    (v : SpaceTime d → ℝ) (B : ℝ → ℝ)
    (hv : AEStronglyMeasurable v
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D)))
    (hB : Integrable B ((volume : Measure ℝ).restrict I))
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        ‖v (t, x)‖ ≤ ‖B t‖) :
    ∃ k : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D),
      Integrable k ((volume : Measure ℝ).restrict I) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (k t : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D]
          fun x => v (t, x)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ‖k t‖ ≤ Real.sqrt ((volume : Measure (Space d)) D).toReal * ‖B t‖) ∧
      (∫ t, ‖k t‖ ∂(volume : Measure ℝ).restrict I) ≤
        Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (∫ t, ‖B t‖ ∂(volume : Measure ℝ).restrict I) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (ne_of_lt hDfinite)
  let : MeasurableSpace.CountablyGenerated (Space d) := inferInstance
  let : SFinite ((volume : Measure (Space d)).restrict D) := inferInstance
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : IsSeparable ((volume : Measure (Space d)).restrict D) := inferInstance
  let : SecondCountableTopology
      (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) := inferInstance
  obtain ⟨k, hk, hsection, hnorm, hintegral⟩ :=
    l2Sections_of_ae_bound v B hv hB hbound
  refine ⟨k, hk, hsection, ?_, ?_⟩
  · filter_upwards [hnorm] with t ht
    simpa only [Measure.restrict_apply_univ] using ht
  · simpa only [Measure.restrict_apply_univ] using hintegral

end MathLeanDirichletHeatKernelBounds.Internal.Variational
