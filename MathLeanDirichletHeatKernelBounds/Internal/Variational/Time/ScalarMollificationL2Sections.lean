/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2SlicePath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarMollificationProductL2

/-! Actual L² paths and spatial sections of the literal scalar time averages.

Product L² data give L² spatial sections of each literal scalar average at
every time. The identification with a Bochner time average is a separate
pairing statement and is not asserted here. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]
variable (ν : Measure X) [SFinite ν]

private theorem scalarTimeMollifyProduct_memLp_section_of_measurable
    (n : ℕ) (v : ℝ × X → ℝ) (hv : Measurable v)
    (hLp : MemLp v 2 ((volume : Measure ℝ).prod ν)) (t : ℝ) :
    MemLp (fun x => scalarTimeMollifyProduct n v (t, x)) 2 ν := by
  let q : ℝ × X → ℝ := fun z => ‖v z‖ ^ 2
  have hq : Integrable q ((volume : Measure ℝ).prod ν) := by
    exact (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hsections : ∀ᵐ x ∂ν, MemLp (fun τ : ℝ => v (τ, x)) 2 volume := by
    have hqsections : ∀ᵐ x ∂ν, Integrable (fun τ : ℝ => q (τ, x)) volume :=
      hq.prod_left_ae
    filter_upwards [hqsections] with x hx
    have hsectionMeas : AEStronglyMeasurable (fun τ : ℝ => v (τ, x)) volume := by
      exact (hv.comp (by fun_prop)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hsectionMeas).2
    change Integrable (fun τ : ℝ => ‖v (τ, x)‖ ^ 2) volume at hx
    exact hx
  let κ : ℝ → ℝ := timeMollifier (timeMollifyRadius n)
    (timeMollifyRadius_pos n)
  let H : ℝ × X → ℝ := fun z => κ z.1 * ‖v (t - z.1, z.2)‖ ^ 2
  have hshift : Integrable
      (fun z : ℝ × X => ‖v (t - z.1, z.2)‖ ^ 2)
      ((volume : Measure ℝ).prod ν) := by
    have hmp : MeasurePreserving (fun z : ℝ × X => (t - z.1, z.2))
        ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) :=
      (volume.measurePreserving_sub_left t).prod (MeasurePreserving.id ν)
    exact (hmp.integrable_comp hq.aestronglyMeasurable).2 hq
  have hκcontinuous :=
    (timeMollifier_smooth (timeMollifyRadius n) (timeMollifyRadius_pos n)).continuous
  obtain ⟨C, hC⟩ := hκcontinuous.bounded_above_of_compact_support
    (timeMollifier_compact (timeMollifyRadius n) (timeMollifyRadius_pos n))
  have hH : Integrable H ((volume : Measure ℝ).prod ν) := by
    dsimp [H, κ]
    apply hshift.bdd_mul
    · exact (((timeMollifier_smooth (timeMollifyRadius n)
          (timeMollifyRadius_pos n)).continuous.measurable.comp measurable_fst)
        ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => hC z.1
  let m : X → ℝ := fun x => timeMollify (timeMollifyRadius n)
    (timeMollifyRadius_pos n) (fun τ => ‖v (τ, x)‖ ^ 2) t
  have hkernelMass (x : X) :
      m x = ∫ r : ℝ, H (r, x) ∂(volume : Measure ℝ) := by
    simp only [m, H, κ, timeMollify, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hmInt : Integrable m ν := by
    rw [show m = (fun x => ∫ r : ℝ, H (r, x) ∂(volume : Measure ℝ)) from
      funext hkernelMass]
    exact hH.swap.integral_prod_left
  have hmNonneg (x : X) : 0 ≤ m x := by
    simp only [m, timeMollify, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact integral_nonneg fun r =>
      mul_nonneg (timeMollifier_nonneg (timeMollifyRadius n)
        (timeMollifyRadius_pos n) r) (sq_nonneg _)
  have hw : Measurable (scalarTimeMollifyProduct n v) :=
    scalarTimeMollifyProduct_measurable n hv
  have hwSection : AEStronglyMeasurable
      (fun x => scalarTimeMollifyProduct n v (t, x)) ν := by
    exact (hw.comp (by fun_prop)).aestronglyMeasurable
  have hwSq : AEStronglyMeasurable
      (fun x => ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2) ν :=
    hwSection.norm.pow 2
  have hjensen : ∀ᵐ x ∂ν,
      ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2 ≤ m x := by
    filter_upwards [hsections] with x hx
    have h := timeMollify_sq_norm_le (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (fun τ => v (τ, x)) hx t
    simpa [scalarTimeMollifyProduct, m] using h
  have hwSqInt : Integrable
      (fun x => ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2) ν := by
    apply hmInt.mono' hwSq
    filter_upwards [hjensen] with x hx
    have hleft : 0 ≤ ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hleft]
    exact hx
  exact (memLp_two_iff_integrable_sq_norm hwSection).2 hwSqInt

/-- A product a.e. equality makes the literal scalar averages equal almost
everywhere in space at each fixed evaluation time. -/
theorem scalarTimeMollifyProduct_congr_ae_at_time
    {u v : ℝ × X → ℝ} (huv : u =ᵐ[(volume : Measure ℝ).prod ν] v)
    (n : ℕ) (t : ℝ) :
    (fun x => scalarTimeMollifyProduct n u (t, x)) =ᵐ[ν]
      (fun x => scalarTimeMollifyProduct n v (t, x)) := by
  have hswap : ∀ᵐ z ∂(ν.prod (volume : Measure ℝ)),
      u (z.2, z.1) = v (z.2, z.1) :=
    (measurePreserving_swap (μ := ν) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae huv
  have hsections := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hsections] with x hx
  have htime := timeMollify_congr_ae (timeMollifyRadius n)
    (timeMollifyRadius_pos n) hx
  simpa only [scalarTimeMollifyProduct] using congrFun htime t

/-- Product L² of the input gives L² spatial sections of its literal scalar
mollification at every evaluation time. No measurability or time-slice L²
hypothesis on the supplied representative is needed. -/
theorem scalarTimeMollifyProduct_memLp_section
    (n : ℕ) (v : ℝ × X → ℝ)
    (hv : MemLp v 2 ((volume : Measure ℝ).prod ν)) (t : ℝ) :
    MemLp (fun x => scalarTimeMollifyProduct n v (t, x)) 2 ν := by
  let hm := hv.aestronglyMeasurable
  let v₀ := hm.mk v
  have hv₀ : MemLp v₀ 2 ((volume : Measure ℝ).prod ν) :=
    hv.ae_eq hm.ae_eq_mk
  have hsection₀ := scalarTimeMollifyProduct_memLp_section_of_measurable
    ν n v₀ hm.measurable_mk hv₀ t
  have hcongr := scalarTimeMollifyProduct_congr_ae_at_time ν
    hm.ae_eq_mk n t
  exact (memLp_congr_ae hcongr).2 hsection₀

/-- The every-time section result implies the corresponding a.e.-time result. -/
theorem scalarTimeMollifyProduct_memLp_sections_ae
    (n : ℕ) (v : ℝ × X → ℝ)
    (hv : MemLp v 2 ((volume : Measure ℝ).prod ν)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun x => scalarTimeMollifyProduct n v (t, x)) 2 ν := by
  exact Filter.Eventually.of_forall fun t =>
    scalarTimeMollifyProduct_memLp_section ν n v hv t

/-- Construct an actual Bochner L² path from product L² data and retain both
its original almost-every-time spatial representatives and every-time L²
membership of every literal scalar mollification. -/
theorem exists_l2SlicePath_with_scalarMollified_sections_ae
    [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ)
    (hv : MemLp v 2 ((volume : Measure ℝ).prod ν)) :
    ∃ U : Lp (Lp ℝ 2 ν) 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ),
        (U t : X → ℝ) =ᵐ[ν] (fun x => v (t, x))) ∧
      ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ),
        MemLp (fun x => scalarTimeMollifyProduct n v (t, x)) 2 ν := by
  obtain ⟨U, hU⟩ := exists_l2SlicePath_of_memLp (volume : Measure ℝ) ν v hv
  refine ⟨U, hU, ?_⟩
  intro n
  exact scalarTimeMollifyProduct_memLp_sections_ae ν n v hv

end MathLeanDirichletHeatKernelBounds.Internal.Variational
