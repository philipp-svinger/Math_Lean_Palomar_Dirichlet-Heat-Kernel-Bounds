/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import Mathlib.MeasureTheory.Integral.Prod

/-! Scalar time mollification on a spacetime product. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The actual scalar time average of a spacetime function, taken at each fixed
spatial point. -/
def scalarTimeMollifyProduct (n : ℕ) (v : ℝ × X → ℝ) : ℝ × X → ℝ :=
  fun z => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
    (fun τ => v (τ, z.2)) z.1

variable (ν : Measure X) [SFinite ν]

/-- Joint measurability of the literal scalar averages. -/
theorem scalarTimeMollifyProduct_measurable (n : ℕ)
    {v : ℝ × X → ℝ} (hv : Measurable v) :
    Measurable (scalarTimeMollifyProduct n v) := by
  let ε := timeMollifyRadius n
  have hε : 0 < ε := timeMollifyRadius_pos n
  have hkernel : Measurable (timeMollifier ε hε) :=
    (timeMollifier_smooth ε hε).continuous.measurable
  have hkernel' : Measurable
      (fun z : (ℝ × X) × ℝ => timeMollifier ε hε z.2) :=
    hkernel.comp measurable_snd
  have harg : Measurable (fun z : (ℝ × X) × ℝ =>
      (z.1.1 - z.2, z.1.2)) := by
    fun_prop
  have hint : Measurable (fun z : (ℝ × X) × ℝ =>
      timeMollifier ε hε z.2 • v (z.1.1 - z.2, z.1.2)) := by
    change Measurable (fun z : (ℝ × X) × ℝ =>
      timeMollifier ε hε z.2 * v (z.1.1 - z.2, z.1.2))
    exact hkernel'.mul (hv.comp harg)
  change Measurable (fun z : ℝ × X =>
    ∫ y : ℝ, timeMollifier ε hε y • v (z.1 - y, z.2) ∂volume)
  exact hint.stronglyMeasurable.integral_prod_right'.measurable

private theorem scalarTimeMollifyProduct_sections_memLp
    (v : ℝ × X → ℝ) (hv : Measurable v)
    (hLp : MemLp v 2 (volume.prod ν)) :
    ∀ᵐ x ∂ν, MemLp (fun t => v (t, x)) 2 volume := by
  have hsq : Integrable (fun z : ℝ × X => ‖v z‖ ^ 2) (volume.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  filter_upwards [hsq.prod_left_ae] with x hx
  have hsec : AEStronglyMeasurable (fun t : ℝ => v (t, x)) volume := by
    exact (hv.comp (by fun_prop)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hsec).2 hx

private theorem scalarTimeMollifyProduct_memLp_of_measurable
    (n : ℕ) (v : ℝ × X → ℝ) (hv : Measurable v)
    (hLp : MemLp v 2 (volume.prod ν)) :
    MemLp (scalarTimeMollifyProduct n v) 2 (volume.prod ν) := by
  let w := scalarTimeMollifyProduct n v
  have hw : Measurable w := scalarTimeMollifyProduct_measurable n hv
  let q : ℝ × X → ℝ := fun z => ‖v z‖ ^ 2
  have hq : Integrable q (volume.prod ν) := by
    exact (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hsections := scalarTimeMollifyProduct_sections_memLp ν v hv hLp
  let qW : ℝ × X → ℝ := fun z => ‖w z‖ ^ 2
  have hqW : Measurable qW := by
    exact hw.norm.pow_const 2
  have hqWsections : ∀ᵐ x ∂ν, Integrable (fun t : ℝ => qW (t, x)) volume := by
    filter_upwards [hsections] with x hx
    have hW : MemLp (fun t : ℝ => w (t, x)) 2 volume := by
      exact timeMollify_memLp (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun t => v (t, x)) hx
    exact (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).1 hW
  have hmass : Integrable (fun x : X => ∫ t : ℝ, q (t, x) ∂volume) ν :=
    hq.integral_prod_right
  have hmassW_meas : AEStronglyMeasurable
      (fun x : X => ∫ t : ℝ, ‖qW (t, x)‖ ∂volume) ν := by
    exact (hqW.norm.stronglyMeasurable.integral_prod_left'
      (μ := (volume : Measure ℝ))).aestronglyMeasurable
  have hmassW : Integrable
      (fun x : X => ∫ t : ℝ, ‖qW (t, x)‖ ∂volume) ν := by
    apply hmass.mono' hmassW_meas
    filter_upwards [hsections] with x hx
    have hle := timeMollify_integral_sq_le (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (fun t => v (t, x)) hx
    have hnW : 0 ≤ ∫ t : ℝ, ‖w (t, x)‖ ^ 2 :=
      integral_nonneg (fun t => sq_nonneg _)
    have hOutEq : (∫ t : ℝ, ‖qW (t, x)‖ ∂volume) =
        ∫ t : ℝ, ‖w (t, x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with t
      simp [qW]
    calc
      ‖∫ t : ℝ, ‖qW (t, x)‖ ∂volume‖ =
          ∫ t : ℝ, ‖w (t, x)‖ ^ 2 := by
        rw [hOutEq, Real.norm_eq_abs, abs_of_nonneg hnW]
      _ ≤ ∫ t : ℝ, ‖v (t, x)‖ ^ 2 := hle
      _ = ∫ t : ℝ, q (t, x) ∂volume := rfl
  have hqWprod : Integrable qW (volume.prod ν) :=
    (integrable_prod_iff' hqW.aestronglyMeasurable).2 ⟨hqWsections, hmassW⟩
  exact (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2 hqWprod

/-- Scalar averaging respects product almost-everywhere equality. -/
theorem scalarTimeMollifyProduct_congr_ae
    {v u : ℝ × X → ℝ} (hvu : v =ᵐ[volume.prod ν] u) (n : ℕ) :
    scalarTimeMollifyProduct n v =ᵐ[volume.prod ν]
      scalarTimeMollifyProduct n u := by
  have hswap : ∀ᵐ z ∂(ν.prod (volume : Measure ℝ)),
      v (z.2, z.1) = u (z.2, z.1) :=
    (measurePreserving_swap (μ := ν) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hvu
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have haverage : ∀ᵐ x ∂ν,
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun t => v (t, x)) =
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun t => u (t, x)) := by
    filter_upwards [hsections] with x hx
    exact timeMollify_congr_ae _ _ hx
  have hprod := (quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := ν)).ae haverage
  filter_upwards [hprod] with z hz
  exact congrFun hz z.1

/-- Joint almost-everywhere measurability needs no product L² assumption. -/
theorem scalarTimeMollifyProduct_aestronglyMeasurable (n : ℕ)
    (v : ℝ × X → ℝ) (hv : AEStronglyMeasurable v (volume.prod ν)) :
    AEStronglyMeasurable (scalarTimeMollifyProduct n v) (volume.prod ν) := by
  have hmeas := scalarTimeMollifyProduct_measurable n hv.measurable_mk
  have heq := scalarTimeMollifyProduct_congr_ae ν hv.ae_eq_mk n
  exact hmeas.aestronglyMeasurable.congr heq.symm

/-- Time averaging preserves product L² for every S-finite spatial measure.
The claim is for the literal representative supplied by `MemLp`. -/
theorem scalarTimeMollifyProduct_memLp (n : ℕ) (v : ℝ × X → ℝ)
    (hv : MemLp v 2 (volume.prod ν)) :
    MemLp (scalarTimeMollifyProduct n v) 2 (volume.prod ν) := by
  let hm := hv.aestronglyMeasurable
  let v₀ := hm.mk v
  have hvEq : v =ᵐ[volume.prod ν] v₀ := hm.ae_eq_mk
  have hv₀ : MemLp v₀ 2 (volume.prod ν) := hv.ae_eq hvEq
  have hW₀ := scalarTimeMollifyProduct_memLp_of_measurable ν n v₀
    hm.measurable_mk hv₀
  have hWae := scalarTimeMollifyProduct_congr_ae ν hvEq n
  exact (memLp_congr_ae hWae).2 hW₀

private theorem scalarTimeMollifySection_integral_sq_tendsto
    (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t : ℝ,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  let F : Lp ℝ 2 volume := hf.toLp f
  have hFae : (F : ℝ → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have heq (n : ℕ) :
      (∫ t : ℝ,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (F : ℝ → ℝ) t - (F : ℝ → ℝ) t‖ ^ 2) =
      ∫ t : ℝ,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖ ^ 2 := by
    have hconv := timeMollify_congr_ae (timeMollifyRadius n)
      (timeMollifyRadius_pos n) hFae
    apply integral_congr_ae
    filter_upwards [hFae] with t ht
    rw [congrFun hconv t, ht]
  simpa only [heq] using timeMollify_tendsto F

private theorem scalarTimeMollifyProduct_integral_sq_tendsto_of_measurable
    (v : ℝ × X → ℝ) (hv : Measurable v)
    (hLp : MemLp v 2 (volume.prod ν)) :
    Filter.Tendsto
      (fun n : ℕ => ∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν))
      Filter.atTop (nhds (0 : ℝ)) := by
  let q : ℝ × X → ℝ := fun z => ‖v z‖ ^ 2
  have hq : Integrable q (volume.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hmass : Integrable (fun x : X => ∫ t : ℝ, q (t, x) ∂volume) ν :=
    hq.integral_prod_right
  have hsections := scalarTimeMollifyProduct_sections_memLp ν v hv hLp
  let d : ℕ → X → ℝ := fun n x =>
    ∫ t : ℝ,
      ‖scalarTimeMollifyProduct n v (t, x) - v (t, x)‖ ^ 2
  have hd_meas (n : ℕ) : Measurable (d n) := by
    have hw := scalarTimeMollifyProduct_measurable n hv
    have he : Measurable (fun z : ℝ × X =>
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2) := by
      exact (hw.sub hv).norm.pow_const 2
    exact he.stronglyMeasurable.integral_prod_left'.measurable
  have hd_bound (n : ℕ) (x : X)
      (hx : MemLp (fun t : ℝ => v (t, x)) 2 volume) : d n x ≤ 4 * ∫ t : ℝ, q (t, x) := by
    have hw : MemLp (fun t : ℝ => scalarTimeMollifyProduct n v (t, x)) 2 volume := by
      exact timeMollify_memLp (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun t => v (t, x)) hx
    have hdiff : MemLp
        (fun t : ℝ => scalarTimeMollifyProduct n v (t, x) - v (t, x)) 2 volume :=
      hw.sub hx
    have hIout : Integrable
        (fun t : ℝ => ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
    have hIin : Integrable (fun t : ℝ => ‖v (t, x)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    have hIdiff : Integrable
        (fun t : ℝ =>
          ‖scalarTimeMollifyProduct n v (t, x) - v (t, x)‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
    have hIsum : Integrable
        (fun t : ℝ =>
          2 * ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2 + 2 * ‖v (t, x)‖ ^ 2)
        volume := (hIout.const_mul 2).add (hIin.const_mul 2)
    have hpoint (t : ℝ) :
        ‖scalarTimeMollifyProduct n v (t, x) - v (t, x)‖ ^ 2 ≤
          2 * ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2 + 2 * ‖v (t, x)‖ ^ 2 := by
      have hab := norm_sub_le (scalarTimeMollifyProduct n v (t, x)) (v (t, x))
      have hmul : 0 ≤
          (‖scalarTimeMollifyProduct n v (t, x)‖ + ‖v (t, x)‖ -
            ‖scalarTimeMollifyProduct n v (t, x) - v (t, x)‖) *
          (‖scalarTimeMollifyProduct n v (t, x)‖ + ‖v (t, x)‖ +
            ‖scalarTimeMollifyProduct n v (t, x) - v (t, x)‖) :=
        mul_nonneg (sub_nonneg.mpr hab) (by positivity)
      nlinarith [hmul,
        sq_nonneg (‖scalarTimeMollifyProduct n v (t, x)‖ - ‖v (t, x)‖)]
    have hcontract := timeMollify_integral_sq_le (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (fun t => v (t, x)) hx
    change (∫ t : ℝ, ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2) ≤
      ∫ t : ℝ, ‖v (t, x)‖ ^ 2 at hcontract
    calc
      d n x ≤ ∫ t : ℝ,
          2 * ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2 + 2 * ‖v (t, x)‖ ^ 2 :=
        integral_mono hIdiff hIsum hpoint
      _ = 2 * (∫ t : ℝ, ‖scalarTimeMollifyProduct n v (t, x)‖ ^ 2) +
          2 * (∫ t : ℝ, ‖v (t, x)‖ ^ 2) := by
        rw [integral_add (hIout.const_mul 2) (hIin.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 4 * (∫ t : ℝ, ‖v (t, x)‖ ^ 2) := by linarith
      _ = 4 * ∫ t : ℝ, q (t, x) := rfl
  have hdom : ∀ n : ℕ, ∀ᵐ x ∂ν, ‖d n x‖ ≤ 4 * ∫ t : ℝ, q (t, x) := by
    intro n
    filter_upwards [hsections] with x hx
    have hnonneg : 0 ≤ d n x := integral_nonneg (fun t => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hd_bound n x hx
  have hlim : ∀ᵐ x ∂ν, Filter.Tendsto (fun n : ℕ => d n x)
      Filter.atTop (nhds (0 : ℝ)) := by
    filter_upwards [hsections] with x hx
    exact scalarTimeMollifySection_integral_sq_tendsto (fun t => v (t, x)) hx
  have hmajor : Integrable (fun x : X => 4 * ∫ t : ℝ, q (t, x) ∂volume) ν :=
    hmass.const_mul 4
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun x : X => 4 * ∫ t : ℝ, q (t, x) ∂volume)
    (Filter.Eventually.of_forall fun n => (hd_meas n).aestronglyMeasurable)
    (Filter.Eventually.of_forall (hdom ·)) hmajor hlim
  have hdiffSq (n : ℕ) : Integrable
      (fun z : ℝ × X =>
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2) (volume.prod ν) := by
    have hdiff : MemLp (scalarTimeMollifyProduct n v - v) 2 (volume.prod ν) :=
      (scalarTimeMollifyProduct_memLp_of_measurable ν n v hv hLp).sub hLp
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).1 hdiff
  have heq (n : ℕ) :
      (∫ x : X, d n x ∂ν) =
        ∫ z : ℝ × X,
          ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν) := by
    simpa [d] using
      (integral_prod_symm
        (fun z : ℝ × X => ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2)
        (hdiffSq n)).symm
  simpa only [heq, integral_zero] using hDCT

/-- The integrated squared error of the actual product average tends to zero,
including for an arbitrary `MemLp` representative. -/
theorem scalarTimeMollifyProduct_integral_sq_tendsto
    (v : ℝ × X → ℝ) (hv : MemLp v 2 (volume.prod ν)) :
    Filter.Tendsto
      (fun n : ℕ => ∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν))
      Filter.atTop (nhds (0 : ℝ)) := by
  let hm := hv.aestronglyMeasurable
  let v₀ := hm.mk v
  have hvEq : v =ᵐ[volume.prod ν] v₀ := hm.ae_eq_mk
  have hv₀ : MemLp v₀ 2 (volume.prod ν) := hv.ae_eq hvEq
  have hconv := scalarTimeMollifyProduct_integral_sq_tendsto_of_measurable
    ν v₀ hm.measurable_mk hv₀
  have hWae (n : ℕ) := scalarTimeMollifyProduct_congr_ae ν hvEq n
  have heq (n : ℕ) :
      (∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v₀ z - v₀ z‖ ^ 2 ∂(volume.prod ν)) =
      ∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν) := by
    apply integral_congr_ae
    filter_upwards [hWae n, hvEq] with z hw hvz
    rw [← hw, ← hvz]
  simpa only [heq] using hconv

private theorem eLpNorm_two_eq_sqrt_integral_sq
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Y → ℝ) (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ)) := by
  have h := hf.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ∞)
  simpa [Real.sqrt_eq_rpow] using h

/-- Actual scalar time averages converge to arbitrary spacetime product-L² data
in the full L² norm. -/
theorem scalarTimeMollifyProduct_tendsto
    (v : ℝ × X → ℝ) (hv : MemLp v 2 (volume.prod ν)) :
    Filter.Tendsto
      (fun n : ℕ => eLpNorm (scalarTimeMollifyProduct n v - v) 2
        (volume.prod ν))
      Filter.atTop (nhds (0 : ENNReal)) := by
  have hsq := scalarTimeMollifyProduct_integral_sq_tendsto ν v hv
  have hsqrt : Filter.Tendsto
      (fun n : ℕ => Real.sqrt (∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hENN : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.sqrt (∫ z : ℝ × X,
        ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν))))
      Filter.atTop (nhds (0 : ENNReal)) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
  have heq (n : ℕ) :
      eLpNorm (scalarTimeMollifyProduct n v - v) 2 (volume.prod ν) =
        ENNReal.ofReal (Real.sqrt (∫ z : ℝ × X,
          ‖scalarTimeMollifyProduct n v z - v z‖ ^ 2 ∂(volume.prod ν))) := by
    exact eLpNorm_two_eq_sqrt_integral_sq _
      ((scalarTimeMollifyProduct_memLp ν n v hv).sub hv)
  simpa only [heq] using hENN

end MathLeanDirichletHeatKernelBounds.Internal.Variational
