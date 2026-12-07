/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Uniform measurable bilinear forms on a real Hilbert triple. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a separable real Hilbert space, measurable evaluation at every vector
determines a strongly measurable dual-valued function. -/
theorem dual_stronglyMeasurable_of_eval {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopology V]
    (f : ℝ → V →L[ℝ] ℝ)
    (hf : ∀ v, Measurable (fun t => f t v)) :
    StronglyMeasurable f := by
  classical
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let e : V → (ℕ → ℝ) := fun x n => ⟪x, TopologicalSpace.denseSeq V n⟫_ℝ
  have hecont : Continuous e := by
    rw [continuous_pi_iff]
    intro n
    fun_prop
  have heinj : Function.Injective e := by
    intro x y hxy
    apply ext_inner_right ℝ
    intro v
    have hh : (fun w : V => ⟪x, w⟫_ℝ) = (fun w : V => ⟪y, w⟫_ℝ) := by
      apply (TopologicalSpace.denseRange_denseSeq V).equalizer (by fun_prop) (by fun_prop)
      funext n
      exact congrFun hxy n
    exact congrFun hh v
  have he : MeasurableEmbedding e := hecont.measurableEmbedding heinj
  let g : ℝ → V := fun t => (InnerProductSpace.toDual ℝ V).symm (f t)
  have heg : Measurable (e ∘ g) := by
    apply Measurable.of_eval
    intro n
    have h := hf (TopologicalSpace.denseSeq V n)
    convert h using 1
    funext t
    exact InnerProductSpace.toDual_symm_apply
      (E := V) (x := TopologicalSpace.denseSeq V n) (y := f t)
  have hg : Measurable g := he.measurable_comp_iff.mp heg
  have hgs : StronglyMeasurable g := stronglyMeasurable_iff_measurable.mpr hg
  have hfg : (fun t => (InnerProductSpace.toDual ℝ V) (g t)) = f := by
    funext t
    simp [g]
  rw [← hfg]
  exact (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable hgs

/-- A time-dependent bounded form with scalar measurability and uniform Gårding data. -/
structure MeasurableEnergyForm (T : HilbertTriple V H) where
  form : ℝ → V →L[ℝ] V →L[ℝ] ℝ
  M : ℝ
  α : ℝ
  ω : ℝ
  M_nonneg : 0 ≤ M
  α_pos : 0 < α
  ω_nonneg : 0 ≤ ω
  bound : ∀ t v w, |form t v w| ≤ M * ‖v‖ * ‖w‖
  measurable : ∀ v w, Measurable (fun t => form t v w)
  garding : ∀ t v, α * ‖v‖ ^ 2 - ω * ‖T.inclusion v‖ ^ 2 ≤ form t v v

namespace MeasurableEnergyForm

variable {T : HilbertTriple V H} (E : MeasurableEnergyForm T)

/-- The form at time `t`, viewed as a bounded map from energy space to its dual. -/
def formOperator (t : ℝ) : V →L[ℝ] (V →L[ℝ] ℝ) := E.form t

@[simp] theorem formOperator_apply (t : ℝ) (v w : V) :
    E.formOperator t v w = E.form t v w := rfl

theorem formOperator_bound (t : ℝ) (v : V) :
    ‖E.formOperator t v‖ ≤ E.M * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg E.M_nonneg (norm_nonneg v))
  intro w
  simpa [Real.norm_eq_abs] using E.bound t v w

theorem formOperator_norm_le (t : ℝ) : ‖E.formOperator t‖ ≤ E.M := by
  exact ContinuousLinearMap.opNorm_le_bound _ E.M_nonneg (E.formOperator_bound t)

theorem formOperator_scalar_measurable (v w : V) :
    Measurable (fun t => E.formOperator t v w) := E.measurable v w

/-- A fixed energy vector has a strongly measurable time-dependent dual action. -/
theorem formOperator_fixed_stronglyMeasurable (v : V) :
    StronglyMeasurable (fun t => E.formOperator t v) := by
  let : CompleteSpace V := T.completeV
  let : SecondCountableTopology V := T.separableV
  exact dual_stronglyMeasurable_of_eval _ (E.formOperator_scalar_measurable v)

/-- The dual action on a strongly measurable energy section is strongly measurable. -/
theorem formOperator_action_stronglyMeasurable {u : ℝ → V}
    (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => E.formOperator t (u t)) := by
  classical
  induction u, hu using StronglyMeasurable.induction' with
  | const c => exact E.formOperator_fixed_stronglyMeasurable c
  | @pcw f g S hf hg hS hfm hgm =>
      have heq : (fun t => E.formOperator t (S.piecewise f g t)) =
          S.piecewise (fun t => E.formOperator t (f t))
            (fun t => E.formOperator t (g t)) := by
        funext t
        by_cases ht : t ∈ S <;> simp [ht]
      rw [heq]
      exact hfm.piecewise hS hgm
  | @lim f g hf hg hfm hfg =>
      apply stronglyMeasurable_of_tendsto Filter.atTop hfm
      apply tendsto_pi_nhds.mpr
      intro t
      exact (E.formOperator t).continuous.tendsto (g t) |>.comp (hfg t)

/-- The dual action is strongly measurable on a Bochner-measurable representative. -/
theorem formOperator_action_aeStronglyMeasurable {μ : Measure ℝ} {u : ℝ → V}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => E.formOperator t (u t)) μ := by
  apply AEStronglyMeasurable.congr
    (E.formOperator_action_stronglyMeasurable hu.stronglyMeasurable_mk).aestronglyMeasurable
  filter_upwards [hu.ae_eq_mk] with t ht
  simp [← ht]

/-- The form sends any square-integrable energy section to a square-integrable dual section. -/
theorem formOperator_action_memLp {μ : Measure ℝ} {u : ℝ → V}
    (hu : MemLp u 2 μ) :
    MemLp (fun t => E.formOperator t (u t)) 2 μ := by
  exact hu.of_le_mul
    (E.formOperator_action_aeStronglyMeasurable hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => E.formOperator_bound t (u t))

/-- The form family induces a linear map on square-integrable time sections. -/
def timeActionLinear (μ : Measure ℝ) :
    Lp V 2 μ →ₗ[ℝ] Lp (V →L[ℝ] ℝ) 2 μ where
  toFun u := (E.formOperator_action_memLp (Lp.memLp u)).toLp
    (fun t => E.formOperator t (u t))
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp (u + v))),
      MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp u)),
      MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp v)),
      Lp.coeFn_add
        ((E.formOperator_action_memLp (Lp.memLp u)).toLp
          (fun t => E.formOperator t (u t)))
        ((E.formOperator_action_memLp (Lp.memLp v)).toLp
          (fun t => E.formOperator t (v t))),
      Lp.coeFn_add u v] with t hsum hu hv houtput huv
    simpa only [hu, hv, houtput, huv, Pi.add_apply, map_add] using hsum
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp (c • u))),
      MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp u)),
      Lp.coeFn_smul c
        ((E.formOperator_action_memLp (Lp.memLp u)).toLp
          (fun t => E.formOperator t (u t))),
      Lp.coeFn_smul c u] with t hcu hu houtput hcu'
    simpa only [hu, houtput, hcu', Pi.smul_apply, map_smul, RingHom.id_apply] using hcu

/-- The L²-time form action has norm bounded by the uniform form constant. -/
def timeAction (μ : Measure ℝ) :
    Lp V 2 μ →L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ :=
  (E.timeActionLinear μ).mkContinuous E.M (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp u))]
      with t ht
    change ‖((E.formOperator_action_memLp (Lp.memLp u)).toLp
      (fun r => E.formOperator r (u r))) t‖ ≤ E.M * ‖u t‖
    rw [ht]
    exact E.formOperator_bound t (u t))

theorem timeAction_apply_ae {μ : Measure ℝ} (u : Lp V 2 μ) :
    (E.timeAction μ u : ℝ → V →L[ℝ] ℝ) =ᵐ[μ]
      (fun t => E.formOperator t (u t)) :=
  MemLp.coeFn_toLp (E.formOperator_action_memLp (Lp.memLp u))

theorem timeAction_norm_le {μ : Measure ℝ} (u : Lp V 2 μ) :
    ‖E.timeAction μ u‖ ≤ E.M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [E.timeAction_apply_ae u] with t ht
  rw [ht]
  exact E.formOperator_bound t (u t)

/-- The time-integrated form, continuously bilinear on energy-valued L² sections. -/
def integratedForm (μ : Measure ℝ) :
    Lp V 2 μ →L[ℝ] Lp V 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u w => ∫ t, (E.timeAction μ u) t (w t) ∂μ)
      (by
        intro u v w
        have heq : (fun t => (E.timeAction μ (u + v)) t (w t)) =ᵐ[μ]
            (fun t => (E.timeAction μ u) t (w t) +
              (E.timeAction μ v) t (w t)) := by
          rw [map_add]
          filter_upwards [Lp.coeFn_add (E.timeAction μ u) (E.timeAction μ v)]
            with t ht
          simp only [ht, Pi.add_apply, add_apply]
        rw [integral_congr_ae heq,
          integral_add (dualPair_integrable (E.timeAction μ u) w)
            (dualPair_integrable (E.timeAction μ v) w)])
      (by
        intro c u w
        have heq : (fun t => (E.timeAction μ (c • u)) t (w t)) =ᵐ[μ]
            (fun t => c • ((E.timeAction μ u) t (w t))) := by
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul c (E.timeAction μ u)] with t ht
          simp [ht]
        rw [integral_congr_ae heq, integral_smul])
      (by
        intro u w z
        have heq : (fun t => (E.timeAction μ u) t ((w + z) t)) =ᵐ[μ]
            (fun t => (E.timeAction μ u) t (w t) +
              (E.timeAction μ u) t (z t)) := by
          filter_upwards [Lp.coeFn_add w z] with t ht
          simp only [ht, Pi.add_apply, map_add]
        rw [integral_congr_ae heq,
          integral_add (dualPair_integrable (E.timeAction μ u) w)
            (dualPair_integrable (E.timeAction μ u) z)])
      (by
        intro c u w
        have heq : (fun t => (E.timeAction μ u) t ((c • w) t)) =ᵐ[μ]
            (fun t => c • ((E.timeAction μ u) t (w t))) := by
          filter_upwards [Lp.coeFn_smul c w] with t ht
          simp [ht]
        rw [integral_congr_ae heq, integral_smul]))
    E.M (by
      intro u w
      rw [Real.norm_eq_abs]
      calc
        |∫ t, (E.timeAction μ u) t (w t) ∂μ| ≤
            ‖E.timeAction μ u‖ * ‖w‖ := dualPair_integral_bound _ _
        _ ≤ E.M * ‖u‖ * ‖w‖ := by
          gcongr
          exact E.timeAction_norm_le u)

theorem integratedForm_apply (μ : Measure ℝ) (u w : Lp V 2 μ) :
    E.integratedForm μ u w = ∫ t, E.form t (u t) (w t) ∂μ := by
  change (∫ t, (E.timeAction μ u) t (w t) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [E.timeAction_apply_ae u] with t ht
  simp [ht, formOperator]

/-- The integrated form obeys the uniform bound on genuinely varying L² sections. -/
theorem integratedForm_bound (μ : Measure ℝ) (u w : Lp V 2 μ) :
    |E.integratedForm μ u w| ≤ E.M * ‖u‖ * ‖w‖ := by
  change |∫ t, (E.timeAction μ u) t (w t) ∂μ| ≤ E.M * ‖u‖ * ‖w‖
  calc
    |∫ t, (E.timeAction μ u) t (w t) ∂μ| ≤
        ‖E.timeAction μ u‖ * ‖w‖ := dualPair_integral_bound _ _
    _ ≤ E.M * ‖u‖ * ‖w‖ := by
      gcongr
      exact E.timeAction_norm_le u

/-- Evaluation against a strongly measurable time-dependent test remains measurable. -/
theorem formOperator_fixed_scalar_measurable (v : V) {w : ℝ → V}
    (hw : StronglyMeasurable w) :
    Measurable (fun t => E.formOperator t v (w t)) := by
  classical
  induction w, hw using StronglyMeasurable.induction' with
  | const c => exact E.formOperator_scalar_measurable v c
  | @pcw f g S hf hg hS hfm hgm =>
      have heq : (fun t => E.formOperator t v (S.piecewise f g t)) =
          S.piecewise (fun t => E.formOperator t v (f t))
            (fun t => E.formOperator t v (g t)) := by
        funext t
        by_cases ht : t ∈ S <;> simp [ht]
      rw [heq]
      exact hfm.piecewise hS hgm
  | @lim f g hf hg hfm hfg =>
      apply measurable_of_tendsto_metrizable hfm
      apply tendsto_pi_nhds.mpr
      intro t
      exact ((E.formOperator t v).continuous.tendsto (g t)).comp (hfg t)

/-- Both time-varying strongly measurable arguments have a measurable scalar form action. -/
theorem formOperator_scalar_action_measurable {v w : ℝ → V}
    (hv : StronglyMeasurable v) (hw : StronglyMeasurable w) :
    Measurable (fun t => E.formOperator t (v t) (w t)) := by
  classical
  induction v, hv using StronglyMeasurable.induction' with
  | const c => exact E.formOperator_fixed_scalar_measurable c hw
  | @pcw f g S hf hg hS hfm hgm =>
      have heq : (fun t => E.formOperator t (S.piecewise f g t) (w t)) =
          S.piecewise (fun t => E.formOperator t (f t) (w t))
            (fun t => E.formOperator t (g t) (w t)) := by
        funext t
        by_cases ht : t ∈ S <;> simp [ht]
      rw [heq]
      exact hfm.piecewise hS hgm
  | @lim f g hf hg hfm hfg =>
      apply measurable_of_tendsto_metrizable hfm
      apply tendsto_pi_nhds.mpr
      intro t
      have hc : Continuous (fun x : V => E.formOperator t x (w t)) := by fun_prop
      exact (hc.tendsto (g t)).comp (hfg t)

/-- The scalar action on two Bochner-measurable sections has a measurable representative. -/
theorem formOperator_scalar_action_aeMeasurable {μ : Measure ℝ} {v w : ℝ → V}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) :
    AEMeasurable (fun t => E.formOperator t (v t) (w t)) μ := by
  apply AEMeasurable.congr
    (E.formOperator_scalar_action_measurable hv.stronglyMeasurable_mk
      hw.stronglyMeasurable_mk).aemeasurable
  filter_upwards [hv.ae_eq_mk, hw.ae_eq_mk] with t hvt hwt
  simp [← hvt, ← hwt]

/-- The pullback of the H inner product to the energy space. -/
def massForm (T : HilbertTriple V H) : V →L[ℝ] V →L[ℝ] ℝ :=
  T.pivotCLM.comp T.inclusion

@[simp] theorem massForm_apply (v w : V) :
    massForm T v w = ⟪T.inclusion v, T.inclusion w⟫_ℝ := rfl

/-- Adding a fixed mass term to the form. -/
def shiftedForm (c : ℝ) (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  E.form t + c • massForm T

@[simp] theorem shiftedForm_apply (c t : ℝ) (v w : V) :
    E.shiftedForm c t v w = E.form t v w + c * ⟪T.inclusion v, T.inclusion w⟫_ℝ := by
  simp [shiftedForm, smul_eq_mul]

theorem shiftedForm_coercive (c : ℝ) (hc : E.ω ≤ c) (t : ℝ) :
    IsCoercive (E.shiftedForm c t) := by
  refine ⟨E.α, E.α_pos, ?_⟩
  intro v
  have hg := E.garding t v
  have hn : 0 ≤ ‖T.inclusion v‖ ^ 2 := sq_nonneg _
  rw [E.shiftedForm_apply, real_inner_self_eq_norm_sq]
  nlinarith

end MeasurableEnergyForm

/-- A measurable nonconstant coefficient between one and two. -/
def varyingCoefficient (t : ℝ) : ℝ := 1 + min |t| 1

theorem varyingCoefficient_bounds (t : ℝ) :
    1 ≤ varyingCoefficient t ∧ varyingCoefficient t ≤ 2 := by
  constructor
  · simp only [varyingCoefficient]
    have h : 0 ≤ min |t| (1 : ℝ) := le_min (abs_nonneg _) (by norm_num)
    linarith
  · simp only [varyingCoefficient]
    have h : min |t| (1 : ℝ) ≤ 1 := min_le_right _ _
    linarith

/-- A varying scalar multiple of the fixed coercive Hilbert inner-product form. -/
def varyingInnerForm (T : HilbertTriple V H) : MeasurableEnergyForm T where
  form t := varyingCoefficient t • innerSL ℝ
  M := 2
  α := 1
  ω := 0
  M_nonneg := by norm_num
  α_pos := by norm_num
  ω_nonneg := le_refl _
  bound := by
    intro t v w
    have hc := (varyingCoefficient_bounds t).2
    have hc0 := (varyingCoefficient_bounds t).1
    have hi := abs_real_inner_le_norm v w
    change |varyingCoefficient t * ⟪v, w⟫_ℝ| ≤ 2 * ‖v‖ * ‖w‖
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ varyingCoefficient t)]
    calc
      varyingCoefficient t * |⟪v, w⟫_ℝ| ≤
          varyingCoefficient t * (‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hi (by linarith)
      _ ≤ 2 * (‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 * ‖v‖ * ‖w‖ := by ring
  measurable := by
    classical
    intro v w
    have hc : Measurable varyingCoefficient := by
      unfold varyingCoefficient
      fun_prop
    change Measurable (fun t => varyingCoefficient t * ⟪v, w⟫_ℝ)
    exact hc.mul_const _
  garding := by
    intro t v
    have hc := (varyingCoefficient_bounds t).1
    simp only [one_mul, zero_mul, sub_zero]
    change ‖v‖ ^ 2 ≤ varyingCoefficient t * ⟪v, v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]

theorem varyingCoefficient_nonconstant :
    varyingCoefficient 0 ≠ varyingCoefficient 1 := by
  norm_num [varyingCoefficient]

/-- The nonconstant form acts measurably on a strongly measurable energy section. -/
theorem varyingInnerForm_action_aeStronglyMeasurable (T : HilbertTriple V H)
    {μ : Measure ℝ} {u : ℝ → V} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable
      (fun t => (varyingInnerForm T).formOperator t (u t)) μ := by
  have hc : AEStronglyMeasurable varyingCoefficient μ := by
    apply Measurable.aestronglyMeasurable
    unfold varyingCoefficient
    fun_prop
  change AEStronglyMeasurable (fun t => varyingCoefficient t • innerSL ℝ (u t)) μ
  exact hc.smul ((innerSL ℝ).continuous.comp_aestronglyMeasurable hu)

/-- The nonconstant form maps every L² energy section to an L² dual section. -/
theorem varyingInnerForm_action_memLp (T : HilbertTriple V H)
    {μ : Measure ℝ} {u : ℝ → V} (hu : MemLp u 2 μ) :
    MemLp (fun t => (varyingInnerForm T).formOperator t (u t)) 2 μ := by
  exact hu.of_le_mul
    (varyingInnerForm_action_aeStronglyMeasurable T hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t =>
      (varyingInnerForm T).formOperator_bound t (u t))

/-- Replace a form outside a measurable full-measure set by a fixed coercive form. -/
def MeasurableEnergyForm.ofAE (T : HilbertTriple V H)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M α ω : ℝ)
    (hM : 0 ≤ M) (hα : 0 < α) (hω : 0 ≤ ω)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hbound : ∀ t ∈ S, ∀ v w, |a t v w| ≤ M * ‖v‖ * ‖w‖)
    (hmeas : ∀ v w, Measurable (fun t => a t v w))
    (hgarding : ∀ t ∈ S, ∀ v,
      α * ‖v‖ ^ 2 - ω * ‖T.inclusion v‖ ^ 2 ≤ a t v v) :
    MeasurableEnergyForm T where
  form t := by classical exact if t ∈ S then a t else α • innerSL ℝ
  M := max M α
  α := α
  ω := ω
  M_nonneg := le_trans hM (le_max_left _ _)
  α_pos := hα
  ω_nonneg := hω
  bound := by
    intro t v w
    by_cases ht : t ∈ S
    · simp only [ht, ↓reduceIte]
      exact (hbound t ht v w).trans (by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (le_max_left M α) (norm_nonneg v)
        · exact norm_nonneg w)
    · simp only [ht, ↓reduceIte]
      have hi := abs_real_inner_le_norm v w
      change |α * ⟪v, w⟫_ℝ| ≤ max M α * ‖v‖ * ‖w‖
      rw [abs_mul, abs_of_nonneg hα.le]
      calc
        α * |⟪v, w⟫_ℝ| ≤ α * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hi hα.le
        _ ≤ max M α * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (le_max_right M α)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = max M α * ‖v‖ * ‖w‖ := by ring
  measurable := by
    classical
    intro v w
    have hfixed : Measurable (fun _ : ℝ => (α • innerSL ℝ) v w) := measurable_const
    have heq : (fun t => ((if t ∈ S then a t else α • innerSL ℝ) v) w) =
        (fun t => if t ∈ S then a t v w else (α • innerSL ℝ) v w) := by
      funext t
      by_cases ht : t ∈ S <;> simp only [ht, ↓reduceIte]
    rw [heq]
    exact Measurable.ite hS (hmeas v w) hfixed
  garding := by
    intro t v
    by_cases ht : t ∈ S
    · simpa only [ht, ↓reduceIte] using hgarding t ht v
    · simp only [ht, ↓reduceIte]
      change α * ‖v‖ ^ 2 - ω * ‖T.inclusion v‖ ^ 2 ≤ α * ⟪v, v⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖T.inclusion v‖]

theorem MeasurableEnergyForm.ofAE_eq_ae (T : HilbertTriple V H) {μ : Measure ℝ}
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M α ω : ℝ)
    (hM : 0 ≤ M) (hα : 0 < α) (hω : 0 ≤ ω)
    (S : Set ℝ) (hS : MeasurableSet S) (hfull : ∀ᵐ t ∂μ, t ∈ S)
    (hbound : ∀ t ∈ S, ∀ v w, |a t v w| ≤ M * ‖v‖ * ‖w‖)
    (hmeas : ∀ v w, Measurable (fun t => a t v w))
    (hgarding : ∀ t ∈ S, ∀ v,
      α * ‖v‖ ^ 2 - ω * ‖T.inclusion v‖ ^ 2 ≤ a t v v) :
    (fun t => (MeasurableEnergyForm.ofAE T a M α ω hM hα hω S hS hbound
      hmeas hgarding).form t) =ᵐ[μ] a := by
  filter_upwards [hfull] with t ht
  simp [MeasurableEnergyForm.ofAE, ht]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
