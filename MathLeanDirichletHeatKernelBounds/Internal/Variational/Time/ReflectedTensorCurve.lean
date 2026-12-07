/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTensorOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyIntersectionComplete
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Continuous reflected-kernel tensor operators and their L² adapters. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction Topology

/-- Scalar multiplication of Lp paths as a bounded bilinear operator. -/
def scalarKernelMultiplierCLM {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure ℝ) :
    Lp ℝ p μ →L[ℝ] V →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip.compLpL₂ p μ).flip

private theorem bcf_memLp_of_finite {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : BoundedContinuousFunction ℝ ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemLp (g : ℝ → ℝ) p μ := by
  have hg : MemLp (g : ℝ → ℝ) ∞ μ := BoundedContinuousFunction.memLp_top g
  have hg' : MemLp (g : ℝ → ℝ) p μ := hg.mono_exponent (by simp)
  exact hg'

private theorem bcf_toLp_eq_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : BoundedContinuousFunction ℝ ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hg : MemLp (g : ℝ → ℝ) p μ) :
    hg.toLp (g : ℝ → ℝ) = BoundedContinuousFunction.toLp p μ ℝ g := by
  apply Lp.ext
  exact hg.coeFn_toLp.trans (BoundedContinuousFunction.coeFn_toLp p μ ℝ g).symm

/-- A bounded continuous scalar time kernel determines an actual compatible
tensor operator on a finite measure time set. The two components are formed by
the existing scalar tensor maps and then restricted to the compatible energy
intersection. -/
def EnergyIntersection.tensorKernelOperatorCLM
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)] :
    BoundedContinuousFunction ℝ ℝ →L[ℝ]
      V →L[ℝ] EnergyIntersection Q I := by
  let μ : Measure ℝ := volume.restrict I
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  let A : BoundedContinuousFunction ℝ ℝ →L[ℝ]
      V →L[ℝ] Lp V 2 μ :=
    (scalarKernelMultiplierCLM (V := V) (p := 2) μ).comp
      (BoundedContinuousFunction.toLp 2 μ ℝ)
  let B₀ : BoundedContinuousFunction ℝ ℝ →L[ℝ]
      H →L[ℝ] Lp H ∞ μ :=
    (scalarKernelMultiplierCLM (V := H) (p := ∞) μ).comp
      (BoundedContinuousFunction.toLp ∞ μ ℝ)
  let B : BoundedContinuousFunction ℝ ℝ →L[ℝ]
      V →L[ℝ] Lp H ∞ μ :=
    ((ContinuousLinearMap.compL ℝ V H (Lp H ∞ μ)).flip Q).comp B₀
  let F : BoundedContinuousFunction ℝ ℝ →L[ℝ]
      V →L[ℝ] (Lp V 2 μ × Lp H ∞ μ) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp (A.prod B)
  let T : BoundedContinuousFunction ℝ ℝ →ₗ[ℝ]
      V →L[ℝ] EnergyIntersection Q I :=
    { toFun := fun g => (F g).codRestrict (energyIntersection Q I) (by
        intro v
        have hg₂ : MemLp (g : ℝ → ℝ) 2 μ := bcf_memLp_of_finite g 2
        have hgTop : MemLp (g : ℝ → ℝ) ∞ μ := BoundedContinuousFunction.memLp_top g
        have h₂ : hg₂.toLp (g : ℝ → ℝ) =
            BoundedContinuousFunction.toLp 2 μ ℝ g := bcf_toLp_eq_of_memLp g 2 hg₂
        have hTop : hgTop.toLp (g : ℝ → ℝ) =
            BoundedContinuousFunction.toLp ∞ μ ℝ g := bcf_toLp_eq_of_memLp g ∞ hgTop
        have hfirst := EnergyIntersection.scalarTensorCLM_ae
          (g : ℝ → ℝ) hg₂ v
        have hsecond := EnergyIntersection.scalarTensorCLM_ae
          (g : ℝ → ℝ) hgTop (Q v)
        have hA : A g = EnergyIntersection.scalarTensorCLM (hg₂.toLp (g : ℝ → ℝ)) := by
          change scalarKernelMultiplierCLM μ (BoundedContinuousFunction.toLp 2 μ ℝ g) = _
          rw [← h₂]
          rfl
        have hB : B g =
            (EnergyIntersection.scalarTensorCLM (hgTop.toLp (g : ℝ → ℝ))).comp Q := by
          change (scalarKernelMultiplierCLM μ
            (BoundedContinuousFunction.toLp ∞ μ ℝ g)).comp Q = _
          rw [← hTop]
          rfl
        have hfirst' : ((A g) v : ℝ → V) =ᵐ[μ] fun t => g t • v := by
          simpa only [hA] using hfirst
        have hsecond' : ((B g) v : ℝ → H) =ᵐ[μ] fun t => g t • Q v := by
          simpa only [hB, ContinuousLinearMap.comp_apply] using hsecond
        change ∀ᵐ t ∂μ, Q (((A g) v) t) = ((B g) v) t
        filter_upwards [hfirst', hsecond'] with t ht hs
        rw [ht, hs, map_smul]
      )
      map_add' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro v
        apply Subtype.ext
        change (F (g + h)) v = (F g) v + (F h) v
        rw [map_add]
        rfl
      map_smul' := by
        intro c g
        apply ContinuousLinearMap.ext
        intro v
        apply Subtype.ext
        change (F (c • g)) v = c • (F g) v
        rw [map_smul]
        rfl }
  let C : ℝ := max ‖A‖ ‖B‖
  have hbound (g : BoundedContinuousFunction ℝ ℝ) : ‖T g‖ ≤ C * ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg _))
    intro v
    change ‖(F g) v‖ ≤ (C * ‖g‖) * ‖v‖
    rw [Prod.norm_def]
    apply max_le
    · calc
        ‖(A g) v‖ ≤ ‖A g‖ * ‖v‖ := (A g).le_opNorm v
        _ ≤ (‖A‖ * ‖g‖) * ‖v‖ := by gcongr; exact A.le_opNorm g
        _ ≤ (C * ‖g‖) * ‖v‖ := by gcongr; exact le_max_left _ _
    · calc
        ‖(B g) v‖ ≤ ‖B g‖ * ‖v‖ := (B g).le_opNorm v
        _ ≤ (‖B‖ * ‖g‖) * ‖v‖ := by gcongr; exact B.le_opNorm g
        _ ≤ (C * ‖g‖) * ‖v‖ := by gcongr; exact le_max_right _ _
  exact T.mkContinuous C hbound

/-- The reflected time kernel, as a bounded continuous function of the time
variable on which the energy tensor is evaluated. -/
def reflectedTimeKernel (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    BoundedContinuousFunction ℝ ℝ := by
  let κ : ℝ → ℝ := timeMollifier ε hε
  have hκc : Continuous κ := (timeMollifier_smooth ε hε).continuous
  have hκs : HasCompactSupport κ := timeMollifier_compact ε hε
  let hb := hκs.exists_bound_of_continuous hκc
  exact BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ => κ (t - τ)) (by fun_prop) (Classical.choose hb)
    (fun τ => Classical.choose_spec hb (t - τ))

/-- The bounded continuous reflected kernel agrees with the literal reflected
function. -/
theorem reflectedTimeKernel_apply (ε : ℝ) (hε : 0 < ε) (t τ : ℝ) :
    reflectedTimeKernel ε hε t τ = timeMollifier ε hε (t - τ) := rfl

private theorem reflectedTimeKernel_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (reflectedTimeKernel ε hε) := by
  let κ : ℝ → ℝ := timeMollifier ε hε
  have hκc : Continuous κ := (timeMollifier_smooth ε hε).continuous
  have hκs : HasCompactSupport κ := timeMollifier_compact ε hε
  have hκzero : Tendsto κ (cocompact ℝ) (𝓝 0) := hκs.is_zero_at_infty
  have hκuc : UniformContinuous κ := hκc.uniformContinuous_of_tendsto_cocompact hκzero
  rw [Metric.continuous_iff]
  intro t δ hδ
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuous_iff.mp hκuc (δ / 2) (by linarith)
  refine ⟨r, hr, fun s hs => ?_⟩
  apply lt_of_le_of_lt (b := δ / 2) ?_ (by linarith)
  apply (BoundedContinuousFunction.dist_le (by positivity : 0 ≤ δ / 2)).2
  intro τ
  have harg : dist (s - τ) (t - τ) < r := by
    calc
      dist (s - τ) (t - τ) = ‖(s - τ) - (t - τ)‖ := dist_eq_norm _ _
      _ = ‖s - t‖ := by congr 1; ring
      _ = dist s t := (dist_eq_norm _ _).symm
      _ < r := hs
  exact (hclose harg).le

/-- For a compactly supported continuous kernel, the bounded-continuous
kernel operator is exactly the pre-existing smooth tensor operator. -/
theorem EnergyIntersection.tensorKernelOperatorCLM_apply_of_hasCompactSupport
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (g : BoundedContinuousFunction ℝ ℝ) (hgc : Continuous (g : ℝ → ℝ))
    (hgs : HasCompactSupport (g : ℝ → ℝ)) (v : V) :
    EnergyIntersection.tensorKernelOperatorCLM Q I g v =
      EnergyIntersection.smoothTensorCLM Q I (g : ℝ → ℝ) hgc hgs v := by
  let μ : Measure ℝ := volume.restrict I
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  have hη₂ : MemLp (g : ℝ → ℝ) 2 μ :=
    (hgc.memLp_of_hasCompactSupport hgs).mono_measure Measure.restrict_le_self
  have hηTop : MemLp (g : ℝ → ℝ) ∞ μ :=
    hgc.memLp_top_of_hasCompactSupport hgs μ
  apply Subtype.ext
  apply Prod.ext
  · change EnergyIntersection.scalarTensorCLM
      (BoundedContinuousFunction.toLp 2 μ ℝ g) v =
      EnergyIntersection.scalarTensorCLM (hη₂.toLp (g : ℝ → ℝ)) v
    rw [bcf_toLp_eq_of_memLp g 2 hη₂]
  · change EnergyIntersection.scalarTensorCLM
      (BoundedContinuousFunction.toLp ∞ μ ℝ g) (Q v) =
      EnergyIntersection.scalarTensorCLM (hηTop.toLp (g : ℝ → ℝ)) (Q v)
    rw [bcf_toLp_eq_of_memLp g ∞ hηTop]

/-- The reflected kernel tensor operator at time `t`. -/
def reflectedTensorOperator
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    V →L[ℝ] EnergyIntersection Q I :=
  EnergyIntersection.tensorKernelOperatorCLM Q I (reflectedTimeKernel ε hε t)

/-- Applying the reflected operator gives the pre-existing smooth energy
tensor for the actual compactly supported reflected kernel. -/
theorem reflectedTensorOperator_apply
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (v : V) :
    reflectedTensorOperator Q I ε hε t v =
      EnergyIntersection.smoothTensor Q I
        (fun τ => timeMollifier ε hε (t - τ))
        ((timeMollifier_smooth ε hε).continuous.comp (by fun_prop))
        (by
          let φ : ℝ ≃ₜ ℝ := Homeomorph.subLeft t
          simpa only [φ, Homeomorph.coe_subLeft, Function.comp_def] using
            (timeMollifier_compact ε hε).comp_homeomorph φ) v := by
  let g := reflectedTimeKernel ε hε t
  have hgc : Continuous (g : ℝ → ℝ) := by
    change Continuous (fun τ => timeMollifier ε hε (t - τ))
    exact (timeMollifier_smooth ε hε).continuous.comp (by fun_prop)
  have hgs : HasCompactSupport (g : ℝ → ℝ) := by
    change HasCompactSupport (fun τ => timeMollifier ε hε (t - τ))
    let φ : ℝ ≃ₜ ℝ := Homeomorph.subLeft t
    simpa only [φ, Homeomorph.coe_subLeft, Function.comp_def] using
      (timeMollifier_compact ε hε).comp_homeomorph φ
  have hmain := EnergyIntersection.tensorKernelOperatorCLM_apply_of_hasCompactSupport
    Q I g hgc hgs v
  calc
    reflectedTensorOperator Q I ε hε t v =
        EnergyIntersection.tensorKernelOperatorCLM Q I g v := by
          rfl
    _ = EnergyIntersection.smoothTensorCLM Q I (g : ℝ → ℝ) hgc hgs v := hmain
    _ = EnergyIntersection.smoothTensor Q I (g : ℝ → ℝ) hgc hgs v :=
      EnergyIntersection.smoothTensorCLM_apply Q I (g : ℝ → ℝ) hgc hgs v
    _ = _ := rfl

/-- The reflected tensor operator varies continuously in operator norm. -/
theorem continuous_reflectedTensorOperator
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) :
    Continuous (reflectedTensorOperator Q I ε hε) := by
  change Continuous (fun t =>
    EnergyIntersection.tensorKernelOperatorCLM Q I (reflectedTimeKernel ε hε t))
  exact (EnergyIntersection.tensorKernelOperatorCLM Q I).continuous.comp
    (reflectedTimeKernel_continuous ε hε)

/-- The reflected tensor operators have a time-independent norm bound. -/
theorem exists_reflectedTensorOperator_norm_bound
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖reflectedTensorOperator Q I ε hε t‖ ≤ C := by
  let K := reflectedTimeKernel ε hε 0
  let C : ℝ := ‖EnergyIntersection.tensorKernelOperatorCLM Q I‖ * ‖K‖
  refine ⟨C, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun t => ?_⟩
  calc
    ‖reflectedTensorOperator Q I ε hε t‖ ≤
        ‖EnergyIntersection.tensorKernelOperatorCLM Q I‖ *
          ‖reflectedTimeKernel ε hε t‖ :=
      (EnergyIntersection.tensorKernelOperatorCLM Q I).le_opNorm
        (reflectedTimeKernel ε hε t)
    _ ≤ C := by
      dsimp [C]
      gcongr
      apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
      intro τ
      have hpoint : reflectedTimeKernel ε hε t τ = K (τ - t) := by
        simp only [K, reflectedTimeKernel_apply]
        congr 1
        ring
      rw [hpoint]
      exact BoundedContinuousFunction.norm_coe_le_norm K (τ - t)

/-- An L² path restricted to a finite-measure measurable subset remains
integrable after application of the actual reflected tensor operator curve. -/
theorem reflectedTensorOperator_integrable_L2
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I S : Set ℝ) [IsFiniteMeasure (volume.restrict I)]
    (hSI : S ⊆ I) (ε : ℝ) (hε : 0 < ε)
    (P : Lp V 2 (volume.restrict I)) :
    Integrable (fun t => reflectedTensorOperator Q I ε hε t (P t))
      (volume.restrict S) := by
  have hPint : IntegrableOn (P : ℝ → V) S volume :=
    ((Lp.memLp P).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono hSI le_rfl)
  obtain ⟨C, _, hC⟩ :=
    exists_reflectedTensorOperator_norm_bound Q I ε hε
  have hOp : Continuous (reflectedTensorOperator Q I ε hε) :=
    continuous_reflectedTensorOperator Q I ε hε
  let : SecondCountableTopologyEither ℝ (V →L[ℝ] EnergyIntersection Q I) :=
    ⟨Or.inl inferInstance⟩
  have hOpSM : AEStronglyMeasurable
      (reflectedTensorOperator Q I ε hε) (volume.restrict S) :=
    hOp.aestronglyMeasurable
  have hPSM : AEStronglyMeasurable (P : ℝ → V) (volume.restrict S) :=
    (Lp.memLp P).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hSI le_rfl)
  let eval : (V →L[ℝ] EnergyIntersection Q I) →L[ℝ]
      V →L[ℝ] EnergyIntersection Q I :=
    ContinuousLinearMap.id ℝ (V →L[ℝ] EnergyIntersection Q I)
  have hcurve : AEStronglyMeasurable
      (fun t => eval (reflectedTensorOperator Q I ε hε t) (P t))
      (volume.restrict S) :=
    eval.continuous₂.comp_aestronglyMeasurable₂ hOpSM hPSM
  change Integrable
    (fun t => eval (reflectedTensorOperator Q I ε hε t) (P t))
    (volume.restrict S)
  apply Integrable.mono' ((hPint.norm).const_mul C) hcurve
  filter_upwards with t
  calc
    ‖eval (reflectedTensorOperator Q I ε hε t) (P t)‖ ≤
        ‖reflectedTensorOperator Q I ε hε t‖ * ‖P t‖ :=
      (reflectedTensorOperator Q I ε hε t).le_opNorm (P t)
    _ ≤ C * ‖P t‖ := mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
