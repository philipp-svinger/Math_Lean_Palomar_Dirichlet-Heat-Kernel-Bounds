/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTensorEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Derivative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffFarSource
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual energy-dual time derivative of a localized homogeneous weak
solution. Finite extended time-Lp tail data, including p = infinity, produce
the required real L2 tail and the separated L2 source internally. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal InnerProductSpace

private theorem pivot_time_memLp {V H α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace α]
    (T : HilbertTriple V H) (μ : Measure α) (k : Lp H 2 μ) :
    MemLp (fun t => T.pivotCLM (k t)) 2 μ :=
  T.pivotCLM.comp_memLp' (Lp.memLp k)

private theorem scalar_dual_product_integrable {V α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace α]
    (μ : Measure α) (ζ : α → ℝ) (hζ : MemLp ζ 2 μ)
    (g : α → V →L[ℝ] ℝ) (hg : MemLp g 2 μ) (v : V) :
    Integrable (fun t => ζ t * g t v) μ := by
  let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact memLp_one_iff_integrable.mp (hζ.mul (ev.comp_memLp' hg))

private theorem energy_derivative_of_tensor {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : Set ℝ)
    (W : Lp V 2 (volume.restrict I))
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : Lp H 2 (volume.restrict I)) (kfar : ℝ → H)
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (hkfar : kfar =ᵐ[volume.restrict I] (fun t => k t))
    (htensor : ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ I → ∀ v : V,
      -(∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in I, ζ t * A.formOperator t (W t) v) =
        (∫ t in I, ζ t * G t v) + (∫ t in I, ζ t * T.pivot (kfar t) v)) :
    ∃ g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I),
      HasEnergyTimeDerivative T I W g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : V,
        g t v = G t v + T.pivot (k t) v - A.formOperator t (W t) v) := by
  let μ : Measure ℝ := volume.restrict I
  have hA : MemLp (fun t => A.formOperator t (W t)) 2 μ :=
    A.formOperator_action_memLp (Lp.memLp W)
  have hkp : MemLp (fun t => T.pivotCLM (k t)) 2 μ :=
    pivot_time_memLp T μ k
  let forcing : ℝ → V →L[ℝ] ℝ := fun t =>
    G t + T.pivotCLM (k t) - A.formOperator t (W t)
  have hg : MemLp forcing 2 μ := ((Lp.memLp G).add hkp).sub hA
  let g : Lp (V →L[ℝ] ℝ) 2 μ := hg.toLp forcing
  have hgae : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] forcing := hg.coeFn_toLp
  have haction : ∀ᵐ t ∂μ, ∀ v : V,
      g t v = G t v + T.pivot (k t) v - A.formOperator t (W t) v := by
    filter_upwards [hgae] with t ht
    intro v
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    simpa only [forcing, _root_.sub_apply,
      _root_.add_apply, HilbertTriple.pivotCLM_apply] using hv
  refine ⟨g, ?_, haction⟩
  intro ζ hζ hζc hζI v
  have hζ2 : MemLp ζ 2 μ :=
    (hζ.continuous.memLp_of_hasCompactSupport hζc).mono_measure Measure.restrict_le_self
  have hiG : Integrable (fun t => ζ t * G t v) μ :=
    scalar_dual_product_integrable μ ζ hζ2 (fun t => G t) (Lp.memLp G) v
  have hik : Integrable (fun t => ζ t * T.pivot (k t) v) μ := by
    simpa only [HilbertTriple.pivotCLM_apply] using
      scalar_dual_product_integrable μ ζ hζ2 (fun t => T.pivotCLM (k t)) hkp v
  have hiA : Integrable (fun t => ζ t * A.formOperator t (W t) v) μ :=
    scalar_dual_product_integrable μ ζ hζ2 (fun t => A.formOperator t (W t)) hA v
  have hright : (∫ t in I, ζ t * g t v) =
      (∫ t in I, ζ t * G t v) + (∫ t in I, ζ t * T.pivot (k t) v) -
        (∫ t in I, ζ t * A.formOperator t (W t) v) := by
    calc
      _ = ∫ t, (ζ t * G t v + ζ t * T.pivot (k t) v) -
          ζ t * A.formOperator t (W t) v ∂μ := by
        apply integral_congr_ae
        filter_upwards [haction] with t ht
        rw [ht v]
        ring
      _ = _ := by
        have hsplit := integral_sub (hiG.add hik) hiA
        simp only [Pi.add_apply] at hsplit
        rw [hsplit, integral_add hiG hik]
  have hfarInt : (∫ t in I, ζ t * T.pivot (kfar t) v) =
      ∫ t in I, ζ t * T.pivot (k t) v := by
    apply integral_congr_ae
    filter_upwards [hkfar] with t ht
    rw [ht]
  have hraw := htensor ζ hζ hζc hζI v
  rw [hfarInt] at hraw
  rw [hright]
  linarith only [hraw]

private theorem dual_action_cancel {a e b p g : ℝ}
    (h : a - e = b + p) (hg : g = b + p - a) : g + e = 0 := by
  linarith only [h, hg]

/-- Spatial localization of the original unforced public weak solution has an
actual L2 energy-dual distributional derivative. On one common full-measure
time set its action on every energy test is the negative original signed
energy form, whose integrand is integrable. The path is represented on the
whole space by the original solution times the cutoff. -/
theorem publicWeak_ballCutoff_homogeneous_energyTimeDerivative
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ} (_hab : a < b)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (R / 2) x₀ u < ∞) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Metric.ball x₀ (7 * R / 8)
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
      energyTriple hd s hs0 hs1 E Metric.isOpen_ball
    ∃ (W : Lp (HsZero d s E) 2 (volume.restrict I))
      (g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
      HasEnergyTimeDerivative T I W g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        (g : ℝ → HsZero d s E →L[ℝ] ℝ) t v +
          energyForm K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x) = 0) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable
          (energyIntegrand K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) volume) := by
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := univ ∩ Metric.ball x₀ (7 * R / 8)
  let μ : Measure ℝ := volume.restrict I
  have hE : IsOpen E := isOpen_univ.inter Metric.isOpen_ball
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have htailL2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2 μ :=
    (publicWeak_physical_ordinaryTail_memLp_two hd hs0 a b x₀ R hR K u 0
      hu p hp htail x₀ (R / 2) (half_pos hR)).2
  have hsigma : R / 2 ≤ R := by linarith only [hR]
  have htheta : (0 : ℝ) ≤ 7 * R / 8 := by linarith only [hR]
  have hts : 7 * R / 8 < R := by linarith only [hR]
  have hEtaMeas : Measurable (ballCutoff x₀ R hR) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hEtaBound : ∀ x ∈ E, ‖ballCutoff x₀ R hR x‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc x₀ R hR x).1]
    exact (ballCutoff_mem_Icc x₀ R hR x).2
  have hsource := nestedBallCutoff_farSource_L2 hd s hs0 x₀ hR
    (R := R) (sigma := R) (theta := 7 * R / 8)
    hsigma htheta hts E hE.measurableSet inter_subset_right
    (ballCutoff x₀ R hR) hEtaMeas hEtaBound
    I u hum lambda Lambda K hK hlambda hLambda hweighted htailL2
  obtain ⟨k2, hk2⟩ := hsource
  -- Transport the finished conclusion, keeping the provider tuple on its literal domain.
  let P (D : Set (Space d)) : Prop :=
    ∀ hD : IsOpen D,
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
        energyTriple hd s hs0 hs1 D hD
      ∃ (W : Lp (HsZero d s D) 2 (volume.restrict I))
        (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s ((W : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ)
            =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
        HasEnergyTimeDerivative T I W g ∧
        (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
          (g : ℝ → HsZero d s D →L[ℝ] ℝ) t v +
            energyForm K t (fun x => u (t, x))
              (fun x => ballCutoff x₀ R hR x * energyTestRep v x) = 0) ∧
        (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
          Integrable
            (energyIntegrand K t (fun x => u (t, x))
              (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) volume)
  have hlocal : P (univ ∩ Metric.ball x₀ (7 * R / 8)) := by
    intro hE
    let E : Set (Space d) := univ ∩ Metric.ball x₀ (7 * R / 8)
    let hbE : Bornology.IsBounded E :=
      Metric.isBounded_ball.subset inter_subset_right
    let μ : Measure ℝ := volume.restrict I
    let energyNAG : NormedAddCommGroup (HsZero d s E) := inferInstance
    let energyIP : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    let pivotNAG : NormedAddCommGroup (Lp ℝ 2 (volume.restrict E)) := inferInstance
    let pivotIP : InnerProductSpace ℝ (Lp ℝ 2 (volume.restrict E)) := inferInstance
    -- Fix all four class parameters before the provider's dependent tuple exists.
    let tensorDerivative := @energy_derivative_of_tensor
      (HsZero d s E) (Lp ℝ 2 (volume.restrict E))
      energyNAG energyIP pivotNAG pivotIP I
    let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
      energyTriple hd s hs0 hs1 E hE
    let A : MeasurableEnergyForm T :=
      kernelEnergyForm hd hs0 hs1 E hE hbE
        hK hlambda hLambda
    have hu' : IsWeakSolution s K I (univ ∩ Metric.ball x₀ R) u 0 := by
      simpa only [univ_inter] using hu
    have hzero : u =ᵐ[volume.restrict
        (I ×ˢ (Metric.ball x₀ R \ (univ : Set (Space d))))] 0 := by
      simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    have hdata := publicWeak_ballCutoff_tensor_equation_exactRadius hd hs0 hs1
      univ isOpen_univ x₀ hR hK hlambda hLambda hu' hzero
    obtain ⟨W, G, kfar, hW, _, _, hkfarRep, _, hcomm, htensor⟩ := hdata
    have hkfar : kfar =ᵐ[μ] (fun t => k2 t) := by
      filter_upwards [hkfarRep, hk2] with t hfar htwo
      exact Lp.ext (hfar.trans htwo.1.symm)
    have htensor0 : ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
        HasCompactSupport ζ → tsupport ζ ⊆ I → ∀ v : HsZero d s E,
        -(∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) +
          (∫ t in I, ζ t * A.formOperator t (W t) v) =
          (∫ t in I, ζ t * G t v) + (∫ t in I, ζ t * T.pivot (kfar t) v) := by
      intro ζ hζ hζc hζI v
      have hz : (∫ t in I, ζ t * ∫ x in E,
          (ballCutoff x₀ R hR x * (0 : SpaceTime d → ℝ) (t, x)) * energyTestRep v x) = 0 := by
        simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero]
      exact (htensor ζ hζ hζc hζI v).trans
        ((congrArg (fun q : ℝ => (∫ t in I, ζ t * G t v) +
          (∫ t in I, ζ t * T.pivot (kfar t) v) + q) hz).trans (add_zero _))
    -- Apply in stages so elaboration fixes the inherited instances before
    -- comparing the concrete triple, form, and tensor identity.
    let tdW := tensorDerivative W
    let tdG := tdW G
    let tdK := tdG k2
    let tdFar := tdK kfar
    let tdT := tdFar T
    let tdA := tdT A
    let tdAE := tdA hkfar
    let tdDone := tdAE htensor0
    obtain ⟨g, hderiv, hgae⟩ := tdDone
    refine ⟨W, g, hW, hderiv, ?_, ?_⟩
    · filter_upwards [hgae, hcomm, hW, hkfar] with t hgt hct hWt hkt
      intro v
      have hcanonical : A.formOperator t (W t) v =
          energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
            (energyTestRep v) :=
        (kernelEnergyForm_apply hd hs0 hs1 E hE
          hbE hK hlambda hLambda t (W t) v).trans
          (energyForm_congr_ae K t hWt
            (energyTestRep_spec hE.measurableSet v).1.symm)
      have hc : A.formOperator t (W t) v -
          energyForm K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x) =
          G t v + T.pivot (k2 t) v := by
        calc
          _ = energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
              (energyTestRep v) - energyForm K t (fun x => u (t, x))
              (fun x => ballCutoff x₀ R hR x * energyTestRep v x) :=
            congrArg (fun q : ℝ => q - energyForm K t (fun x => u (t, x))
              (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) hcanonical
          _ = G t v + T.pivot (kfar t) v := (hct v).2.2
          _ = _ := congrArg (fun q => G t v + T.pivot q v) hkt
      exact dual_action_cancel hc (hgt v)
    · filter_upwards [hcomm] with t ht
      exact fun v => (ht v).2.1
  have hball : P (Metric.ball x₀ (7 * R / 8)) :=
    Eq.mp (congrArg P (Set.univ_inter (Metric.ball x₀ (7 * R / 8)))) hlocal
  exact hball Metric.isOpen_ball

end MathLeanDirichletHeatKernelBounds.Internal.Variational
