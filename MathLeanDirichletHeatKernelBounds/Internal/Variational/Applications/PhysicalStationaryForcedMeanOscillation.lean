/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.EllipticData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.NormNum
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.InteractionEnergyWeightedTail
public import Mathlib.MeasureTheory.Measure.OpenPos
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalComparisonHigherHolderAllDimension
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderMeanOscillation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.QuadraticOscillationComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
/-! Existence of a rough zero-exterior variational source correction. The source
is represented in the actual restricted-domain L² space, not a globally measurable
extension. No continuity, pointwise bound or public time-dependent class is claimed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem stationarySourceExists_pivot_pairing
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : Space d → ℝ) (hf₂ : MemLp f 2 (volume.restrict D))
    (p : HsZero d s D) :
    Integrable (fun x => f x * (Hs.toL2 s (p : Hs d s)) x) (volume.restrict D) ∧
      T.pivot (hf₂.toLp f) p =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
  have hp₂ : MemLp (Hs.toL2 s (p : Hs d s) : Space d → ℝ) 2 (volume.restrict D) :=
    (Hs.memHs_rep s (p : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun x => f x * (Hs.toL2 s (p : Hs d s)) x)
      (volume.restrict D) := hf₂.integrable_mul hp₂
  have hinc : T.inclusion p = HsZero.toL2Domain s D p :=
    (congrArg (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) => L p) hT).trans
      (HsZero.toL2DomainCLM_apply s D p)
  have hinner : inner ℝ (hf₂.toLp f) (T.inclusion p) =
      inner ℝ (hf₂.toLp f) (HsZero.toL2Domain s D p) :=
    congrArg (fun h : Lp ℝ 2 (volume.restrict D) => inner ℝ (hf₂.toLp f) h) hinc
  have hpRep : (HsZero.toL2Domain s D p : Space d → ℝ) =ᵐ[volume.restrict D]
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (p : Hs d s))
  have hpair : inner ℝ (hf₂.toLp f) (HsZero.toL2Domain s D p) =
      ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp, hpRep] with x hfx hpx
    simp only [RCLike.inner_apply, conj_trivial, hfx, hpx, mul_comm]
  exact ⟨hprod, (HilbertTriple.pivot_apply T (hf₂.toLp f) p).trans (hinner.trans hpair)⟩

/-- An actual bounded source on an open bounded domain has a rough zero-exterior
variational solution in every order. Source measurability is required only on D;
all signed HsZero tests are retained, and the empty domain is permitted. -/
theorem stationary_zeroExterior_source_solution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D)) :
    ∃ w : HsZero d s D, ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s))
        (Hs.toL2 s (p : Hs d s)) =
          ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hf₂ : MemLp f 2 (volume.restrict D) :=
    hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  clear_value T
  let G : Lp ℝ 2 (volume.restrict D) := hf₂.toLp f
  let F : HsZero d s D →L[ℝ] ℝ := T.pivot G
  have hF : ∀ p : HsZero d s D,
      F p = ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
    intro p
    exact (stationarySourceExists_pivot_pairing T hT f hf₂ p).2
  clear_value F
  have solutionExists := EllipticData.boundedOpen_kernel_dual_solve
    (K := fun _ : ℝ => K0) hd hs0 hs1 D hD hDb hK hlower hupper 0 F
  refine solutionExists.elim ?_
  intro w hw
  have hvariational : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s))
        (Hs.toL2 s (p : Hs d s)) = F p := hw.1
  exact ⟨w, fun p => (hvariational p).trans (hF p)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational


/-! The rough zero-exterior source correction has an actual stationary public weak
solution representative. Continuity is neither assumed nor concluded. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem stationarySourcePublic_pivot_pairing
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (f : Space d → ℝ) (hf₂ : MemLp f 2 (volume.restrict D))
    (p : HsZero d s D) :
    Integrable (fun x => f x * (Hs.toL2 s (p : Hs d s)) x) (volume.restrict D) ∧
      (energyTriple hd s hs0 hs1 D hD).pivot (hf₂.toLp f) p =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
  have hp₂ : MemLp (Hs.toL2 s (p : Hs d s) : Space d → ℝ) 2 (volume.restrict D) :=
    (Hs.memHs_rep s (p : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun x => f x * (Hs.toL2 s (p : Hs d s)) x)
      (volume.restrict D) := hf₂.integrable_mul hp₂
  have hpRep : (HsZero.toL2Domain s D p : Space d → ℝ) =ᵐ[volume.restrict D]
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (p : Hs d s))
  refine ⟨hprod, ?_⟩
  rw [pivot_apply hd s hs0 hs1 D hD (hf₂.toLp f) p, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp, hpRep] with x hfx hpx
  simp only [RCLike.inner_apply, conj_trivial, hfx, hpx, mul_comm]

/-- The same rough variational correction solves the public stationary weak
problem on every finite time interval. Only the constructed correction and test
vectors have global Hs; the source carrier remains restricted to D. -/
theorem stationary_zeroExterior_source_public_solution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D)) :
    ∃ w : HsZero d s D,
      (∀ p : HsZero d s D,
        energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s))
          (Hs.toL2 s (p : Hs d s)) =
            ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) ∧
      ∀ a b : ℝ, a < b →
        IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
          (fun z : SpaceTime d => (Hs.toL2 s (w : Hs d s)) z.2)
          (fun z : SpaceTime d => f z.2) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hf₂ : MemLp f 2 (volume.restrict D) :=
    hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have correctionExists := stationary_zeroExterior_source_solution_exists
    hd hs0 hs1 hlower hupper K0 hK D hD hDb f hf
  refine correctionExists.elim ?_
  intro w hform
  let wraw : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have hw : MemHs s wraw := Hs.memHs_rep s (w : Hs d s)
  have hlocal : MemLocalEnergy s D univ wraw :=
    ⟨hw.1.aestronglyMeasurable.aemeasurable.restrict,
      hw.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s wraw (subset_univ D) (Subset.refl univ)).trans_lt hw.2⟩
  have hunitEnergy : fractionalEnergy s (ball (0 : Space d) 1) univ wraw < ⊤ :=
    (fractionalEnergy_mono s wraw (subset_univ _) (Subset.refl univ)).trans_lt hw.2
  have hunitVolume : 0 < (volume : Measure (Space d)) (ball (0 : Space d) 1) :=
    Metric.measure_ball_pos volume (0 : Space d) zero_lt_one
  have htail : weightedTailNorm s wraw < ⊤ :=
    weightedTailNorm_lt_top_of_fractionalEnergy hd hs0 (ball (0 : Space d) 1)
      measurableSet_ball hunitVolume wraw hw.1.aestronglyMeasurable.aemeasurable hunitEnergy
  let ψ : InteractionLift d s D :=
    { toFun := wraw, localEnergy := hlocal, tail := htail }
  have hψ : (ψ : Space d → ℝ) = wraw := rfl
  clear_value ψ
  have hpivotForm : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 ψ (Hs.toL2 s (p : Hs d s)) =
        (energyTriple hd s hs0 hs1 D hD).pivot (hf₂.toLp f) p := by
    intro p
    have hψForm : energyForm (fun _ : ℝ => K0) 0 ψ (Hs.toL2 s (p : Hs d s)) =
        energyForm (fun _ : ℝ => K0) 0 wraw (Hs.toL2 s (p : Hs d s)) :=
      congrArg (fun v : Space d → ℝ => energyForm (fun _ : ℝ => K0) 0 v
        (Hs.toL2 s (p : Hs d s))) hψ
    exact (hψForm.trans (hform p)).trans
      (stationarySourcePublic_pivot_pairing hd s hs0 hs1 D hD f hf₂ p).2.symm
  have hspacetime : (fun z : SpaceTime d => ψ z.2) =
      (fun z : SpaceTime d => (Hs.toL2 s (w : Hs d s)) z.2) := by
    funext z
    exact congrFun hψ z.2
  refine ⟨w, hform, ?_⟩
  intro a b hab
  have hstationary := stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1 hab
    D hD hDb K0 hK hlower hupper f hf₂ ψ hpivotForm
  exact Eq.mp (congrArg (fun U : SpaceTime d → ℝ =>
    IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D U
      (fun z : SpaceTime d => f z.2)) hspacetime) hstationary

end MathLeanDirichletHeatKernelBounds.Internal.Variational


/-! A priori global L² control for a zero-exterior stationary source solution.

This is only an estimate for an already-given HsZero solution of the literal
weak source equation. It does not construct such a solution.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem stationarySourceBudget_norm_ball
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (x₀ : Space d) (R : ℝ) (hDB : D ⊆ ball x₀ R) (w : HsZero d s D) :
    (∫ x in ball x₀ R, (Hs.toL2 s (w : Hs d s) x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) =
      ‖Hs.toL2 s (w : Hs d s)‖ := by
  let B : Set (Space d) := ball x₀ R
  let v : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  let wB : HsZero d s B := HsZero.mono s hDB w
  have hwBCoe : (wB : Hs d s) = (w : Hs d s) := by
    change (HsZero.mono s hDB w : Hs d s) = (w : Hs d s)
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ w
  have hNormDomain₀ :=
    HsZero.norm_toL2_eq_norm_toL2Domain s B measurableSet_ball wB
  have hNormDomain :
      ‖Hs.toL2 s (w : Hs d s)‖ = ‖HsZero.toL2Domain s B wB‖ := by
    simpa only [hwBCoe] using hNormDomain₀
  have hIntegralDomain₀ := HsZero.integral_sq_eq_norm_toL2Domain s B wB
  have hIntegralDomain :
      (∫ x in B, (Hs.toL2 s (w : Hs d s) x) ^ 2 ∂volume) =
        ‖HsZero.toL2Domain s B wB‖ ^ 2 := by
    simpa only [hwBCoe] using hIntegralDomain₀
  have hroot :
      (∫ x in B, v x ^ 2 ∂volume) ^ (1 / 2 : ℝ) =
        ‖Hs.toL2 s (w : Hs d s)‖ := by
    change (∫ x in B,
        (Hs.toL2 s (w : Hs d s) x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) = _
    rw [hIntegralDomain, hNormDomain]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (norm_nonneg _)
  exact hroot

private theorem stationarySourceBudget_pair_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f v : α → ℝ)
    (hf : MemLp f ∞ μ) (hv : Integrable v μ) :
    let F : ℝ := (eLpNorm f ∞ μ).toReal
    Integrable (fun x => f x * v x) μ ∧
      |∫ x, f x * v x ∂μ| ≤ F * ∫ x, |v x| ∂μ := by
  intro F
  have htopEq : eLpNorm f ∞ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  have hEssFin : eLpNormEssSup f μ < ∞ := by
    rw [← htopEq]
    exact hf.eLpNorm_lt_top
  have hFae : ∀ᵐ x ∂μ, |f x| ≤ F := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    have hx' : (‖f x‖ₑ).toReal ≤ (eLpNormEssSup f μ).toReal :=
      ENNReal.toReal_mono hEssFin.ne hx
    simpa [F, htopEq, Real.norm_eq_abs] using hx'
  have hVabsμ : Integrable (fun x => |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hv.norm
  have hDomμ : Integrable (fun x => F * |v x|) μ := by
    simpa only [Real.norm_eq_abs] using hVabsμ.const_mul F
  have hProductDom : ∀ᵐ x ∂μ, |f x * v x| ≤ F * |v x| := by
    filter_upwards [hFae] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg (v x))
  have hProductMeas : AEStronglyMeasurable (fun x => f x * v x) μ :=
    hf.aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hProductInt : Integrable (fun x => f x * v x) μ :=
    hDomμ.mono' hProductMeas (by
      filter_upwards [hProductDom] with x hx
      simpa only [Real.norm_eq_abs] using hx)
  have hPairBound :
      |∫ x, f x * v x ∂μ| ≤ F * ∫ x, |v x| ∂μ := by
    calc
      |∫ x, f x * v x ∂μ| = ‖∫ x, f x * v x ∂μ‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ x, ‖f x * v x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, |f x * v x| ∂μ := by
        simp only [Real.norm_eq_abs]
      _ ≤ ∫ x, F * |v x| ∂μ := integral_mono_ae
        hProductInt.norm hDomμ hProductDom
      _ = F * ∫ x, |v x| ∂μ := integral_const_mul F _
  exact ⟨hProductInt, hPairBound⟩

private theorem stationarySourceBudget_scalar_bound
    (dim s lower R F Pone Ptwo E n : ℝ)
    (hR : 0 < R) (hlower : 0 < lower) (hF : 0 ≤ F)
    (hPone : 0 ≤ Pone) (hPtwo : 0 ≤ Ptwo) (hE : 0 ≤ E)
    (hL2 : n ≤ Ptwo * R ^ s * E ^ (1 / 2 : ℝ))
    (hEnergy : (lower / 2) * E ≤
      (F * Pone * R ^ (dim / 2 + s)) * E ^ (1 / 2 : ℝ)) :
    n ≤ (Pone * Ptwo / (lower / 2)) * R ^ (2 * s + dim / 2) * F := by
  let α : ℝ := dim / 2 + s
  let A : ℝ := F * Pone * R ^ α
  let q : ℝ := Real.sqrt E
  have hden : 0 < lower / 2 := div_pos hlower (by norm_num)
  have hEnergyFinal : (lower / 2) * E ≤ A * E ^ (1 / 2 : ℝ) := hEnergy
  have hqnonneg : 0 ≤ q := Real.sqrt_nonneg E
  have hqPower : E ^ (1 / 2 : ℝ) = q := by
    dsimp only [q]
    exact (Real.sqrt_eq_rpow E).symm
  have hqSq : E = q ^ 2 := by
    dsimp only [q]
    exact (Real.sq_sqrt hE).symm
  have hAnonneg : 0 ≤ A :=
    mul_nonneg (mul_nonneg hF hPone) (Real.rpow_nonneg hR.le _)
  have hqbound : q ≤ A / (lower / 2) := by
    by_cases hqzero : q = 0
    · rw [hqzero]
      exact div_nonneg hAnonneg hden.le
    · have hqpos : 0 < q := lt_of_le_of_ne hqnonneg (Ne.symm hqzero)
      have hEnergyQ := hEnergyFinal
      rw [hqPower, hqSq, pow_two] at hEnergyQ
      have hlinear : (lower / 2) * q ≤ A := by
        have hmul : ((lower / 2) * q) * q ≤ A * q := by
          simpa only [mul_assoc] using hEnergyQ
        exact le_of_mul_le_mul_right hmul hqpos
      exact (le_div_iff₀ hden).2 (by simpa only [mul_comm] using hlinear)
  have hRpower : R ^ s * R ^ α = R ^ (2 * s + dim / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    dsimp only [α]
    ring
  calc
    n ≤ Ptwo * R ^ s * q := by
      rw [← hqPower]
      exact hL2
    _ ≤ Ptwo * R ^ s * (A / (lower / 2)) :=
      mul_le_mul_of_nonneg_left hqbound
        (mul_nonneg hPtwo (Real.rpow_nonneg hR.le _))
    _ = (Pone * Ptwo / (lower / 2)) * R ^ (2 * s + dim / 2) * F := by
      calc
        Ptwo * R ^ s * (A / (lower / 2)) =
            (Ptwo * Pone * F / (lower / 2)) * (R ^ s * R ^ α) := by
          dsimp only [A]
          ring
        _ = (Pone * Ptwo / (lower / 2)) * R ^ (2 * s + dim / 2) * F := by
          rw [hRpower]
          ring

theorem stationary_zeroExterior_source_l2_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (_hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (D : Set (Space d)), IsOpen D → D ⊆ ball x₀ R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (f : Space d → ℝ),
        MemLp f ∞ ((volume : Measure (Space d)).restrict D) →
      ∀ (w : HsZero d s D),
        (∀ p : HsZero d s D,
          energyForm (fun _ : ℝ => K0) 0
              (Hs.toL2 s (w : Hs d s))
              (Hs.toL2 s (p : Hs d s)) =
            ∫ x in D, f x * Hs.toL2 s (p : Hs d s) x ∂volume) →
        ‖Hs.toL2 s (w : Hs d s)‖ ≤
          C * R ^ (2 * s + (d : ℝ) / 2) *
            (eLpNorm f ∞ ((volume : Measure (Space d)).restrict D)).toReal := by
  let Vunit : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let Q : ℝ := (3 : ℝ) ^ d - (2 : ℝ) ^ d
  let Pone : ℝ :=
    ((((4 : ℝ) ^ ((d : ℝ) + 2 * s) / (Q * Vunit)) * Vunit) ^
      (1 / 2 : ℝ))
  let Ptwo : ℝ :=
    ((4 : ℝ) ^ ((d : ℝ) + 2 * s) / (Q * Vunit)) ^ (1 / 2 : ℝ)
  let C : ℝ := Pone * Ptwo / (lower / 2)
  have hVunit : 0 < Vunit := unit_ball_volume_real_pos hd
  have hQ : 0 < Q := by
    dsimp [Q]
    apply sub_pos.mpr
    gcongr
    norm_num
  have hFour : 0 < (4 : ℝ) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hPone : 0 < Pone := by
    dsimp [Pone]
    apply Real.rpow_pos_of_pos
    exact mul_pos (div_pos hFour (mul_pos hQ hVunit)) hVunit
  have hPtwo : 0 < Ptwo := by
    dsimp [Ptwo]
    apply Real.rpow_pos_of_pos
    exact div_pos hFour (mul_pos hQ hVunit)
  have hden : 0 < lower / 2 := by positivity
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos hPone hPtwo) hden
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR D _hDopen hDB K0 hK f hf w hsource
  let B : Set (Space d) := ball x₀ R
  let v : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let F : ℝ := (eLpNorm f ∞ μ).toReal
  let α : ℝ := (d : ℝ) / 2 + s
  let E : ℝ := (fractionalEnergy s Set.univ Set.univ v).toReal
  have hFnonneg : 0 ≤ F := ENNReal.toReal_nonneg
  have hzeroB : v =ᵐ[(volume : Measure (Space d)).restrict Bᶜ] (fun _ => 0) := by
    change (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] 0
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.compl_subset_compl.mpr hDB) (HsZero.exterior_ae_zero s D w)
  have hroot : (∫ x in B, v x ^ 2 ∂volume) ^ (1 / 2 : ℝ) =
      ‖Hs.toL2 s (w : Hs d s)‖ := stationarySourceBudget_norm_ball x₀ R hDB w
  have hrepHs : MemHs s v := Hs.memHs_rep s (w : Hs d s)
  have hPoincareL1 := poincare_zeroExterior_ball_global_l1 hd hs0 x₀ hR v hrepHs hzeroB
  have hPoincareL2 := poincare_zeroExterior_ball_l2 hd hs0 x₀ hR v hrepHs hzeroB
  have hL1bound : (∫ x : Space d, |v x|) ≤ Pone * R ^ α * E ^ (1 / 2 : ℝ) := by
    simpa [Pone, v, α, E] using hPoincareL1.2
  have hL2bound : ‖Hs.toL2 s (w : Hs d s)‖ ≤ Ptwo * R ^ s * E ^ (1 / 2 : ℝ) := by
    rw [← hroot]
    simpa [Ptwo, v, E] using hPoincareL2
  clear_value Pone Ptwo
  have hVμ : Integrable v μ := hPoincareL1.1.integrableOn
  have pairData := stationarySourceBudget_pair_bound μ f v hf hVμ
  have hPairBound : |∫ x, f x * v x ∂μ| ≤ F * ∫ x, |v x| ∂μ := pairData.2
  have hVabsGlobal : Integrable (fun x => |v x|) volume := by
    simpa only [Real.norm_eq_abs] using hPoincareL1.1.norm
  have hDmass : (∫ x in D, |v x| ∂volume) ≤ ∫ x : Space d, |v x| := by
    simpa only [setIntegral_univ] using
      (setIntegral_mono_set (s := D) (t := Set.univ) hVabsGlobal.integrableOn
        (Filter.Eventually.of_forall fun x => abs_nonneg (v x))
        (Filter.Eventually.of_forall fun x _ => Set.mem_univ x))
  have hDmassμ : (∫ x, |v x| ∂μ) ≤ ∫ x : Space d, |v x| := hDmass
  have hweakEval : energyForm (fun _ : ℝ => K0) 0
      (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (w : Hs d s)) =
        ∫ x, f x * v x ∂μ := by
    simpa [v, μ] using hsource w
  have hSourceBound : energyForm (fun _ : ℝ => K0) 0
      (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (w : Hs d s)) ≤ F * ∫ x : Space d, |v x| := by
    calc
      _ = ∫ x, f x * v x ∂μ := hweakEval
      _ ≤ |∫ x, f x * v x ∂μ| := le_abs_self _
      _ ≤ F * ∫ x, |v x| ∂μ := hPairBound
      _ ≤ F * ∫ x : Space d, |v x| := mul_le_mul_of_nonneg_left hDmassμ hFnonneg
  have henergyLower := energyForm_lower_bound hd hK hlower hupper (0 : ℝ)
    (Hs.toL2 s (w : Hs d s)) hrepHs
  have hE_nonneg : 0 ≤ E := ENNReal.toReal_nonneg
  have hEnergyFinal : (lower / 2) * E ≤
      (F * Pone * R ^ α) * E ^ (1 / 2 : ℝ) := by
    calc
      (lower / 2) * E ≤ energyForm (fun _ : ℝ => K0) 0
          (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
        simpa [E, v] using henergyLower
      _ ≤ F * ∫ x : Space d, |v x| := hSourceBound
      _ ≤ F * (Pone * R ^ α * E ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL1bound hFnonneg
      _ = (F * Pone * R ^ α) * E ^ (1 / 2 : ℝ) := by ring
  have hfinal := stationarySourceBudget_scalar_bound (d : ℝ) s lower R F Pone Ptwo E
    ‖Hs.toL2 s (w : Hs d s)‖ hR hlower hFnonneg hPone.le hPtwo.le hE_nonneg
    hL2bound hEnergyFinal
  simpa only [C, F, μ] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end


/-! Subtracting a stationary source correction gives a homogeneous weak solution. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- One same rough correction retains its signed source form and global L²
budget, while subtraction gives the homogeneous public equation on every finite
interval. No continuity of the correction or original profile is assumed. -/
theorem stationary_source_homogeneous_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (D : Set (Space d)), IsOpen D → D ⊆ ball x₀ R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict D) →
      ∀ (u : Space d → ℝ),
        (∀ a b : ℝ, a < b →
          IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
            (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)) →
        ∃ w : HsZero d s D,
          (∀ p : HsZero d s D,
            energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s))
              (Hs.toL2 s (p : Hs d s)) =
                ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) ∧
          ‖Hs.toL2 s (w : Hs d s)‖ ≤
            C * R ^ (2 * s + (d : ℝ) / 2) * (eLpNorm f ⊤ (volume.restrict D)).toReal ∧
          ∀ a b : ℝ, a < b →
            IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
              (fun z : SpaceTime d => u z.2 - (Hs.toL2 s (w : Hs d s)) z.2)
              (0 : SpaceTime d → ℝ) := by
  have budgetExists := stationary_zeroExterior_source_l2_bound_exists hd hs0 hs1 hlower hupper
  refine budgetExists.elim ?_
  intro C Cdata
  refine ⟨C, Cdata.1, ?_⟩
  intro x₀ R hR D hD hDB K0 hK f hf u hu
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hDB
  have correctionExists := stationary_zeroExterior_source_public_solution_exists
    hd hs0 hs1 hlower hupper K0 hK D hD hDb f hf
  refine correctionExists.elim ?_
  intro w wdata
  have hform : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s))
        (Hs.toL2 s (p : Hs d s)) =
          ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := wdata.1
  have hbudget : ‖Hs.toL2 s (w : Hs d s)‖ ≤
      C * R ^ (2 * s + (d : ℝ) / 2) * (eLpNorm f ⊤ (volume.restrict D)).toReal :=
    Cdata.2 x₀ R hR D hD hDB K0 hK f hf w hform
  have hzeroSource : (fun z : SpaceTime d => f z.2 - f z.2) =
      (0 : SpaceTime d → ℝ) := by
    funext z
    exact sub_self (f z.2)
  refine ⟨w, hform, hbudget, ?_⟩
  intro a b hab
  have hraw := publicWeakSolution_sub_sources (hu a b hab) (wdata.2 a b hab)
  exact Eq.mp (congrArg (fun F : SpaceTime d → ℝ =>
    IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
      (fun z : SpaceTime d => u z.2 - (Hs.toL2 s (w : Hs d s)) z.2) F)
        hzeroSource) hraw

end MathLeanDirichletHeatKernelBounds.Internal.Variational


/-! Higher regularity of the homogeneous part of a stationary source solution.
The same rough correction is retained with its source form and global L² budget.
This is not a Hölder assertion for the forced solution itself. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem stationarySourceHolder_local_l2
    {d : ℕ} (g : Lp ℝ 2 (volume : Measure (Space d)))
    (D : Set (Space d)) (L : ℝ) (hg : ‖g‖ ≤ L) :
    eLpNorm (fun x => g x) 2 (volume.restrict D) ≤ ENNReal.ofReal L := by
  have hglobal : eLpNorm (fun x => g x) 2 volume = ENNReal.ofReal ‖g‖ :=
    (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)).symm
  exact (eLpNorm_mono_measure (fun x => g x) Measure.restrict_le_self).trans
    (hglobal.le.trans (ENNReal.ofReal_le_ofReal hg))

private theorem stationarySourceHolder_absorb
    (M T F B : ℝ) (hM : 0 ≤ M) (hT : 0 ≤ T) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    M + T + B * F ≤ (1 + B) * (M + T + F) := by
  calc
    M + T + B * F ≤ M + T + B * F + (B * (M + T) + F) :=
      le_add_of_nonneg_right (add_nonneg (mul_nonneg hB (add_nonneg hM hT)) hF)
    _ = (1 + B) * (M + T + F) := by ring

/-- The source correction leaves a homogeneous part with a continuous Hölder representative up to
the terminal time. -/
theorem stationary_source_unit_homogeneous_comparison_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ TAU RHO Cw C : ℝ,
      0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧ 0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧
      0 < Cw ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
      ∀ (u : Space d → ℝ),
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b)
          (ball (0 : Space d) 2) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z.2| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) < ∞ →
      let Q : Set (SpaceTime d) :=
        Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ ball (0 : Space d) (RHO * (1 / 4 : ℝ))
      ∃ w : HsZero d s (ball (0 : Space d) 2),
        (∀ p : HsZero d s (ball (0 : Space d) 2),
          energyForm (fun _ : ℝ => K0) 0 (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (p : Hs d s)) =
            ∫ x in ball (0 : Space d) 2, f x * (Hs.toL2 s (p : Hs d s)) x) ∧
        ‖Hs.toL2 s (w : Hs d s)‖ ≤ Cw * (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d)
          2))).toReal ∧
        IsWeakSolution s (fun _ : ℝ => K0) (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 2)
          (fun z : SpaceTime d => u z.2 - (Hs.toL2 s (w : Hs d s)) z.2) 0 ∧
        ∃ v : {z : SpaceTime d // z ∈ Q} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ Q} ∂(volume : Measure (SpaceTime d)).comap
            (Subtype.val : {z : SpaceTime d // z ∈ Q} → SpaceTime d),
            u z.val.2 - (Hs.toL2 s (w : Hs d s)) z.val.2 = v z) ∧
          ∀ z q : {z : SpaceTime d // z ∈ Q},
            |v z - v q| ≤ C *
              (M + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d)
                (fun z : SpaceTime d => u z.2)).toReal +
                (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) *
              (‖z.val.2 - q.val.2‖ ^ gamma + |z.val.1 - q.val.1| ^ (gamma / (2 * s))) := by
  have comparisonFactory := stationary_source_homogeneous_comparison_exists hd hs0 hs1 hlower hupper
  refine comparisonFactory.elim ?_
  intro Csource CsourceData
  have holderFactory :=
    publicWeak_natural_comparison_allDimension_higher_parabolic_holder_closedTop_exists
    hd hs0 hs1 hlower hupper gamma hgamma hgammaMax
  refine holderFactory.elim ?_
  intro TAU afterTAU
  refine afterTAU.elim ?_
  intro RHO afterRHO
  refine afterRHO.elim ?_
  intro Ch holderData
  have hTAU := holderData.1
  have hTAUle := holderData.2.1
  have hRHO := holderData.2.2.1
  have hRHOle := holderData.2.2.2.1
  have hCh := holderData.2.2.2.2.1
  let Cw : ℝ := Csource * (2 : ℝ) ^ (2 * s + (d : ℝ) / 2)
  have hCw : 0 < Cw := mul_pos CsourceData.1 (Real.rpow_pos_of_pos (by norm_num) _)
  let C : ℝ := Ch * (1 + Cw)
  have hC : 0 < C := mul_pos hCh (add_pos zero_lt_one hCw)
  refine ⟨TAU, RHO, Cw, C, hTAU, hTAUle, hRHO, hRHOle, hCw, hC, ?_⟩
  intro K0 hK htrans f hf u hu M hM hheight htail Q
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let D : Set (Space d) := ball (0 : Space d) 2
  let U : SpaceTime d → ℝ := fun z => u z.2
  have correctionExists := CsourceData.2 (0 : Space d) 2 (by norm_num) D isOpen_ball
    (Subset.refl D) K0 hK f hf u hu
  refine correctionExists.elim ?_
  intro w wdata
  let W : SpaceTime d → ℝ := fun z => (Hs.toL2 s (w : Hs d s)) z.2
  let F : ℝ := (eLpNorm f ⊤ (volume.restrict D)).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hwBound : ‖Hs.toL2 s (w : Hs d s)‖ ≤ Cw * F := wdata.2.1
  have hHom : IsWeakSolution s (fun _ : ℝ => K0) I D (fun z => U z - W z) 0 :=
    wdata.2.2 (-1) 0 (by norm_num)
  have huI := hu (-1) 0 (by norm_num)
  have hUm : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) := huI.2.2.2.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hWglobal := (Hs.memHs_rep s (w : Hs d s)).1
  have hWprod : MemLp W 2 (((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d))) :=
    hWglobal.comp_snd ((volume : Measure ℝ).restrict I)
  have hWm : AEStronglyMeasurable W (volume.restrict (I ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact hWprod.aestronglyMeasurable
  have hWzero : ∀ᵐ z ∂volume.restrict (I ×ˢ Dᶜ), W z = 0 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)).restrict Dᶜ)).ae (HsZero.exterior_ae_zero s D w)
  have hL : 0 ≤ Cw * F := mul_nonneg hCw.le hF
  have hWL2 : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => W (t, x)) 2 (volume.restrict D) ≤ ENNReal.ofReal (Cw * F) :=
    Filter.Eventually.of_forall fun _ =>
      stationarySourceHolder_local_l2 (Hs.toL2 s (w : Hs d s)) D (Cw * F) hwBound
  have holderExists := holderData.2.2.2.2.2 (K := fun _ : ℝ => K0) hK (fun _ => htrans)
    U W hUm hWm M hM hheight htail hWzero (Cw * F) hL hWL2 hHom
  refine ⟨w, wdata.1, hwBound, hHom, ?_⟩
  refine holderExists.elim ?_
  intro v vdata
  refine ⟨v, vdata.1, vdata.2.1, ?_⟩
  intro z q
  have hT : 0 ≤ (tailTimeNorm ∞ I s 1 (0 : Space d) U).toReal := ENNReal.toReal_nonneg
  have habsorb := stationarySourceHolder_absorb M
    (tailTimeNorm ∞ I s 1 (0 : Space d) U).toReal F Cw hM hT hF hCw.le
  have hgap : 0 ≤ ‖z.val.2 - q.val.2‖ ^ gamma + |z.val.1 - q.val.1| ^ (gamma / (2 * s)) :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    |v z - v q| ≤ Ch * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) U).toReal + Cw * F) *
        (‖z.val.2 - q.val.2‖ ^ gamma + |z.val.1 - q.val.1| ^ (gamma / (2 * s))) := vdata.2.2 z q
    _ ≤ Ch * ((1 + Cw) * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) U).toReal + F)) *
        (‖z.val.2 - q.val.2‖ ^ gamma + |z.val.1 - q.val.1| ^ (gamma / (2 * s))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb hCh.le) hgap
    _ = C * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) U).toReal + F) *
        (‖z.val.2 - q.val.2‖ ^ gamma + |z.val.1 - q.val.1| ^ (gamma / (2 * s))) := by
      dsimp only [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational


/-! Actual unit-scale mean oscillation from a constructed stationary source
correction. The correction error is retained; no forced Hölder conclusion is
assumed or asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem stationaryMean_unit_geometry
    {d : ℕ} (s TAU RHO : ℝ) (hs : 0 < s)
    (hTAU : 0 < TAU) (hRHO : 0 < RHO) :
    ∃ kappa : ℝ, 0 < kappa ∧ kappa ≤ (1 / 8 : ℝ) ∧
      ∀ h : ℝ, 0 < h → h ≤ kappa →
        centeredCylinder s univ 0 (0 : Space d) h ⊆
          Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
            ball (0 : Space d) (RHO * (1 / 4 : ℝ)) ∧
        (0, (0 : Space d)) ∈
          Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
            ball (0 : Space d) (RHO * (1 / 4 : ℝ)) ∧
        centeredCylinder s univ 0 (0 : Space d) h ⊆
          Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2 := by
  let theta : ℝ := TAU ^ (1 / (2 * s))
  let m : ℝ := min 1 (min RHO theta)
  let kappa : ℝ := m / 8
  have htheta : 0 < theta := Real.rpow_pos_of_pos hTAU _
  have hm : 0 < m := lt_min zero_lt_one (lt_min hRHO htheta)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmRHO : m ≤ RHO := (min_le_right _ _).trans (min_le_left _ _)
  have hmtheta : m ≤ theta := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 0 < kappa := div_pos hm (by norm_num)
  have hk8 : kappa ≤ (1 / 8 : ℝ) := by
    dsimp only [kappa]
    exact div_le_div_of_nonneg_right hm1 (by norm_num)
  refine ⟨kappa, hk, hk8, ?_⟩
  intro h hh hsmall
  have hspace : h ≤ RHO * (1 / 4 : ℝ) := by
    dsimp only [kappa] at hsmall
    linarith only [hsmall, hmRHO, hRHO]
  have htimeRadius : h ≤ theta * (1 / 4 : ℝ) := by
    dsimp only [kappa] at hsmall
    linarith only [hsmall, hmtheta, htheta]
  have hthetaPow : theta ^ (2 * s) = TAU := by
    dsimp only [theta]
    rw [← Real.rpow_mul hTAU.le]
    have hnz : 2 * s ≠ 0 := mul_ne_zero (by norm_num) hs.ne'
    rw [div_mul_cancel₀ 1 hnz, Real.rpow_one]
  have htime : h ^ (2 * s) ≤ TAU * (1 / 4 : ℝ) ^ (2 * s) := by
    calc
      h ^ (2 * s) ≤ (theta * (1 / 4 : ℝ)) ^ (2 * s) :=
        Real.rpow_le_rpow hh.le htimeRadius (by positivity)
      _ = _ := by rw [Real.mul_rpow htheta.le (by norm_num), hthetaPow]
  have htimePos : 0 < TAU * (1 / 4 : ℝ) ^ (2 * s) :=
    mul_pos hTAU (Real.rpow_pos_of_pos (by norm_num) _)
  have hh1 : h ≤ 1 := hsmall.trans (hk8.trans (by norm_num))
  have hp1 : h ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow hh.le hh1 (show 0 ≤ 2 * s by positivity))
  have hQ : centeredCylinder s univ 0 (0 : Space d) h =
      Ioo (-(h ^ (2 * s))) 0 ×ˢ ball (0 : Space d) h := by
    simp only [centeredCylinder, backwardInterval, univ_inter, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]
    intro z hz
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg htime) hz.1.1, hz.1.2.le⟩,
      ball_subset_ball hspace hz.2⟩
  · exact ⟨⟨neg_lt_zero.mpr htimePos, le_rfl⟩,
      by simpa only [mem_ball, dist_self] using (mul_pos hRHO (by norm_num : (0 : ℝ) < 1 / 4))⟩
  · rw [hQ]
    intro z hz
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hp1) hz.1.1, hz.1.2⟩,
      ball_subset_ball (hh1.trans (by norm_num)) hz.2⟩

private theorem stationaryMean_correction_integral
    {d : ℕ} (s : ℝ) (w : HsZero d s (ball (0 : Space d) 2)) :
    Integrable (fun z : SpaceTime d => (Hs.toL2 s (w : Hs d s) z.2) ^ 2)
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2)) ∧
    (∫ z in Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2,
      (Hs.toL2 s (w : Hs d s) z.2) ^ 2) = ‖Hs.toL2 s (w : Hs d s)‖ ^ 2 := by
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let D : Set (Space d) := ball (0 : Space d) 2
  let muI : Measure ℝ := volume.restrict I
  let muD : Measure (Space d) := volume.restrict D
  let g : Lp ℝ 2 (volume : Measure (Space d)) := Hs.toL2 s (w : Hs d s)
  let : IsFiniteMeasure muI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmem : MemLp (fun x => g x) 2 muD :=
    (Hs.memHs_rep s (w : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hprod : MemLp (fun z : SpaceTime d => g z.2) 2 (muI.prod muD) := hmem.comp_snd muI
  have hspatial : (∫ x in D, g x ^ 2) = ‖g‖ ^ 2 := by
    change (∫ x in D, (Hs.toL2 s (w : Hs d s) x) ^ 2) = _
    rw [HsZero.integral_sq_eq_norm_toL2Domain s D w,
      ← HsZero.norm_toL2_eq_norm_toL2Domain s D measurableSet_ball w]
  have htime : muI.real univ = 1 := by
    simp [muI, I, Measure.real_def, Real.volume_Ioo]
  refine ⟨?_, ?_⟩
  · simpa only [spacetime_restrict_eq_prod] using hprod.integrable_sq
  · rw [spacetime_restrict_eq_prod]
    change (∫ z, g z.2 ^ 2 ∂muI.prod muD) = ‖g‖ ^ 2
    rw [integral_fun_snd (μ := muI) (ν := muD) (fun x : Space d => g x ^ 2), htime, one_smul]
    exact hspatial

private theorem stationaryMean_moment
    {a : Type*} [MeasurableSpace a] (mu : Measure a)
    (g : a → ℝ) (hg : MemLp g 2 mu) :
    ENNReal.ofReal (∫ z, g z ^ 2 ∂mu) = eLpNorm g 2 mu ^ (2 : ℝ) := by
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) mu := by
    simpa only [ENNReal.ofReal_ofNat] using hg
  have h := (memLp_real_moment_integrable mu 2 (by norm_num) g hg').2
  simpa only [Real.rpow_two, sq_abs, ENNReal.ofReal_ofNat] using h

/-- A true source correction gives the original solution's unit mean-oscillation
bound, retaining its squared correction error for subsequent scale iteration. -/
theorem stationary_source_unit_mean_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ C kappa : ℝ, 0 < C ∧ 0 < kappa ∧ kappa ≤ (1 / 8 : ℝ) ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
      ∀ (u : Space d → ℝ),
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b)
          (ball (0 : Space d) 2) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z.2| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) < ∞ →
      let U : SpaceTime d → ℝ := fun z => u z.2
      let F : ℝ := (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
      let H : ℝ := M + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) U).toReal + F
      ∀ h : ℝ, 0 < h → h ≤ kappa →
        MemLp U 2 (volume.restrict (centeredCylinder s univ 0 (0 : Space d) h)) ∧
        (∫ z in centeredCylinder s univ 0 (0 : Space d) h,
          (U z - cylinderAverage s univ 0 (0 : Space d) h U) ^ 2) ≤
            C * (H ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma) + F ^ 2) := by
  obtain ⟨TAU, RHO, Cw, CH, hTAU, _hTAUle, hRHO, _hRHOle, hCw, hCH, hCompare⟩ :=
    stationary_source_unit_homogeneous_comparison_holder_exists
      hd hs0 hs1 hlower hupper gamma hgamma hgammaMax
  obtain ⟨Cdim, _hFormula, hCdim, hOsc⟩ :=
    holder_representative_actual_quadratic_mean_oscillation hd
  obtain ⟨kappa, hkappa, hkappa8, hGeometry⟩ :=
    stationaryMean_unit_geometry (d := d) s TAU RHO hs0 hTAU hRHO
  let A : ℝ := 2 * Cw ^ 2
  let B : ℝ := 2 * Cdim * CH ^ 2
  let C : ℝ := A + B
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (sq_nonneg Cw)
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hCdim) (sq_pos_of_pos hCH)
  have hC : 0 < C := add_pos_of_nonneg_of_pos hA hB
  refine ⟨C, kappa, hC, hkappa, hkappa8, ?_⟩
  intro K0 hK htrans f hf u hu M hM hheight htail U F H h hh hsmall
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) hF
  let Q := centeredCylinder s univ 0 (0 : Space d) h
  let mu : Measure (SpaceTime d) := volume.restrict Q
  let E : Set (SpaceTime d) := Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
    ball (0 : Space d) (RHO * (1 / 4 : ℝ))
  obtain ⟨hQE, hcenter, hQparent⟩ := hGeometry h hh hsmall
  have hQfinite : (volume : Measure (SpaceTime d)) Q ≠ ∞ :=
    centeredCylinder_volume_ne_top hd s 0 h (0 : Space d) hh univ
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hQfinite
  have huI := hu (-1) 0 (by norm_num)
  have hQcarrier : Q ⊆ Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)) :=
    hQparent.trans (Set.prod_mono (Subset.refl _) (subset_univ _))
  have hUm : AEStronglyMeasurable U mu :=
    huI.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hQcarrier)
  have hheightQ : ∀ᵐ z ∂mu, |U z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hQparent hheight
  have huLp : MemLp U 2 mu := by
    apply MemLp.of_bound hUm M
    filter_upwards [hheightQ] with z hz
    simpa only [Real.norm_eq_abs] using hz
  obtain ⟨w, _hwForm, hwBound, hwWeak, v, _hvCont, hvEq, hvHolder⟩ :=
    hCompare K0 hK htrans f hf u hu M hM hheight htail
  let W : SpaceTime d → ℝ := fun z => (Hs.toL2 s (w : Hs d s)) z.2
  let V : SpaceTime d → ℝ := fun z => U z - W z
  have hVm : AEStronglyMeasurable V mu :=
    hwWeak.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hQcarrier)
  have hPoint : ∀ z q : {z : SpaceTime d // z ∈ E},
      |v z - v q| ≤ (CH * H) *
        ((‖z.val.2 - q.val.2‖ / 1) ^ gamma +
          (|z.val.1 - q.val.1| / (1 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s))) := by
    simpa only [div_one, Real.one_rpow] using hvHolder
  obtain ⟨hvLp0, hvNorm0⟩ := hOsc s gamma 1 hs0 hgamma (by norm_num)
    0 (0 : Space d) h hh E (measurableSet_Ioc.prod measurableSet_ball)
    hQE hcenter V v (CH * H) hVm hvEq (mul_nonneg hCH.le hH) hPoint
  have hvLp : MemLp V 2 mu := by simpa only [ENNReal.ofReal_ofNat] using hvLp0
  have hvCenterLp : MemLp (fun z => V z - cylinderAverage s univ 0 (0 : Space d) h V) 2 mu :=
    hvLp.sub (memLp_const _)
  have hvMoment := stationaryMean_moment mu
    (fun z => V z - cylinderAverage s univ 0 (0 : Space d) h V) hvCenterLp
  have hvNorm : eLpNorm (fun z => V z - cylinderAverage s univ 0 (0 : Space d) h V) 2 mu ^
      (2 : ℝ) ≤ ENNReal.ofReal
        (Cdim * (CH * H) ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma)) := by
    simpa only [ENNReal.ofReal_ofNat, Real.one_rpow, mul_one] using hvNorm0
  have hvInt : (∫ z in Q, (V z - cylinderAverage s univ 0 (0 : Space d) h V) ^ 2) ≤
      Cdim * (CH * H) ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma) := by
    rw [← hvMoment] at hvNorm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvNorm
  have hwBig := stationaryMean_correction_integral s w
  have hwInt : (∫ z in Q, W z ^ 2) ≤ Cw ^ 2 * F ^ 2 := by
    calc
      _ ≤ ∫ z in Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2, W z ^ 2 :=
        setIntegral_mono_set hwBig.1
          (Filter.Eventually.of_forall fun z => sq_nonneg (W z))
          (Filter.Eventually.of_forall fun z hz => hQparent hz)
      _ = ‖Hs.toL2 s (w : Hs d s)‖ ^ 2 := hwBig.2
      _ ≤ (Cw * F) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCw.le hF)).2 hwBound
      _ = Cw ^ 2 * F ^ 2 := by ring
  have hComparison := integral_sq_mean_oscillation_le_comparison_error mu U V huLp hvLp
  have hError : (fun z => (U z - V z) ^ 2) = (fun z => W z ^ 2) := by
    funext z
    dsimp only [V]
    ring
  rw [hError] at hComparison
  change (∫ z in Q, (U z - cylinderAverage s univ 0 (0 : Space d) h U) ^ 2) ≤
    2 * (∫ z in Q, W z ^ 2) +
      2 * (∫ z in Q, (V z - cylinderAverage s univ 0 (0 : Space d) h V) ^ 2) at hComparison
  refine ⟨huLp, ?_⟩
  let X : ℝ := H ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hh.le _)
  have hvIntB : 2 * (∫ z in Q, (V z - cylinderAverage s univ 0 (0 : Space d) h V) ^ 2) ≤ B * X := by
    calc
      _ ≤ 2 * (Cdim * (CH * H) ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma)) :=
        mul_le_mul_of_nonneg_left hvInt (by norm_num)
      _ = B * X := by dsimp only [B, X]; ring
  calc
    _ ≤ 2 * (∫ z in Q, W z ^ 2) +
        2 * (∫ z in Q, (V z - cylinderAverage s univ 0 (0 : Space d) h V) ^ 2) := hComparison
    _ ≤ A * F ^ 2 + B * X := by
      exact add_le_add (by simpa only [A, mul_assoc] using
        (mul_le_mul_of_nonneg_left hwInt (by norm_num : (0 : ℝ) ≤ 2))) hvIntB
    _ ≤ C * F ^ 2 + C * X := add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (sq_nonneg F))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hX)
    _ = C * (H ^ 2 * h ^ ((d : ℝ) + 2 * s + 2 * gamma) + F ^ 2) := by
      dsimp only [X]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational


/-! Translated positive spatial dilation of a stationary public weak solution,
including the exact restricted source infinity norm. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem stationaryAffineSource_time_preimage
    (s R : ℝ) (hR : 0 < R) (a b : ℝ) :
    timeAffine 0 R s hR ⁻¹' Ioo (R ^ (2 * s) * a) (R ^ (2 * s) * b) = Ioo a b := by
  have hP : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  ext t
  simp only [mem_preimage, mem_Ioo, timeAffine_apply, zero_add]
  constructor
  · intro h
    exact ⟨lt_of_mul_lt_mul_left h.1 hP.le, lt_of_mul_lt_mul_left h.2 hP.le⟩
  · intro h
    exact ⟨mul_lt_mul_of_pos_left h.1 hP, mul_lt_mul_of_pos_left h.2 hP⟩

/-- Restricted-source norm transport uses a measurable representative only on
its given physical domain; the original source need not be globally measurable. -/
private theorem stationaryAffineSource_source_norm
    {d : ℕ} (s : ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D))
    (x0 : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let S := spatialAffine x0 R hR O
    MemLp (fun x => R ^ (2 * s) * f (S x)) ⊤ (volume.restrict (S ⁻¹' D)) ∧
    eLpNorm (fun x => R ^ (2 * s) * f (S x)) ⊤ (volume.restrict (S ⁻¹' D)) =
      ENNReal.ofReal (R ^ (2 * s)) * eLpNorm f ⊤ (volume.restrict D) := by
  intro S
  let fm : Space d → ℝ := hf.aemeasurable.mk f
  have hfm : Measurable fm := hf.aemeasurable.measurable_mk
  have hphysical : f =ᵐ[volume.restrict D] fm := hf.aemeasurable.ae_eq_mk
  have hpull : (fun x => f (S x)) =ᵐ[volume.restrict (S ⁻¹' D)]
      (fun x => fm (S x)) :=
    spatialAffine_ae_pull x0 R hR O D hphysical
  have hmNorm : eLpNorm (fun x => fm (S x)) ⊤ (volume.restrict (S ⁻¹' D)) =
      eLpNorm fm ⊤ (volume.restrict D) := by
    simpa only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero,
      ENNReal.rpow_zero, one_mul] using
      spatial_eLpNorm_affine ⊤ D hD fm hfm x0 R hR O
  have hNorm : eLpNorm (fun x => f (S x)) ⊤ (volume.restrict (S ⁻¹' D)) =
      eLpNorm f ⊤ (volume.restrict D) :=
    (eLpNorm_congr_ae hpull).trans (hmNorm.trans (eLpNorm_congr_ae hphysical.symm))
  have hscaled : eLpNorm (fun x => R ^ (2 * s) * f (S x)) ⊤
      (volume.restrict (S ⁻¹' D)) =
      ENNReal.ofReal (R ^ (2 * s)) * eLpNorm f ⊤ (volume.restrict D) := by
    change eLpNorm ((R ^ (2 * s)) • (fun x => f (S x))) ⊤
      (volume.restrict (S ⁻¹' D)) = _
    rw [eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hR (2 * s)).le, hNorm]
  refine ⟨?_, hscaled⟩
  apply (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2
  rw [hscaled]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

/-- Public stationary weak data and the exact source infinity norm under an
arbitrary translated positive dilation. No regularity of the raw profile is assumed. -/
theorem stationary_publicWeak_affine_source_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (_hs1 : s < 1) (_hlower : 0 < lower) (_hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (x0 : Space d) (R : ℝ) (hR : 0 < R)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict (ball x0 (2 * R))))
    (u : Space d → ℝ)
    (hu : ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) (ball x0 (2 * R))
        (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine x0 R hR O
    let KR0 : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
    let uR : Space d → ℝ := fun x => u (S x)
    let fR : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
    IsEllipticKernel s lower upper (fun _ : ℝ => KR0) ∧
    (∀ x y a : Space d, KR0 (x + a) (y + a) = KR0 x y) ∧
    MemLp fR ⊤ (volume.restrict (ball (0 : Space d) 2)) ∧
    eLpNorm fR ⊤ (volume.restrict (ball (0 : Space d) 2)) =
      ENNReal.ofReal (R ^ (2 * s)) * eLpNorm f ⊤ (volume.restrict (ball x0 (2 * R))) ∧
    ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => KR0) (Ioo a b) (ball (0 : Space d) 2)
        (fun z : SpaceTime d => uR z.2) (fun z : SpaceTime d => fR z.2) := by
  intro O S KR0 uR fR
  have hSzero : S (0 : Space d) = x0 := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hBpre : S ⁻¹' ball x0 (2 * R) = ball (0 : Space d) 2 := by
    have h := spatialAffine_preimage_ball x0 R hR O (0 : Space d) 2
    change S ⁻¹' ball (S (0 : Space d)) (R * 2) = ball (0 : Space d) 2 at h
    rw [hSzero, mul_comm R 2] at h
    exact h
  have hKernel : IsEllipticKernel s lower upper (fun _ : ℝ => KR0) :=
    IsEllipticKernel.rescale (K := fun _ : ℝ => K0) hK 0 x0 R hR O
  have hSadd (x a : Space d) : S (x + a) = S x + R • a := by
    change x0 + R • (x + a) = (x0 + R • x) + R • a
    rw [smul_add, add_assoc]
  have hKernelTrans : ∀ x y a : Space d, KR0 (x + a) (y + a) = KR0 x y := by
    intro x y a
    change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S (x + a)) (S (y + a)) = _
    rw [hSadd, hSadd, htrans]
  have hsource := stationaryAffineSource_source_norm s (ball x0 (2 * R))
    isOpen_ball.measurableSet f hf x0 R hR O
  change MemLp fR ⊤ (volume.restrict (S ⁻¹' ball x0 (2 * R))) ∧
    eLpNorm fR ⊤ (volume.restrict (S ⁻¹' ball x0 (2 * R))) = _ at hsource
  rw [hBpre] at hsource
  refine ⟨hKernel, hKernelTrans, hsource.1, hsource.2, ?_⟩
  intro a b hab
  have hP : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hphysical := hu (R ^ (2 * s) * a) (R ^ (2 * s) * b)
    (mul_lt_mul_of_pos_left hab hP)
  have hscaled := IsWeakSolution.rescale hd s hs0 (fun _ : ℝ => K0)
    (Ioo (R ^ (2 * s) * a) (R ^ (2 * s) * b)) (ball x0 (2 * R))
    (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)
    hphysical 0 x0 R 1 hR (by norm_num) O
  change IsWeakSolution s (fun _ : ℝ => KR0)
    (timeAffine 0 R s hR ⁻¹' Ioo (R ^ (2 * s) * a) (R ^ (2 * s) * b))
    (S ⁻¹' ball x0 (2 * R))
    (fun z : SpaceTime d => (1 : ℝ)⁻¹ * uR z.2)
    (fun z : SpaceTime d => (R ^ (2 * s) / 1) * f (S z.2)) at hscaled
  rw [stationaryAffineSource_time_preimage, hBpre] at hscaled
  simpa only [inv_one, one_mul, div_one] using hscaled

end MathLeanDirichletHeatKernelBounds.Internal.Variational

/-! Exact affine covariance of the genuine cylinder average and its quadratic
oscillation, using only restricted L² data for the original raw function. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private theorem aqo_cylinder_positive_finite
    {d : ℕ} (hd : 0 < d) (s t : ℝ) (x : Space d) (r : ℝ) (hr : 0 < r) :
    0 < (volume : Measure (SpaceTime d)) (centeredCylinder s univ t x r) ∧
    (volume : Measure (SpaceTime d)) (centeredCylinder s univ t x r) ≠ ∞ := by
  refine ⟨?_, centeredCylinder_volume_ne_top hd s t r x hr univ⟩
  rw [centeredCylinder_volume hd t x r s hr]
  exact ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    (ball_volume_pos_finite (0 : Space d) (R := 1) (by norm_num)).1.ne'

private theorem aqo_preimage
    {d : ℕ} (s t0 : ℝ) (x0 : Space d) (R h : ℝ) (hR : 0 < R) (hh : 0 < h)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spacetimeAffine t0 x0 R s hR O ⁻¹'
      centeredCylinder s univ t0 x0 (R * h) =
      centeredCylinder s univ 0 (0 : Space d) h := by
  let T := timeAffine t0 R s hR
  let S := spatialAffine x0 R hR O
  let P := spacetimeAffine t0 x0 R s hR O
  have hP : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hleft : T.symm (t0 - (R * h) ^ (2 * s)) = -(h ^ (2 * s)) := by
    change (timeAffine t0 R s hR).symm (t0 - (R * h) ^ (2 * s)) = _
    rw [timeAffine_symm_apply, Real.mul_rpow hR.le hh.le]
    calc
      (R ^ (2 * s))⁻¹ * (t0 - R ^ (2 * s) * h ^ (2 * s) - t0) =
          -((R ^ (2 * s))⁻¹ * R ^ (2 * s)) * h ^ (2 * s) := by ring
      _ = -(h ^ (2 * s)) := by rw [inv_mul_cancel₀ hP.ne']; ring
  have hright : T.symm t0 = 0 := by
    simp only [T, timeAffine_symm_apply, sub_self, mul_zero]
  have htime : T ⁻¹' backwardInterval s t0 (R * h) = backwardInterval s 0 h := by
    change T ⁻¹' Ioo (t0 - (R * h) ^ (2 * s)) t0 = Ioo (0 - h ^ (2 * s)) 0
    rw [timeAffine_preimage_Ioo, hleft, hright, zero_sub]
  have hSzero : S (0 : Space d) = x0 := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hspace : S ⁻¹' ball x0 (R * h) = ball (0 : Space d) h := by
    have hb := spatialAffine_preimage_ball x0 R hR O (0 : Space d) h
    change S ⁻¹' ball (S (0 : Space d)) (R * h) = ball (0 : Space d) h at hb
    rw [hSzero] at hb
    exact hb
  have hprod (I : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (I ×ˢ D) = (T ⁻¹' I) ×ˢ (S ⁻¹' D) := by
    ext z
    rfl
  change P ⁻¹' centeredCylinder s univ t0 x0 (R * h) =
    centeredCylinder s univ 0 (0 : Space d) h
  simp only [centeredCylinder, univ_inter]
  rw [hprod, htime, hspace]

private theorem aqo_average_cancel (J V A : ℝ) (hJ : J ≠ 0) :
    (J * V)⁻¹ * (J * A) = V⁻¹ * A := by
  rw [mul_inv_rev]
  calc
    V⁻¹ * J⁻¹ * (J * A) = V⁻¹ * (J⁻¹ * J) * A := by ring
    _ = V⁻¹ * A := by rw [inv_mul_cancel₀ hJ, mul_one]

/-- A positive translated parabolic dilation preserves the actual integral
average and transforms the quadratic oscillation by the inverse Jacobian.
The only function-carrier input is local L² on the physical cylinder. -/
theorem cylinder_quadratic_oscillation_affine
    {d : ℕ} (hd : 0 < d) (s : ℝ) (_hs : 0 < s)
    (t0 : ℝ) (x0 : Space d) (R : ℝ) (hR : 0 < R) (h : ℝ) (hh : 0 < h)
    (U : SpaceTime d → ℝ)
    (hU : MemLp U 2 (volume.restrict (centeredCylinder s univ t0 x0 (R * h)))) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine t0 x0 R s hR O
    let Qunit := centeredCylinder s univ 0 (0 : Space d) h
    let Qphys := centeredCylinder s univ t0 x0 (R * h)
    P ⁻¹' Qphys = Qunit ∧
    MemLp (fun z => U (P z)) 2 (volume.restrict Qunit) ∧
    cylinderAverage s univ 0 (0 : Space d) h (fun z => U (P z)) =
      cylinderAverage s univ t0 x0 (R * h) U ∧
    (∫ z in Qunit,
      (U (P z) - cylinderAverage s univ 0 (0 : Space d) h (fun q => U (P q))) ^ 2) =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ z in Qphys, (U z - cylinderAverage s univ t0 x0 (R * h) U) ^ 2 := by
  intro O P Qunit Qphys
  let J : ℝ := (R ^ ((d : ℝ) + 2 * s))⁻¹
  have hJ : 0 < J := inv_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hpre : P ⁻¹' Qphys = Qunit := aqo_preimage s t0 x0 R h hR hh O
  have hunitVolume := aqo_cylinder_positive_finite hd s 0 (0 : Space d) h hh
  have hphysVolume := aqo_cylinder_positive_finite hd s t0 x0 (R * h) (mul_pos hR hh)
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Qunit) :=
    isFiniteMeasure_restrict.mpr hunitVolume.2
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Qphys) :=
    isFiniteMeasure_restrict.mpr hphysVolume.2
  have hQmeas : MeasurableSet Qphys :=
    measurableSet_centeredCylinder s MeasurableSet.univ t0 x0 (R * h)
  have hmap : Measure.map P ((volume : Measure (SpaceTime d)).restrict Qunit) =
      ENNReal.ofReal J • (volume : Measure (SpaceTime d)).restrict Qphys := by
    rw [← hpre]
    exact spacetimeAffine_map_restrict t0 x0 R s hR O Qphys hQmeas
  have hUmap : MemLp U 2 (Measure.map P (volume.restrict Qunit)) := by
    rw [hmap]
    exact hU.smul_measure ENNReal.ofReal_ne_top
  have hUunit : MemLp (fun z => U (P z)) 2 (volume.restrict Qunit) :=
    hUmap.comp_of_map P.continuous.measurable.aemeasurable
  have hUone : Integrable U (volume.restrict Qphys) := hU.integrable (by norm_num)
  have hUnitOne : Integrable (fun z => U (P z)) (volume.restrict Qunit) :=
    hUunit.integrable (by norm_num)
  have hconstant := spacetimeAffine_integral_restrict_of_integrable t0 x0 R s 1 hR O
    Qphys hQmeas (fun _ => (1 : ℝ)) (integrable_const 1)
  have hvol : (volume : Measure (SpaceTime d)).real Qunit =
      J * (volume : Measure (SpaceTime d)).real Qphys := by
    have hv := hconstant.2
    rw [hpre] at hv
    simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using hv
  have hraw := spacetimeAffine_integral_restrict_of_integrable t0 x0 R s 1 hR O
    Qphys hQmeas U hUone
  have hIntegral : (∫ z in Qunit, U (P z)) = J * ∫ z in Qphys, U z := by
    have hi := hraw.2
    rw [hpre] at hi
    simpa only [one_mul] using hi
  have hAverage : cylinderAverage s univ 0 (0 : Space d) h (fun z => U (P z)) =
      cylinderAverage s univ t0 x0 (R * h) U := by
    change (⨍ z in Qunit, U (P z)) = (⨍ z in Qphys, U z)
    simp only [setAverage_eq, smul_eq_mul]
    rw [hvol, hIntegral]
    exact aqo_average_cancel J _ _ hJ.ne'
  let m : ℝ := cylinderAverage s univ t0 x0 (R * h) U
  have hcenter : MemLp (fun z => U z - m) 2 (volume.restrict Qphys) :=
    hU.sub (memLp_const m)
  have hsq : Integrable (fun z => (U z - m) ^ 2) (volume.restrict Qphys) :=
    hcenter.integrable_sq
  have hquadratic := spacetimeAffine_integral_restrict_of_integrable t0 x0 R s 1 hR O
    Qphys hQmeas (fun z => (U z - m) ^ 2) hsq
  refine ⟨hpre, hUunit, hAverage, ?_⟩
  rw [hAverage]
  have hq := hquadratic.2
  rw [hpre] at hq
  simpa only [one_mul] using hq

end MathLeanDirichletHeatKernelBounds.Internal

/-! AE height and exact infinity-time tail transport for raw time-strip data.
Only a restricted AE strongly measurable carrier is required. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

private theorem ahtn_tail_norm_congr_strip
    {d : ℕ} (s r : ℝ) (x : Space d) (I : Set ℝ)
    {u v : SpaceTime d → ℝ}
    (huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)] v) :
    tailTimeNorm ⊤ I s r x u = tailTimeNorm ⊤ I s r x v := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_slices_of_ae_spacetime_restrict huv] with t ht
  change (fun y : Space d => u (t, y)) =ᵐ[
    (volume : Measure (Space d)).restrict univ] (fun y => v (t, y)) at ht
  exact tail_congr_ae s r x (u := u) (v := v) t
    (by simpa only [Measure.restrict_univ] using ht)

/-- Affine pullback preserves AE height bounds and the exact infinity-time
norm of the physical tail. The raw function need only have the actual public
weak time-strip measurability carrier, not a global measurable representative. -/
theorem spacetime_affine_height_and_tail_norm
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (I : Set ℝ) (hI : MeasurableSet I) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)))
    (t0 : ℝ) (x0 : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let T := timeAffine t0 R s hR
    let S := spatialAffine x0 R hR O
    let P := spacetimeAffine t0 x0 R s hR O
    (∀ (D : Set (Space d)) (M : ℝ),
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M) →
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        ((T ⁻¹' I) ×ˢ (S ⁻¹' D)), |u (P z)| ≤ M) ∧
    (∀ (x : Space d) (r : ℝ), 0 < r →
      tailTimeNorm ⊤ (T ⁻¹' I) s r x (fun z => u (P z)) =
        tailTimeNorm ⊤ I s (R * r) (S x) u) := by
  intro T S P
  have hpre (J : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (J ×ˢ D) = (T ⁻¹' J) ×ˢ (S ⁻¹' D) := by
    ext z
    rfl
  constructor
  · intro D M hheight
    rw [← hpre I D]
    exact spacetimeAffine_ae_pull t0 x0 R s hR O (I ×ˢ D) hheight
  · let v : SpaceTime d → ℝ := hu.mk u
    have hv : Measurable v := hu.measurable_mk
    have huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)] v :=
      hu.ae_eq_mk
    have hstrip : P ⁻¹' (I ×ˢ (univ : Set (Space d))) =
        (T ⁻¹' I) ×ˢ univ := by
      rw [hpre, preimage_univ]
    have hscaled : (fun z => u (P z)) =ᵐ[
        (volume : Measure (SpaceTime d)).restrict ((T ⁻¹' I) ×ˢ univ)]
        (fun z => v (P z)) := by
      rw [← hstrip]
      exact spacetimeAffine_ae_pull t0 x0 R s hR O (I ×ˢ univ) huv
    intro x r hr
    have hmodel : tailTimeNorm ⊤ (T ⁻¹' I) s r x (fun z => v (P z)) =
        tailTimeNorm ⊤ I s (R * r) (S x) v := by
      unfold tailTimeNorm
      change eLpNorm (fun t => tail s r x
        (fun z => v (timeAffine t0 R s hR z.1, spatialAffine x0 R hR O z.2)) t) ⊤
        ((volume : Measure ℝ).restrict (timeAffine t0 R s hR ⁻¹' I)) =
        eLpNorm (fun t => tail s (R * r) (spatialAffine x0 R hR O x) v t) ⊤
          ((volume : Measure ℝ).restrict I)
      have hm := tail_time_eLpNorm_spatialAffine hd s hs ⊤ I hI v hv
        t0 x0 R hR O x r hr
      simpa only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero,
        mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using hm
    calc
      tailTimeNorm ⊤ (T ⁻¹' I) s r x (fun z => u (P z)) =
          tailTimeNorm ⊤ (T ⁻¹' I) s r x (fun z => v (P z)) :=
        ahtn_tail_norm_congr_strip s r x (T ⁻¹' I) hscaled
      _ = tailTimeNorm ⊤ I s (R * r) (S x) v := hmodel
      _ = tailTimeNorm ⊤ I s (R * r) (S x) u :=
        (ahtn_tail_norm_congr_strip s (R * r) (S x) I huv).symm

end MathLeanDirichletHeatKernelBounds.Internal

/-! Physical mean oscillation from the actual stationary source correction,
retaining its scale-dependent error for a later Campanato bootstrap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem physicalStationaryMean_radius_power
    (D γ R h : ℝ) (hR : 0 < R) (hh : 0 < h) :
    R ^ D * (h / R) ^ (D + 2 * γ) = R ^ (-2 * γ) * h ^ (D + 2 * γ) := by
  rw [Real.div_rpow hh.le hR.le]
  calc
    R ^ D * (h ^ (D + 2 * γ) / R ^ (D + 2 * γ)) =
        (R ^ D / R ^ (D + 2 * γ)) * h ^ (D + 2 * γ) := by ring
    _ = R ^ (D - (D + 2 * γ)) * h ^ (D + 2 * γ) := by
      rw [← Real.rpow_sub hR]
    _ = R ^ (-2 * γ) * h ^ (D + 2 * γ) := by congr 2; ring

private theorem physicalStationaryMean_source_power
    (D s R F : ℝ) (hR : 0 < R) :
    R ^ D * (R ^ (2 * s) * F) ^ 2 = F ^ 2 * R ^ (D + 4 * s) := by
  have htwo : (R ^ (2 * s)) ^ 2 = R ^ (4 * s) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [mul_pow, htwo, Real.rpow_add hR]
  ring

private theorem physicalStationaryMean_scale_estimate
    (D s γ R h C H F Eunit Ephys : ℝ) (hR : 0 < R) (hh : 0 < h)
    (hcov : Eunit = (R ^ D)⁻¹ * Ephys)
    (hunit : Eunit ≤ C * (H ^ 2 * (h / R) ^ (D + 2 * γ) + (R ^ (2 * s) * F) ^ 2)) :
    Ephys ≤ C * (H ^ 2 * R ^ (-2 * γ) * h ^ (D + 2 * γ) +
      F ^ 2 * R ^ (D + 4 * s)) := by
  have hp : 0 < R ^ D := Real.rpow_pos_of_pos hR D
  have heq : Ephys = R ^ D * Eunit := by
    rw [hcov]
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  calc
    Ephys = R ^ D * Eunit := heq
    _ ≤ R ^ D * (C * (H ^ 2 * (h / R) ^ (D + 2 * γ) + (R ^ (2 * s) * F) ^ 2)) :=
      mul_le_mul_of_nonneg_left hunit hp.le
    _ = C * (H ^ 2 * (R ^ D * (h / R) ^ (D + 2 * γ)) +
        R ^ D * (R ^ (2 * s) * F) ^ 2) := by ring
    _ = C * (H ^ 2 * R ^ (-2 * γ) * h ^ (D + 2 * γ) +
        F ^ 2 * R ^ (D + 4 * s)) := by
      rw [physicalStationaryMean_radius_power D γ R h hR hh,
        physicalStationaryMean_source_power D s R F hR]
      ring

/-- The actual original stationary solution has physical quadratic mean
oscillation with its genuine source-correction error retained. All structural
constants precede the kernel, center, scale and solution data. -/
theorem stationary_source_physical_mean_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (γ : ℝ) (hγ : 0 < γ) (hγMax : γ < min (2 * s) 1) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ (1 / 8 : ℝ) ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (x0 : Space d) (R : ℝ), 0 < R →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict (ball x0 (2 * R))) →
      ∀ (u : Space d → ℝ),
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b)
          (ball x0 (2 * R)) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)) →
      ∀ (t0 M : ℝ), 0 ≤ M →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (backwardInterval s t0 R ×ˢ ball x0 (2 * R)), |u z.2| ≤ M) →
        tailTimeNorm ⊤ (backwardInterval s t0 R) s R x0
          (fun z : SpaceTime d => u z.2) < ∞ →
      let U : SpaceTime d → ℝ := fun z => u z.2
      let F := (eLpNorm f ⊤ (volume.restrict (ball x0 (2 * R)))).toReal
      let H := M + (tailTimeNorm ⊤ (backwardInterval s t0 R) s R x0 U).toReal + R ^ (2 * s) * F
      ∀ h : ℝ, 0 < h → h ≤ κ * R →
        MemLp U 2 (volume.restrict (centeredCylinder s univ t0 x0 h)) ∧
        (∫ z in centeredCylinder s univ t0 x0 h,
          (U z - cylinderAverage s univ t0 x0 h U) ^ 2) ≤
          C * (H ^ 2 * R ^ (-2 * γ) * h ^ ((d : ℝ) + 2 * s + 2 * γ) +
            F ^ 2 * R ^ ((d : ℝ) + 2 * s + 4 * s)) := by
  obtain ⟨C, κ, hC, hκ, hκ8, hunit⟩ :=
    stationary_source_unit_mean_oscillation_exists hd hs0 hs1 hlower hupper γ hγ hγMax
  refine ⟨C, κ, hC, hκ, hκ8, ?_⟩
  intro K0 hK htrans x0 R hR f hf u hu t0 M hM hheight htail U F H h hh hsmall
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine x0 R hR O
  let T := timeAffine t0 R s hR
  let P := spacetimeAffine t0 x0 R s hR O
  let I := backwardInterval s t0 R
  let KR : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
  let uR : Space d → ℝ := fun x => u (S x)
  let fR : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
  let UR : SpaceTime d → ℝ := fun z => uR z.2
  have hSzero : S (0 : Space d) = x0 := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hTpre : T ⁻¹' I = Ioo (-1 : ℝ) 0 :=
    timeAffine_preimage_backwardInterval t0 R s hR
  have hSpre : S ⁻¹' ball x0 (2 * R) = ball (0 : Space d) 2 := by
    have hb := spatialAffine_preimage_ball x0 R hR O (0 : Space d) 2
    change S ⁻¹' ball (S (0 : Space d)) (R * 2) = ball (0 : Space d) 2 at hb
    rw [hSzero, mul_comm R 2] at hb
    exact hb
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hweakI := hu (t0 - R ^ (2 * s)) t0 (by linarith)
  have hUm : AEStronglyMeasurable U
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) := hweakI.2.2.2.1
  have htransport := spacetime_affine_height_and_tail_norm hd s hs0 I
    measurableSet_Ioo U hUm t0 x0 R hR O
  have hheightPull := htransport.1 (ball x0 (2 * R)) M hheight
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
    ((T ⁻¹' I) ×ˢ (S ⁻¹' ball x0 (2 * R))), |UR z| ≤ M at hheightPull
  rw [hTpre, hSpre] at hheightPull
  have htailPull := htransport.2 (0 : Space d) 1 zero_lt_one
  change tailTimeNorm ⊤ (T ⁻¹' I) s 1 (0 : Space d) UR =
    tailTimeNorm ⊤ I s (R * 1) (S (0 : Space d)) U at htailPull
  rw [hTpre, mul_one, hSzero] at htailPull
  have htailUnit : tailTimeNorm ⊤ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) UR < ∞ := by
    rw [htailPull]
    exact htail
  have hdata := stationary_publicWeak_affine_source_data hd hs0 hs1 hlower hupper
    K0 hK htrans x0 R hR f hf u hu
  dsimp only at hdata
  rcases hdata with ⟨hKR, htransR, hfR, hnormR, huR⟩
  have hFR : (eLpNorm fR ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal =
      R ^ (2 * s) * F := by
    change (eLpNorm (fun x => R ^ (2 * s) * f (S x)) ⊤
      (volume.restrict (ball (0 : Space d) 2))).toReal = _
    rw [hnormR, ENNReal.toReal_mul, ENNReal.toReal_ofReal hRpow.le]
  let η : ℝ := h / R
  have hη : 0 < η := div_pos hh hR
  have hηκ : η ≤ κ := (div_le_iff₀ hR).2 hsmall
  have hunitEstimate := hunit KR hKR htransR fR hfR uR huR M hM hheightPull htailUnit η hη hηκ
  dsimp only at hunitEstimate
  have hscaledEstimate :
      (∫ z in centeredCylinder s univ 0 (0 : Space d) η,
        (UR z - cylinderAverage s univ 0 (0 : Space d) η UR) ^ 2) ≤
        C * (H ^ 2 * η ^ ((d : ℝ) + 2 * s + 2 * γ) + (R ^ (2 * s) * F) ^ 2) := by
    simpa only [UR, hFR, htailPull, H, I] using hunitEstimate.2
  have hκ1 : κ ≤ 1 := hκ8.trans (by norm_num)
  have hκR : κ * R ≤ R := by
    calc
      κ * R ≤ 1 * R := mul_le_mul_of_nonneg_right hκ1 hR.le
      _ = R := one_mul R
  have hhR : h ≤ R := hsmall.trans hκR
  have hQparent : centeredCylinder s univ t0 x0 h ⊆
      I ×ˢ ball x0 (2 * R) := by
    intro z hz
    have hzR := centeredCylinder_mono hs0 hh hhR hz
    exact ⟨hzR.1, ball_subset_ball (by linarith) hzR.2.2⟩
  have hQstrip : centeredCylinder s univ t0 x0 h ⊆ I ×ˢ (univ : Set (Space d)) :=
    hQparent.trans (Set.prod_mono (Subset.refl _) (subset_univ _))
  have hQfinite := centeredCylinder_volume_ne_top hd s t0 h x0 hh univ
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict
      (centeredCylinder s univ t0 x0 h)) := isFiniteMeasure_restrict.mpr hQfinite
  have hULp : MemLp U 2 (volume.restrict (centeredCylinder s univ t0 x0 h)) := by
    apply MemLp.of_bound (hUm.mono_measure (Measure.restrict_mono_set _ hQstrip)) M
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQparent hheight] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hRh : R * η = h := by
    dsimp [η]
    calc
      R * (h / R) = h * (R * R⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = h := by rw [mul_inv_cancel₀ hR.ne', mul_one]
  have hULpRh : MemLp U 2 (volume.restrict (centeredCylinder s univ t0 x0 (R * η))) := by
    rw [hRh]
    exact hULp
  have hcov := cylinder_quadratic_oscillation_affine hd s hs0 t0 x0 R hR η hη U hULpRh
  dsimp only at hcov
  have hcovEq :
      (∫ z in centeredCylinder s univ 0 (0 : Space d) η,
        (UR z - cylinderAverage s univ 0 (0 : Space d) η UR) ^ 2) =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ z in centeredCylinder s univ t0 x0 h,
          (U z - cylinderAverage s univ t0 x0 h U) ^ 2 := by
    have hc := hcov.2.2.2
    change (∫ z in centeredCylinder s univ 0 (0 : Space d) η,
        (UR z - cylinderAverage s univ 0 (0 : Space d) η UR) ^ 2) =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ z in centeredCylinder s univ t0 x0 (R * η),
          (U z - cylinderAverage s univ t0 x0 (R * η) U) ^ 2 at hc
    simpa only [hRh] using hc
  refine ⟨hULp, ?_⟩
  exact physicalStationaryMean_scale_estimate ((d : ℝ) + 2 * s) s γ R h C H F _ _
    hR hh hcovEq hscaledEstimate

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
