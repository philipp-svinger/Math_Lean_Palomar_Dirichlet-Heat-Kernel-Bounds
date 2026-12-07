/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarProductRule
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConstantPhysicalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual energy and trace data for an affine-in-time stationary barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- Adding an affine time function to a multiple of a stationary barrier
gives full interaction data and the literal continuous L² trace. -/
theorem affine_stationary_barrier_path_data_of_real_slope
    {d : ℕ} (hd : 0 < d) {s a b m ρ : ℝ} (hs : 0 < s) (_hab : a < b)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) (W : Space d → ℝ)
    (hW : Measurable W) (hWLocal : MemLocalEnergy s D univ W)
    (hWTail : weightedTailNorm s W < ∞) :
    let v : SpaceTime d → ℝ := fun z => m * W z.2 + ρ * (b - z.1)
    AEStronglyMeasurable v (volume.restrict (Ioo a b ×ˢ univ)) ∧
      MemLp v 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => v (t, x))) < ∞ ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => v (t, x))) < ∞ ∧
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict D), Continuous h ∧
        ∀ t, (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x)) := by
  let I := Ioo a b
  let q : ℝ → ℝ := fun t => ρ * (b - t)
  let v : SpaceTime d → ℝ := fun z => m * W z.2 + q z.1
  let P : ℝ := |ρ| * (b - a)
  have hq (t : ℝ) (ht : t ∈ I) : |q t| ≤ P := by
    rw [show q t = ρ * (b - t) from rfl, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le b) (abs_nonneg _)
  have hqCont : Continuous q := continuous_const.mul (continuous_const.sub continuous_id)
  have hvMeas : Measurable v :=
    (measurable_const.mul (hW.comp measurable_snd)).add (hqCont.measurable.comp measurable_fst)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hqL2 : MemLp q 2 (volume.restrict I) := by
    apply MemLp.of_bound hqCont.aestronglyMeasurable P
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t ht
    rw [Real.norm_eq_abs]
    exact hq t ht
  have hvL2 : MemLp v 2 (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact ((hWLocal.2.1.comp_snd (volume.restrict I)).const_mul m).add
      (hqL2.comp_fst (volume.restrict D))
  have hEv (t : ℝ) : fractionalEnergy s D univ (fun x => v (t, x)) =
      ENNReal.ofReal (m ^ 2) * fractionalEnergy s D univ W := by
    change fractionalEnergy s D univ (fun x => m * W x + q t) = _
    simp_rw [← sub_neg_eq_add, fractionalEnergy_sub_const_eq, fractionalEnergy_smul]
  have hvEnergy : (∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x))) < ∞ := by
    simp_rw [hEv]
    exact lintegral_const_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWLocal.2.2.ne)
  let one : Space d → ℝ := fun _ => 1
  have hOneTail : weightedTailNorm s one < ∞ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs le_rfl
      (by positivity) zero_le_one aemeasurable_const
    exact Eventually.of_forall fun _ => by simp only [abs_one, Real.rpow_zero, one_mul, le_rfl]
  have htBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => v (t, x)) ≤
        ENNReal.ofReal |m| * weightedTailNorm s W + ENNReal.ofReal P * weightedTailNorm s one := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t ht
    change weightedTailNorm s (fun x => m * W x + q t) ≤ _
    have hFirst : Measurable (fun x => m * W x) := measurable_const.mul hW
    refine (weightedTailNorm_add_le s (w := fun _ => q t) hFirst).trans ?_
    have hTerm : (fun _ : Space d => q t) = (fun x => q t * one x) := by
      funext x
      exact (mul_one (q t)).symm
    rw [hTerm, weightedTailNorm_smul, weightedTailNorm_smul]
    gcongr
    exact hq t ht
  have hvTail : (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) < ∞ := by
    exact (lintegral_mono_ae htBound).trans_lt (lintegral_const_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWTail,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOneTail⟩).ne)
  let W₂ : Lp ℝ 2 (volume.restrict D) := hWLocal.2.1.toLp W
  let one₂ := boundedDomainConstantL2 D hbD 1
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => m • W₂ + q t • one₂
  have hh : Continuous h := continuous_const.add (hqCont.smul continuous_const)
  refine ⟨hvMeas.aestronglyMeasurable, hvL2, hvEnergy, hvTail, h, hh, ?_⟩
  intro t
  filter_upwards [Lp.coeFn_add (m • W₂) (q t • one₂), Lp.coeFn_smul m W₂,
    Lp.coeFn_smul (q t) one₂, hWLocal.2.1.coeFn_toLp, boundedDomainConstantL2_ae D hbD 1]
    with x hAdd hM hQ hW₂ hOne₂
  change (m • W₂ + q t • one₂ : Lp ℝ 2 (volume.restrict D)) x = m * W x + q t
  rw [hAdd]
  change (m • W₂ : Lp ℝ 2 (volume.restrict D)) x + (q t • one₂ : Lp ℝ 2 (volume.restrict D)) x = _
  rw [show (m • W₂ : Lp ℝ 2 (volume.restrict D)) x = m * W₂ x from hM,
    show (q t • one₂ : Lp ℝ 2 (volume.restrict D)) x = q t * one₂ x from hQ,
    show W₂ x = W x from hW₂, show one₂ x = 1 from hOne₂, mul_one]

/-- The decreasing affine path data in the boundary comparison. -/
theorem affine_stationary_barrier_path_data
    {d : ℕ} (hd : 0 < d) {s a b m ρ : ℝ} (hs : 0 < s) (hab : a < b) (_hρ : 0 ≤ ρ)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) (W : Space d → ℝ)
    (hW : Measurable W) (hWLocal : MemLocalEnergy s D univ W)
    (hWTail : weightedTailNorm s W < ∞) :
    let v : SpaceTime d → ℝ := fun z => m * W z.2 + ρ * (b - z.1)
    AEStronglyMeasurable v (volume.restrict (Ioo a b ×ˢ univ)) ∧
      MemLp v 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => v (t, x))) < ∞ ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => v (t, x))) < ∞ ∧
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict D), Continuous h ∧
        ∀ t, (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x)) :=
  affine_stationary_barrier_path_data_of_real_slope hd hs hab D hbD W hW hWLocal hWTail

/-- The affine correction has exactly the constant forcing loss rho.
The remaining form is the stationary supersolution form times m. -/
theorem affine_stationary_barrier_tensor_lower_bound
    {d : ℕ} {s a b m ρ c : ℝ} (hab : a < b) (hm : 0 ≤ m)
    (D : Set (Space d)) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (W : Space d → ℝ) (hWL2 : MemLp W 2 (volume.restrict D))
    (p : HsZero d s D)
    (hpForm : c * (∫ x in D, energyTestRep p x) ≤
      energyForm (fun _ : ℝ => K₀) 0 W (energyTestRep p))
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) (hη₀ : ∀ t, 0 ≤ η t) :
    let v : SpaceTime d → ℝ := fun z => m * W z.2 + ρ * (b - z.1)
    (∫ t in Ioo a b, η t * ((m * c - ρ) * ∫ x in D, energyTestRep p x)) ≤
      -(∫ t in Ioo a b, deriv η t * ∫ x in D, v (t, x) * energyTestRep p x) +
        ∫ t in Ioo a b, η t * energyForm (fun _ : ℝ => K₀) t
          (fun x => v (t, x)) (energyTestRep p) := by
  let v : SpaceTime d → ℝ := fun z => m * W z.2 + ρ * (b - z.1)
  let q := energyTestRep p
  let μ := ∫ x in D, q x
  let Q := ∫ x in D, W x * q x
  let E := energyForm (fun _ : ℝ => K₀) 0 W q
  have hQ : IntegrableOn (fun x => W x * q x) D volume :=
    (domainL2_energyTest_pairing hD (hWL2.toLp W) W hWL2.coeFn_toLp p).1
  have hμ : IntegrableOn q D volume := by
    have h := (domainL2_energyTest_pairing hD (boundedDomainConstantL2 D hbD 1)
      (fun _ => 1) (boundedDomainConstantL2_ae D hbD 1) p).1
    simpa only [q, one_mul] using h
  let F : ℝ → ℝ := fun t => m * Q + (ρ * (b - t)) * μ
  have hSpace (t : ℝ) : (∫ x in D, v (t, x) * q x) = F t := by
    calc
      _ = ∫ x in D, m * (W x * q x) + (ρ * (b - t)) * q x := by
        apply setIntegral_congr_fun hD
        intro x _
        dsimp only [v]
        ring
      _ = _ := by
        rw [integral_add (hQ.const_mul m) (hμ.const_mul _), integral_const_mul,
          integral_const_mul]
  have hDeriv (t : ℝ) : HasDerivAt F (-ρ * μ) t := by
    have htime := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul ρ
    convert (hasDerivAt_const t (m * Q)).add (htime.mul_const μ) using 1
    · rfl
    · ring
  have hTime := finite_interval_scalar_product_rule hab F (fun _ => -ρ * μ) η
    (fun t _ => hDeriv t) continuousOn_const hη hc hηI
  have hForm (t : ℝ) :
      energyForm (fun _ : ℝ => K₀) t (fun x => v (t, x)) q = m * E := by
    have hPair (x y : Space d) :
        (v (t, x) - v (t, y)) * (q x - q y) * (K₀ x y).toReal =
          m * ((W x - W y) * (q x - q y) * (K₀ x y).toReal) := by
      dsimp only [v]
      ring
    change energyForm (fun _ : ℝ => K₀) t (fun x => v (t, x)) q =
      m * energyForm (fun _ : ℝ => K₀) 0 W q
    unfold energyForm
    simp_rw [hPair, integral_const_mul]
    ring
  change (∫ t in Ioo a b, η t * ((m * c - ρ) * μ)) ≤
    -(∫ t in Ioo a b, deriv η t * ∫ x in D, v (t, x) * q x) +
      ∫ t in Ioo a b, η t * energyForm (fun _ : ℝ => K₀) t (fun x => v (t, x)) q
  simp_rw [hSpace, hForm]
  rw [hTime, integral_mul_const, integral_mul_const, integral_mul_const]
  have hTimeNonneg : 0 ≤ ∫ t in Ioo a b, η t := integral_nonneg hη₀
  have hFormBound : m * (c * μ) ≤ m * E := mul_le_mul_of_nonneg_left hpForm hm
  have h := mul_le_mul_of_nonneg_left hFormBound hTimeNonneg
  nlinarith only [h]


end MathLeanDirichletHeatKernelBounds.Internal.Variational
