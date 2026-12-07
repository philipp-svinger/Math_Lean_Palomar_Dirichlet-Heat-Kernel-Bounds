/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Smooth, locally uniformly convergent mollifications of continuous profiles
with subcritical polynomial growth and a common weighted-tail bound. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MathLeanDirichletHeatKernelBounds.Internal
open ContinuousLinearMap Filter MeasureTheory Metric
open scoped ContDiff Convolution ENNReal Topology

variable {d : ℕ}

/-- The positive radii used to approximate a continuous spatial profile. -/
def hsMollifyRadius (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem hsMollifyRadius_pos (n : ℕ) : 0 < hsMollifyRadius n := by
  unfold hsMollifyRadius
  positivity

theorem hsMollifyRadius_le_one (n : ℕ) : hsMollifyRadius n ≤ 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold hsMollifyRadius
  exact (div_le_iff₀ hden).2 (by simpa only [one_mul] using hle)

/-- The normalized compact-bump mollifications at radii `1 / (n + 1)`. -/
def hsMollifySeq (u : Space d → ℝ) (n : ℕ) : Space d → ℝ :=
  hsMollify (hsMollifyRadius n) (hsMollifyRadius_pos n) u

theorem tendsto_hsMollifyRadius : Tendsto hsMollifyRadius atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact Filter.Tendsto.const_div_atTop hden 1

/-- A continuous profile is locally integrable and its compact-bump
mollification is smooth at every positive radius. -/
theorem contDiff_hsMollify_of_continuous {u : Space d → ℝ} (hu : Continuous u)
    (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (hsMollify ε hε u) :=
  (hsMollifierKernel_compact ε hε).contDiff_convolution_left
    (lsmul ℝ ℝ) (hsMollifierKernel_smooth ε hε) hu.locallyIntegrable

theorem contDiff_hsMollifySeq {u : Space d → ℝ} (hu : Continuous u) (n : ℕ) :
    ContDiff ℝ ∞ (hsMollifySeq u n) :=
  contDiff_hsMollify_of_continuous hu _ (hsMollifyRadius_pos n)

/-- Approximation by the shrinking normalized bumps is locally uniform. -/
theorem tendstoLocallyUniformly_hsMollifySeq {u : Space d → ℝ} (hu : Continuous u) :
    TendstoLocallyUniformly (hsMollifySeq u) u atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  let φ (n : ℕ) : ContDiffBump (0 : Space d) :=
    hsMollifier (hsMollifyRadius n) (hsMollifyRadius_pos n)
  have hφ : Tendsto (fun n : ℕ × Space d => (φ n.1).rOut) (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    tendsto_hsMollifyRadius.comp tendsto_fst
  have hu' : Tendsto (fun p : ℕ × Space d => u p.2) (atTop ×ˢ 𝓝 x) (𝓝 (u x)) :=
    (hu.tendsto x).comp tendsto_snd
  have hconv : Tendsto (fun p : ℕ × Space d => hsMollifySeq u p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (u x)) := by
    simpa only [φ, hsMollifySeq, hsMollify, hsMollifierKernel] using
      (ContDiffBump.convolution_tendsto_right
        (μ := (volume : Measure (Space d))) (φ := fun p : ℕ × Space d => φ p.1)
        (g := fun _ => u) (k := Prod.snd)
        hφ (Eventually.of_forall fun _ => hu.aestronglyMeasurable)
        ((hu.tendsto x).comp tendsto_snd) tendsto_snd)
  exact (hu'.prodMk_nhds hconv).mono_right (nhds_le_uniformity (u x))

private theorem growth_coefficient_nonneg {u : Space d → ℝ} {A β : ℝ}
    (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β) : 0 ≤ A := by
  simpa only [norm_zero, add_zero, Real.one_rpow, mul_one] using
    (abs_nonneg (u 0)).trans (hgrowth 0)

/-- A radius of at most one costs at most a factor `2 ^ β` in the
polynomial growth coefficient. -/
theorem abs_hsMollify_le_of_polynomial_growth {u : Space d → ℝ} (hu : Continuous u)
    {A β : ℝ} (hβ : 0 ≤ β) (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Space d) :
    |hsMollify ε hε u x| ≤ (A * (2 : ℝ) ^ β) * (1 + ‖x‖) ^ β := by
  let k : Space d → ℝ := hsMollifierKernel ε hε
  let M : ℝ := (A * (2 : ℝ) ^ β) * (1 + ‖x‖) ^ β
  have hA := growth_coefficient_nonneg hgrowth
  have hk (y : Space d) : 0 ≤ k y := hsMollifierKernel_nonneg ε hε y
  have hkint : Integrable k volume := hsMollifierKernel_integrable ε hε
  have hku : Integrable (fun y : Space d => k y * u (x - y)) volume := by
    have hex : ConvolutionExistsAt k u x (lsmul ℝ ℝ) volume :=
      (hsMollifierKernel_compact ε hε).convolutionExists_left
        (lsmul ℝ ℝ) (hsMollifierKernel_smooth ε hε).continuous hu.locallyIntegrable x
    simpa only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] using hex
  have hpoint (y : Space d) : ‖k y * u (x - y)‖ ≤ k y * M := by
    by_cases hy : y ∈ Function.support k
    · have hy' : y ∈ ball (0 : Space d) ε := by
        simpa only [k, hsMollifierKernel_support] using hy
      have hynorm : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy').le.trans hε1
      have hbase : 1 + ‖x - y‖ ≤ 2 * (1 + ‖x‖) := by
        linarith only [norm_sub_le x y, hynorm, norm_nonneg x]
      have huBound : |u (x - y)| ≤ M := by
        calc
          _ ≤ A * (1 + ‖x - y‖) ^ β := hgrowth _
          _ ≤ A * (2 * (1 + ‖x‖)) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hβ) hA
          _ = M := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 1 + ‖x‖)]
            simp only [M, mul_assoc]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk y)]
      exact mul_le_mul_of_nonneg_left huBound (hk y)
    · simp only [Function.notMem_support.mp hy, zero_mul, norm_zero, le_refl]
  calc
    |hsMollify ε hε u x| = ‖∫ y : Space d, k y * u (x - y)‖ := by
      simp only [hsMollify, convolution_def, lsmul_apply, smul_eq_mul, k, Real.norm_eq_abs]
    _ ≤ ∫ y : Space d, ‖k y * u (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Space d, k y * M := integral_mono hku.norm (hkint.mul_const M) hpoint
    _ = M := by
      rw [integral_mul_const, show (∫ y : Space d, k y) = 1 from
        hsMollifierKernel_integral ε hε, one_mul]

theorem abs_hsMollifySeq_le_of_polynomial_growth {u : Space d → ℝ} (hu : Continuous u)
    {A β : ℝ} (hβ : 0 ≤ β) (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β)
    (n : ℕ) (x : Space d) :
    |hsMollifySeq u n x| ≤ (A * (2 : ℝ) ^ β) * (1 + ‖x‖) ^ β :=
  abs_hsMollify_le_of_polynomial_growth hu hβ hgrowth
    (hsMollifyRadius_pos n) (hsMollifyRadius_le_one n) x

/-- All mollifications have a common explicit tail budget given by the
weighted tail of the radial polynomial majorant. -/
theorem weightedTailNorm_hsMollifySeq_le_of_subcritical_growth
    (hd : 0 < d) {u : Space d → ℝ} (hu : Continuous u)
    {s A β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 * s)
    (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β) :
    let T : ℝ := (A * (2 : ℝ) ^ β) *
      (weightedTailNorm s (fun x : Space d => (1 + ‖x‖) ^ β)).toReal
    0 ≤ T ∧ ∀ n, weightedTailNorm s (hsMollifySeq u n) ≤ ENNReal.ofReal T := by
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  let C : ℝ := A * (2 : ℝ) ^ β
  have hA := growth_coefficient_nonneg hgrowth
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hs : 0 < s := by linarith only [hβ0, hβ]
  have hφnonneg (x : Space d) : 0 ≤ φ x := Real.rpow_nonneg (by positivity) _
  have hφcont : Continuous φ :=
    (continuous_const.add continuous_norm).rpow_const (fun _ => Or.inr hβ0)
  have hφgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |φ x| ≤ (1 : ℝ) * (1 + ‖x‖) ^ β :=
    Eventually.of_forall fun x => by
      simpa only [abs_of_nonneg (hφnonneg x), one_mul] using (le_rfl : φ x ≤ φ x)
  have hφfinite : weightedTailNorm s φ < ⊤ :=
    weightedTailNorm_lt_top_of_ae_subcritical_growth hd s β 1 hs hβ0 hβ
      zero_le_one hφcont.measurable.aemeasurable hφgrowth
  change 0 ≤ C * (weightedTailNorm s φ).toReal ∧
    ∀ n, weightedTailNorm s (hsMollifySeq u n) ≤
      ENNReal.ofReal (C * (weightedTailNorm s φ).toReal)
  refine ⟨mul_nonneg hC ENNReal.toReal_nonneg, fun n => ?_⟩
  calc
    weightedTailNorm s (hsMollifySeq u n) ≤ weightedTailNorm s (fun x => C * φ x) := by
      unfold weightedTailNorm
      apply lintegral_mono
      intro x
      dsimp only
      rw [abs_of_nonneg (mul_nonneg hC (hφnonneg x))]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (abs_hsMollifySeq_le_of_polynomial_growth hu hβ0 hgrowth n x)
        (Real.rpow_nonneg (by positivity) _))
    _ = ENNReal.ofReal (C * (weightedTailNorm s φ).toReal) := by
      rw [weightedTailNorm_smul, abs_of_nonneg hC, ENNReal.ofReal_mul hC,
        ENNReal.ofReal_toReal hφfinite.ne]

/-- Regularity, convergence, growth and a real tail budget for the
regularizations of a continuous subcritical profile. -/
theorem hsMollifySeq_regularization_bounds
    (hd : 0 < d) {u : Space d → ℝ} (hu : Continuous u)
    {s A β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2 * s)
    (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β) :
    (∀ n, ContDiff ℝ ∞ (hsMollifySeq u n)) ∧
      TendstoLocallyUniformly (hsMollifySeq u) u atTop ∧
      (∀ n x, |hsMollifySeq u n x| ≤ (A * (2 : ℝ) ^ β) * (1 + ‖x‖) ^ β) ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∀ n, weightedTailNorm s (hsMollifySeq u n) < ⊤ ∧
        (weightedTailNorm s (hsMollifySeq u n)).toReal ≤ T := by
  let T := (A * (2 : ℝ) ^ β) *
    (weightedTailNorm s (fun x : Space d => (1 + ‖x‖) ^ β)).toReal
  have hT : 0 ≤ T ∧ ∀ n, weightedTailNorm s (hsMollifySeq u n) ≤ ENNReal.ofReal T :=
    weightedTailNorm_hsMollifySeq_le_of_subcritical_growth hd hu hβ0 hβ hgrowth
  refine ⟨contDiff_hsMollifySeq hu, tendstoLocallyUniformly_hsMollifySeq hu,
    abs_hsMollifySeq_le_of_polynomial_growth hu hβ0 hgrowth, T, hT.1, fun n => ?_⟩
  exact ⟨(hT.2 n).trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT.2 n)).trans_eq (ENNReal.toReal_ofReal hT.1)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
