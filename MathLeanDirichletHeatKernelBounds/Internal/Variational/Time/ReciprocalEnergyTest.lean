/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ClippedLogPotentialL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationPaths
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The concrete cutoff reciprocal test in the full zero-exterior energy space.
This spatial construction supplies no weak-equation or time-chain identity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology

/-- Subtract the reciprocal's static value and normalize to a normal contraction. -/
def reciprocalNormalScalar (ε r : ℝ) : ℝ :=
  ε ^ 2 * (clippedLogGradient ε r - 1 / ε)

@[simp] theorem reciprocalNormalScalar_zero (ε : ℝ) :
    reciprocalNormalScalar ε 0 = 0 := by
  simp only [reciprocalNormalScalar, clippedLogGradient_zero, sub_self, mul_zero]

theorem reciprocalNormalScalar_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (reciprocalNormalScalar ε) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have heq : reciprocalNormalScalar ε a - reciprocalNormalScalar ε b =
      ε ^ 2 * (clippedLogGradient ε a - clippedLogGradient ε b) := by
    unfold reciprocalNormalScalar
    ring
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ ε ^ 2 * ((1 / ε ^ 2) * |a - b|) :=
      mul_le_mul_of_nonneg_left (clippedLogGradient_abs_sub_le hε a b) (sq_nonneg ε)
    _ = |a - b| := by field_simp [hε.ne']

/-- Actual normal contraction on the zero-exterior graph, not an assumed test. -/
def hsZeroReciprocalNormal {d : ℕ} (s : ℝ) (D : Set (Space d))
    {ε : ℝ} (hε : 0 < ε) (v : HsZero d s D) : HsZero d s D :=
  HsZero.comp_lipschitz s D v (reciprocalNormalScalar_lipschitz hε)
    (reciprocalNormalScalar_zero ε)

theorem hsZeroReciprocalNormal_continuous {d : ℕ} (s : ℝ) (D : Set (Space d))
    {ε : ℝ} (hε : 0 < ε) : Continuous (hsZeroReciprocalNormal s D hε) :=
  hsZero_comp_lipschitz_continuous s D (reciprocalNormalScalar_lipschitz hε)
    (reciprocalNormalScalar_zero ε)

theorem hsZeroReciprocalNormal_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    {ε : ℝ} (hε : 0 < ε) (v : HsZero d s D) :
    ‖hsZeroReciprocalNormal s D hε v‖ ≤ ‖v‖ :=
  hsZero_comp_lipschitz_norm_le s D (reciprocalNormalScalar_lipschitz hε)
    (reciprocalNormalScalar_zero ε) v

private theorem hsZero_smul_rep {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (c : ℝ) (v : HsZero d s D) :
    (Hs.toL2 s ((c • v : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => c * Hs.toL2 s (v : Hs d s) x := by
  change (Hs.toL2 s (c • (v : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_smul]
  simpa only [Pi.smul_def, smul_eq_mul] using Lp.coeFn_smul c (Hs.toL2 s (v : Hs d s))

private theorem hsZero_add_rep {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (v w : HsZero d s D) :
    (Hs.toL2 s ((v + w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => Hs.toL2 s (v : Hs d s) x + Hs.toL2 s (w : Hs d s) x := by
  change (Hs.toL2 s ((v : Hs d s) + (w : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_add]
  exact Lp.coeFn_add (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s))

private theorem continuous_twice_clm_affine {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (N : E → E) (hN : Continuous N) (c : ℝ) (z : E) :
    Continuous (fun v => c • M (M (N v)) + z) :=
  ((M.continuous.comp (M.continuous.comp hN)).const_smul c).add continuous_const

private theorem twice_clm_affine_growth {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (N : E → E) (hN : ∀ v, ‖N v‖ ≤ ‖v‖)
    (c : ℝ) (hc : 0 ≤ c) (z v : E) :
    ‖c • M (M (N v)) + z - z‖ ≤ (c * ‖M‖ ^ 2 + 1) * ‖v‖ := by
  have hm : ‖M (M (N v))‖ ≤ ‖M‖ * (‖M‖ * ‖v‖) :=
    (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN v) (norm_nonneg M)))
      (norm_nonneg M))
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    c * ‖M (M (N v))‖ ≤ c * (‖M‖ * (‖M‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = (c * ‖M‖ ^ 2) * ‖v‖ := by ring
    _ ≤ (c * ‖M‖ ^ 2 + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v)

variable {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
variable (x₀ : Space d) (R : ℝ) (hR : 0 < R) (ε : ℝ)

local notation "D" => Metric.ball x₀ (2 * R)
local notation "V" => HsZero d s D
local notation "M" => ballCutoffHsZeroCLM hd hs0 hs1 x₀ R hR D
local notation "η" => ballCutoff x₀ R hR

/-- Fixed energy element representing the static value `η²/ε`. -/
def cutoffReciprocalBase : V :=
  (1 / ε) • M (ballCutoff_HsZero hd s hs0 hs1 x₀ R hR)

/-- Literal construction of the energy-space reciprocal test. -/
def cutoffReciprocalTest (hε : 0 < ε) (v : V) : V :=
  (1 / ε ^ 2) • M (M (hsZeroReciprocalNormal s D hε v)) +
    cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε

/-- Explicit positive affine-growth constant, fixed before the energy input. -/
def cutoffReciprocalGrowthConstant : ℝ := (1 / ε ^ 2) * ‖M‖ ^ 2 + 1

theorem cutoffReciprocalGrowthConstant_pos :
    0 < cutoffReciprocalGrowthConstant hd s hs0 hs1 x₀ R hR ε := by
  unfold cutoffReciprocalGrowthConstant
  positivity

theorem cutoffReciprocalTest_continuous (hε : 0 < ε) :
    Continuous (cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε) := by
  let exactSpace : NormedSpace ℝ V := inferInstance
  let m : V →L[ℝ] V := M
  exact @continuous_twice_clm_affine V _ exactSpace m (hsZeroReciprocalNormal s D hε)
    (hsZeroReciprocalNormal_continuous s D hε) (1 / ε ^ 2)
    (cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε)

/-- Affine growth in the FULL energy norm, with the actual static energy vector. -/
theorem cutoffReciprocalTest_growth (hε : 0 < ε) (v : V) :
    ‖cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v -
      cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε‖ ≤
      cutoffReciprocalGrowthConstant hd s hs0 hs1 x₀ R hR ε * ‖v‖ := by
  let exactSpace : NormedSpace ℝ V := inferInstance
  let m : V →L[ℝ] V := M
  exact @twice_clm_affine_growth V _ exactSpace m (hsZeroReciprocalNormal s D hε)
    (hsZeroReciprocalNormal_norm_le s D hε) (1 / ε ^ 2)
    (div_nonneg zero_le_one (sq_nonneg ε))
    (cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε) v

/-- Both witnesses are fixed by spatial data and ε before choosing the input. -/
theorem cutoffReciprocalTest_affine_growth (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ v₀ : V, ∀ v : V,
      ‖cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v - v₀‖ ≤ C * ‖v‖ :=
  ⟨cutoffReciprocalGrowthConstant hd s hs0 hs1 x₀ R hR ε,
    cutoffReciprocalGrowthConstant_pos hd s hs0 hs1 x₀ R hR ε,
    cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε,
    cutoffReciprocalTest_growth hd s hs0 hs1 x₀ R hR ε hε⟩

private theorem cutoffMultiplier_rep (v : V) :
    (Hs.toL2 s (M v : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => η x * Hs.toL2 s (v : Hs d s) x :=
  ballCutoffHs_ae hd hs0 hs1 x₀ R hR (v : Hs d s)

theorem cutoffReciprocalBase_ae :
    (Hs.toL2 s (cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε : Hs d s) :
      Space d → ℝ) =ᵐ[volume] fun x => η x ^ 2 / ε := by
  let e := ballCutoff_HsZero hd s hs0 hs1 x₀ R hR
  have he : (Hs.toL2 s (e : Hs d s) : Space d → ℝ) =ᵐ[volume] η :=
    Hs.ofMemHs_ae s η (ballCutoff_memHs hd s hs0 hs1 x₀ R hR)
  filter_upwards [hsZero_smul_rep (1 / ε) (M e),
    cutoffMultiplier_rep hd s hs0 hs1 x₀ R hR e, he] with x hc hm he
  change Hs.toL2 s (((1 / ε) • M e : V) : Hs d s) x = _
  rw [hc, hm, he]
  ring

/-- The constructed test equals the prescribed reciprocal on the WHOLE space AE. -/
theorem cutoffReciprocalTest_ae (hε : 0 < ε) (v : V) :
    (Hs.toL2 s (cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v : Hs d s) :
      Space d → ℝ) =ᵐ[volume]
      fun x => η x ^ 2 * clippedLogGradient ε (Hs.toL2 s (v : Hs d s) x) := by
  let n := hsZeroReciprocalNormal s D hε v
  let b := cutoffReciprocalBase hd s hs0 hs1 x₀ R hR ε
  have hn : (Hs.toL2 s (n : Hs d s) : Space d → ℝ) =ᵐ[volume]
      reciprocalNormalScalar ε ∘ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    HsZero.comp_lipschitz_ae s D v (reciprocalNormalScalar_lipschitz hε)
      (reciprocalNormalScalar_zero ε)
  filter_upwards [hsZero_add_rep ((1 / ε ^ 2) • M (M n)) b,
    hsZero_smul_rep (1 / ε ^ 2) (M (M n)),
    cutoffMultiplier_rep hd s hs0 hs1 x₀ R hR (M n),
    cutoffMultiplier_rep hd s hs0 hs1 x₀ R hR n, hn,
    cutoffReciprocalBase_ae hd s hs0 hs1 x₀ R hR ε] with x ha hc hm hm' hn hb
  change Hs.toL2 s ((((1 / ε ^ 2) • M (M n)) + b : V) : Hs d s) x = _
  rw [ha, hc, hm, hm', hn, hb]
  simp only [Function.comp_apply, reciprocalNormalScalar]
  field_simp [hε.ne']
  ring

/-- The actual squared cutoff is a measurable weight in `[0,1]`. -/
theorem ballCutoff_sq_measurable : Measurable (fun x => η x ^ 2) :=
  (ballCutoff_contDiff x₀ R hR).continuous.measurable.pow_const 2

theorem ballCutoff_sq_mem_Icc (x : Space d) : 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := by
  have h := ballCutoff_mem_Icc x₀ R hR x
  exact ⟨sq_nonneg _, by nlinarith only [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

include hR in
theorem reciprocalBall_finiteMeasure : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
  isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ (mul_pos (by norm_num) hR)).2.ne

/-- Equality with the ALREADY constructed weighted L² gradient, for every energy input.
The finite-measure instance is produced internally from the ball geometry. -/
theorem cutoffReciprocalTest_toL2Domain (hε : 0 < ε) (v : V) :
    have := reciprocalBall_finiteMeasure x₀ R hR
    HsZero.toL2Domain s D (cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v) =
      weightedClippedLogGradientL2 (fun x => η x ^ 2)
        (ballCutoff_sq_measurable x₀ R hR) (ballCutoff_sq_mem_Icc x₀ R hR) hε
        (HsZero.toL2Domain s D v) := by
  have := reciprocalBall_finiteMeasure x₀ R hR
  apply Lp.ext
  have hp := LpToLpRestrictCLM_coeFn ℝ D
    (Hs.toL2 s (cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v : Hs d s))
  have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hg := weightedClippedLogGradientL2_ae (fun x => η x ^ 2)
    (ballCutoff_sq_measurable x₀ R hR) (ballCutoff_sq_mem_Icc x₀ R hR) hε
    (HsZero.toL2Domain s D v)
  filter_upwards [hp, hv, hg,
    ae_restrict_of_ae (cutoffReciprocalTest_ae hd s hs0 hs1 x₀ R hR ε hε v)]
    with x hp hv hg ht
  exact hp.trans (ht.trans (hg.trans (congrArg
    (fun r : ℝ => η x ^ 2 * clippedLogGradient ε r) hv)).symm)

/-- Compatibility with the actual Hilbert-triple inclusion on the ball. -/
theorem energyTriple_inclusion_cutoffReciprocalTest (hε : 0 < ε) (v : V) :
    have := reciprocalBall_finiteMeasure x₀ R hR
    (energyTriple hd s hs0 hs1 D Metric.isOpen_ball).inclusion
        (cutoffReciprocalTest hd s hs0 hs1 x₀ R hR ε hε v) =
      weightedClippedLogGradientL2 (fun x => η x ^ 2)
        (ballCutoff_sq_measurable x₀ R hR) (ballCutoff_sq_mem_Icc x₀ R hR) hε
        ((energyTriple hd s hs0 hs1 D Metric.isOpen_ball).inclusion v) := by
  have := reciprocalBall_finiteMeasure x₀ R hR
  simpa only [energyTriple_inclusion_apply] using
    cutoffReciprocalTest_toL2Domain hd s hs0 hs1 x₀ R hR ε hε v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
