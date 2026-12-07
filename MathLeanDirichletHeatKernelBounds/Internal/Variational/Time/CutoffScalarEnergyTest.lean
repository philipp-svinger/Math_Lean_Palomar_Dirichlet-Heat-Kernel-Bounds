/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedScalarPotentialL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationPaths
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A generic cutoff scalar test in the full zero-exterior energy space.
The scalar map is arbitrary Lipschitz; boundedness is needed only for its L² gradient.
This spatial construction supplies no weak-equation or time-chain identity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped NNReal ENNReal Topology

/-- A strictly positive normalization, including when the Lipschitz constant is zero. -/
def scalarNormalScale (L : ℝ≥0) : ℝ := (L : ℝ) + 1

theorem scalarNormalScale_pos (L : ℝ≥0) : 0 < scalarNormalScale L :=
  add_pos_of_nonneg_of_pos L.coe_nonneg zero_lt_one

/-- Center and normalize the actual scalar map to a zero-preserving contraction. -/
def scalarNormalMap (L : ℝ≥0) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (g r - g 0) / scalarNormalScale L

@[simp] theorem scalarNormalMap_zero (L : ℝ≥0) (g : ℝ → ℝ) :
    scalarNormalMap L g 0 = 0 := by
  simp only [scalarNormalMap, sub_self, zero_div]

theorem scalarNormalMap_lipschitz {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith L g) : LipschitzWith 1 (scalarNormalMap L g) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have heq : scalarNormalMap L g a - scalarNormalMap L g b =
      (g a - g b) / scalarNormalScale L := by
    unfold scalarNormalMap
    ring
  rw [heq, abs_div, abs_of_pos (scalarNormalScale_pos L)]
  apply (div_le_iff₀ (scalarNormalScale_pos L)).mpr
  calc
    |g a - g b| ≤ (L : ℝ) * |a - b| := by
      simpa only [Real.dist_eq] using hg.dist_le_mul a b
    _ ≤ |a - b| * scalarNormalScale L := by
      dsimp only [scalarNormalScale]
      nlinarith only [abs_nonneg (a - b)]

/-- Actual composition on the full zero-exterior energy carrier. -/
def hsZeroScalarNormal {d : ℕ} (s : ℝ) (D : Set (Space d))
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)
    (v : HsZero d s D) : HsZero d s D :=
  HsZero.comp_lipschitz s D v (scalarNormalMap_lipschitz hg)
    (scalarNormalMap_zero L g)

theorem hsZeroScalarNormal_continuous {d : ℕ} (s : ℝ) (D : Set (Space d))
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) :
    Continuous (hsZeroScalarNormal s D hg) :=
  hsZero_comp_lipschitz_continuous s D (scalarNormalMap_lipschitz hg)
    (scalarNormalMap_zero L g)

theorem hsZeroScalarNormal_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) (v : HsZero d s D) :
    ‖hsZeroScalarNormal s D hg v‖ ≤ ‖v‖ :=
  hsZero_comp_lipschitz_norm_le s D (scalarNormalMap_lipschitz hg)
    (scalarNormalMap_zero L g) v

private theorem scalarTest_smul_rep {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (c : ℝ) (v : HsZero d s D) :
    (Hs.toL2 s ((c • v : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => c * Hs.toL2 s (v : Hs d s) x := by
  change (Hs.toL2 s (c • (v : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_smul]
  simpa only [Pi.smul_def, smul_eq_mul] using Lp.coeFn_smul c (Hs.toL2 s (v : Hs d s))

private theorem scalarTest_add_rep {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (v w : HsZero d s D) :
    (Hs.toL2 s ((v + w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => Hs.toL2 s (v : Hs d s) x + Hs.toL2 s (w : Hs d s) x := by
  change (Hs.toL2 s ((v : Hs d s) + (w : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_add]
  exact Lp.coeFn_add (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s))

private theorem scalarTest_continuous_affine {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (N : E → E) (hN : Continuous N) (c : ℝ) (z : E) :
    Continuous (fun v => c • M (M (N v)) + z) :=
  ((M.continuous.comp (M.continuous.comp hN)).const_smul c).add continuous_const

private theorem scalarTest_affine_bound {E : Type*}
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
variable (x₀ : Space d) (R : ℝ) (hR : 0 < R)
variable {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)

local notation "D" => Metric.ball x₀ (2 * R)
local notation "V" => HsZero d s D
local notation "M" => ballCutoffHsZeroCLM hd hs0 hs1 x₀ R hR D
local notation "η" => ballCutoff x₀ R hR

/-- Fixed energy vector representing the actual static value `g(0) * η²`. -/
def cutoffScalarBase (g : ℝ → ℝ) : V :=
  g 0 • M (ballCutoff_HsZero hd s hs0 hs1 x₀ R hR)

/-- Literal cutoff scalar test on every element of the full energy space. -/
def cutoffScalarTest (v : V) : V :=
  (scalarNormalScale L) • M (M (hsZeroScalarNormal s D hg v)) +
    cutoffScalarBase hd s hs0 hs1 x₀ R hR g

/-- Explicit positive affine-growth constant, fixed before the energy input. -/
def cutoffScalarGrowthConstant (L : ℝ≥0) : ℝ := (scalarNormalScale L) * ‖M‖ ^ 2 + 1

theorem cutoffScalarGrowthConstant_pos (L : ℝ≥0) :
    0 < cutoffScalarGrowthConstant hd s hs0 hs1 x₀ R hR L := by
  unfold cutoffScalarGrowthConstant
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (scalarNormalScale_pos L).le (sq_nonneg ‖M‖)) zero_lt_one

theorem cutoffScalarTest_continuous :
    Continuous (cutoffScalarTest hd s hs0 hs1 x₀ R hR hg) := by
  let exactSpace : NormedSpace ℝ V := inferInstance
  let m : V →L[ℝ] V := M
  exact @scalarTest_continuous_affine V _ exactSpace m (hsZeroScalarNormal s D hg)
    (hsZeroScalarNormal_continuous s D hg) (scalarNormalScale L)
    (cutoffScalarBase hd s hs0 hs1 x₀ R hR g)

/-- Affine growth in the FULL energy norm, with the actual static energy vector. -/
theorem cutoffScalarTest_growth (v : V) :
    ‖cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v -
      cutoffScalarBase hd s hs0 hs1 x₀ R hR g‖ ≤
      cutoffScalarGrowthConstant hd s hs0 hs1 x₀ R hR L * ‖v‖ := by
  let exactSpace : NormedSpace ℝ V := inferInstance
  let m : V →L[ℝ] V := M
  exact @scalarTest_affine_bound V _ exactSpace m (hsZeroScalarNormal s D hg)
    (hsZeroScalarNormal_norm_le s D hg) (scalarNormalScale L)
    (scalarNormalScale_pos L).le
    (cutoffScalarBase hd s hs0 hs1 x₀ R hR g) v

/-- Both witnesses are fixed by spatial data and the scalar map before choosing the input. -/
theorem cutoffScalarTest_affine_growth :
    ∃ C : ℝ, 0 < C ∧ ∃ v₀ : V, ∀ v : V,
      ‖cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v - v₀‖ ≤ C * ‖v‖ :=
  ⟨cutoffScalarGrowthConstant hd s hs0 hs1 x₀ R hR L,
    cutoffScalarGrowthConstant_pos hd s hs0 hs1 x₀ R hR L,
    cutoffScalarBase hd s hs0 hs1 x₀ R hR g,
    cutoffScalarTest_growth hd s hs0 hs1 x₀ R hR hg⟩

private theorem scalarTest_multiplier_rep (v : V) :
    (Hs.toL2 s (M v : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => η x * Hs.toL2 s (v : Hs d s) x :=
  ballCutoffHs_ae hd hs0 hs1 x₀ R hR (v : Hs d s)

theorem cutoffScalarBase_ae (g : ℝ → ℝ) :
    (Hs.toL2 s (cutoffScalarBase hd s hs0 hs1 x₀ R hR g : Hs d s) :
      Space d → ℝ) =ᵐ[volume] fun x => g 0 * η x ^ 2 := by
  let e := ballCutoff_HsZero hd s hs0 hs1 x₀ R hR
  have he : (Hs.toL2 s (e : Hs d s) : Space d → ℝ) =ᵐ[volume] η :=
    Hs.ofMemHs_ae s η (ballCutoff_memHs hd s hs0 hs1 x₀ R hR)
  filter_upwards [scalarTest_smul_rep (g 0) (M e),
    scalarTest_multiplier_rep hd s hs0 hs1 x₀ R hR e, he] with x hc hm he
  change Hs.toL2 s ((g 0 • M e : V) : Hs d s) x = _
  rw [hc, hm, he]
  ring

/-- The constructed test equals `η² * g(v)` on the WHOLE space AE. -/
theorem cutoffScalarTest_ae (v : V) :
    (Hs.toL2 s (cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v : Hs d s) :
      Space d → ℝ) =ᵐ[volume]
      fun x => η x ^ 2 * g (Hs.toL2 s (v : Hs d s) x) := by
  let n := hsZeroScalarNormal s D hg v
  let b := cutoffScalarBase hd s hs0 hs1 x₀ R hR g
  have hn : (Hs.toL2 s (n : Hs d s) : Space d → ℝ) =ᵐ[volume]
      scalarNormalMap L g ∘ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    HsZero.comp_lipschitz_ae s D v (scalarNormalMap_lipschitz hg)
      (scalarNormalMap_zero L g)
  filter_upwards [scalarTest_add_rep ((scalarNormalScale L) • M (M n)) b,
    scalarTest_smul_rep (scalarNormalScale L) (M (M n)),
    scalarTest_multiplier_rep hd s hs0 hs1 x₀ R hR (M n),
    scalarTest_multiplier_rep hd s hs0 hs1 x₀ R hR n, hn,
    cutoffScalarBase_ae hd s hs0 hs1 x₀ R hR g] with x ha hc hm hm' hn hb
  change Hs.toL2 s ((((scalarNormalScale L) • M (M n)) + b : V) : Hs d s) x = _
  rw [ha, hc, hm, hm', hn, hb]
  simp only [Function.comp_apply, scalarNormalMap]
  field_simp [(scalarNormalScale_pos L).ne']
  ring

/-- The literal representative has the actual cutoff's spatial support. -/
theorem cutoffScalarTest_rep_support (v : V) :
    Function.support (fun x => η x ^ 2 * g (Hs.toL2 s (v : Hs d s) x)) ⊆
      Metric.ball x₀ (3 * R / 4) := by
  intro x hx
  rw [← ballCutoff_support x₀ R hR]
  change η x ≠ 0
  intro hz
  apply hx
  change η x ^ 2 * g (Hs.toL2 s (v : Hs d s) x) = 0
  rw [hz]
  ring

/-- The actual squared cutoff is a measurable weight in `[0,1]`. -/
theorem scalarTestCutoff_sq_measurable : Measurable (fun x => η x ^ 2) :=
  (ballCutoff_contDiff x₀ R hR).continuous.measurable.pow_const 2

theorem scalarTestCutoff_sq_mem_Icc (x : Space d) : 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := by
  have h := ballCutoff_mem_Icc x₀ R hR x
  exact ⟨sq_nonneg _, by nlinarith only [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

include hR in
theorem scalarTestBall_finiteMeasure : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
  isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ (mul_pos (by norm_num) hR)).2.ne

variable {B : ℝ≥0} (hB : ∀ r, ‖g r‖ ≤ (B : ℝ))

/-- Equality with the ALREADY constructed weighted L² gradient, for every energy input.
The finite-measure instance is produced internally from the ball geometry. -/
theorem cutoffScalarTest_toL2Domain (v : V) :
    have := scalarTestBall_finiteMeasure x₀ R hR
    HsZero.toL2Domain s D (cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v) =
      weightedScalarGradientL2 (fun x => η x ^ 2)
        (scalarTestCutoff_sq_measurable x₀ R hR) (scalarTestCutoff_sq_mem_Icc x₀ R hR) hg hB
        (HsZero.toL2Domain s D v) := by
  have := scalarTestBall_finiteMeasure x₀ R hR
  apply Lp.ext
  have hp := LpToLpRestrictCLM_coeFn ℝ D
    (Hs.toL2 s (cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v : Hs d s))
  have hv := LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hgrad := weightedScalarGradientL2_ae (fun x => η x ^ 2)
    (scalarTestCutoff_sq_measurable x₀ R hR) (scalarTestCutoff_sq_mem_Icc x₀ R hR) hg hB
    (HsZero.toL2Domain s D v)
  filter_upwards [hp, hv, hgrad,
    ae_restrict_of_ae (cutoffScalarTest_ae hd s hs0 hs1 x₀ R hR hg v)]
    with x hp hv hgrad ht
  exact hp.trans (ht.trans (hgrad.trans (congrArg
    (fun r : ℝ => η x ^ 2 * g r) hv)).symm)

/-- Compatibility with the actual Hilbert-triple inclusion on the ball. -/
theorem energyTriple_inclusion_cutoffScalarTest (v : V) :
    have := scalarTestBall_finiteMeasure x₀ R hR
    (energyTriple hd s hs0 hs1 D Metric.isOpen_ball).inclusion
        (cutoffScalarTest hd s hs0 hs1 x₀ R hR hg v) =
      weightedScalarGradientL2 (fun x => η x ^ 2)
        (scalarTestCutoff_sq_measurable x₀ R hR) (scalarTestCutoff_sq_mem_Icc x₀ R hR) hg hB
        ((energyTriple hd s hs0 hs1 D Metric.isOpen_ball).inclusion v) := by
  have := scalarTestBall_finiteMeasure x₀ R hR
  simpa only [energyTriple_inclusion_apply] using
    cutoffScalarTest_toL2Domain hd s hs0 hs1 x₀ R hR hg hB v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
