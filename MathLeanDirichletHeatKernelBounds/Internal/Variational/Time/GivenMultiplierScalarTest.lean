/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.CutoffScalarEnergyTest
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedScalarPotentialL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar energy tests for a given multiplier and a given energy representative.
The construction has no geometric restriction on the multiplier. Representation
data identify the literal map with the weighted scalar gradient; no PDE is asserted. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped NNReal ENNReal Topology

private theorem givenScalar_continuous_affine {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Aop : E →L[ℝ] E) (N : E → E) (hN : Continuous N) (c : ℝ) (z : E) :
    Continuous (fun v => c • Aop (Aop (N v)) + z) :=
  ((Aop.continuous.comp (Aop.continuous.comp hN)).const_smul c).add continuous_const

private theorem givenScalar_affine_bound {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Aop : E →L[ℝ] E) (N : E → E) (hN : ∀ v, ‖N v‖ ≤ ‖v‖)
    (c : ℝ) (hc : 0 ≤ c) (z v : E) :
    ‖c • Aop (Aop (N v)) + z - z‖ ≤ (c * ‖Aop‖ ^ 2 + 1) * ‖v‖ := by
  have hm : ‖Aop (Aop (N v))‖ ≤ ‖Aop‖ * (‖Aop‖ * ‖v‖) :=
    (Aop.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((Aop.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN v) (norm_nonneg Aop)))
      (norm_nonneg Aop))
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    c * ‖Aop (Aop (N v))‖ ≤ c * (‖Aop‖ * (‖Aop‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = (c * ‖Aop‖ ^ 2) * ‖v‖ := by ring
    _ ≤ (c * ‖Aop‖ ^ 2 + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v)

private theorem givenScalar_smul_rep {d : ℕ} {s : ℝ} {energyDomain : Set (Space d)}
    (c : ℝ) (v : HsZero d s energyDomain) :
    (Hs.toL2 s ((c • v : HsZero d s energyDomain) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => c * Hs.toL2 s (v : Hs d s) x := by
  change (Hs.toL2 s (c • (v : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_smul]
  simpa only [Pi.smul_def, smul_eq_mul] using Lp.coeFn_smul c (Hs.toL2 s (v : Hs d s))

private theorem givenScalar_add_rep {d : ℕ} {s : ℝ} {energyDomain : Set (Space d)}
    (v w : HsZero d s energyDomain) :
    (Hs.toL2 s ((v + w : HsZero d s energyDomain) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      fun x => Hs.toL2 s (v : Hs d s) x + Hs.toL2 s (w : Hs d s) x := by
  change (Hs.toL2 s ((v : Hs d s) + (w : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  rw [Hs.toL2_add]
  exact Lp.coeFn_add (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s))

variable {d : ℕ} (s : ℝ) (energyDomain : Set (Space d))
variable (Aop : (HsZero d s energyDomain) →L[ℝ] (HsZero d s energyDomain))
  (e : (HsZero d s energyDomain))
variable {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)

/-- The actual static energy vector for the given multiplier and representative. -/
def givenMultiplierScalarBase (g : ℝ → ℝ) : (HsZero d s energyDomain) := g 0 • Aop e

/-- Literal affine scalar construction on the full zero-exterior energy space. -/
def givenMultiplierScalarTest (v : (HsZero d s energyDomain)) : (HsZero d s energyDomain) :=
  scalarNormalScale L • Aop (Aop (hsZeroScalarNormal s energyDomain hg v)) +
    givenMultiplierScalarBase s energyDomain Aop e g

/-- A positive constant for growth in the full energy norm. -/
def givenMultiplierScalarGrowthConstant (L : ℝ≥0) : ℝ :=
  scalarNormalScale L * ‖Aop‖ ^ 2 + 1

theorem givenMultiplierScalarGrowthConstant_pos (L : ℝ≥0) :
    0 < givenMultiplierScalarGrowthConstant s energyDomain Aop L := by
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (scalarNormalScale_pos L).le (sq_nonneg ‖Aop‖)) zero_lt_one

theorem givenMultiplierScalarTest_continuous :
    Continuous (givenMultiplierScalarTest s energyDomain Aop e hg) := by
  let closedNormedSpace : NormedSpace ℝ (HsZero d s energyDomain) := inferInstance
  exact @givenScalar_continuous_affine (HsZero d s energyDomain) _ closedNormedSpace Aop
    (hsZeroScalarNormal s energyDomain hg) (hsZeroScalarNormal_continuous s energyDomain hg)
    (scalarNormalScale L) (givenMultiplierScalarBase s energyDomain Aop e g)

/-- Full affine growth from the specified static vector, with no input-dependent constant. -/
theorem givenMultiplierScalarTest_growth (v : (HsZero d s energyDomain)) :
    ‖givenMultiplierScalarTest s energyDomain Aop e hg v - givenMultiplierScalarBase s
      energyDomain Aop e g‖ ≤
      givenMultiplierScalarGrowthConstant s energyDomain Aop L * ‖v‖ := by
  let closedNormedSpace : NormedSpace ℝ (HsZero d s energyDomain) := inferInstance
  exact @givenScalar_affine_bound (HsZero d s energyDomain) _ closedNormedSpace Aop
    (hsZeroScalarNormal s energyDomain hg)
    (hsZeroScalarNormal_norm_le s energyDomain hg) (scalarNormalScale L)
    (scalarNormalScale_pos L).le (givenMultiplierScalarBase s energyDomain Aop e g) v

theorem givenMultiplierScalarTest_affine_growth :
    ∃ C : ℝ, 0 < C ∧ ∃ v₀ : (HsZero d s energyDomain), ∀ v : (HsZero d s energyDomain),
      ‖givenMultiplierScalarTest s energyDomain Aop e hg v - v₀‖ ≤ C * ‖v‖ :=
  ⟨givenMultiplierScalarGrowthConstant s energyDomain Aop L,
    givenMultiplierScalarGrowthConstant_pos s energyDomain Aop L,
    givenMultiplierScalarBase s energyDomain Aop e g, givenMultiplierScalarTest_growth s
      energyDomain Aop e hg⟩

variable (η : Space d → ℝ)
variable (hM : ∀ v : (HsZero d s energyDomain), (Hs.toL2 s (Aop v : Hs d s) : Space d → ℝ)
  =ᵐ[volume]
  fun x => η x * Hs.toL2 s (v : Hs d s) x)
variable (he : (Hs.toL2 s (e : Hs d s) : Space d → ℝ) =ᵐ[volume] η)

include hM he in
theorem givenMultiplierScalarBase_ae (g : ℝ → ℝ) :
    (Hs.toL2 s (givenMultiplierScalarBase s energyDomain Aop e g : Hs d s) : Space d → ℝ)
      =ᵐ[volume] fun x => g 0 * η x ^ 2 := by
  filter_upwards [givenScalar_smul_rep (g 0) (Aop e), hM e, he] with x hc hm he
  change Hs.toL2 s ((g 0 • Aop e : (HsZero d s energyDomain)) : Hs d s) x = _
  rw [hc, hm, he]
  ring

include hM he in
/-- Whole-space AE characterization, with no additional exterior-support premise. -/
theorem givenMultiplierScalarTest_ae (v : (HsZero d s energyDomain)) :
    (Hs.toL2 s (givenMultiplierScalarTest s energyDomain Aop e hg v : Hs d s) : Space d → ℝ)
      =ᵐ[volume] fun x => η x ^ 2 * g (Hs.toL2 s (v : Hs d s) x) := by
  let n := hsZeroScalarNormal s energyDomain hg v
  let b := givenMultiplierScalarBase s energyDomain Aop e g
  have hn : (Hs.toL2 s (n : Hs d s) : Space d → ℝ) =ᵐ[volume]
      scalarNormalMap L g ∘ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    HsZero.comp_lipschitz_ae s energyDomain v (scalarNormalMap_lipschitz hg)
      (scalarNormalMap_zero L g)
  filter_upwards [givenScalar_add_rep (scalarNormalScale L • Aop (Aop n)) b,
    givenScalar_smul_rep (scalarNormalScale L) (Aop (Aop n)), hM (Aop n), hM n, hn,
    givenMultiplierScalarBase_ae s energyDomain Aop e η hM he g] with x ha hc hm hm' hn hb
  change Hs.toL2 s (((scalarNormalScale L • Aop (Aop n)) + b : (HsZero d s energyDomain)) : Hs d
    s) x = _
  rw [ha, hc, hm, hm', hn, hb]
  simp only [Function.comp_apply, scalarNormalMap]
  field_simp [(scalarNormalScale_pos L).ne']
  ring

variable (hη : Measurable η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)

include hη01 in
theorem givenScalarWeight_sq_mem_Icc (x : Space d) : 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := by
  have h := hη01 x
  exact ⟨sq_nonneg _, by nlinarith only [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

variable [IsFiniteMeasure ((volume : Measure (Space d)).restrict energyDomain)]
variable {B : ℝ≥0} (hB : ∀ r, ‖g r‖ ≤ (B : ℝ))

include hM he in
/-- Equality to the actual weighted L² gradient for every energy input. -/
theorem givenMultiplierScalarTest_toL2Domain (v : (HsZero d s energyDomain)) :
    HsZero.toL2Domain s energyDomain (givenMultiplierScalarTest s energyDomain Aop e hg v) =
      weightedScalarGradientL2 (fun x => η x ^ 2) (hη.pow_const 2)
        (givenScalarWeight_sq_mem_Icc η hη01) hg hB (HsZero.toL2Domain s energyDomain v) := by
  apply Lp.ext
  have hp := LpToLpRestrictCLM_coeFn ℝ energyDomain
    (Hs.toL2 s (givenMultiplierScalarTest s energyDomain Aop e hg v : Hs d s))
  have hv := LpToLpRestrictCLM_coeFn ℝ energyDomain (Hs.toL2 s (v : Hs d s))
  have hgrad := weightedScalarGradientL2_ae (fun x => η x ^ 2) (hη.pow_const 2)
    (givenScalarWeight_sq_mem_Icc η hη01) hg hB (HsZero.toL2Domain s energyDomain v)
  filter_upwards [hp, hv, hgrad,
    ae_restrict_of_ae (givenMultiplierScalarTest_ae s energyDomain Aop e hg η hM he v)]
    with x hp hv hgrad ht
  exact hp.trans (ht.trans (hgrad.trans (congrArg
    (fun r : ℝ => η x ^ 2 * g r) hv)).symm)

include hM he in
/-- Compatibility with the concrete energy triple, rather than a supplied inclusion equation. -/
theorem energyTriple_inclusion_givenMultiplierScalarTest
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (hDopen : IsOpen energyDomain)
      (v : (HsZero d s energyDomain)) :
    (energyTriple hd s hs0 hs1 energyDomain hDopen).inclusion
        (givenMultiplierScalarTest s energyDomain Aop e hg v) =
      weightedScalarGradientL2 (fun x => η x ^ 2) (hη.pow_const 2)
        (givenScalarWeight_sq_mem_Icc η hη01) hg hB
        ((energyTriple hd s hs0 hs1 energyDomain hDopen).inclusion v) := by
  simpa only [energyTriple_inclusion_apply] using
    givenMultiplierScalarTest_toL2Domain s energyDomain Aop e hg η hM he hη hη01 hB v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
