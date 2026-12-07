/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NormNum

/-! Shifted-level potential calculus for differentiable L² paths. A nonnegative level makes the
contraction fix zero, so no constant function is needed in global L². -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- Nonnegative levels give zero-preserving scalar contractions. -/
theorem levelPositivePart_zero {k : ℝ} (hk : 0 ≤ k) :
    levelPositivePart k 0 = 0 := by
  change max (0 - k) 0 = 0
  exact max_eq_right (sub_nonpos.mpr hk)

/-- Translate the reviewed positive-part scalar remainder by the level. -/
theorem level_positive_part_quadratic_remainder (k a b : ℝ) :
    0 ≤ (1 / 2 : ℝ) * (levelPositivePart k b) ^ 2 -
        (1 / 2 : ℝ) * (levelPositivePart k a) ^ 2 -
        levelPositivePart k a * (b - a) ∧
    (1 / 2 : ℝ) * (levelPositivePart k b) ^ 2 -
        (1 / 2 : ℝ) * (levelPositivePart k a) ^ 2 -
        levelPositivePart k a * (b - a) ≤ (1 / 2 : ℝ) * (b - a) ^ 2 := by
  simpa only [levelPositivePart, sub_sub_sub_cancel_right] using
    positive_part_quadratic_remainder (a - k) (b - k)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℝ}

/-- The actual level contraction on L², also on infinite measure spaces. -/
def levelPositivePartL2 (hk : 0 ≤ k) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (levelPositivePart_lipschitz k).compLp (levelPositivePart_zero hk) u

theorem levelPositivePartL2_ae (hk : 0 ≤ k) (u : Lp ℝ 2 μ) :
    (levelPositivePartL2 hk u : α → ℝ) =ᵐ[μ]
      fun x => levelPositivePart k (u x) :=
  (levelPositivePart_lipschitz k).coeFn_compLp (levelPositivePart_zero hk) u

theorem levelPositivePartL2_lipschitz (hk : 0 ≤ k) :
    LipschitzWith 1 (levelPositivePartL2 hk : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  (levelPositivePart_lipschitz k).lipschitzWith_compLp (levelPositivePart_zero hk)

theorem levelPositivePartL2_continuous (hk : 0 ≤ k) :
    Continuous (levelPositivePartL2 hk : Lp ℝ 2 μ → Lp ℝ 2 μ) :=
  (levelPositivePartL2_lipschitz hk).continuous

theorem levelPositivePartL2_norm_sub_le (hk : 0 ≤ k) (u v : Lp ℝ 2 μ) :
    ‖levelPositivePartL2 hk u - levelPositivePartL2 hk v‖ ≤ ‖u - v‖ := by
  simpa only [levelPositivePartL2, NNReal.coe_one, one_mul] using
    (levelPositivePart_lipschitz k).norm_compLp_sub_le (levelPositivePart_zero hk) u v

theorem levelPositivePartL2_norm_le (hk : 0 ≤ k) (u : Lp ℝ 2 μ) :
    ‖levelPositivePartL2 hk u‖ ≤ ‖u‖ := by
  simpa only [levelPositivePartL2, NNReal.coe_one, one_mul] using
    (levelPositivePart_lipschitz k).norm_compLp_le (levelPositivePart_zero hk) u

/-- One-half the squared norm of the actual shifted level contraction. -/
def levelPositivePartPotential (hk : 0 ≤ k) (u : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖levelPositivePartL2 hk u‖ ^ 2

/-- The scalar spatial energy is genuinely integrable on an arbitrary measure. -/
theorem levelPositivePart_integrable_sq (hk : 0 ≤ k) (u : Lp ℝ 2 μ) :
    Integrable (fun x => (levelPositivePart k (u x)) ^ 2) μ := by
  apply ((Lp.memLp (levelPositivePartL2 hk u)).integrable_sq).congr
  filter_upwards [levelPositivePartL2_ae hk u] with x hx
  exact congrArg (fun a : ℝ => a ^ 2) hx

theorem levelPositivePartPotential_eq_integral (hk : 0 ≤ k) (u : Lp ℝ 2 μ) :
    levelPositivePartPotential hk u =
      ∫ x, (1 / 2 : ℝ) * (max (u x - k) 0) ^ 2 ∂μ := by
  rw [levelPositivePartPotential, l2_norm_sq_eq_integral_sq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [levelPositivePartL2_ae hk u] with x hx
  rw [hx]
  rfl

/-- Integrate the translated scalar estimate; the linear term is an L² inner
product, with no finite-measure hypothesis. -/
theorem levelPositivePartPotential_remainder (hk : 0 ≤ k) (u v : Lp ℝ 2 μ) :
    0 ≤ levelPositivePartPotential hk v - levelPositivePartPotential hk u -
        ⟪levelPositivePartL2 hk u, v - u⟫_ℝ ∧
    levelPositivePartPotential hk v - levelPositivePartPotential hk u -
        ⟪levelPositivePartL2 hk u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  let R : α → ℝ := fun x =>
    (1 / 2 : ℝ) * (levelPositivePartL2 hk v x) ^ 2 -
      (1 / 2 : ℝ) * (levelPositivePartL2 hk u x) ^ 2 -
      levelPositivePartL2 hk u x * ((v - u) x)
  have hv : Integrable (fun x => (1 / 2 : ℝ) * (levelPositivePartL2 hk v x) ^ 2) μ :=
    (Lp.memLp (levelPositivePartL2 hk v)).integrable_sq.const_mul _
  have hu : Integrable (fun x => (1 / 2 : ℝ) * (levelPositivePartL2 hk u x) ^ 2) μ :=
    (Lp.memLp (levelPositivePartL2 hk u)).integrable_sq.const_mul _
  have hp := l2_integrable_mul (levelPositivePartL2 hk u) (v - u)
  have hR : Integrable R μ := (hv.sub hu).sub hp
  have hD : Integrable (fun x => (1 / 2 : ℝ) * ((v - u) x) ^ 2) μ :=
    (Lp.memLp (v - u)).integrable_sq.const_mul _
  have hR_eq : (∫ x, R x ∂μ) = levelPositivePartPotential hk v -
      levelPositivePartPotential hk u - ⟪levelPositivePartL2 hk u, v - u⟫_ℝ := by
    dsimp only [R]
    have hsub := integral_sub (hv.sub hu) hp
    have hsub' := integral_sub hv hu
    simp only [Pi.sub_apply] at hsub hsub'
    rw [hsub, hsub', integral_const_mul, integral_const_mul,
      ← l2_norm_sq_eq_integral_sq, ← l2_norm_sq_eq_integral_sq,
      ← l2_inner_eq_integral_mul]
    rfl
  have hbounds : ∀ᵐ x ∂μ, 0 ≤ R x ∧
      R x ≤ (1 / 2 : ℝ) * ((v - u) x) ^ 2 := by
    filter_upwards [levelPositivePartL2_ae hk u, levelPositivePartL2_ae hk v,
      Lp.coeFn_sub v u] with x hux hvx hsub
    simpa only [R, hux, hvx, hsub, Pi.sub_apply] using
      level_positive_part_quadratic_remainder k (u x) (v x)
  constructor
  · rw [← hR_eq]
    exact integral_nonneg_of_ae (hbounds.mono fun _ hx => hx.1)
  · have hle := integral_mono_ae hR hD (hbounds.mono fun _ hx => hx.2)
    rw [hR_eq, integral_const_mul, ← l2_norm_sq_eq_integral_sq] at hle
    exact hle

theorem hasFDerivAt_levelPositivePartPotential (hk : 0 ≤ k) (u : Lp ℝ 2 μ) :
    HasFDerivAt (levelPositivePartPotential hk) (innerSL ℝ (levelPositivePartL2 hk u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig :
      (fun h : Lp ℝ 2 μ => levelPositivePartPotential hk (u + h) -
        levelPositivePartPotential hk u - innerSL ℝ (levelPositivePartL2 hk u) h)
        =O[𝓝 0] (fun h : Lp ℝ 2 μ => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (1 / 2 : ℝ)
    apply Filter.Eventually.of_forall
    intro h
    have hrem := levelPositivePartPotential_remainder hk u (u + h)
    simp only [add_sub_cancel_left] at hrem
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hrem.1,
      norm_pow, norm_norm]
    exact hrem.2
  exact hbig.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

theorem continuous_levelPositivePartPotential_derivative (hk : 0 ≤ k) :
    Continuous (fun u : Lp ℝ 2 μ => innerSL ℝ (levelPositivePartL2 hk u)) :=
  (innerSL ℝ).continuous.comp (levelPositivePartL2_continuous hk)

theorem contDiff_levelPositivePartPotential (hk : 0 ≤ k) :
    ContDiff ℝ 1 (levelPositivePartPotential hk : Lp ℝ 2 μ → ℝ) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u => innerSL ℝ (levelPositivePartL2 hk u),
      continuous_levelPositivePartPotential_derivative hk,
      hasFDerivAt_levelPositivePartPotential hk⟩

/-- Classical L²-path derivative. This premise is not imposed on weak energy
solutions, whose derivatives can be only dual-valued. -/
theorem hasDerivAt_levelPositivePartPotential (hk : 0 ≤ k)
    {U : ℝ → Lp ℝ 2 μ} {U' : Lp ℝ 2 μ} {t : ℝ} (hU : HasDerivAt U U' t) :
    HasDerivAt (fun r => levelPositivePartPotential hk (U r))
      ⟪levelPositivePartL2 hk (U t), U'⟫_ℝ t := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (hasFDerivAt_levelPositivePartPotential hk (U t)).comp_hasDerivAt t hU

/-- Strong L² convergence of the literal scalar level truncations. -/
theorem levelPositivePartL2_tendsto_eLpNorm (hk : 0 ≤ k)
    {ι : Type*} {l : Filter ι} {U : ι → Lp ℝ 2 μ} {u : Lp ℝ 2 μ}
    (hU : Tendsto U l (𝓝 u)) :
    Tendsto (fun n => eLpNorm (fun x =>
      levelPositivePart k (U n x) - levelPositivePart k (u x)) 2 μ) l (𝓝 0) := by
  have ht := ((levelPositivePartL2_continuous hk).tendsto u).comp hU
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht
  apply hraw.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [levelPositivePartL2_ae hk (U n), levelPositivePartL2_ae hk u]
    with x hn hu
  exact congrArg₂ (fun a b : ℝ => a - b) hn hu

/-- Restriction of actual L² functions commutes with the scalar level map. -/
theorem levelPositivePartL2_restrict (hk : 0 ≤ k) (D : Set α) (u : Lp ℝ 2 μ) :
    LpToLpRestrictCLM α ℝ ℝ μ 2 D (levelPositivePartL2 hk u) =
      levelPositivePartL2 hk (LpToLpRestrictCLM α ℝ ℝ μ 2 D u) := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ D (levelPositivePartL2 hk u),
    (levelPositivePartL2_ae hk u).restrict,
    levelPositivePartL2_ae hk (LpToLpRestrictCLM α ℝ ℝ μ 2 D u),
    LpToLpRestrictCLM_coeFn ℝ D u] with x hrestrict hlevel hlevel' hu
  change _ = levelPositivePartL2 hk (LpToLpRestrictCLM α ℝ ℝ μ 2 D u) x
  rw [hrestrict, hlevel, hlevel', hu]

/-- The spatial zero-exterior level truncation agrees with the constructed
full-space L² contraction. -/
theorem hsZero_levelPositivePart_toL2 {d : ℕ} (s : ℝ) (D : Set (Space d))
    (u : HsZero d s D) (hk : 0 ≤ k) :
    Hs.toL2 s (HsZero.levelPositivePart s D u hk : Hs d s) =
      levelPositivePartL2 hk (Hs.toL2 s (u : Hs d s)) := by
  apply Lp.ext
  exact (HsZero.comp_lipschitz_ae s D u (levelPositivePart_lipschitz k)
    (levelPositivePart_zero hk)).trans
    (levelPositivePartL2_ae hk (Hs.toL2 s (u : Hs d s))).symm

/-- Compatibility with the literal domain pivot used by weak energy paths. -/
theorem hsZero_levelPositivePart_toL2Domain {d : ℕ} (s : ℝ) (D : Set (Space d))
    (u : HsZero d s D) (hk : 0 ≤ k) :
    HsZero.toL2Domain s D (HsZero.levelPositivePart s D u hk) =
      levelPositivePartL2 hk (HsZero.toL2Domain s D u) := by
  change LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
      (Hs.toL2 s (HsZero.levelPositivePart s D u hk : Hs d s)) = _
  rw [hsZero_levelPositivePart_toL2 s D u hk]
  exact levelPositivePartL2_restrict hk D (Hs.toL2 s (u : Hs d s))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
