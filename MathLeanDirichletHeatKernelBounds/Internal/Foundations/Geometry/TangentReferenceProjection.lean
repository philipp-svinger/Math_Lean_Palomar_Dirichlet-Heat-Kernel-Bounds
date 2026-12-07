/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive reference integral over the tangent space is independent of the normal and the
nonzero normal coordinate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

private theorem tangentReference_square_scale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) (hp : (Module.finrank ℝ E : ℝ) < p)
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : E => (‖z‖ ^ 2 + a ^ 2) ^ (-p / 2)) volume ∧
      (∫ z : E, (‖z‖ ^ 2 + a ^ 2) ^ (-p / 2)) =
        a ^ ((Module.finrank ℝ E : ℝ) - p) *
          ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-p / 2) := by
  let g : E → ℝ := fun z => (1 + ‖z‖ ^ 2) ^ (-p / 2)
  let f : E → ℝ := fun z => (‖z‖ ^ 2 + a ^ 2) ^ (-p / 2)
  have hg : Integrable g volume := integrable_rpow_neg_one_add_norm_sq hp
  have hpow : (a ^ 2) ^ (-p / 2) = a ^ (-p) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    congr 1
    ring
  have hpoint (z : E) : f (a • z) = a ^ (-p) * g z := by
    dsimp only [f, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      show (a * ‖z‖) ^ 2 + a ^ 2 = a ^ 2 * (1 + ‖z‖ ^ 2) by ring,
      Real.mul_rpow (sq_nonneg a) (by positivity), hpow]
  have hscaled : Integrable (fun z : E => f (a • z)) volume := by
    have heq : (fun z : E => f (a • z)) = (fun z => a ^ (-p) * g z) := funext hpoint
    rw [heq]
    exact hg.const_mul _
  have hf : Integrable f volume :=
    (integrable_comp_smul_iff (volume : Measure E) f ha.ne').1 hscaled
  have hscaledValue : (∫ z : E, f (a • z)) = a ^ (-p) * ∫ z : E, g z := by
    simp_rw [hpoint]
    exact integral_const_mul _ _
  have hchange : (∫ z : E, f (a • z)) =
      (a ^ Module.finrank ℝ E)⁻¹ * ∫ z : E, f z := by
    simpa only [smul_eq_mul] using
      (Measure.integral_comp_smul_of_nonneg (volume : Measure E) f a (hR := ha.le))
  refine ⟨hf, ?_⟩
  calc
    (∫ z : E, f z) = a ^ Module.finrank ℝ E *
        ((a ^ Module.finrank ℝ E)⁻¹ * ∫ z : E, f z) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    _ = a ^ Module.finrank ℝ E * (a ^ (-p) * ∫ z : E, g z) := by
      rw [← hchange, hscaledValue]
    _ = (a ^ (Module.finrank ℝ E : ℝ) * a ^ (-p)) * ∫ z : E, g z := by
      rw [Real.rpow_natCast]
      ring
    _ = a ^ ((Module.finrank ℝ E : ℝ) - p) * ∫ z : E, g z := by
      rw [← Real.rpow_add ha]
      congr 2

/-- A positive dimension-only constant gives the exact normal projection of
the fractional reference kernel. Both the real integral and its nonnegative
lintegral are genuine finite integrals, including when the tangent dimension
is zero. No upper restriction on the positive order s is required. -/
theorem exists_tangent_reference_projection_constant
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ c0 : ℝ, 0 < c0 ∧
      c0 = (∫ z : Space (d - 1), (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + 2 * s) / 2)) ∧
      ∀ (ν : Space d), ‖ν‖ = 1 → ∀ (r : ℝ), r ≠ 0 →
        Integrable (fun z : TangentPlane ν =>
          ‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) volume ∧
        (∫ z : TangentPlane ν, ‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) =
          c0 / |r| ^ (1 + 2 * s) ∧
        (∫⁻ z : TangentPlane ν,
          ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s)))) =
          ENNReal.ofReal (c0 / |r| ^ (1 + 2 * s)) ∧
        (∫⁻ z : TangentPlane ν,
          ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s)))) < ⊤ := by
  classical
  let p : ℝ := (d : ℝ) + 2 * s
  let g : Space (d - 1) → ℝ := fun z => (1 + ‖z‖ ^ 2) ^ (-p / 2)
  let c0 : ℝ := ∫ z : Space (d - 1), g z
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hdim : (Module.finrank ℝ (Space (d - 1)) : ℝ) < p := by
    have he : Module.finrank ℝ (Space (d - 1)) = d - 1 := by simp [Space]
    rw [he, hcast]
    dsimp only [p]
    linarith only [hs]
  have hg : Integrable g volume := integrable_rpow_neg_one_add_norm_sq hdim
  have hgcont : Continuous g := by
    apply (continuous_const.add (continuous_norm.pow 2)).rpow_const
    intro z
    exact Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2))
  have hgnonneg : 0 ≤ g := fun z => Real.rpow_nonneg (by positivity) _
  have hgatZero : g (0 : Space (d - 1)) ≠ 0 := by simp [g]
  have hc0 : 0 < c0 := integral_pos_of_integrable_nonneg_ne_zero hgcont hg hgnonneg hgatZero
  refine ⟨c0, hc0, rfl, ?_⟩
  intro ν hν r hr
  have har : 0 < |r| := abs_pos.mpr hr
  let e : TangentPlane ν ≃ₗᵢ[ℝ] Space (d - 1) :=
    ((stdOrthonormalBasis ℝ (TangentPlane ν)).reindex
      (finCongr (tangentPlane_finrank ν hν))).repr
  have hunit : (∫ z : TangentPlane ν, (1 + ‖z‖ ^ 2) ^ (-p / 2)) = c0 := by
    calc
      _ = ∫ z : TangentPlane ν, g (e z) := by
        simp only [g, e.norm_map]
      _ = c0 := MeasureTheory.integral_comp e g
  have hdimT : (Module.finrank ℝ (TangentPlane ν) : ℝ) < p := by
    rw [tangentPlane_finrank ν hν, hcast]
    dsimp only [p]
    linarith only [hs]
  have hshift := tangentReference_square_scale (E := TangentPlane ν) p hdimT |r| har
  have hnormsq (z : TangentPlane ν) :
      ‖(z : Space d) + r • ν‖ ^ 2 = ‖z‖ ^ 2 + |r| ^ 2 := by
    have hperp : ⟪(z : Space d), ν⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    rw [norm_add_sq_real]
    simp only [real_inner_smul_right, hperp, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, Submodule.norm_coe]
  have hpoint (z : TangentPlane ν) :
      ‖(z : Space d) + r • ν‖ ^ (-p) = (‖z‖ ^ 2 + |r| ^ 2) ^ (-p / 2) := by
    have hnormpos : 0 < ‖(z : Space d) + r • ν‖ := by
      by_contra hnot
      have hz : ‖(z : Space d) + r • ν‖ = 0 :=
        le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
      have hsq := hnormsq z
      rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
      have ha2 : 0 < |r| ^ 2 := sq_pos_of_pos har
      nlinarith only [hsq, sq_nonneg ‖z‖, ha2]
    calc
      _ = (‖(z : Space d) + r • ν‖ ^ 2) ^ (-p / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hnormpos.le]
        congr 1
        ring
      _ = _ := by rw [hnormsq]
  have hfun : (fun z : TangentPlane ν => ‖(z : Space d) + r • ν‖ ^ (-p)) =
      (fun z => (‖z‖ ^ 2 + |r| ^ 2) ^ (-p / 2)) := funext hpoint
  have hf : Integrable (fun z : TangentPlane ν => ‖(z : Space d) + r • ν‖ ^ (-p)) volume := by
    rw [hfun]
    exact hshift.1
  have hexp : (Module.finrank ℝ (TangentPlane ν) : ℝ) - p = -(1 + 2 * s) := by
    rw [tangentPlane_finrank ν hν, hcast]
    dsimp only [p]
    ring
  have hvalue : (∫ z : TangentPlane ν, ‖(z : Space d) + r • ν‖ ^ (-p)) =
      c0 / |r| ^ (1 + 2 * s) := by
    calc
      _ = ∫ z : TangentPlane ν, (‖z‖ ^ 2 + |r| ^ 2) ^ (-p / 2) := by rw [hfun]
      _ = |r| ^ ((Module.finrank ℝ (TangentPlane ν) : ℝ) - p) *
          ∫ z : TangentPlane ν, (1 + ‖z‖ ^ 2) ^ (-p / 2) := hshift.2
      _ = c0 / |r| ^ (1 + 2 * s) := by
        rw [hexp, hunit, Real.rpow_neg (abs_nonneg r), div_eq_mul_inv]
        ring
  have hnonneg : 0 ≤ᵐ[(volume : Measure (TangentPlane ν))]
      (fun z : TangentPlane ν => ‖(z : Space d) + r • ν‖ ^ (-p)) :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hlintegral : (∫⁻ z : TangentPlane ν,
      ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-p))) =
      ENNReal.ofReal (c0 / |r| ^ (1 + 2 * s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf hnonneg, hvalue]
  exact ⟨hf, hvalue, hlintegral, by rw [hlintegral]; exact ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal
