/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical scalar coordinates for a continuous representative constructed at unit scale. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Filter Set Metric
open scoped ENNReal

/-- Undo the positive spatial dilation on the representative and on its
Hölder seminorm. The local equality to the raw solution is transported in
Lebesgue measure. Both endpoints of the positive observation interval are included. -/
theorem halfline_holder_representative_dilation {s a L : ℝ} (ha : 0 < a)
    (v : ℝ → ℝ) (W : Space 1 → ℝ)
    (hW : ContinuousOn W (ball (0 : Space 1) 1))
    (hrep : (fun x : Space 1 => v (a * x 0)) =ᵐ[volume.restrict (ball 0 1)] W)
    (hzero : ∀ x : Space 1, x 0 ≤ 0 → W x = 0)
    (hpairs : ∀ x y : Space 1, x 0 ∈ Icc (0 : ℝ) (2 / 3) → y 0 ∈ Icc (0 : ℝ) (2 / 3) →
      |W x - W y| ≤ L * ‖x - y‖ ^ s) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-a) a) ∧
      v =ᵐ[volume.restrict (Ioo (-a) a)] w ∧
      (∀ t ≤ 0, w t = 0) ∧
      ∀ x y : ℝ, x ∈ Icc 0 ((2 / 3) * a) → y ∈ Icc 0 ((2 / 3) * a) →
        |w x - w y| ≤ a ^ (-s) * L * |x - y| ^ s := by
  let e (x : ℝ) : Space 1 := PiLp.single 2 (0 : Fin 1) x
  let b (x : ℝ) := e (a⁻¹ * x)
  have he : Isometry e := isometry_iff_dist_eq.mpr (fun x y => PiLp.dist_single_same ..)
  have hb : Continuous b := he.continuous.comp (continuous_const.mul continuous_id)
  have hcoord (t : ℝ) : b t 0 = a⁻¹ * t := PiLp.single_eq_same ..
  have hball (x : ℝ) (hx : x ∈ Ioo (-a) a) : b x ∈ ball (0 : Space 1) 1 := by
    rw [mem_ball, dist_zero_right, one_dimensional_norm_eq_abs_coordinate, hcoord, abs_mul,
      abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, div_lt_one ha]
    exact abs_lt.mpr hx
  have hmeas : QuasiMeasurePreserving b (volume : Measure ℝ) (volume : Measure (Space 1)) :=
    one_dimensional_coordinate_measurePreserving.2.quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha.ne'))
  refine ⟨fun x => W (b x), hW.comp hb.continuousOn hball, ?_, ?_, ?_⟩
  · have hglobal := hmeas.ae (ae_imp_of_ae_restrict hrep)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hglobal] with x hx hxin
    have h := hx (hball x hxin)
    change v (a * (b x 0)) = W (b x) at h
    rwa [hcoord, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h
  · intro x hx
    exact hzero _ (by rw [hcoord]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hx)
  · intro x y hx hy
    have in_unit (t : ℝ) (ht : t ∈ Icc 0 ((2 / 3) * a)) : b t 0 ∈ Icc (0 : ℝ) (2 / 3) := by
      rw [hcoord, inv_mul_eq_div]
      exact ⟨div_nonneg ht.1 ha.le, (div_le_iff₀ ha).mpr ht.2⟩
    have hdist : ‖b x - b y‖ = a⁻¹ * |x - y| := by
      rw [← dist_eq_norm]
      change dist (e (a⁻¹ * x)) (e (a⁻¹ * y)) = _
      rw [he.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have h := hpairs _ _ (in_unit x hx) (in_unit y hy)
    rw [hdist, Real.mul_rpow (inv_nonneg.mpr ha.le) (abs_nonneg _), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le] at h
    exact h.trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
