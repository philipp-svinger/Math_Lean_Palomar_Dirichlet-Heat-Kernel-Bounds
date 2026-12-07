/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! The lower contribution of a single interior corkscrew at scale `R`. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At every interior corkscrew, the weighted mass has a uniform lower
bound of order `R^(p - 2*s)` for powers in `[0,2]`. -/
theorem boundaryPower_kernel_mass_on_corkscrew_exists
    {d : ℕ} (hd : 0 < d) {s lower upper κ : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (Ω : Set (Space d)) (δ : Space d → ℝ),
        (∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y) →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t p : ℝ), 0 ≤ p → p ≤ 2 →
      ∀ (x c : Space d) (R : ℝ), 0 < R →
        let E := ball c (κ * R / 2)
        (∀ y ∈ E, κ * R / 2 ≤ boundaryDistance Ω y ∧
          0 < dist y x ∧ dist y x ≤ 2 * R) →
        IntegrableOn (fun y => δ y ^ p * (K t x y).toReal) E →
        a * R ^ (p - 2 * s) ≤ ∫ y in E, δ y ^ p * (K t x y).toReal := by
  let q : ℝ := (d : ℝ) + 2 * s
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let m := (κ / 3) ^ (2 : ℕ) * (lower / (2 : ℝ) ^ q)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hm : 0 < m := by dsimp only [m]; positivity
  refine ⟨m * (κ / 2) ^ d * V, by positivity, ?_⟩
  intro Ω δ hδ K hK t p hp hp₂ x c R hR E hDepth hInt
  let J := m * R ^ (p - q)
  have hRad : 0 < κ * R / 2 := by positivity
  have hPoint (y : Space d) (hy : y ∈ E) : J ≤ δ y ^ p * (K t x y).toReal := by
    obtain ⟨hDep, hDist, hFar⟩ := hDepth y hy
    have hδLower : (κ / 3) * R ≤ δ y := by
      have h := mul_le_mul_of_nonneg_left hDep (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hh := hδ y
      linarith only [h, hh]
    have hP : (κ / 3) ^ (2 : ℕ) * R ^ p ≤ δ y ^ p := by
      calc
        _ = (κ / 3) ^ (2 : ℝ) * R ^ p := by rw [Real.rpow_two]
        _ ≤ (κ / 3) ^ p * R ^ p := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith only [hκ₁]) hp₂)
          (Real.rpow_nonneg hR.le _)
        _ = ((κ / 3) * R) ^ p := (Real.mul_rpow (by positivity) hR.le).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hδLower hp
    have hxy : x ≠ y := fun h => (ne_of_gt hDist) (by simp [h])
    have hPositive : 0 < ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hDist
    have hNorm : ‖x - y‖ ≤ 2 * R := by rw [← dist_eq_norm, dist_comm]; exact hFar
    have hKernel : lower / (2 * R) ^ q ≤ (K t x y).toReal :=
      (div_le_div_of_nonneg_left hlower.le (Real.rpow_pos_of_pos hPositive _)
        (Real.rpow_le_rpow hPositive.le hNorm hq.le)).trans
        (kernel_toReal_bounds hK hlower hupper t hxy).1
    calc
      J = ((κ / 3) ^ (2 : ℕ) * R ^ p) * (lower / (2 * R) ^ q) := by
        dsimp only [J, m]
        rw [Real.mul_rpow (by norm_num) hR.le, Real.rpow_sub hR]
        ring
      _ ≤ _ := mul_le_mul hP hKernel (by positivity)
        (Real.rpow_nonneg ((by positivity : 0 ≤ κ / 3 * R).trans hδLower) _)
  have hConst : IntegrableOn (fun _ : Space d => J) E :=
    integrableOn_const measure_ball_lt_top.ne
  calc
    _ = (volume : Measure (Space d)).real E * J := by
      change _ = (volume : Measure (Space d)).real (ball c (κ * R / 2)) * J
      rw [ball_volume_real_eq_radius_pow hd c hRad,
        show κ * R / 2 = (κ / 2) * R by ring, mul_pow]
      have hPow : R ^ d * R ^ (p - q) = R ^ (p - 2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hR]
        congr 1
        dsimp only [q]
        ring
      dsimp only [J, V]
      rw [← hPow]
      ring
    _ = ∫ _ in E, J := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on hConst hInt measurableSet_ball hPoint

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
