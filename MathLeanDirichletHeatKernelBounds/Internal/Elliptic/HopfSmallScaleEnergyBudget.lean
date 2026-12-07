/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Function.L2Space

/-! Scalar and time scaling in the small-radius Hopf freezing estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set
open scoped ENNReal

/-- Squaring the actual pointwise tail budget and integrating over the
backward interval supplies a second factor of R^(2s). -/
theorem hopf_integral_sq_le_of_scaled_time_bound
    {s ε R C : ℝ} (hε : 0 < ε) (hR : 0 < R) (hC : 0 ≤ C) (t₀ : ℝ) (T : ℝ → ℝ) :
    let I := backwardInterval s t₀ R
    MemLp T 2 (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I, 0 ≤ T t ∧ T t ≤ C * ε ^ (-s) * R ^ s) →
    (∫ t in I, T t ^ 2) ≤ C ^ 2 * ε ^ (-(2 * s)) * R ^ (4 * s) := by
  intro I hLp hBound
  let M := C * ε ^ (-s) * R ^ s
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hTime : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hConst : Integrable (fun _ : ℝ => M ^ 2) (volume.restrict I) := integrable_const _
  have hVol : (volume : Measure ℝ).real I = R ^ (2 * s) := by
    change ((volume : Measure ℝ) (Ioo (t₀ - R ^ (2 * s)) t₀)).toReal = _
    rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hTime.le]
  have hDouble (r : ℝ) (hr : 0 < r) (a : ℝ) :
      (r ^ a) ^ 2 = r ^ (2 * a) := by
    rw [pow_two, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ ≤ ∫ _t in I, M ^ 2 := integral_mono_ae hLp.integrable_sq hConst
      (hBound.mono fun _ ht => (sq_le_sq₀ ht.1 hM).2 ht.2)
    _ = R ^ (2 * s) * M ^ 2 := by rw [setIntegral_const, smul_eq_mul, hVol]
    _ = _ := by
      dsimp only [M]
      rw [mul_pow, mul_pow, hDouble ε hε, hDouble R hR,
        show 2 * -s = -(2 * s) by ring, show (4 * s) = 2 * s + 2 * s by ring,
        Real.rpow_add hR]
      ring

/-- The three terms of the zero-source freezing energy budget have the
common small-radius scale ε^(-2s) R^(d+2s+2σ). -/
theorem hopf_small_scale_freezing_budget_le
    {d : ℕ} {s σ ε R C₀ C₁ C₂ E T : ℝ}
    (hs : 0 < s) (hσs : σ ≤ s)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 0 < R) (hRε : R ≤ ε) (hC₂ : 0 ≤ C₂)
    (hE : E ≤ C₀ * ε ^ (-(2 * s)) * R ^ ((d : ℝ) + 2 * s))
    (hT : T ≤ C₁ * ε ^ (-(2 * s)) * R ^ (4 * s)) :
    R ^ (2 * σ) * E + R ^ ((d : ℝ) - 2 * s + 2 * σ) * T +
      C₂ * R ^ ((d : ℝ) + 4 * s) ≤
        (C₀ + C₁ + C₂) * ε ^ (-(2 * s)) * R ^ ((d : ℝ) + 2 * s + 2 * σ) := by
  let P := ε ^ (-(2 * s)) * R ^ ((d : ℝ) + 2 * s + 2 * σ)
  have hExpand (a b : ℝ) : R ^ a * R ^ b = R ^ (a + b) := (Real.rpow_add hR a b).symm
  have h₁ : R ^ (2 * σ) * E ≤ C₀ * P := by
    calc
      _ ≤ R ^ (2 * σ) * (C₀ * ε ^ (-(2 * s)) * R ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hR.le _)
      _ = C₀ * (ε ^ (-(2 * s)) * (R ^ ((d : ℝ) + 2 * s) * R ^ (2 * σ))) := by ring
      _ = _ := by rw [hExpand]
  have h₂ : R ^ ((d : ℝ) - 2 * s + 2 * σ) * T ≤ C₁ * P := by
    calc
      _ ≤ R ^ ((d : ℝ) - 2 * s + 2 * σ) *
          (C₁ * ε ^ (-(2 * s)) * R ^ (4 * s)) :=
        mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hR.le _)
      _ = C₁ * (ε ^ (-(2 * s)) * (R ^ ((d : ℝ) - 2 * s + 2 * σ) * R ^ (4 * s))) := by ring
      _ = _ := by
        rw [hExpand]
        dsimp only [P]
        congr 3
        ring
  have hPow : R ^ ((d : ℝ) + 4 * s) ≤ R ^ ((d : ℝ) + 2 * s + 2 * σ) :=
    Real.rpow_le_rpow_of_exponent_ge hR (hRε.trans hε₁) (by linarith only [hσs])
  have hScale : 1 ≤ ε ^ (-(2 * s)) := by
    rw [← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [hs])
  have h₃ : C₂ * R ^ ((d : ℝ) + 4 * s) ≤ C₂ * P :=
    mul_le_mul_of_nonneg_left (hPow.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg hR.le _) hScale)) hC₂
  calc
    _ ≤ C₀ * P + C₁ * P + C₂ * P := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by dsimp only [P]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
