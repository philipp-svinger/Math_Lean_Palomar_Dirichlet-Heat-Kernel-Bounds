/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedCenteredModifiedTail
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-! The scalar initial-scale terms in the Hopf freezing estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational.Applications
open scoped ENNReal

/-- The modified tail centered by the actual ball mean of a bounded barrier
has a square integral bounded by the length of the full backward interval. -/
theorem bounded_barrier_centered_modified_tail_sq_le
    {d : ℕ} (hd : 0 < d) {s σ : ℝ}
    (hs : 0 < s) (hσ : 0 ≤ σ) (hσ₂ : σ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) {R : ℝ}, 0 < R →
      ∀ u : SpaceTime d → ℝ,
      let I := backwardInterval s t₀ R
      let T := fun t => (modifiedTail s σ B R x₀
        (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal
      AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ 1) →
      (∫ t in I, (T t) ^ 2) ≤ C * R ^ (2 * s) := by
  obtain ⟨M, hM, hTail⟩ := bounded_centeredModifiedTail_time_memLp_two hd hs hσ hσ₂
  refine ⟨M ^ 2, by positivity, ?_⟩
  intro B t₀ x₀ R hR u I T hum hBound
  let a := t₀ - R ^ (2 * s)
  have hTime : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have ha : a < t₀ := sub_lt_self _ hTime
  have hTailData := hTail a t₀ ha B x₀ R 1 hR zero_le_one u hum hBound
  have hBoundT := hTailData.1
  have hTL2 : MemLp T 2 (volume.restrict I) := hTailData.2.2
  have hTF : ∀ᵐ t ∂volume.restrict I, T t ≤ M := by
    filter_upwards [hBoundT] with t ht
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [T, mul_one, ENNReal.toReal_ofReal hM.le] using ht'
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hConst : Integrable (fun _ : ℝ => M ^ 2) (volume.restrict I) := integrable_const _
  have hL2 : Integrable (fun t => (T t) ^ 2) (volume.restrict I) := hTL2.integrable_sq
  have hVol : (volume : Measure ℝ).real I = R ^ (2 * s) := by
    change ((volume : Measure ℝ) (Ioo a t₀)).toReal = _
    rw [Real.volume_Ioo, show t₀ - a = R ^ (2 * s) by dsimp only [a]; ring,
      ENNReal.toReal_ofReal hTime.le]
  calc
    _ ≤ ∫ _t in I, M ^ 2 := integral_mono_ae hL2 hConst (hTF.mono fun t ht =>
      (sq_le_sq₀ ENNReal.toReal_nonneg hM.le).2 ht)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hVol, mul_comm]

/-- The full initial interval contributes exactly order R^(d+2σ) to the
squared freezing budget when the regional barrier energy is order R^d. -/
theorem parent_barrier_freezing_budget_le
    {d : ℕ} {s σ R C₀ C₁ E T : ℝ}
    (hs : 0 < s) (hσs : σ ≤ s)
    (hR : 0 < R) (hR₁ : R ≤ 1)
    (hE : E ≤ C₀ * R ^ d) (hT : T ≤ C₁ * R ^ (2 * s)) :
    R ^ (2 * σ) * E + R ^ ((d : ℝ) - 2 * s + 2 * σ) * T +
      R ^ ((d : ℝ) + 4 * s) ≤ (C₀ + C₁ + 1) * R ^ ((d : ℝ) + 2 * σ) := by
  have h₀ : R ^ (2 * σ) * E ≤ C₀ * R ^ ((d : ℝ) + 2 * σ) := by
    calc
      _ ≤ R ^ (2 * σ) * (C₀ * R ^ d) :=
        mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hR.le _)
      _ = _ := by rw [Real.rpow_add hR, Real.rpow_natCast]; ring
  have h₁ : R ^ ((d : ℝ) - 2 * s + 2 * σ) * T ≤ C₁ * R ^ ((d : ℝ) + 2 * σ) := by
    calc
      _ ≤ R ^ ((d : ℝ) - 2 * s + 2 * σ) * (C₁ * R ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hR.le _)
      _ = _ := by
        rw [← mul_assoc, mul_comm _ C₁, mul_assoc, ← Real.rpow_add hR]
        congr 2
        ring
  have h₂ : R ^ ((d : ℝ) + 4 * s) ≤ R ^ ((d : ℝ) + 2 * σ) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by linarith only [hσs, hs])
  calc
    _ ≤ C₀ * R ^ ((d : ℝ) + 2 * σ) + C₁ * R ^ ((d : ℝ) + 2 * σ) + R ^ ((d : ℝ) + 2 * σ) :=
      add_le_add (add_le_add h₀ h₁) h₂
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
