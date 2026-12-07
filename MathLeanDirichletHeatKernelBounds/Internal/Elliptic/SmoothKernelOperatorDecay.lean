/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelReferenceTest
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CompactTestKernelFarDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Global decay and measurability of smooth test operator integrals, uniformly
in the actual elliptic kernel with a fixed upper ellipticity constant. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A smooth compactly supported test produces a uniform global decay constant
before the actual kernel. Measurability and absolute integrability of each
symmetric operator integral are also produced. -/
theorem smooth_compact_kernel_operator_decay
    {d : ℕ} (hd : 0 < d) {s upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hupper : 0 < upper) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lower : ℝ), 0 < lower → lower ≤ upper →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        Measurable (fun x : Space d => ∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) ∧
        ∀ x : Space d,
          Integrable (fun h : Space d =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) volume ∧
          |∫ h : Space d,
            (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤
            C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  let ν : Measure (Space d) := (volume : Measure (Space d)).withDensity
    (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
  have : IsFiniteMeasure ν := isFiniteMeasure_radialKernelReferenceMeasure hd hs0 hs1
  obtain ⟨Q, hQ0, hQ⟩ :=
    smooth_compact_symmetric_second_difference_quotient_bound φ hφ hcompact
  obtain ⟨R, hR, F, hF0, hfar⟩ :=
    compactTest_kernel_far_decay hd hs0 hupper φ hφ.continuous hcompact
  let B : ℝ := (Q * upper) * ν.real Set.univ
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hQ0 hupper.le) measureReal_nonneg
  let D : ℝ := (d : ℝ) + 2 * s
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨F + B * (1 + 2 * R) ^ D, by positivity, ?_⟩
  intro lower hlower hlowerupper K0 hK
  have hφmeas : Measurable φ := hφ.continuous.measurable
  have hslice : Measurable (fun h : Space d => K0 0 h) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    exact hK.1.comp hmap
  have hjoint : Measurable (fun z : Space d × Space d =>
      (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) * (K0 0 z.2).toReal) := by
    fun_prop
  refine ⟨hjoint.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  intro x
  have hpair := actual_smooth_symmetric_kernel_pairing hd hs0 hs1 K0 hK
    hlower hlowerupper φ hφ hcompact x
  refine ⟨hpair.1, ?_⟩
  have hnear : |∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤ B := by
    rw [hpair.2.2]
    have hb := normalizedKernelDensity_ae_bounds hd hs0 hs1 K0 hK hlower hlowerupper
    have hnorm : ∀ᵐ h ∂ν,
        ‖((2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)) *
          ((K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))‖ ≤ Q * upper := by
      filter_upwards [hb.1, hb.2] with h hlo hhi
      have hrho0 : 0 ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) :=
        hlower.le.trans hlo
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrho0]
      exact mul_le_mul (hQ x h) hhi hrho0 hQ0
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hnorm
  have hden : 0 < (1 + ‖x‖) ^ D := Real.rpow_pos_of_pos (by positivity) _
  by_cases hx : 2 * R ≤ ‖x‖
  · exact (hfar lower K0 hK x hx).2.trans
      (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hden.le)
  · have hbase : 1 + ‖x‖ ≤ 1 + 2 * R := by linarith
    have hp : (1 + ‖x‖) ^ D ≤ (1 + 2 * R) ^ D :=
      Real.rpow_le_rpow (by positivity) hbase hD0
    apply (le_div_iff₀ hden).mpr
    calc
      |∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| *
          (1 + ‖x‖) ^ D ≤ B * (1 + ‖x‖) ^ D :=
        mul_le_mul_of_nonneg_right hnear hden.le
      _ ≤ B * (1 + 2 * R) ^ D := mul_le_mul_of_nonneg_left hp hB0
      _ ≤ F + B * (1 + 2 * R) ^ D := le_add_of_nonneg_left hF0

end MathLeanDirichletHeatKernelBounds.Internal
