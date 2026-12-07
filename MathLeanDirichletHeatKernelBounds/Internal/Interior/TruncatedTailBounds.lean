/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform ordinary-tail bound for the positive truncation of a shifted
function. The dimensional radial constant is independent of the radius and
center. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The ordinary tail of a nonnegative spatial constant has the exact radial
value, independent of its radius, center, and time. -/
theorem ordinaryTail_constant_eq {d : ℕ} (hd : 0 < d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (x₀ : Space d) (M : ℝ) (hM : 0 ≤ M)
    (t : ℝ) :
    tail s R x₀ (fun _ : SpaceTime d => M) t =
      ENNReal.ofReal
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * M) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  have ha : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith
  have hkernel :
      (∫⁻ y in (ball x₀ R)ᶜ,
        ENNReal.ofReal (M / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) =
        ENNReal.ofReal M * ENNReal.ofReal
          ((d : ℝ) * V * (R ^ (-2 * s) / (2 * s))) := by
    calc
      _ = ∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal M *
            ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
        have hdist : 0 < ‖y - x₀‖ := by
          have hnot : ¬ ‖y - x₀‖ < R := by
            simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy
          exact lt_of_lt_of_le hR (le_of_not_gt hnot)
        have hexp : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
        have hpow : ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s) =
            1 / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := by
          rw [hexp, Real.rpow_neg hdist.le, one_div]
        have hreal : M / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) =
            M * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s) := by
          rw [hpow]
          ring
        calc
          _ = ENNReal.ofReal
              (M * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s)) :=
                congrArg ENNReal.ofReal hreal
          _ = _ := ENNReal.ofReal_mul hM
      _ = ENNReal.ofReal M *
          (∫⁻ y in (ball x₀ R)ᶜ,
            ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal M * ENNReal.ofReal
          ((d : ℝ) * V * (R ^ (-2 * s) / (2 * s))) := by
        rw [lintegral_norm_rpow_compl_ball hd ha x₀ hR]
        congr 1
        have hnum : (d : ℝ) + (-(d : ℝ) - 2 * s) = -2 * s := by ring
        have hden : -(d : ℝ) - (-(d : ℝ) - 2 * s) = 2 * s := by ring
        rw [hnum, hden]
  have hcancel : R ^ (2 * s) * R ^ (-2 * s) = 1 := by
    rw [← Real.rpow_add hR]
    simp
  unfold tail
  dsimp only
  rw [abs_of_nonneg hM, hkernel, ← ENNReal.ofReal_mul hM,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  congr 1
  calc
    R ^ (2 * s) * (M * ((d : ℝ) * V * (R ^ (-2 * s) / (2 * s))) ) =
        M * ((d : ℝ) * V / (2 * s)) * (R ^ (2 * s) * R ^ (-2 * s)) := by ring
    _ = M * ((d : ℝ) * V / (2 * s)) := by rw [hcancel, mul_one]
    _ = ((d : ℝ) * V / (2 * s)) * M := by ring

/-- Shifting the positive truncation by `M` adds at most the uniform radial
tail of that constant to the tail of the negative part. No measurability,
integrability, or finiteness assumption on the original function is needed. -/
theorem ordinaryTail_positivePart_sub_le_negativePart_add_constant
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ), 0 < R → ∀ (x₀ : Space d) (M : ℝ), 0 ≤ M →
        ∀ (u : SpaceTime d → ℝ) (t : ℝ),
          tail s R x₀ (fun z => positivePart (M - u z)) t ≤
            tail s R x₀ (fun z => negativePart (u z)) t + ENNReal.ofReal (C * M) := by
  let C : ℝ :=
    (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (mul_pos (by norm_num) hs)
  refine ⟨C, hC, ?_⟩
  intro R hR x₀ M hM u t
  let p : ℝ := (d : ℝ) + 2 * s
  have hkernel_nonneg (y : Space d) :
      0 ≤ ‖y - x₀‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hparts (y : Space d) :
      |positivePart (M - u (t, y))| ≤ negativePart (u (t, y)) + M := by
    change |max (M - u (t, y)) 0| ≤ max (-u (t, y)) 0 + M
    rw [abs_of_nonneg (le_max_right (M - u (t, y)) 0)]
    apply max_le
    · linarith [le_max_left (-u (t, y)) 0]
    · exact add_nonneg (le_max_right (-u (t, y)) 0) hM
  have hpoint (y : Space d) :
      ENNReal.ofReal
          (|positivePart (M - u (t, y))| / ‖y - x₀‖ ^ p) ≤
        ENNReal.ofReal (M / ‖y - x₀‖ ^ p) +
          ENNReal.ofReal (negativePart (u (t, y)) / ‖y - x₀‖ ^ p) := by
    have hsplit :
        ENNReal.ofReal ((negativePart (u (t, y)) + M) / ‖y - x₀‖ ^ p) =
          ENNReal.ofReal (M / ‖y - x₀‖ ^ p) +
            ENNReal.ofReal (negativePart (u (t, y)) / ‖y - x₀‖ ^ p) := by
      rw [add_comm (negativePart (u (t, y))) M, add_div]
      exact ENNReal.ofReal_add (div_nonneg hM (hkernel_nonneg y))
        (div_nonneg (le_max_right (-u (t, y)) 0) (hkernel_nonneg y))
    calc
      _ ≤ ENNReal.ofReal
          ((negativePart (u (t, y)) + M) / ‖y - x₀‖ ^ p) :=
        ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hparts y) (hkernel_nonneg y))
      _ = _ := hsplit
  have hconstantMeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (M / ‖y - x₀‖ ^ p)) := by
    have hden : Measurable (fun y : Space d => ‖y - x₀‖ ^ p) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (measurable_const.div hden)
  have hlintegral :
      (∫⁻ y in (ball x₀ R)ᶜ,
        ENNReal.ofReal (|positivePart (M - u (t, y))| / ‖y - x₀‖ ^ p)) ≤
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (M / ‖y - x₀‖ ^ p)) +
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (negativePart (u (t, y)) / ‖y - x₀‖ ^ p)) := by
    calc
      _ ≤ ∫⁻ y in (ball x₀ R)ᶜ,
          (ENNReal.ofReal (M / ‖y - x₀‖ ^ p) +
            ENNReal.ofReal (negativePart (u (t, y)) / ‖y - x₀‖ ^ p)) :=
        lintegral_mono hpoint
      _ = _ := by rw [lintegral_add_left hconstantMeas]
  calc
    tail s R x₀ (fun z => positivePart (M - u z)) t ≤
        tail s R x₀ (fun z => negativePart (u z)) t +
          tail s R x₀ (fun _ : SpaceTime d => M) t := by
      unfold tail
      calc
        _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
            ((∫⁻ y in (ball x₀ R)ᶜ,
                ENNReal.ofReal (M / ‖y - x₀‖ ^ p)) +
              ∫⁻ y in (ball x₀ R)ᶜ,
                ENNReal.ofReal (negativePart (u (t, y)) / ‖y - x₀‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hlintegral bot_le
        _ = _ := by
          have hneg (y : Space d) : 0 ≤ negativePart (u (t, y)) := le_max_right _ _
          simp only [abs_of_nonneg hM, abs_of_nonneg (hneg _)]
          dsimp only [p]
          rw [mul_add]
          ac_rfl
    _ = tail s R x₀ (fun z => negativePart (u z)) t +
        ENNReal.ofReal (C * M) := by
      rw [ordinaryTail_constant_eq hd hs hR x₀ M hM t]

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
