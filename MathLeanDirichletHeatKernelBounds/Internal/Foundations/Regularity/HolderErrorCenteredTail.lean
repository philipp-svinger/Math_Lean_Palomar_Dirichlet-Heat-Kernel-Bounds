/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderCenteredTail
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A physical-radius centered-tail estimate with a bounded additive error.

The near field retains separate `E` and `H r^gamma` contributions. The far
field retains the physical `r^(2*s)` decay of the original exterior tail.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

private theorem holder_error_div_rpow_le {v E H R gamma q : ℝ}
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hyp : 0 < R) (hb : v ≤ E + H * R ^ gamma) :
    ENNReal.ofReal (v / R ^ q) ≤
      ENNReal.ofReal E * ENNReal.ofReal (R ^ (-q)) +
        ENNReal.ofReal H * ENNReal.ofReal (R ^ (gamma - q)) := by
  have hreal : v / R ^ q ≤
      E * R ^ (-q) + H * R ^ (gamma - q) := by
    calc
      _ ≤ (E + H * R ^ gamma) / R ^ q :=
        div_le_div_of_nonneg_right hb (Real.rpow_nonneg hyp.le _)
      _ = E * (R ^ (0 : ℝ) / R ^ q) +
          H * (R ^ gamma / R ^ q) := by
        rw [add_div]
        rw [Real.rpow_zero]
        ring
      _ = _ := by
        have hpow0 : R ^ (0 : ℝ) / R ^ q =
            R ^ (-q) := by
          rw [← Real.rpow_sub hyp]
          congr 1
          ring
        have hpowγ : R ^ gamma / R ^ q =
            R ^ (gamma - q) := by
          rw [← Real.rpow_sub hyp]
        rw [hpow0, hpowγ]
  calc
    _ ≤ ENNReal.ofReal
        (E * R ^ (-q) + H * R ^ (gamma - q)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_add
        (mul_nonneg hE (Real.rpow_nonneg hyp.le _))
        (mul_nonneg hH (Real.rpow_nonneg hyp.le _)),
        ENNReal.ofReal_mul hE, ENNReal.ofReal_mul hH]

/-- A spatial Hölder estimate with an additive error on `ball x₀ L` controls
the centered tail at every `r ≤ L`, with its far part scaled by `r / L`. -/
theorem tail_sub_const_le_holder_error_centered_ratio (hd : 0 < d)
    {s gamma : ℝ} (hs : 0 < s) (_hgamma0 : 0 < gamma)
    (hgamma : gamma < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (u : Space d → ℝ) (c E H L r : ℝ),
      AEStronglyMeasurable u volume → 0 ≤ E → 0 ≤ H → 0 < L → 0 < r → r ≤ L →
      (∀ᵐ y ∂(volume.restrict (ball x₀ L)),
        |u y - c| ≤ E + H * ‖y - x₀‖ ^ gamma) →
      tail s L x₀ (fun z => u z.2) 0 < ∞ →
      tail s r x₀ (fun z => u z.2 - c) 0 ≤
        ENNReal.ofReal (C * (E + H * r ^ gamma +
          ((tail s L x₀ (fun z => u z.2) 0).toReal + |c|) * (r / L) ^ (2 * s))) := by
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let Kγ : ℝ := A / (2 * s - gamma)
  let K0 : ℝ := A / (2 * s)
  let C : ℝ := 1 + Kγ + K0
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
  have hKγ : 0 < Kγ := div_pos hA (sub_pos.mpr hgamma)
  have hK0 : 0 < K0 := div_pos hA (by linarith only [hs])
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ u c E H L r hu hE hH hL hr hrL hHolder hTail
  let B : ℝ := L ^ (-(2 * s))
  have hB : 0 < B := Real.rpow_pos_of_pos hL _
  let q : ℝ := (d : ℝ) + 2 * s
  let S : Set (Space d) := (ball x₀ r)ᶜ ∩ ball x₀ L
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|u y - c| / ‖y - x₀‖ ^ q)
  let T : ℝ≥0∞ := tail s L x₀ (fun z => u z.2) 0
  let I : ℝ≥0∞ := ∫⁻ y in (ball x₀ L)ᶜ,
    ENNReal.ofReal (|u y| / ‖y - x₀‖ ^ q)
  have hT : T < ∞ := hTail
  have hTailEq : T = ENNReal.ofReal (L ^ (2 * s)) * I := by
    simp only [T, tail, I, q]
  obtain ⟨hI, hIExact⟩ := finite_scaled_tail_lintegral hL hTailEq hT
  have hS : MeasurableSet S := measurableSet_ball.compl.inter measurableSet_ball
  have hqMeas : Measurable (fun y : Space d => ‖y - x₀‖ ^ q) := by fun_prop
  have huabs : AEMeasurable (fun y : Space d => |u y|) volume :=
    continuous_abs.measurable.comp_aemeasurable hu.aemeasurable
  have hOriginalInt : IntegrableOn
      (fun y => |u y| / ‖y - x₀‖ ^ q) (ball x₀ L)ᶜ volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (huabs.div hqMeas.aemeasurable).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa only [I, q, Pi.div_apply] using hI.ne
  have hzeroBelow : (0 : ℝ) < 2 * s := by linarith only [hs]
  have hRadγ : (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q))) =
      ENNReal.ofReal (Kγ * r ^ (gamma - 2 * s)) := by
    rw [show gamma - q = gamma - (d : ℝ) - 2 * s by dsimp [q]; ring]
    exact holder_centered_radial_lintegral hd hgamma hr x₀
  have hRad0_aux (R : ℝ) (hR : 0 < R) :
      (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-q))) =
        ENNReal.ofReal (K0 * R ^ (-(2 * s))) := by
    rw [show -q = 0 - (d : ℝ) - 2 * s by dsimp [q]; ring]
    simpa only [sub_zero, zero_sub, K0, A] using
      holder_centered_radial_lintegral hd hzeroBelow hR x₀
  have hRad0 := hRad0_aux r hr
  have hFarRad0 := hRad0_aux L hL
  have hNearPoint : ∀ᵐ y ∂(volume.restrict S),
      F y ≤ ENNReal.ofReal E * ENNReal.ofReal (‖y - x₀‖ ^ (-q)) +
        ENNReal.ofReal H * ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q)) := by
    have hHolderS := ae_restrict_of_ae_restrict_of_subset
      (show S ⊆ ball x₀ L from Set.inter_subset_right) hHolder
    filter_upwards [ae_restrict_mem hS, hHolderS] with y hy hb
    have hyn : r ≤ ‖y - x₀‖ := by
      simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hy.1
    have hyp : 0 < ‖y - x₀‖ := hr.trans_le hyn
    exact holder_error_div_rpow_le hE hH hyp hb
  have hPow0Meas : AEMeasurable
      (fun y : Space d => ENNReal.ofReal (‖y - x₀‖ ^ (-q)))
      (volume.restrict S) := by
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have hPowγMeas : AEMeasurable
      (fun y : Space d => ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q)))
      (volume.restrict S) := by
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have hNear : (∫⁻ y in S, F y) ≤ ENNReal.ofReal
      (E * (K0 * r ^ (-(2 * s))) + H * (Kγ * r ^ (gamma - 2 * s))) := by
    calc
      _ ≤ ∫⁻ y in S,
          (ENNReal.ofReal E * ENNReal.ofReal (‖y - x₀‖ ^ (-q)) +
            ENNReal.ofReal H * ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q))) :=
        lintegral_mono_ae hNearPoint
      _ = ENNReal.ofReal E * (∫⁻ y in S, ENNReal.ofReal (‖y - x₀‖ ^ (-q))) +
          ENNReal.ofReal H * (∫⁻ y in S,
            ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q))) := by
        rw [lintegral_add_left' (hPow0Meas.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal E *
          (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-q))) +
          ENNReal.ofReal H *
          (∫⁻ y in (ball x₀ r)ᶜ,
            ENNReal.ofReal (‖y - x₀‖ ^ (gamma - q))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (lintegral_mono_set Set.inter_subset_left) bot_le
        · exact mul_le_mul_of_nonneg_left
            (lintegral_mono_set Set.inter_subset_left) bot_le
      _ = _ := by
        rw [hRad0, hRadγ, ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul hH,
          ← ENNReal.ofReal_add
            (mul_nonneg hE (mul_nonneg hK0.le (Real.rpow_nonneg hr.le _)))
            (mul_nonneg hH (mul_nonneg hKγ.le
              (Real.rpow_nonneg hr.le _)))]
  have hFarConst : (∫⁻ y in (ball x₀ L)ᶜ,
      ENNReal.ofReal (|c| / ‖y - x₀‖ ^ q)) =
      ENNReal.ofReal (|c| * (K0 * B)) := by
    calc
      _ = ∫⁻ y in (ball x₀ L)ᶜ,
          ENNReal.ofReal |c| * ENNReal.ofReal (‖y - x₀‖ ^ (-q)) := by
        apply lintegral_congr_ae
        filter_upwards [] with y
        rw [Real.rpow_neg (norm_nonneg _),
          ← ENNReal.ofReal_mul (abs_nonneg c), div_eq_mul_inv]
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hFarRad0,
          ← ENNReal.ofReal_mul (abs_nonneg c)]
  have hFar : (∫⁻ y in (ball x₀ L)ᶜ, F y) ≤
      ENNReal.ofReal (B * T.toReal + |c| * (K0 * B)) := by
    have h := lintegral_abs_sub_const_div_le (volume.restrict (ball x₀ L)ᶜ)
      u (fun y => ‖y - x₀‖ ^ q) c
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      hOriginalInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    change (∫⁻ y in (ball x₀ L)ᶜ, F y) ≤ I + _ at h
    rw [hIExact, hFarConst, ← ENNReal.ofReal_add
      (mul_nonneg hB.le ENNReal.toReal_nonneg)
      (mul_nonneg (abs_nonneg c) (mul_nonneg hK0.le hB.le))] at h
    exact h
  have hFarSet : (ball x₀ r)ᶜ \ ball x₀ L = (ball x₀ L)ᶜ := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    constructor
    · exact fun h => h.2
    · exact fun hy => ⟨fun hyr => hy (ball_subset_ball hrL hyr), hy⟩
  have hSplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) (B := ball x₀ L)
    F (ball x₀ r)ᶜ measurableSet_ball
  rw [hFarSet] at hSplit
  have hNearReal : 0 ≤ E * (K0 * r ^ (-(2 * s))) +
      H * (Kγ * r ^ (gamma - 2 * s)) := by positivity
  have hRaw : (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤ ENNReal.ofReal
      (E * (K0 * r ^ (-(2 * s))) + H * (Kγ * r ^ (gamma - 2 * s)) +
        B * T.toReal + |c| * (K0 * B)) := by
    rw [← hSplit]
    calc
      _ ≤ ENNReal.ofReal
            (E * (K0 * r ^ (-(2 * s))) + H * (Kγ * r ^ (gamma - 2 * s))) +
          ENNReal.ofReal (B * T.toReal + |c| * (K0 * B)) := add_le_add hNear hFar
      _ = _ := by rw [← ENNReal.ofReal_add hNearReal (by positivity)]; ring_nf
  have hPower0 : r ^ (2 * s) * r ^ (-(2 * s)) = 1 := by
    rw [← Real.rpow_add hr]
    simp
  have hPowerγ : r ^ (2 * s) * r ^ (gamma - 2 * s) = r ^ gamma := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hScaledRaw : r ^ (2 * s) *
      (E * (K0 * r ^ (-(2 * s))) + H * (Kγ * r ^ (gamma - 2 * s)) +
        B * T.toReal + |c| * (K0 * B)) =
      E * K0 + H * Kγ * r ^ gamma + B * T.toReal * r ^ (2 * s) +
        |c| * (K0 * B) * r ^ (2 * s) := by
    calc
      _ = E * K0 * (r ^ (2 * s) * r ^ (-(2 * s))) +
          H * Kγ * (r ^ (2 * s) * r ^ (gamma - 2 * s)) +
          B * T.toReal * r ^ (2 * s) + |c| * (K0 * B) * r ^ (2 * s) := by ring
      _ = _ := by rw [hPower0, hPowerγ]; ring
  have hK0C : K0 ≤ C := by dsimp [C]; linarith only [hKγ]
  have hKγC : Kγ ≤ C := by dsimp [C]; linarith only [hK0]
  have hOneC : 1 ≤ C := by dsimp [C]; linarith only [hK0, hKγ]
  have hRatio : (r / L) ^ (2 * s) = B * r ^ (2 * s) := by
    rw [Real.div_rpow hr.le hL.le, show B = L ^ (-(2 * s)) from rfl,
      Real.rpow_neg hL.le, div_eq_mul_inv, mul_comm]
  have hCoeff : E * K0 + H * Kγ * r ^ gamma +
      B * T.toReal * r ^ (2 * s) + |c| * (K0 * B) * r ^ (2 * s) ≤
      C * (E + H * r ^ gamma + (T.toReal + |c|) * (r / L) ^ (2 * s)) := by
    have h1 := mul_le_mul_of_nonneg_right hK0C hE
    have h2 := mul_le_mul_of_nonneg_right hKγC
      (mul_nonneg hH (Real.rpow_nonneg hr.le gamma))
    have h3 := mul_le_mul_of_nonneg_right hOneC
      (show 0 ≤ T.toReal * (r / L) ^ (2 * s) by positivity)
    have h4 := mul_le_mul_of_nonneg_right hK0C
      (show 0 ≤ |c| * (r / L) ^ (2 * s) by positivity)
    rw [hRatio] at h3 h4 ⊢
    linarith only [h1, h2, h3, h4]
  change ENNReal.ofReal (r ^ (2 * s)) *
      (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤ _
  calc
    _ ≤ ENNReal.ofReal (r ^ (2 * s)) * ENNReal.ofReal
        (E * (K0 * r ^ (-(2 * s))) + H * (Kγ * r ^ (gamma - 2 * s)) +
          B * T.toReal + |c| * (K0 * B)) :=
      mul_le_mul_of_nonneg_left hRaw bot_le
    _ = ENNReal.ofReal
        (E * K0 + H * Kγ * r ^ gamma + B * T.toReal * r ^ (2 * s) +
          |c| * (K0 * B) * r ^ (2 * s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      rw [hScaledRaw]
    _ ≤ ENNReal.ofReal
        (C * (E + H * r ^ gamma + (T.toReal + |c|) * (r / L) ^ (2 * s))) :=
      ENNReal.ofReal_le_ofReal hCoeff

/-- The centered-tail bound with the far comparison radius fixed before the
data and its factor absorbed into the constant. -/
theorem tail_sub_const_le_holder_error_centered_radius (hd : 0 < d)
    {s gamma : ℝ} (hs : 0 < s) (hgamma0 : 0 < gamma)
    (hgamma : gamma < 2 * s) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (u : Space d → ℝ) (c E H r : ℝ),
      AEStronglyMeasurable u volume → 0 ≤ E → 0 ≤ H → 0 < r → r ≤ L →
      (∀ᵐ y ∂(volume.restrict (ball x₀ L)),
        |u y - c| ≤ E + H * ‖y - x₀‖ ^ gamma) →
      tail s L x₀ (fun z => u z.2) 0 < ∞ →
      tail s r x₀ (fun z => u z.2 - c) 0 ≤
        ENNReal.ofReal (C * (E + H * r ^ gamma +
          (tail s L x₀ (fun z => u z.2) 0).toReal * r ^ (2 * s) +
          |c| * r ^ (2 * s))) := by
  obtain ⟨C, hC, hBound⟩ := tail_sub_const_le_holder_error_centered_ratio hd hs hgamma0 hgamma
  let B := max 1 (L ^ (-(2 * s)))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨C * B, mul_pos hC (zero_lt_one.trans_le hB), ?_⟩
  intro x₀ u c E H r hu hE hH hr hrL hNear hTail
  refine (hBound x₀ u c E H L r hu hE hH hL hr hrL hNear hTail).trans ?_
  rw [Real.div_rpow hr.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  let T := (tail s L x₀ (fun z => u z.2) 0).toReal
  have hNear' : E + H * r ^ gamma ≤ B * (E + H * r ^ gamma) :=
    le_mul_of_one_le_left (by positivity) hB
  have hFar : (T + |c|) * r ^ (2 * s) * L ^ (-(2 * s)) ≤
      (T + |c|) * r ^ (2 * s) * B :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by dsimp only [T]; positivity)
  change E + H * r ^ gamma + (T + |c|) * (r ^ (2 * s) * L ^ (-(2 * s))) ≤
    B * (E + H * r ^ gamma + T * r ^ (2 * s) + |c| * r ^ (2 * s))
  linarith only [hNear', hFar]

end MathLeanDirichletHeatKernelBounds.Internal
