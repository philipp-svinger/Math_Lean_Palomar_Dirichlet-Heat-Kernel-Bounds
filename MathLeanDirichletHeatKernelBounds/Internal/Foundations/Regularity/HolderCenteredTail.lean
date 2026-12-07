/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A spatial Hölder bound on a unit ball and a finite exterior tail control the centered ordinary
tail at smaller radii. See term `A₂,₂` in `Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- The ordinary exterior power is integrable before its radial moment is
used. The denominator is `2*s-alpha`, so there is no lower bound on `s`
beyond positivity, and no assumption `2*s < d`. -/
theorem holder_centered_radial_moment (hd : 0 < d) {s alpha r : ℝ}
    (ha : alpha < 2 * s) (hr : 0 < r) (x₀ : Space d) :
    IntegrableOn (fun y : Space d => ‖y - x₀‖ ^ (alpha - (d : ℝ) - 2 * s))
      (ball x₀ r)ᶜ volume ∧
    (∫ y : Space d in (ball x₀ r)ᶜ,
      ‖y - x₀‖ ^ (alpha - (d : ℝ) - 2 * s)) =
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (r ^ (alpha - 2 * s) / (2 * s - alpha)) := by
  have he : alpha - (d : ℝ) - 2 * s < -(d : ℝ) := by linarith only [ha]
  refine ⟨integrableOn_norm_rpow_compl_ball hd he x₀ hr, ?_⟩
  rw [integral_norm_rpow_compl_ball hd he x₀ hr]
  have hnum : (d : ℝ) + (alpha - (d : ℝ) - 2 * s) = alpha - 2 * s := by ring
  have hden : -(d : ℝ) - (alpha - (d : ℝ) - 2 * s) = 2 * s - alpha := by ring
  rw [hnum, hden]

/-- The exterior radial moment in the extended integral used by the tail. -/
theorem holder_centered_radial_lintegral (hd : 0 < d) {s alpha r : ℝ}
    (ha : alpha < 2 * s) (hr : 0 < r) (x₀ : Space d) :
    (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (alpha - (d : ℝ) - 2 * s))) =
      ENNReal.ofReal ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) /
        (2 * s - alpha) * r ^ (alpha - 2 * s)) := by
  obtain ⟨hInt, hReal⟩ := holder_centered_radial_moment hd ha hr x₀
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _), hReal]
  congr 1
  ring

/-- Removing the radius factor from a finite tail retains its literal integral. -/
theorem finite_scaled_tail_lintegral {s L : ℝ} (hL : 0 < L) {T I : ℝ≥0∞}
    (hTailEq : T = ENNReal.ofReal (L ^ (2 * s)) * I) (hT : T < ∞) :
    I < ∞ ∧ I = ENNReal.ofReal (L ^ (-(2 * s)) * T.toReal) := by
  have hTailFactor : 0 < ENNReal.ofReal (L ^ (2 * s)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _)
  have hI : I < ∞ := by
    rw [hTailEq, ENNReal.mul_lt_top_iff] at hT
    rcases hT with ⟨_, hfin⟩ | hzero | hzero
    · exact hfin
    · exact False.elim (hTailFactor.ne' hzero)
    · simp [hzero]
  refine ⟨hI, ?_⟩
  have hcancel : L ^ (-(2 * s)) * L ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hL]
    simp
  rw [← ENNReal.ofReal_toReal hI.ne, hTailEq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _), ← mul_assoc, hcancel, one_mul]

/-- The additive cost of subtracting a constant in an exterior weighted integral. -/
theorem lintegral_abs_sub_const_div_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f D : X → ℝ) (c : ℝ) (hD : ∀ x, 0 ≤ D x)
    (hf : AEMeasurable (fun x => ENNReal.ofReal (|f x| / D x)) μ) :
    (∫⁻ x, ENNReal.ofReal (|f x - c| / D x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (|f x| / D x) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (|c| / D x) ∂μ := by
  rw [← lintegral_add_left' hf]
  apply lintegral_mono
  intro y
  have habs : |f y - c| ≤ |f y| + |c| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (f y) c
  apply (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right habs (hD y))).trans_eq
  rw [add_div, ENNReal.ofReal_add (div_nonneg (abs_nonneg _) (hD y))
    (div_nonneg (abs_nonneg _) (hD y))]

/-- An almost-everywhere spatial Hölder bound on the unit ball and a finite exterior tail give
weighted integrability and a quantitative tail bound at each smaller radius. -/
theorem tail_sub_const_le_holder_centered (hd : 0 < d)
    {s alpha : ℝ} (hs : 0 < s) (_hs1 : s < 1)
    (_ha0 : 0 < alpha) (ha : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (f : Space d → ℝ) (c H r : ℝ),
      AEStronglyMeasurable f volume → 0 ≤ H → 0 < r → r ≤ 1 →
      (∀ᵐ y ∂(volume.restrict (ball x₀ 1)),
        |f y - c| ≤ H * ‖y - x₀‖ ^ alpha) →
      tail s 1 x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn
        (fun y => |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (ball x₀ r)ᶜ volume ∧
      tail s r x₀ (fun z => f z.2 - c) 0 ≤
        ENNReal.ofReal
          (C * (H + (tail s 1 x₀ (fun z => f z.2) 0).toReal + |c|) * r ^ alpha) := by
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let Ka : ℝ := A / (2 * s - alpha)
  let K0 : ℝ := A / (2 * s)
  let C : ℝ := 1 + Ka + K0
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
  have hKa : 0 < Ka := div_pos hA (sub_pos.mpr ha)
  have hK0 : 0 < K0 := div_pos hA (by linarith only [hs])
  have hC : 0 < C := by dsimp [C]; linarith only [hKa, hK0]
  refine ⟨C, hC, ?_⟩
  intro x₀ f c H r hf hH hr hr1 hHolder hTail
  let q : ℝ := (d : ℝ) + 2 * s
  let a : ℝ := alpha - (d : ℝ) - 2 * s
  let S : Set (Space d) := (ball x₀ r)ᶜ ∩ ball x₀ 1
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|f y - c| / ‖y - x₀‖ ^ q)
  let T : ℝ≥0∞ := tail s 1 x₀ (fun z => f z.2) 0
  have hT : T < ∞ := hTail
  have hS : MeasurableSet S := measurableSet_ball.compl.inter measurableSet_ball
  have hqMeas : Measurable (fun y : Space d => ‖y - x₀‖ ^ q) := by fun_prop
  have hfabs : AEMeasurable (fun y : Space d => |f y|) volume :=
    continuous_abs.measurable.comp_aemeasurable hf.aemeasurable
  have hsubabs : AEMeasurable (fun y : Space d => |f y - c|) volume :=
    continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable.sub aemeasurable_const)
  have hOriginalInt : IntegrableOn
      (fun y => |f y| / ‖y - x₀‖ ^ q) (ball x₀ 1)ᶜ volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hfabs.div hqMeas.aemeasurable).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa only [T, tail, Real.one_rpow, ENNReal.ofReal_one, one_mul, q, Pi.div_apply] using hT.ne
  -- Ordinary radial integrability precedes every estimate with that power.
  obtain ⟨hRadInt, hRadReal⟩ := holder_centered_radial_moment hd ha hr x₀
  obtain ⟨hZeroInt, hZeroReal⟩ :=
    holder_centered_radial_moment hd (show (0 : ℝ) < 2 * s by linarith only [hs])
      (show (0 : ℝ) < 1 by norm_num) x₀
  have hRad : (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ a)) =
      ENNReal.ofReal (Ka * r ^ (alpha - 2 * s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hRadInt
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _),
      hRadReal]
    congr 1
    dsimp [Ka, A]
    ring
  have hZero : (∫⁻ y in (ball x₀ 1)ᶜ,
      ENNReal.ofReal (‖y - x₀‖ ^ (-q))) = ENNReal.ofReal K0 := by
    have he : (0 : ℝ) - (d : ℝ) - 2 * s = -q := by dsimp [q]; ring
    rw [← he, ← ofReal_integral_eq_lintegral_ofReal hZeroInt
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _),
      hZeroReal]
    simp only [Real.one_rpow, sub_zero]
    congr 1
    dsimp [K0, A]
    ring
  have hNearPoint : ∀ᵐ y ∂(volume.restrict S),
      F y ≤ ENNReal.ofReal H * ENNReal.ofReal (‖y - x₀‖ ^ a) := by
    have hHolderS := ae_restrict_of_ae_restrict_of_subset
      (show S ⊆ ball x₀ 1 from Set.inter_subset_right) hHolder
    filter_upwards [ae_restrict_mem hS, hHolderS] with y hy hb
    have hyn : r ≤ ‖y - x₀‖ := by
      simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hy.1
    have hyp : 0 < ‖y - x₀‖ := hr.trans_le hyn
    have he : a = alpha - q := by dsimp [a, q]; ring
    have hreal : |f y - c| / ‖y - x₀‖ ^ q ≤ H * ‖y - x₀‖ ^ a := by
      rw [he, Real.rpow_sub hyp]
      calc
        _ ≤ (H * ‖y - x₀‖ ^ alpha) / ‖y - x₀‖ ^ q :=
          div_le_div_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_mul hH)
  have hNear : (∫⁻ y in S, F y) ≤
      ENNReal.ofReal (H * (Ka * r ^ (alpha - 2 * s))) := by
    calc
      _ ≤ ∫⁻ y in S, ENNReal.ofReal H * ENNReal.ofReal (‖y - x₀‖ ^ a) :=
        lintegral_mono_ae hNearPoint
      _ = ENNReal.ofReal H * (∫⁻ y in S, ENNReal.ofReal (‖y - x₀‖ ^ a)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal H *
          (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ a)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set Set.inter_subset_left) bot_le
      _ = _ := by rw [hRad, ← ENNReal.ofReal_mul hH]
  have hFar : (∫⁻ y in (ball x₀ 1)ᶜ, F y) ≤
      ENNReal.ofReal (T.toReal + |c| * K0) := by
    have hConst : (∫⁻ y in (ball x₀ 1)ᶜ,
        ENNReal.ofReal (|c| / ‖y - x₀‖ ^ q)) = ENNReal.ofReal (|c| * K0) := by
      calc
        _ = ∫⁻ y in (ball x₀ 1)ᶜ,
            ENNReal.ofReal |c| * ENNReal.ofReal (‖y - x₀‖ ^ (-q)) := by
          apply lintegral_congr_ae
          filter_upwards [] with y
          rw [Real.rpow_neg (norm_nonneg _),
            ← ENNReal.ofReal_mul (abs_nonneg c), div_eq_mul_inv]
        _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hZero,
            ← ENNReal.ofReal_mul (abs_nonneg c)]
    calc
      _ ≤ ∫⁻ y in (ball x₀ 1)ᶜ,
          (ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q) +
            ENNReal.ofReal (|c| / ‖y - x₀‖ ^ q)) := by
        apply lintegral_mono
        intro y
        have habs : |f y - c| ≤ |f y| + |c| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (f y) c
        apply (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right habs
            (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq
        rw [add_div, ENNReal.ofReal_add
          (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
      _ = T + ENNReal.ofReal (|c| * K0) := by
        have hm : AEMeasurable
            (fun y => ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q))
            (volume.restrict (ball x₀ 1)ᶜ) := by
          exact hOriginalInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        rw [lintegral_add_left' hm, hConst]
        congr 1
        simp only [T, tail, Real.one_rpow, ENNReal.ofReal_one, one_mul, q]
      _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
          (mul_nonneg (abs_nonneg _) hK0.le), ENNReal.ofReal_toReal hT.ne]
  have hFarSet : (ball x₀ r)ᶜ \ ball x₀ 1 = (ball x₀ 1)ᶜ := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    constructor
    · exact fun h => h.2
    · exact fun hy => ⟨fun hyr => hy (ball_subset_ball hr1 hyr), hy⟩
  have hSplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) (B := ball x₀ 1)
    F (ball x₀ r)ᶜ measurableSet_ball
  rw [hFarSet] at hSplit
  have hRaw : (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤
      ENNReal.ofReal (H * (Ka * r ^ (alpha - 2 * s)) + T.toReal + |c| * K0) := by
    rw [← hSplit]
    calc
      _ ≤ ENNReal.ofReal (H * (Ka * r ^ (alpha - 2 * s))) +
          ENNReal.ofReal (T.toReal + |c| * K0) := add_le_add hNear hFar
      _ = _ := by
        rw [← ENNReal.ofReal_add
          (mul_nonneg hH (mul_nonneg hKa.le (Real.rpow_nonneg hr.le _)))
          (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg _) hK0.le))]
        congr 1
        ring
  have hShiftInt : IntegrableOn
      (fun y => |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
      (ball x₀ r)ᶜ volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hsubabs.div hqMeas.aemeasurable).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp
    exact (lt_of_le_of_lt hRaw ENNReal.ofReal_lt_top).ne
  refine ⟨hShiftInt, ?_⟩
  have hScale : r ^ (2 * s) * r ^ (alpha - 2 * s) = r ^ alpha := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hPowers : r ^ (2 * s) ≤ r ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 ha.le
  have hCoeff : H * Ka + (T.toReal + |c| * K0) ≤
      C * (H + T.toReal + |c|) := by
    have h1 : Ka ≤ C := by dsimp [C]; linarith only [hK0]
    have h2 : (1 : ℝ) ≤ C := by dsimp [C]; linarith only [hKa, hK0]
    have h3 : K0 ≤ C := by dsimp [C]; linarith only [hKa]
    have hH' := mul_le_mul_of_nonneg_right h1 hH
    have hT' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ T.toReal from ENNReal.toReal_nonneg)
    have hc' := mul_le_mul_of_nonneg_right h3 (abs_nonneg c)
    nlinarith only [hH', hT', hc']
  change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤ _
  calc
    _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
        ENNReal.ofReal (H * (Ka * r ^ (alpha - 2 * s)) + T.toReal + |c| * K0) :=
      mul_le_mul_of_nonneg_left hRaw bot_le
    _ = ENNReal.ofReal
        (H * Ka * r ^ alpha + (T.toReal + |c| * K0) * r ^ (2 * s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      calc
        _ = H * Ka * (r ^ (2 * s) * r ^ (alpha - 2 * s)) +
            (T.toReal + |c| * K0) * r ^ (2 * s) := by ring
        _ = _ := by rw [hScale]
    _ ≤ ENNReal.ofReal ((H * Ka + (T.toReal + |c| * K0)) * r ^ alpha) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H * Ka * r ^ alpha + (T.toReal + |c| * K0) * r ^ alpha :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hPowers
            (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (abs_nonneg c) hK0.le)))
        _ = _ := by ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hr.le _))

end MathLeanDirichletHeatKernelBounds.Internal
