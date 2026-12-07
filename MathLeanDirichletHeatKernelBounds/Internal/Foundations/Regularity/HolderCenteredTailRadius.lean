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
import Mathlib.Tactic.NormNum

/-! A spatial Hölder bound on any fixed-radius ball and a finite exterior tail control the
centered ordinary tail at smaller radii. See term `A₂,₂` in `Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- An almost-everywhere spatial Hölder bound on the data ball and a finite exterior tail give
weighted integrability and a quantitative bound at each smaller radius. The constant may depend on
the data radius. -/
theorem tail_sub_const_le_holder_centered_radius (hd : 0 < d)
    {s alpha : ℝ} (hs : 0 < s) (_hs1 : s < 1)
    (_ha0 : 0 < alpha) (ha : alpha < 2 * s)
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (f : Space d → ℝ) (c H r : ℝ),
      AEStronglyMeasurable f volume → 0 ≤ H → 0 < r → r ≤ min L 1 →
      (∀ᵐ y ∂(volume.restrict (ball x₀ L)),
        |f y - c| ≤ H * ‖y - x₀‖ ^ alpha) →
      tail s L x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn
        (fun y => |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (ball x₀ r)ᶜ volume ∧
      tail s r x₀ (fun z => f z.2 - c) 0 ≤
        ENNReal.ofReal
          (C * (H + (tail s L x₀ (fun z => f z.2) 0).toReal + |c|) * r ^ alpha) := by
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let Ka : ℝ := A / (2 * s - alpha)
  let K0 : ℝ := A / (2 * s)
  let B : ℝ := L ^ (-2 * s)
  let C : ℝ := 1 + Ka + B * (1 + K0)
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)
  have hKa : 0 < Ka := div_pos hA (sub_pos.mpr ha)
  have hK0 : 0 < K0 := div_pos hA (by linarith only [hs])
  have hB : 0 < B := by
    dsimp [B]
    exact Real.rpow_pos_of_pos hL _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ f c H r hf hH hr hrMin hHolder hTail
  have hrL : r ≤ L := le_min_iff.mp hrMin |>.1
  have hr1 : r ≤ 1 := le_min_iff.mp hrMin |>.2
  let q : ℝ := (d : ℝ) + 2 * s
  let a : ℝ := alpha - (d : ℝ) - 2 * s
  let S : Set (Space d) := (ball x₀ r)ᶜ ∩ ball x₀ L
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|f y - c| / ‖y - x₀‖ ^ q)
  let T : ℝ≥0∞ := tail s L x₀ (fun z => f z.2) 0
  let I : ℝ≥0∞ := ∫⁻ y in (ball x₀ L)ᶜ,
    ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q)
  have hT : T < ∞ := hTail
  have hTailEq : T = ENNReal.ofReal (L ^ (2 * s)) * I := by
    simp only [T, tail, I, q]
  obtain ⟨hI, hIExact'⟩ := finite_scaled_tail_lintegral hL hTailEq hT
  have hIExact : I = ENNReal.ofReal (B * T.toReal) := by
    simpa only [B, neg_mul] using hIExact'
  have hS : MeasurableSet S := measurableSet_ball.compl.inter measurableSet_ball
  have hqMeas : Measurable (fun y : Space d => ‖y - x₀‖ ^ q) := by fun_prop
  have hfabs : AEMeasurable (fun y : Space d => |f y|) volume :=
    continuous_abs.measurable.comp_aemeasurable hf.aemeasurable
  have hsubabs : AEMeasurable (fun y : Space d => |f y - c|) volume :=
    continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable.sub aemeasurable_const)
  have hOriginalInt : IntegrableOn
      (fun y => |f y| / ‖y - x₀‖ ^ q) (ball x₀ L)ᶜ volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hfabs.div hqMeas.aemeasurable).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun y =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa only [I, q, Pi.div_apply] using hI.ne
  have hRad : (∫⁻ y in (ball x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ a)) =
      ENNReal.ofReal (Ka * r ^ (alpha - 2 * s)) :=
    holder_centered_radial_lintegral hd ha hr x₀
  have hZero : (∫⁻ y in (ball x₀ L)ᶜ,
      ENNReal.ofReal (‖y - x₀‖ ^ (-q))) = ENNReal.ofReal (K0 * B) := by
    have h := holder_centered_radial_lintegral hd
      (show (0 : ℝ) < 2 * s by linarith only [hs]) hL x₀
    dsimp only [q, K0, A, B]
    rw [show -((d : ℝ) + 2 * s) = 0 - (d : ℝ) - 2 * s by ring]
    simpa only [sub_zero, zero_sub, neg_mul] using h
  have hNearPoint : ∀ᵐ y ∂(volume.restrict S),
      F y ≤ ENNReal.ofReal H * ENNReal.ofReal (‖y - x₀‖ ^ a) := by
    have hHolderS := ae_restrict_of_ae_restrict_of_subset
      (show S ⊆ ball x₀ L from Set.inter_subset_right) hHolder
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
  have hFar : (∫⁻ y in (ball x₀ L)ᶜ, F y) ≤
      ENNReal.ofReal (B * T.toReal + |c| * (K0 * B)) := by
    have hConst : (∫⁻ y in (ball x₀ L)ᶜ,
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
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hZero,
            ← ENNReal.ofReal_mul (abs_nonneg c)]
    have h := lintegral_abs_sub_const_div_le (volume.restrict (ball x₀ L)ᶜ)
      f (fun y => ‖y - x₀‖ ^ q) c
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      hOriginalInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    change (∫⁻ y in (ball x₀ L)ᶜ, F y) ≤ I + _ at h
    rw [hIExact, hConst, ← ENNReal.ofReal_add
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
  have hRaw : (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤
      ENNReal.ofReal
        (H * (Ka * r ^ (alpha - 2 * s)) + B * T.toReal + |c| * (K0 * B)) := by
    rw [← hSplit]
    calc
      _ ≤ ENNReal.ofReal (H * (Ka * r ^ (alpha - 2 * s))) +
          ENNReal.ofReal (B * T.toReal + |c| * (K0 * B)) := add_le_add hNear hFar
      _ = _ := by
        rw [← ENNReal.ofReal_add
          (mul_nonneg hH (mul_nonneg hKa.le (Real.rpow_nonneg hr.le _)))
          (add_nonneg (mul_nonneg hB.le ENNReal.toReal_nonneg)
            (mul_nonneg (abs_nonneg _) (mul_nonneg hK0.le hB.le)))]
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
  have hCoeff : H * Ka + (B * T.toReal + |c| * (K0 * B)) ≤
      C * (H + T.toReal + |c|) := by
    have hB1 : 0 ≤ B * (1 + K0) := mul_nonneg hB.le (by linarith [hK0])
    have hKB : 0 ≤ K0 * B := mul_nonneg hK0.le hB.le
    have h1 : Ka ≤ C := by dsimp [C]; nlinarith [hB1]
    have h2 : B ≤ C := by dsimp [C]; nlinarith [hB1]
    have h3 : K0 * B ≤ C := by dsimp [C]; nlinarith [hB1, hKB]
    have hH' := mul_le_mul_of_nonneg_right h1 hH
    have hT' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ T.toReal from ENNReal.toReal_nonneg)
    have hc' := mul_le_mul_of_nonneg_right h3 (abs_nonneg c)
    nlinarith only [hH', hT', hc']
  change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in (ball x₀ r)ᶜ, F y) ≤ _
  calc
    _ ≤ ENNReal.ofReal (r ^ (2 * s)) *
        ENNReal.ofReal
          (H * (Ka * r ^ (alpha - 2 * s)) + B * T.toReal + |c| * (K0 * B)) :=
      mul_le_mul_of_nonneg_left hRaw bot_le
    _ = ENNReal.ofReal
        (H * Ka * r ^ alpha + (B * T.toReal + |c| * (K0 * B)) * r ^ (2 * s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      calc
        _ = H * Ka * (r ^ (2 * s) * r ^ (alpha - 2 * s)) +
            (B * T.toReal + |c| * (K0 * B)) * r ^ (2 * s) := by ring
        _ = _ := by rw [hScale]
    _ ≤ ENNReal.ofReal ((H * Ka + (B * T.toReal + |c| * (K0 * B))) * r ^ alpha) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ H * Ka * r ^ alpha + (B * T.toReal + |c| * (K0 * B)) * r ^ alpha :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hPowers
            (add_nonneg (mul_nonneg hB.le ENNReal.toReal_nonneg)
              (mul_nonneg (abs_nonneg c) (mul_nonneg hK0.le hB.le))))
        _ = _ := by ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hr.le _))

end MathLeanDirichletHeatKernelBounds.Internal
