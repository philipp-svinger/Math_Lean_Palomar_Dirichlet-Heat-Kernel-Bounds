/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quantitative recentering of ordinary tails. The coefficient is explicit in
radius and center, so later coverings retain the required radius-gap growth. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open scoped ENNReal
variable {d : ℕ}

/-- The pointwise comparison underlying tail finiteness, retaining its exact
coefficient. No measurability or global L2 of the spatial datum is required. -/
theorem tail_le_explicit_weightedTailNorm (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (x : Space d) (R : ℝ) (hR : 0 < R) :
    tail s R x (fun z => v z.2) 0 ≤
      ENNReal.ofReal (R ^ (2 * s) *
        (1 + (1 + ‖x‖) / R) ^ ((d : ℝ) + 2 * s)) * weightedTailNorm s v := by
  let K : ℝ := 1 + (1 + ‖x‖) / R
  have hK : 0 < K := by dsimp [K]; positivity
  have hm : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hp (y : Space d) (hy : y ∈ (ball x R)ᶜ) :
      ENNReal.ofReal (|v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    have hdist : R ≤ ‖y - x‖ := by
      have hnot : ¬ ‖y - x‖ < R := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy
      exact le_of_not_gt hnot
    have hdistpos : 0 < ‖y - x‖ := lt_of_lt_of_le hR hdist
    have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    have hratio : 1 + ‖x‖ ≤ ((1 + ‖x‖) / R) * ‖y - x‖ := by
      calc
        _ = ((1 + ‖x‖) / R) * R := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)
    have hbase : 1 + ‖y‖ ≤ K * ‖y - x‖ := by
      dsimp [K]
      nlinarith
    have hA : 0 < ‖y - x‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hdistpos _
    have hW : 0 < (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow : (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) ≤
        K ^ ((d : ℝ) + 2 * s) * ‖y - x‖ ^ ((d : ℝ) + 2 * s) := by
      calc
        _ ≤ (K * ‖y - x‖) ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_le_rpow (by positivity) hbase hm
        _ = _ := Real.mul_rpow hK.le hdistpos.le
    have hreal : |v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s) ≤
        K ^ ((d : ℝ) + 2 * s) *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      calc
        _ ≤ (K ^ ((d : ℝ) + 2 * s) * |v y|) /
            (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) := by
          apply (div_le_div_iff₀ hA hW).2
          nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (v y))]
        _ = _ := by ring
    calc
      _ ≤ ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s) *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)
  have hlin : (∫⁻ y in (ball x R)ᶜ,
      ENNReal.ofReal (|v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) * weightedTailNorm s v := by
    calc
      _ ≤ ∫⁻ y in (ball x R)ᶜ,
          ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
        exact hp y hy
      _ = ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
          (∫⁻ y in (ball x R)ᶜ,
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
      _ ≤ _ := by
        unfold weightedTailNorm
        apply mul_le_mul_of_nonneg_left _ bot_le
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (Set.subset_univ ((ball x R)ᶜ)) :
            (∫⁻ y in (ball x R)ᶜ,
              ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) ≤
              ∫⁻ y in Set.univ,
                ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)))
  unfold tail
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) * weightedTailNorm s v) :=
      mul_le_mul_of_nonneg_left hlin bot_le
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      dsimp only [K]
      ac_rfl

/-- On bounded centers and radii at most one the exact comparison has the
uniform explicit growth R^(-d), after the ordinary-tail prefactor cancels. -/
theorem tail_le_uniform_weightedTailNorm (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (x : Space d) (hx : ‖x‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    tail s R x (fun z => v z.2) 0 ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (-(d : ℝ))) *
        weightedTailNorm s v := by
  have hm : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hbase : 1 + (1 + ‖x‖) / R ≤ 3 / R := by
    apply (le_div_iff₀ hR).mpr
    have hc : (1 + (1 + ‖x‖) / R) * R = R + 1 + ‖x‖ := by
      field_simp
      ring
    rw [hc]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + (1 + ‖x‖) / R)
    hbase hm
  have halgebra : R ^ (2 * s) * (3 / R) ^ ((d : ℝ) + 2 * s) =
      (3 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (-(d : ℝ)) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hR.le]
    calc
      _ = (3 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (R ^ (2 * s) * R ^ (-((d : ℝ) + 2 * s))) := by ring
      _ = _ := by rw [← Real.rpow_add hR]; congr 2; ring
  have hfactor : R ^ (2 * s) * (1 + (1 + ‖x‖) / R) ^ ((d : ℝ) + 2 * s) ≤
      (3 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (-(d : ℝ)) := by
    rw [← halgebra]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hR.le _)
  exact (tail_le_explicit_weightedTailNorm hd hs v x R hR).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactor) bot_le)


/-- The same explicit coefficient controls every temporal exponent on any
measurable solution window, through the actual public tail and its AE model. -/
theorem tailTimeNorm_le_uniform_weightedTailTimeNorm
    {d : ℕ} (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hr1 : r ≤ 1) (x₀ : Space d) (hx₀ : ‖x₀‖ ≤ 1)
    (p : ℝ≥0∞) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    tailTimeNorm p I s r x₀ u ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) + 2 * s) * r ^ (-(d : ℝ))) *
        eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
          ((volume : Measure ℝ).restrict I) := by
  let c : ℝ≥0∞ := ENNReal.ofReal
    ((3 : ℝ) ^ ((d : ℝ) + 2 * s) * r ^ (-(d : ℝ)))
  let μI : Measure ℝ := volume.restrict I
  let μcyl : Measure (SpaceTime d) := volume.restrict (I ×ˢ Set.univ)
  let huAE : AEMeasurable u μcyl := hu.aemeasurable
  let v : SpaceTime d → ℝ := huAE.mk u
  have hv : Measurable v := huAE.measurable_mk
  have hslices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huAE.ae_eq_mk
  have hslice : ∀ᵐ t ∂μI,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    filter_upwards [hslices] with t ht
    change ∀ᵐ x ∂volume, u (t, x) = v (t, x)
    simpa only [Measure.restrict_univ] using ht
  let W : ℝ → ℝ≥0∞ := fun t => weightedTailNorm s (fun x => v (t, x))
  let T : ℝ → ℝ≥0∞ := fun t => tail s r x₀ v t
  have hWeq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[μI] W := by
    filter_upwards [hslice] with t ht
    exact weightedTailNorm_congr_ae s ht
  have hWstrong : AEStronglyMeasurable W μI :=
    ((measurable_weightedTailNorm_time s hv).aestronglyMeasurable).restrict
  have hTstrong : AEStronglyMeasurable T μI :=
    ((measurable_tail_time s r x₀ hv).aestronglyMeasurable).restrict
  have hpoint (t : ℝ) : T t ≤ c * W t := by
    simpa only [T, c, W, tail] using
      tail_le_uniform_weightedTailNorm hd hs (fun x => v (t, x)) x₀ hx₀ r hr hr1
  have hTeq : (fun t => tail s r x₀ u t) =ᵐ[μI] T := by
    filter_upwards [hslice] with t ht
    exact tail_congr_ae s r x₀ t ht
  calc
    tailTimeNorm p I s r x₀ u = eLpNorm T p μI := eLpNorm_congr_ae hTeq
    _ ≤ eLpNorm (fun t => c * W t) p μI := by
      apply eLpNorm_mono_eNorm_ae hTstrong
      filter_upwards [] with t
      simpa only [eNorm_eq_self] using hpoint t
    _ = c * eLpNorm W p μI :=
      eLpNorm_ennreal_const_mul μI p c ENNReal.ofReal_ne_top W hWstrong
    _ = _ := by rw [← eLpNorm_congr_ae hWeq]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
