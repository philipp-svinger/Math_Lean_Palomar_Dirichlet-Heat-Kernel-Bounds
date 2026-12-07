/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Measurable stationary data and the uniform tail bound used in the
bounded-data Campanato argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- A stationary weak solution has a globally almost-everywhere equal measurable
spatial profile with finite weighted tail. This profile satisfies the same
public weak equation on each original time interval. -/
theorem stationary_publicWeak_exists_measurable_profile
    {s : ℝ} {K : Kernel d} {D : Set (Space d)} {u f : Space d → ℝ}
    (hu : ∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) D
      (fun z => u z.2) (fun z => f z.2)) :
    ∃ v : Space d → ℝ, Measurable v ∧ u =ᵐ[volume] v ∧
      weightedTailNorm s v < ⊤ ∧
      ∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) D
        (fun z => v z.2) (fun z => f z.2) := by
  have hweak := hu 0 1 zero_lt_one
  have hinterval : ((volume : Measure ℝ).restrict (Ioo 0 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have htime : (volume : Measure ℝ).restrict (Ioo 0 1) ≠ 0 := by
    intro h
    simp [h] at hinterval
  have hjoint := hweak.2.2.2.1
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hjoint
  have hus : AEMeasurable u volume := (hjoint.of_comp_snd htime).aemeasurable
  have htail := hweak.2.2.2.2.2.2.2.2.1
  change (∫⁻ _ in Ioo (0 : ℝ) 1, weightedTailNorm s u) < ⊤ at htail
  rw [lintegral_const, hinterval, mul_one] at htail
  refine ⟨hus.mk u, hus.measurable_mk, hus.ae_eq_mk, ?_, ?_⟩
  · rwa [← weightedTailNorm_congr_ae s hus.ae_eq_mk]
  · intro a b hab
    apply IsWeakSolution.congr_ae s K (Ioo a b) D _ _ _ _ (hu a b hab) _
      (Filter.EventuallyEq.rfl)
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact Measure.quasiMeasurePreserving_snd.ae hus.ae_eq_mk

/-- A bound on the double ball and a finite global weighted tail give uniform
physical tails at every center in the unit ball, down to arbitrarily small
scales. The bound uses the actual raw spatial data. -/
theorem bounded_data_recentered_tail_exists (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
      weightedTailNorm s u < ⊤ →
      ∀ x ∈ ball (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
        tail s r x (fun z => u z.2) 0 < ⊤ ∧
        (tail s r x (fun z => u z.2) 0).toReal ≤ C * (M + (weightedTailNorm s u).toReal) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let A : ℝ := (d : ℝ) * volume.real (ball (0 : Space d) 1) / (2 * s)
  let B : ℝ := 3 ^ q
  have hq : 0 ≤ q := add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) hs.le)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨A + B, add_pos_of_nonneg_of_pos hA hB, ?_⟩
  intro u M hM hheight hweighted x hx r hr hr₁
  let S := (ball x r)ᶜ
  let D := ball (0 : Space d) 2
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|u y| / ‖y - x‖ ^ q)
  let G : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|u y| / (1 + ‖y‖) ^ q)
  have hradial : (∫⁻ y in S, ENNReal.ofReal (‖y - x‖ ^ (-q))) =
      ENNReal.ofReal (A * r ^ (-(2 * s))) := by
    rw [lintegral_norm_rpow_compl_ball hd (show -q < -(d : ℝ) by dsimp [q]; linarith) x hr]
    rw [show (d : ℝ) + -q = -(2 * s) by dsimp [q]; ring,
      show -(d : ℝ) - -q = 2 * s by dsimp [q]; ring]
    congr 1
    dsimp only [A]
    ring
  have hnear : (∫⁻ y in S ∩ D, F y) ≤ ENNReal.ofReal M * ENNReal.ofReal
      (A * r ^ (-(2 * s))) := by
    rw [← hradial]
    calc
      _ ≤ ∫⁻ y in S ∩ D, ENNReal.ofReal M * ENNReal.ofReal (‖y - x‖ ^ (-q)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hheight] with y hy
        dsimp only [F]
        rw [← ENNReal.ofReal_mul hM, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hy (by positivity))
      _ ≤ ∫⁻ y in S, ENNReal.ofReal M * ENNReal.ofReal (‖y - x‖ ^ (-q)) :=
        lintegral_mono_set inter_subset_left
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfar : (∫⁻ y in S \ D, F y) ≤ ENNReal.ofReal B * weightedTailNorm s u := by
    calc
      _ ≤ ∫⁻ y in S \ D, ENNReal.ofReal B * G y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl.diff measurableSet_ball)]
          with y hy
        have hx₁ : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
        have hy₂ : 2 ≤ ‖y‖ := le_of_not_gt (by
          simpa only [D, mem_ball, dist_zero_right] using hy.2)
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - x) x
        have hdist : 0 < ‖y - x‖ := by linarith
        have hbase : 1 + ‖y‖ ≤ 3 * ‖y - x‖ := by linarith
        have hpow : (1 + ‖y‖) ^ q ≤ B * ‖y - x‖ ^ q := calc
          _ ≤ (3 * ‖y - x‖) ^ q := Real.rpow_le_rpow (by positivity) hbase hq
          _ = _ := Real.mul_rpow (by norm_num) (norm_nonneg _)
        have hden : 0 < (1 + ‖y‖) ^ q := Real.rpow_pos_of_pos (by positivity) _
        dsimp only [F, G]
        rw [← ENNReal.ofReal_mul hB.le, ← mul_div_assoc]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hdist _) hden).mpr
        rw [mul_comm B |u y|, mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ ∫⁻ y, ENNReal.ofReal B * G y := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hscale : 0 ≤ r ^ (2 * s) := Real.rpow_nonneg hr.le _
  have hscale₁ : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr.le hr₁ (mul_nonneg (by norm_num) hs.le)
  have hcancel : (r ^ (2 * s)) * (A * r ^ (-(2 * s))) = A := by
    rw [mul_left_comm, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  have htail : tail s r x (fun z => u z.2) 0 ≤
      ENNReal.ofReal M * ENNReal.ofReal A + ENNReal.ofReal B * weightedTailNorm s u := by
    change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in S, F y) ≤ _
    have hsplit := lintegral_inter_add_sdiff (μ := volume) F S
      (measurableSet_ball : MeasurableSet D)
    rw [← hsplit, mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left hnear bot_le).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul hscale, hcancel]
    · refine (mul_le_mul_of_nonneg_left hfar bot_le).trans ?_
      simpa only [ENNReal.ofReal_one, one_mul] using
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hscale₁)
          (bot_le : 0 ≤ ENNReal.ofReal B * weightedTailNorm s u)
  have hnearFinite : ENNReal.ofReal M * ENNReal.ofReal A < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfarFinite : ENNReal.ofReal B * weightedTailNorm s u < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweighted
  have hfinite := ENNReal.add_lt_top.mpr ⟨hnearFinite, hfarFinite⟩
  refine ⟨htail.trans_lt hfinite, ?_⟩
  have hreal := (ENNReal.toReal_le_toReal (htail.trans_lt hfinite).ne hfinite.ne).mpr htail
  rw [ENNReal.toReal_add hnearFinite.ne hfarFinite.ne, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hB.le] at hreal
  calc
    _ ≤ M * A + B * (weightedTailNorm s u).toReal := hreal
    _ ≤ (A + B) * (M + (weightedTailNorm s u).toReal) := by
      have hweightedNonneg : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
      have h₁ := mul_nonneg hA hweightedNonneg
      have h₂ := mul_nonneg hB.le hM
      nlinarith only [h₁, h₂]

/-- The measurable profile of a bounded stationary solution has the local
weak equation, height, and finite tail required for mean oscillation on every
buffered patch, with one uniform bound for their combined budget. -/
theorem stationary_bounded_data_on_buffered_patches (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Kernel d) (u f : Space d → ℝ) (M : ℝ), 0 ≤ M →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
      MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
      (∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) (ball (0 : Space d) 2)
        (fun z => u z.2) (fun z => f z.2)) →
      ∃ v : Space d → ℝ, Measurable v ∧ u =ᵐ[volume] v ∧
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |v y| ≤ M) ∧
        weightedTailNorm s v < ⊤ ∧
        ∀ x ∈ ball (0 : Space d) 1, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 →
          MemLp f ⊤ (volume.restrict (ball x (2 * R))) ∧
          (∀ a b : ℝ, a < b → IsWeakSolution s K (Ioo a b) (ball x (2 * R))
            (fun z => v z.2) (fun z => f z.2)) ∧
          ∀ t : ℝ,
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (backwardInterval s t R ×ˢ ball x (2 * R)), |v z.2| ≤ M) ∧
            tailTimeNorm ⊤ (backwardInterval s t R) s R x (fun z => v z.2) < ⊤ ∧
            M + (tailTimeNorm ⊤ (backwardInterval s t R) s R x (fun z => v z.2)).toReal +
                R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal ≤
              C * (M + (weightedTailNorm s v).toReal +
                (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) := by
  obtain ⟨C, hC, htail⟩ := bounded_data_recentered_tail_exists hd hs
  refine ⟨1 + C, add_pos zero_lt_one hC, ?_⟩
  intro K u f M hM hheight hf hu
  obtain ⟨v, hv, huv, hweighted, hweak⟩ := stationary_publicWeak_exists_measurable_profile hu
  have hvM : ∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |v y| ≤ M := by
    filter_upwards [hheight, ae_restrict_of_ae huv] with y hy hey
    rwa [← hey]
  refine ⟨v, hv, huv, hvM, hweighted, ?_⟩
  intro x hx R hR hRsmall
  have hsub : ball x (2 * R) ⊆ ball (0 : Space d) 2 := by
    intro y hy
    simp only [mem_ball] at hx hy ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith)
  have hmeasure := Measure.restrict_mono_set (volume : Measure (Space d)) hsub
  have hfp := hf.mono_measure hmeasure
  refine ⟨hfp, fun a b hab => IsWeakSolution.restrict_space s K _ _ _ _ _ (hweak a b hab)
    isOpen_ball hsub, ?_⟩
  intro t
  have hstrip : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (backwardInterval s t R ×ˢ ball x (2 * R)), |v z.2| ≤ M := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae_restrict_of_subset hsub hvM)
  have hRone : R ≤ 1 := hRsmall.trans (by norm_num)
  obtain ⟨htailFinite, htailBound⟩ := htail v M hM hvM hweighted x hx R hR hRone
  have htime : (volume : Measure ℝ).restrict (backwardInterval s t R) ≠ 0 := by
    have hpos : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    intro hzero
    have hz := Measure.restrict_eq_zero.mp hzero
    rw [backwardInterval, Real.volume_Ioo, sub_sub_cancel] at hz
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hz
  have hnorm : tailTimeNorm ⊤ (backwardInterval s t R) s R x (fun z => v z.2) =
      tail s R x (fun z => v z.2) 0 := by
    change eLpNorm (fun _ : ℝ => tail s R x (fun z => v z.2) 0) ⊤ _ = _
    rw [eLpNorm_const _ ENNReal.top_ne_zero htime, eNorm_eq_self]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
  refine ⟨hstrip, by rwa [hnorm], ?_⟩
  rw [hnorm]
  let F := (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hFsmall : (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal ≤ F :=
    (ENNReal.toReal_le_toReal hfp.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
      (eLpNorm_mono_measure f hmeasure)
  have hscale : R ^ (2 * s) ≤ 1 := Real.rpow_le_one hR.le hRone (mul_nonneg (by norm_num) hs.le)
  have hsource : R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal ≤ F :=
    (mul_le_mul_of_nonneg_left hFsmall (Real.rpow_nonneg hR.le _)).trans
      (mul_le_of_le_one_left hF hscale)
  change M + _ + _ ≤ (1 + C) * (M + (weightedTailNorm s v).toReal + F)
  have hweightedNonneg : 0 ≤ (weightedTailNorm s v).toReal := ENNReal.toReal_nonneg
  nlinarith only [htailBound, hsource, hweightedNonneg, mul_nonneg hC.le hF]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
