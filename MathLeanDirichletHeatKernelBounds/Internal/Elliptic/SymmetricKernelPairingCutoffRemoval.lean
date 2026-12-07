/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelAbsoluteDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.TruncatedFirstDifferenceIntegrability
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SymmetricDifferencePairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removal of the positive origin cutoff in the symmetric pairing

The energy integrand is genuinely jointly integrable by hypothesis. The
second-difference integrand is proved jointly integrable from the existing
weighted tail and absolute smooth-test decay. Positive origin cutoffs permit
the first-difference transport identity, and product-space dominated
convergence removes them. The energy pairing here is unhalved.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Absolute smooth-test decay and the weighted tail give joint integrability
of the actual second-difference pairing. No regularity or global square
integrability of the first input is required. -/
theorem integrable_symmetric_kernel_secondDifference_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hlowerupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hfinite : weightedTailNorm s u < ⊤) :
    Integrable (fun z : Space d × Space d =>
      u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) *
        (K0 0 z.2).toReal) (volume.prod volume) := by
  obtain ⟨C, _, hdecay⟩ := smooth_compact_kernel_operator_abs_integral_decay
    hd hs0 hs1 (hlower.trans_le hlowerupper) φ hφ hcompact
  have hsection (x : Space d) := hdecay lower hlower hlowerupper K0 hK x
  let Q : Space d × Space d → ℝ := fun z =>
    u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) *
      (K0 0 z.2).toReal
  change Integrable Q (volume.prod volume)
  have hkernel : Measurable (fun h : Space d => (K0 0 h).toReal) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    exact (hK.1.comp hmap).ennreal_toReal
  have htest : Continuous (fun z : Space d × Space d =>
      2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) := by
    fun_prop
  have hQmeas : AEStronglyMeasurable Q (volume.prod volume) :=
    (hu.aestronglyMeasurable.comp_fst.mul htest.aestronglyMeasurable).mul
      (hkernel.comp measurable_snd).aestronglyMeasurable
  have hQsection (x : Space d) : Integrable (fun h => Q (x, h)) volume := by
    simpa only [Q, mul_assoc] using (hsection x).1.const_mul (u x)
  have hbound (x : Space d) : (∫ h, ‖Q (x, h)‖) ≤
      C * (|u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
    calc
      (∫ h, ‖Q (x, h)‖) = |u x| *
          (∫ h, |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal|) := by
        simp only [Q, Real.norm_eq_abs, mul_assoc, abs_mul, integral_const_mul]
      _ ≤ |u x| * (C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left (hsection x).2 (abs_nonneg _)
      _ = C * (|u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by ring
  apply (integrable_prod_iff hQmeas).2
  refine ⟨Eventually.of_forall hQsection, ?_⟩
  exact ((integrable_weightedTailIntegrand s u hu hfinite).const_mul C).mono'
    hQmeas.norm.integral_prod_right'
    (Eventually.of_forall fun x => by
      have hn : 0 ≤ ∫ h : Space d, ‖Q (x, h)‖ := integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact hbound x)

/-- Product-space dominated convergence for literal positive origin cutoffs.
The zero-displacement value is handled algebraically, without a singleton
null-set argument or a restriction on the dimension. -/
private theorem tendsto_integral_origin_cutoff
    {d : ℕ} (f : Space d × Space d → ℝ)
    (hf : Integrable f (volume.prod volume)) (hfzero : ∀ x, f (x, 0) = 0) :
    Tendsto (fun n : ℕ => ∫ z : Space d × Space d,
      ({z : Space d × Space d | 1 / ((n : ℝ) + 1) ≤ ‖z.2‖}).indicator f z
        ∂(volume.prod volume)) atTop (𝓝 (∫ z, f z ∂(volume.prod volume))) := by
  let S : ℕ → Set (Space d × Space d) :=
    fun n => {z | 1 / ((n : ℝ) + 1) ≤ ‖z.2‖}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const measurable_snd.norm
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (hf.indicator (hS n)).aestronglyMeasurable) hf.norm
  · intro n
    exact Eventually.of_forall (fun z => norm_indicator_le_norm_self (s := S n) f z)
  · apply Eventually.of_forall
    intro z
    change Tendsto (fun n => (S n).indicator f z) atTop (𝓝 (f z))
    by_cases hz : z.2 = 0
    · have hfz : f z = 0 := by
        change f (z.1, z.2) = 0
        rw [hz]
        exact hfzero z.1
      have heq : (fun n => (S n).indicator f z) = fun _ : ℕ => (0 : ℝ) := by
        funext n
        by_cases hm : z ∈ S n
        · rw [Set.indicator_of_mem hm, hfz]
        · exact Set.indicator_of_notMem hm f
      rw [heq, hfz]
      exact tendsto_const_nhds
    · have hpos : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
      have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ‖z.2‖ :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      exact (Set.indicator_of_mem (show z ∈ S n from hn.le) f).symm

/-- The actual unhalved energy/operator identity, obtained by positive origin
cutoffs, Fubini, and dominated convergence. Full joint energy integrability
is an explicit input; it is not replaced by integrability of untruncated
first differences. The latter is used only at positive cutoffs. -/
theorem symmetric_kernel_pairing_cutoff_removal
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hlowerupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hfinite : weightedTailNorm s u < ⊤)
    (henergy : Integrable (fun z : Space d × Space d =>
      (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) *
        (K0 0 z.2).toReal) (volume.prod volume)) :
    Integrable (fun z : Space d × Space d =>
        u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) *
          (K0 0 z.2).toReal) (volume.prod volume) ∧
      Integrable (fun x : Space d => u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) volume ∧
      (∫ x : Space d, ∫ h : Space d,
        (u x - u (x + h)) * (φ x - φ (x + h)) * (K0 0 h).toReal) =
        ∫ x : Space d, u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) := by
  let E : Space d × Space d → ℝ := fun z =>
    (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) * (K0 0 z.2).toReal
  let Q : Space d × Space d → ℝ := fun z =>
    u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) * (K0 0 z.2).toReal
  have hE : Integrable E (volume.prod volume) := henergy
  have hQ : Integrable Q (volume.prod volume) :=
    integrable_symmetric_kernel_secondDifference_pairing hd hs0 hs1 hlower
      hlowerupper K0 hK φ hφ hcompact u hu hfinite
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let S : ℕ → Set (Space d × Space d) := fun n => {z | ε n ≤ ‖z.2‖}
  let j : ℕ → Space d → ℝ := fun n =>
    (ball (0 : Space d) (ε n))ᶜ.indicator (fun h => (K0 0 h).toReal)
  have hcut (n : ℕ) (a : Space d × Space d → ℝ) :
      (fun z => a z * j n z.2) =
        (S n).indicator (fun z => a z * (K0 0 z.2).toReal) := by
    funext z
    have hm : z.2 ∈ (ball (0 : Space d) (ε n))ᶜ ↔ z ∈ S n := by
      simp only [S, mem_ofPred_eq, mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    by_cases hh : z ∈ S n
    · simp only [j, Set.indicator_of_mem (hm.mpr hh), Set.indicator_of_mem hh]
    · simp only [j, Set.indicator_of_notMem (fun h => hh (hm.mp h)),
        Set.indicator_of_notMem hh, mul_zero]
  have hcutpair (n : ℕ) : (∫ z, (S n).indicator E z ∂(volume.prod volume)) =
      ∫ z, (S n).indicator Q z ∂(volume.prod volume) := by
    have hε : 0 < ε n := by dsimp [ε]; positivity
    have hP := integrable_truncated_firstDifference_pairing hd hs0 hlower
      hlowerupper hε K0 hK φ hφ.continuous hcompact u hu hfinite
    have heven := (measurable_even_kernel_slice_away_zero (ε n) K0 hK htrans).2
    obtain ⟨hEn, hQn, _, _, _, _, hident⟩ :=
      symmetricDifference_pairing_of_integrable u φ (j n) heven hP
    rw [← integral_prod _ hEn, ← integral_prod _ hQn] at hident
    have hEnEq : (fun z : Space d × Space d =>
        (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) * j n z.2) =
        (S n).indicator E :=
      hcut n (fun z => (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)))
    have hQnEq : (fun z : Space d × Space d =>
        u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) * j n z.2) =
        (S n).indicator Q :=
      hcut n (fun z => u z.1 * (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)))
    rw [hEnEq, hQnEq] at hident
    exact hident
  have hEzero (x : Space d) : E (x, 0) = 0 := by
    simp only [E, add_zero, sub_self, zero_mul]
  have hQzero (x : Space d) : Q (x, 0) = 0 := by
    dsimp [Q]
    simp only [add_zero, sub_zero]
    have hz : 2 * φ x - φ x - φ x = 0 := by ring
    rw [hz, mul_zero, zero_mul]
  have hElim := tendsto_integral_origin_cutoff E hE hEzero
  have hQlim := tendsto_integral_origin_cutoff Q hQ hQzero
  have hEQ : (∫ z, E z ∂(volume.prod volume)) = ∫ z, Q z ∂(volume.prod volume) :=
    tendsto_nhds_unique (hElim.congr' (Eventually.of_forall hcutpair)) hQlim
  have houtereq : (fun x : Space d => ∫ h : Space d, Q (x, h)) =
      (fun x : Space d => u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) := by
    funext x
    simp only [Q, mul_assoc, integral_const_mul]
  refine ⟨hQ, ?_, ?_⟩
  · rw [← houtereq]
    exact hQ.integral_prod_left
  · change (∫ x : Space d, ∫ h : Space d, E (x, h)) = _
    rw [← integral_prod E hE, hEQ, integral_prod Q hQ]
    exact congrArg (fun f : Space d → ℝ => ∫ x, f x) houtereq

end MathLeanDirichletHeatKernelBounds.Internal
