/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpacetimeFirstDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Localization of first differences in normalized coordinates. See Brasco–Lindgren–Schikorra,
Lemma `erik2`. -/
public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

private theorem localFirst_shift_preserving {d : ℕ} (I : Set ℝ) (h : Space d) :
    MeasurePreserving (fun z : SpaceTime d => (z.1, z.2 + h))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  exact (MeasurePreserving.id (volume.restrict I)).prod
    (measurePreserving_add_right (volume : Measure (Space d)) h)

private theorem localFirst_leibniz (c₀ c₁ c₂ u₀ u₁ u₂ : ℝ) :
    c₂ * u₂ - 2 * (c₁ * u₁) + c₀ * u₀ =
      c₂ * (u₂ - 2 * u₁ + u₀) +
        (2 * (u₁ - u₀) * (c₂ - c₁) + u₀ * (c₂ - 2 * c₁ + c₀)) := by
  ring

private theorem localFirst_cutoff_second_difference_bound
    {d : ℕ} (I : Set ℝ) (q : ℝ≥0∞) (hq : 1 ≤ q) (β : ℝ) (hβ1 : β < 1)
    (u : SpaceTime d → ℝ) {L N M : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M) :
    let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
    let D : Set (SpaceTime d) := univ ×ˢ ball (0 : Space d) (1 / 16 : ℝ)
    let S : Set (SpaceTime d) := univ ×ˢ ball (0 : Space d) (1 / 32 : ℝ)
    let χ : Space d → ℝ := ballCutoff 0 (1 / 32) (by norm_num)
    let b : SpaceTime d → ℝ := S.indicator (fun _ => 1)
    let f : SpaceTime d → ℝ := fun z => χ z.2 * u z
    AEStronglyMeasurable u μ →
    (∀ᵐ z ∂μ, z ∈ D → |u z| ≤ 1) →
    (∀ x y : Space d, |χ x - χ y| ≤ L * dist x y) →
    (∀ x : Space d, (1 / 32 : ℝ) ≤ ‖x‖ → χ x = 0) →
    eLpNorm b q μ = ENNReal.ofReal N →
    (∀ h : Space d, 0 < ‖h‖ → ‖h‖ < (1 / 256 : ℝ) →
      eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z)
        q (volume.restrict (I ×ˢ ball (0 : Space d) (1 / 16 : ℝ))) ≤
          ENNReal.ofReal (M * ‖h‖ ^ β)) →
    ∀ h : Space d, 0 < ‖h‖ → ‖h‖ < (1 / 256 : ℝ) →
      eLpNorm (fun z : SpaceTime d =>
        f (z.1, z.2 + (2 : ℝ) • h) - 2 * f (z.1, z.2 + h) + f z) q μ ≤
          ENNReal.ofReal ((M + 6 * L * N) * ‖h‖ ^ β) := by
  intro μ D S χ b f hu hbu hLip hzero hNnorm hsecond
  have hχ (x : Space d) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ballCutoff_mem_Icc 0 (1 / 32) (by norm_num) x
  have hD : MeasurableSet D := MeasurableSet.univ.prod measurableSet_ball
  have hμD : μ.restrict D = volume.restrict (I ×ˢ ball (0 : Space d) (1 / 16 : ℝ)) := by
    dsimp [μ, D]
    rw [Measure.restrict_restrict hD]
    congr 1
    ext z
    simp only [D, mem_inter_iff, mem_prod, mem_univ, true_and, and_comm]
  have hshift (k : Space d) : AEStronglyMeasurable
      (fun z : SpaceTime d => u (z.1, z.2 + k)) μ :=
    hu.comp_measurePreserving (localFirst_shift_preserving I k)
  have hshiftbound (k : Space d) : ∀ᵐ z ∂μ,
      (z.1, z.2 + k) ∈ D → |u (z.1, z.2 + k)| ≤ 1 :=
    (localFirst_shift_preserving I k).quasiMeasurePreserving.ae hbu
  intro h hh hhr
  have hh2 : ‖(2 : ℝ) • h‖ = 2 * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hin (x : Space d) (hx : ‖x‖ < (1 / 32 : ℝ)) :
      ‖x + h‖ < (1 / 16 : ℝ) ∧ ‖x + (2 : ℝ) • h‖ < (1 / 16 : ℝ) := by
    constructor
    · exact (norm_add_le x h).trans_lt (by linarith)
    · exact (norm_add_le x ((2 : ℝ) • h)).trans_lt (by rw [hh2]; linarith)
  have hout (x : Space d) (hx : (1 / 32 : ℝ) ≤ ‖x‖) :
      χ x = 0 ∧ χ (x + h) = 0 ∧ χ (x + (2 : ℝ) • h) = 0 := by
    have hz (k : Space d) (hk : ‖k‖ ≤ 2 * ‖h‖) : χ (x + k) = 0 := by
      by_contra hn
      have hs : x + k ∈ Function.support χ := hn
      rw [ballCutoff_support] at hs
      have hs' : ‖x + k‖ < 3 * (1 / 32 : ℝ) / 4 := by
        simpa only [mem_ball, dist_eq_norm, sub_zero] using hs
      have ht : ‖x‖ ≤ ‖x + k‖ + ‖k‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (x + k) k
      linarith
    exact ⟨hzero x hx, hz h (by linarith [norm_nonneg h]), hz _ hh2.le⟩
  let v : SpaceTime d → ℝ := fun z =>
    u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z
  let P : SpaceTime d → ℝ := fun z => χ (z.2 + (2 : ℝ) • h) * v z
  let E : SpaceTime d → ℝ := fun z =>
    2 * (u (z.1, z.2 + h) - u z) * (χ (z.2 + (2 : ℝ) • h) - χ (z.2 + h)) +
      u z * (χ (z.2 + (2 : ℝ) • h) - 2 * χ (z.2 + h) + χ z.2)
  have hv : AEStronglyMeasurable v μ :=
    ((hshift _).sub ((hshift h).const_mul 2)).add hu
  have hcmeas (k : Space d) : AEStronglyMeasurable
      (fun z : SpaceTime d => χ (z.2 + k)) μ := by
    exact ((ballCutoff_contDiff 0 (1 / 32) (by norm_num)).continuous.comp
      (continuous_snd.add continuous_const)).measurable.aestronglyMeasurable
  have hP : AEStronglyMeasurable P μ := (hcmeas _).mul hv
  have hE : AEStronglyMeasurable E μ := by
    have hc₀ : AEStronglyMeasurable (fun z : SpaceTime d => χ z.2) μ := by
      simpa only [add_zero] using hcmeas 0
    exact ((((hshift h).sub hu).const_mul 2).mul
      ((hcmeas _).sub (hcmeas h))).add
        (hu.mul (((hcmeas _).sub ((hcmeas h).const_mul 2)).add hc₀))
  have hPpoint : ∀ z, ‖P z‖ ≤ ‖D.indicator v z‖ := by
    intro z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      simpa only [P, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ _).1] using
        mul_le_of_le_one_left (abs_nonneg (v z)) (hχ _).2
    · have hn : (1 / 32 : ℝ) ≤ ‖z.2‖ := by
        have : (1 / 16 : ℝ) ≤ ‖z.2‖ := by
          simpa only [D, mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm,
            sub_zero, not_lt] using hz
        linarith
      simp only [P, (hout z.2 hn).2.2, zero_mul, norm_zero]
      exact norm_nonneg _
  have hPN : eLpNorm P q μ ≤ ENNReal.ofReal (M * ‖h‖ ^ β) := by
    calc
      _ ≤ eLpNorm (D.indicator v) q μ := eLpNorm_mono hP hPpoint
      _ = eLpNorm v q (μ.restrict D) := eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
      _ ≤ _ := by rw [hμD]; exact hsecond h hh hhr
  have hEpoint : ∀ᵐ z ∂μ, ‖E z‖ ≤ (6 * L * ‖h‖) * ‖b z‖ := by
    filter_upwards [hbu, hshiftbound h] with z hz hz₁
    by_cases hx : z ∈ S
    · have hn : ‖z.2‖ < (1 / 32 : ℝ) := by
        simpa only [S, mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm, sub_zero] using hx
      have hzD : z ∈ D := ⟨mem_univ _, by
        simpa only [mem_ball, dist_eq_norm, sub_zero] using
          hn.trans (by norm_num : (1 / 32 : ℝ) < 1 / 16)⟩
      have hz₁D : (z.1, z.2 + h) ∈ D := ⟨mem_univ _, by
        simpa only [mem_ball, dist_eq_norm, sub_zero] using (hin z.2 hn).1⟩
      have hu₀ := hz hzD
      have hu₁ := hz₁ hz₁D
      have hdu : |u (z.1, z.2 + h) - u z| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      have hd₁ : |χ (z.2 + (2 : ℝ) • h) - χ (z.2 + h)| ≤ L * ‖h‖ := by
        have he : z.2 + (2 : ℝ) • h - (z.2 + h) = h := by
          rw [two_smul]
          abel
        simpa only [dist_eq_norm, he] using
          hLip (z.2 + (2 : ℝ) • h) (z.2 + h)
      have hd₀ : |χ (z.2 + h) - χ z.2| ≤ L * ‖h‖ := by
        simpa only [dist_eq_norm, add_sub_cancel_left] using hLip (z.2 + h) z.2
      have hdd : |χ (z.2 + (2 : ℝ) • h) - 2 * χ (z.2 + h) + χ z.2| ≤
          2 * L * ‖h‖ := by
        calc
          _ = |(χ (z.2 + (2 : ℝ) • h) - χ (z.2 + h)) -
              (χ (z.2 + h) - χ z.2)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
          _ ≤ _ := by linarith
      simp only [b, indicator_of_mem hx, Real.norm_eq_abs, abs_one, mul_one]
      calc
        |E z| ≤ |2 * (u (z.1, z.2 + h) - u z) *
            (χ (z.2 + (2 : ℝ) • h) - χ (z.2 + h))| +
            |u z * (χ (z.2 + (2 : ℝ) • h) - 2 * χ (z.2 + h) + χ z.2)| := abs_add_le _ _
        _ ≤ 2 * 2 * (L * ‖h‖) + 1 * (2 * L * ‖h‖) := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr
        _ = _ := by ring
    · have hn : (1 / 32 : ℝ) ≤ ‖z.2‖ := by
        simpa only [S, mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm,
          sub_zero, not_lt] using hx
      rcases hout z.2 hn with ⟨hz₀, hz₁, hz₂⟩
      simp only [E, hz₀, hz₁, hz₂, mul_zero, sub_zero, add_zero, norm_zero]
      positivity
  have hEN : eLpNorm E q μ ≤ ENNReal.ofReal (6 * L * N * ‖h‖ ^ β) := by
    calc
      _ ≤ ENNReal.ofReal (6 * L * ‖h‖) * eLpNorm b q μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hE hEpoint q
      _ = ENNReal.ofReal ((6 * L * ‖h‖) * N) := by
        rw [hNnorm, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hr := Real.self_le_rpow_of_le_one (norm_nonneg h)
          (show ‖h‖ ≤ 1 by linarith) hβ1.le
        calc
          _ = 6 * L * N * ‖h‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  have heq : (fun z : SpaceTime d =>
      f (z.1, z.2 + (2 : ℝ) • h) - 2 * f (z.1, z.2 + h) + f z) = P + E := by
    funext z
    exact localFirst_leibniz _ _ _ _ _ _
  rw [heq]
  calc
    _ ≤ eLpNorm P q μ + eLpNorm E q μ := eLpNorm_add_le hq
    _ ≤ ENNReal.ofReal (M * ‖h‖ ^ β) +
        ENNReal.ofReal (6 * L * N * ‖h‖ ^ β) := add_le_add hPN hEN
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The constant is chosen after numerical/time data and before the actual
function and its second-difference constant. All bounds concern the original
open time interval. The zero shift and the endpoint radius are included. -/
theorem localized_first_difference_gain {d : ℕ}
    (a : ℝ) (_ha : -1 ≤ a) (_ha0 : a < 0)
    (p : ℝ) (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u
        ((volume : Measure (SpaceTime d)).restrict (Ioo a 0 ×ˢ univ)) →
      (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (Ioo a 0 ×ˢ ball (0 : Space d) (1 / 16 : ℝ))), |u z| ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ h : Space d, 0 < ‖h‖ → ‖h‖ < (1 / 256 : ℝ) →
        eLpNorm (fun z : SpaceTime d =>
          u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z)
          (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
            (Ioo a 0 ×ˢ ball (0 : Space d) (1 / 16 : ℝ))) ≤
          ENNReal.ofReal (M * ‖h‖ ^ β)) →
      ∀ h : Space d, ‖h‖ ≤ (1 / 256 : ℝ) →
        MemLp (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
          (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
            (Ioo a 0 ×ˢ ball (0 : Space d) (1 / 128 : ℝ))) ∧
        eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
          (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
            (Ioo a 0 ×ˢ ball (0 : Space d) (1 / 128 : ℝ))) ≤
          ENNReal.ofReal (C * (M + 1) * ‖h‖ ^ β) := by
  let I := Ioo a (0 : ℝ)
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let q := ENNReal.ofReal p
  let D : Set (SpaceTime d) := univ ×ˢ ball (0 : Space d) (1 / 16 : ℝ)
  let S : Set (SpaceTime d) := univ ×ˢ ball (0 : Space d) (1 / 32 : ℝ)
  let V : Set (SpaceTime d) := I ×ˢ ball (0 : Space d) (1 / 128 : ℝ)
  let χ : Space d → ℝ := ballCutoff 0 (1 / 32) (by norm_num)
  have hD : MeasurableSet D := MeasurableSet.univ.prod measurableSet_ball
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_ball
  have hV : MeasurableSet V := measurableSet_Ioo.prod measurableSet_ball
  have hμD : μ.restrict D = volume.restrict (I ×ˢ ball (0 : Space d) (1 / 16 : ℝ)) := by
    dsimp [μ, D]
    rw [Measure.restrict_restrict hD]
    congr 1
    ext z
    simp only [D, mem_inter_iff, mem_prod, mem_univ, true_and, and_comm]
  have hfinite : μ S < ∞ := by
    dsimp [μ]
    rw [Measure.restrict_apply hS]
    have heq : S ∩ (I ×ˢ univ) = I ×ˢ ball (0 : Space d) (1 / 32 : ℝ) := by
      ext z
      simp only [S, mem_inter_iff, mem_prod, mem_univ, true_and, and_comm]
    rw [heq]
    exact ((isBounded_Ioo a 0).prod
      (isBounded_ball (x := (0 : Space d)) (r := (1 / 32 : ℝ)))).measure_lt_top
  let b : SpaceTime d → ℝ := S.indicator (fun _ => 1)
  have hb : MemLp b q μ := memLp_indicator_const q hS.nullMeasurableSet 1 (Or.inr hfinite.ne)
  let N : ℝ := (eLpNorm b q μ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNnorm : eLpNorm b q μ = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal hb.eLpNorm_ne_top).symm
  obtain ⟨L₀, hL₀⟩ := ballCutoff_lipschitz_scale (d := d)
  let L : ℝ := (L₀ : ℝ) * ‖(1 / 32 : ℝ)⁻¹‖
  have hL : 0 ≤ L := mul_nonneg L₀.coe_nonneg (norm_nonneg _)
  have hLip (x y : Space d) : |χ x - χ y| ≤ L * dist x y := by
    simpa only [χ, L, Real.dist_eq, NNReal.coe_mul, coe_nnNorm] using
      (hL₀ 0 (1 / 32) (by norm_num)).dist_le_mul x y
  have hχ (x : Space d) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ballCutoff_mem_Icc 0 (1 / 32) (by norm_num) x
  have hzero (x : Space d) (hx : (1 / 32 : ℝ) ≤ ‖x‖) : χ x = 0 := by
    by_contra hn
    have hs : x ∈ Function.support χ := hn
    rw [ballCutoff_support] at hs
    have hs' : ‖x‖ < 3 * (1 / 32 : ℝ) / 4 := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hs
    linarith
  have hq : 1 ≤ q := by
    simpa only [q, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hA, hgain⟩ := spacetime_first_difference_gain I measurableSet_Ioo
    q hq β (1 / 256) hβ0 hβ1 (by norm_num)
  let C := A * (1 + 6 * L * N + N)
  have hC : 0 < C := mul_pos hA (by positivity)
  refine ⟨C, hC, ?_⟩
  intro u hu hbound M hM hsecond
  let f : SpaceTime d → ℝ := fun z => χ z.2 * u z
  have hfmeas : AEStronglyMeasurable f μ :=
    ((ballCutoff_contDiff 0 (1 / 32) (by norm_num)).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable.mul hu
  have hbu : ∀ᵐ z ∂μ, z ∈ D → |u z| ≤ 1 := by
    apply (ae_restrict_iff' hD).1
    rw [hμD]
    exact hbound
  have hfpoint : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖b z‖ := by
    filter_upwards [hbu] with z hz
    by_cases hx : z ∈ S
    · have hd : z ∈ D := ⟨mem_univ _, by
        have hn : ‖z.2‖ < (1 / 32 : ℝ) := by
          simpa only [S, mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm, sub_zero] using hx
        simpa only [mem_ball, dist_eq_norm, sub_zero] using
          hn.trans (by norm_num : (1 / 32 : ℝ) < 1 / 16)⟩
      have hc := hχ z.2
      simpa only [f, b, indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hc.1, abs_one] using
        (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans (hz hd)
    · have hn : (1 / 32 : ℝ) ≤ ‖z.2‖ := by
        simpa only [S, mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm, sub_zero,
          not_lt] using hx
      simp only [f, hzero z.2 hn, zero_mul, norm_zero]
      exact norm_nonneg _
  have hf : MemLp f q μ := hb.of_le hfmeas hfpoint
  have hfN : (eLpNorm f q μ).toReal ≤ N :=
    (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top hb.eLpNorm_ne_top).2
      (eLpNorm_mono_ae hfmeas hfpoint)
  have hfsecond := localFirst_cutoff_second_difference_bound I q hq β hβ1 u hL hN hM
    hu hbu hLip hzero hNnorm hsecond
  have hproduced := hgain f hf (M + 6 * L * N) (by positivity) hfsecond
  intro h hh
  have hon (x : Space d) (hx : ‖x‖ < (1 / 128 : ℝ)) : χ x = 1 ∧ χ (x + h) = 1 := by
    constructor
    · apply ballCutoff_one
      simpa only [mem_closedBall, dist_eq_norm, sub_zero] using
        (show ‖x‖ ≤ (1 / 32 : ℝ) / 2 by linarith)
    · apply ballCutoff_one
      rw [mem_closedBall, dist_eq_norm, sub_zero]
      exact (norm_add_le x h).trans (by linarith)
  have hμV : volume.restrict V ≤ μ := Measure.restrict_mono (by
    intro z hz
    exact ⟨hz.1, mem_univ _⟩) le_rfl
  have heq : (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) =ᵐ[volume.restrict V]
      (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) := by
    filter_upwards [ae_restrict_mem hV] with z hz
    have hn : ‖z.2‖ < (1 / 128 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hz.2
    rcases hon z.2 hn with ⟨hc₀, hc₁⟩
    simp only [f, hc₀, hc₁, one_mul]
  have hfinal : eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
      q (volume.restrict V) ≤ ENNReal.ofReal (C * (M + 1) * ‖h‖ ^ β) := by
    rw [eLpNorm_congr_ae heq]
    calc
      _ ≤ eLpNorm (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) q μ :=
        eLpNorm_mono_measure _ hμV
      _ ≤ _ := (hproduced h).2
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        have hnonneg : 0 ≤ 6 * L * N + N := by positivity
        have hbudget : M + 6 * L * N + (eLpNorm f q μ).toReal ≤
            (1 + 6 * L * N + N) * (M + 1) := by
          nlinarith only [hfN, mul_nonneg hM hnonneg]
        calc
          A * (M + 6 * L * N + (eLpNorm f q μ).toReal) ≤
              A * ((1 + 6 * L * N + N) * (M + 1)) :=
            mul_le_mul_of_nonneg_left hbudget hA.le
          _ = C * (M + 1) := by dsimp [C]; ring
  exact ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).2
    (hfinal.trans_lt ENNReal.ofReal_lt_top), hfinal⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
