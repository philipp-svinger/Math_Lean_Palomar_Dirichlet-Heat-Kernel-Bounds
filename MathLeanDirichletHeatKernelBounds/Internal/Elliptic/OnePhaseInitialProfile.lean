/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift

/-! A literal bounded Lipschitz exterior profile for the first one-phase barrier
problem. The profile is constant one on the right half-line, so it is an
interaction lift and weighted-tail datum, not a global `Hs` function. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem bounded_lipschitz_fractional_sq_le_indicator_majorant
    (D : Set (Space d)) (η : Space d → ℝ)
    (hη : LipschitzWith 1 η)
    (hrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {x y : Space d} (hactive : x ∈ D ∨ y ∈ D) (s : ℝ) :
    (gagliardoDifference s η (x, y)) ^ 2 ≤
      2 * (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
        ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2) *
          cutoffEnergyRadialMajorant s 1 (x - y) := by
  let r : ℝ := ‖x - y‖
  let q : ℝ := (d : ℝ) + 2 * s
  have hqsum : 1 ≤
      ((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
        ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2 := by
    rcases hactive with hx | hy
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg
        (((D.indicator (fun _ : Space d => (1 : ℝ))) y))]
    · rw [Set.indicator_of_mem hy]
      nlinarith [sq_nonneg
        (((D.indicator (fun _ : Space d => (1 : ℝ))) x))]
  by_cases hr : r = 0
  · have hxy : x = y := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hr)
    subst y
    simp only [gagliardoDifference, sub_self, zero_div,
      zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (cutoffEnergyRadialMajorant_nonneg s 1 (0 : Space d))
  · have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hqpos : 0 < r ^ q := Real.rpow_pos_of_pos hrpos q
    have hinc : |η x - η y| ≤ r := by
      have h := hη.dist_le_mul x y
      simpa [Real.dist_eq, dist_eq_norm, r] using h
    have hincOne : |η x - η y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hrange x).1, (hrange x).2,
        (hrange y).1, (hrange y).2]
    have hnearBound : (η x - η y) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hinc 2
    have hfarBound : (η x - η y) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using
        (pow_le_pow_left₀ (abs_nonneg _) hincOne 2 :
          |η x - η y| ^ 2 ≤ (1 : ℝ) ^ 2)
    have hradial_nonneg : 0 ≤ cutoffEnergyRadialMajorant s 1 (x - y) :=
      cutoffEnergyRadialMajorant_nonneg s 1 (x - y)
    have hcoeff : 1 ≤ 2 *
        (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
          ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2) := by
      nlinarith only [hqsum]
    have hlarge : cutoffEnergyRadialMajorant s 1 (x - y) ≤
        2 * (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
          ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2) *
            cutoffEnergyRadialMajorant s 1 (x - y) := by
      calc
        _ = 1 * cutoffEnergyRadialMajorant s 1 (x - y) := by ring
        _ ≤ (2 *
            (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
              ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2)) *
              cutoffEnergyRadialMajorant s 1 (x - y) :=
          mul_le_mul_of_nonneg_right hcoeff hradial_nonneg
    by_cases hnear : r < 1
    · have hball : x - y ∈ Metric.ball (0 : Space d) 1 := by
        simpa [Metric.mem_ball, r] using hnear
      have hradial : cutoffEnergyRadialMajorant s 1 (x - y) =
          r ^ 2 / r ^ q := by
        simp only [cutoffEnergyRadialMajorant, Set.indicator_of_mem hball,
          Set.indicator_of_notMem (Set.notMem_compl_iff.2 hball), add_zero, inv_one,
          norm_one, one_pow, one_mul, r]
        rw [show 2 - (d : ℝ) - 2 * s = 2 - q by dsimp [q]; ring,
          Real.rpow_sub hrpos]
        dsimp [r]
        rw [Real.rpow_two]
      rw [gagliardoDifference_sq]
      calc
        (η x - η y) ^ 2 / r ^ q ≤ r ^ 2 / r ^ q :=
          div_le_div_of_nonneg_right hnearBound hqpos.le
        _ = cutoffEnergyRadialMajorant s 1 (x - y) := hradial.symm
        _ ≤ 2 * (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
            ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2) *
              cutoffEnergyRadialMajorant s 1 (x - y) := hlarge
    · have hfar : 1 ≤ r := le_of_not_gt hnear
      have hnotball : x - y ∉ Metric.ball (0 : Space d) 1 := by
        simpa [Metric.mem_ball, r] using hfar
      have hradial : cutoffEnergyRadialMajorant s 1 (x - y) =
          1 / r ^ q := by
        simp only [cutoffEnergyRadialMajorant, Set.indicator_of_notMem hnotball,
          Set.indicator_of_mem (Set.mem_compl hnotball), zero_add, r, one_div]
        rw [show -(d : ℝ) - 2 * s = -q by dsimp [q]; ring,
          Real.rpow_neg hrpos.le]
      rw [gagliardoDifference_sq]
      calc
        (η x - η y) ^ 2 / r ^ q ≤ 1 / r ^ q :=
          div_le_div_of_nonneg_right hfarBound hqpos.le
        _ = cutoffEnergyRadialMajorant s 1 (x - y) := hradial.symm
        _ ≤ 2 * (((D.indicator (fun _ : Space d => (1 : ℝ))) x) ^ 2 +
            ((D.indicator (fun _ : Space d => (1 : ℝ))) y) ^ 2) *
              cutoffEnergyRadialMajorant s 1 (x - y) := hlarge

/-- Every `[0,1]`-valued globally Lipschitz profile has finite actual regional
interaction energy on a bounded measurable domain and a finite weighted tail.
The interaction-energy conclusion is regional; this makes no global `L²` or
`Hs` assertion about the profile. -/
theorem bounded_lipschitz_memLocalEnergy_and_tail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) (η : Space d → ℝ)
    (hη : LipschitzWith 1 η) (hrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    MemLocalEnergy s D Set.univ η ∧ weightedTailNorm s η < ∞ := by
  classical
  let μD : Measure (Space d) :=
    (volume : Measure (Space d)).restrict D
  have hDfinite : (volume : Measure (Space d)) D < ∞ :=
    hDbounded.measure_lt_top
  have : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hDfinite.ne
  have hηmeas : Measurable η := hη.continuous.measurable
  have hηLp : MemLp η 2 μD := by
    apply MemLp.of_bound hηmeas.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  let A : Set (Space d × Space d) := energyInteraction D Set.univ
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict A
  let qD : Space d → ℝ := D.indicator (fun _ => (1 : ℝ))
  have hqD : MemLp qD 2 (volume : Measure (Space d)) := by
    have hconst : MemLp (fun _ : Space d => (1 : ℝ)) 2 μD := memLp_const _
    simpa only [qD, μD] using (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hconst
  have hfirst := integrable_sq_mul_cutoffEnergyRadialMajorant_fst
    hd hs0 hs1 (by norm_num : (0 : ℝ) < 1) hqD
  have hsecond := integrable_sq_mul_cutoffEnergyRadialMajorant
    hd hs0 hs1 (by norm_num : (0 : ℝ) < 1) hqD
  let H : Space d × Space d → ℝ := fun z =>
    (qD z.1) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2) +
      (qD z.2) ^ 2 * cutoffEnergyRadialMajorant s 1 (z.1 - z.2)
  have hH : Integrable H (volume : Measure (Space d × Space d)) := by
    exact hfirst.add hsecond
  have hmajor : Integrable (fun z => 2 * H z) μ := by
    have hrestrict : μ ≤ (volume : Measure (Space d × Space d)) := by
      dsimp [μ]
      exact Measure.restrict_le_self
    have h := (hH.const_mul 2).mono_measure hrestrict
    exact h
  let F : Space d × Space d → ℝ := fun z =>
    (gagliardoDifference s η z) ^ 2
  have hFmeas : Measurable F := by
    unfold F
    exact (measurable_gagliardoDifference s hηmeas).pow_const 2
  have hpoint : ∀ᵐ z ∂μ, ‖F z‖ ≤ 2 * H z := by
    have hA : MeasurableSet A := by
      dsimp [A, energyInteraction]
      exact (MeasurableSet.univ.prod MeasurableSet.univ).diff
        (hD.compl.prod hD.compl)
    apply ae_restrict_of_forall_mem hA
    intro z hz
    have hactive : z.1 ∈ D ∨ z.2 ∈ D := by
      change z ∈ (Set.univ ×ˢ Set.univ) \ (Dᶜ ×ˢ Dᶜ) at hz
      by_contra hnot
      have hboth : z.1 ∉ D ∧ z.2 ∉ D := not_or.mp hnot
      exact hz.2 ⟨hboth.1, hboth.2⟩
    have hbound := bounded_lipschitz_fractional_sq_le_indicator_majorant
      D η hη hrange hactive s
    simpa [F, H, qD, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (gagliardoDifference s η z)),
      mul_add, mul_assoc, mul_left_comm, mul_comm] using hbound
  have hF : Integrable F μ := Integrable.mono' hmajor
    hFmeas.aestronglyMeasurable hpoint
  have hpointEq (z : Space d × Space d) :
      fractionalEnergyIntegrand s η z = ENNReal.ofReal (F z) := by
    rw [fractionalEnergyIntegrand_eq_gagliardo]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    exact sq_abs _
  have hbridge : ENNReal.ofReal (∫ z, F z ∂μ) =
      ∫⁻ z, ENNReal.ofReal (F z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hF
      (Filter.Eventually.of_forall fun z => sq_nonneg _)
  have henergy_eq : fractionalEnergy s D Set.univ η =
      ENNReal.ofReal (∫ z, F z ∂μ) := by
    unfold fractionalEnergy
    change (∫⁻ z, fractionalEnergyIntegrand s η z ∂μ) = _
    calc
      _ = ∫⁻ z, ENNReal.ofReal (F z) ∂μ := by
        apply lintegral_congr
        intro z
        exact hpointEq z
      _ = ENNReal.ofReal (∫ z, F z ∂μ) := hbridge.symm
  have henergy : fractionalEnergy s D Set.univ η < ∞ := by
    rw [henergy_eq]
    exact ENNReal.ofReal_lt_top
  have hηAEM : AEMeasurable η
      ((volume : Measure (Space d)).restrict (Set.univ : Set (Space d))) := by
    simpa using hηmeas.aemeasurable
  have hlocal : MemLocalEnergy s D Set.univ η :=
    ⟨hηAEM, hηLp, henergy⟩
  have htail_le : weightedTailNorm s η ≤
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (by positivity) _
    have habs : |η x| ≤ 1 := by
      rw [abs_of_nonneg (hrange x).1]
      exact (hrange x).2
    exact div_le_div_of_nonneg_right (by simpa using habs) hden
  exact ⟨hlocal, lt_of_le_of_lt htail_le
    (Variational.weightedTailNorm_one_lt_top hd hs0)⟩

private theorem one_phase_initial_profile_range (x : Space 1) :
    0 ≤ clip 0 1 (x ⟨0, by omega⟩ + 1) ∧
      clip 0 1 (x ⟨0, by omega⟩ + 1) ≤ 1 := by
  constructor
  · change 0 ≤ max (min (x ⟨0, by omega⟩ + 1) 1) 0
    exact le_max_right _ _
  · change max (min (x ⟨0, by omega⟩ + 1) 1) 0 ≤ 1
    exact max_le (min_le_right _ _) (by norm_num)

private theorem one_phase_initial_profile_left_exterior (x : Space 1)
    (hx : x ⟨0, by omega⟩ ≤ -1) :
    clip 0 1 (x ⟨0, by omega⟩ + 1) = 0 := by
  have hshift : x ⟨0, by omega⟩ + 1 ≤ 0 := by linarith
  rw [clip, min_eq_left (hshift.trans zero_le_one), max_eq_right hshift]

private theorem one_phase_initial_profile_right_exterior (x : Space 1)
    (hx : 0 ≤ x ⟨0, by omega⟩) :
    clip 0 1 (x ⟨0, by omega⟩ + 1) = 1 := by
  have hshift : 1 ≤ x ⟨0, by omega⟩ + 1 := by linarith
  rw [clip, min_eq_right hshift, max_eq_left (by norm_num)]

/-- The clipped first-coordinate profile is a genuine one-phase interaction
lift on every bounded measurable subset of `Space 1`. It equals zero to the
left of `-1`, equals one on the right half-line, and carries its actual
regional energy and finite weighted tail in the `InteractionLift` fields. -/
theorem exists_one_phase_initial_profile
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space 1)) (hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) :
    ∃ g : Variational.InteractionLift 1 s D,
      (∀ x, g x = clip 0 1 (x ⟨0, by omega⟩ + 1)) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, x ⟨0, by omega⟩ ≤ -1 → g x = 0) ∧
      (∀ x, 0 ≤ x ⟨0, by omega⟩ → g x = 1) := by
  let η : Space 1 → ℝ := fun x => clip 0 1 (x ⟨0, by omega⟩ + 1)
  have hcoord : LipschitzWith 1 (fun x : Space 1 => x ⟨0, by omega⟩ + 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hcomponent : |x ⟨0, by omega⟩ - y ⟨0, by omega⟩| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - y) (⟨0, by omega⟩ : Fin 1))
    simpa only [add_sub_add_right_eq_sub, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      using hcomponent
  have hη : LipschitzWith 1 η := by
    change LipschitzWith 1 ((clip 0 1) ∘
      (fun x : Space 1 => x ⟨0, by omega⟩ + 1))
    simpa only [one_mul] using (clip_lipschitz 0 1).comp hcoord
  have hrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
    intro x
    simpa only [η] using one_phase_initial_profile_range x
  obtain ⟨hlocal, htail⟩ := bounded_lipschitz_memLocalEnergy_and_tail
    (d := 1) (by norm_num) hs0 hs1 D hD hDbounded η hη hrange
  let g : Variational.InteractionLift 1 s D := ⟨η, hlocal, htail⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    exact hrange x
  · intro x hx
    exact one_phase_initial_profile_left_exterior x hx
  · intro x hx
    exact one_phase_initial_profile_right_exterior x hx

end MathLeanDirichletHeatKernelBounds.Internal
