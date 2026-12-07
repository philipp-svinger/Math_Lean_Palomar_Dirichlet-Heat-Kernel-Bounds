/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTailOrder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfTailOrder
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A separated past donor gives an explicit pointwise lower bound in the
later Harnack window for the actual continuous representative. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The positive-tail weak Harnack estimate transfers the explicit mass of a
separated donor ball to a pointwise lower bound. The weak Harnack constant is
chosen before the geometry, solution, source, and donor data. -/
theorem nonnegative_solution_quantitative_lower_later_of_separated_donor
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
      (K : Kernel d) (_hK : IsEllipticKernel s lower upper K)
      (u f U : SpaceTime d → ℝ) {p : ℝ≥0∞} (_hp : 2 ≤ p),
    let b := R ^ (2 * s)
    let I := Ioo (t₀ - b) (t₀ + b)
    let D := ball x₀ (16 * R / 7)
    let J := Ioo (t₀ + b * (-11 / 16)) (t₀ + b * (-5 / 16))
    let Q := Ioo (t₀ + b * (3 / 8)) (t₀ + b * (5 / 8)) ×ˢ ball x₀ (R / 8)
    IsWeakSolution s K I D u f →
    MemLp f 2 (volume.restrict (I ×ˢ D)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    tailTimeNorm p I s (8 * R / 7) x₀ u < ∞ →
    IsContinuousRepresentativeOn Q u U →
    ∀ H : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn H (Icc (t₀ - b) (t₀ + b)) →
      (∀ᵐ t ∂volume.restrict I,
        (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
    ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ J →
      0 < (volume : Measure ℝ) J' →
      ∀ (y : Space d) (a c M : ℝ), 0 < a → 0 < c → 0 < M →
        dist y x₀ + a ≤ M → ball y a ⊆ Dᶜ →
        (∀ᵐ z ∂volume.restrict (J' ×ˢ ball y a), c ≤ u z) →
        ∀ z ∈ Q,
          (ENNReal.ofReal ((R / 8) ^ (2 * s)) *
            (ENNReal.ofReal (c / M ^ ((d : ℝ) + 2 * s)) * volume (ball y a)) *
            volume J').toReal / (C * R ^ (2 * s)) ≤ U z := by
  obtain ⟨C, hC, hWeakHarnack⟩ :=
    Interior.publicWeak_physical_positive_tail_weak_harnack_exists
      hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR K hK u f U p hp b I D J Q hu hF hF₀ hU₀ hT hU H hH hRep J' hJ'm hJ' hJpos y a c
    M ha hc hM hDistance hDonor hHeight
  have hb : 0 < b := Real.rpow_pos_of_pos hR _
  have hIpos : t₀ - b < t₀ + b := by linarith only [hb]
  have hDpos : 0 < 16 * R / 7 := by positivity
  obtain ⟨v, hv, hvExt, hRange⟩ := nonnegative_homogeneous_replacement_exists
    hd hs hs₁ hlower hupper x₀ hDpos D isOpen_ball le_rfl hIpos K hK u f H
    hu hF hF₀ hU₀ hH hRep
  have hTV : tailTimeNorm p I s (8 * R / 7) x₀ v < ∞ :=
    (ordinary_tail_time_norm_mono_of_ae_nonneg p s (8 * R / 7) x₀ I v u
      hv.2.2.2.1 hRange).trans_lt hT
  obtain ⟨hTpastFin, hLower⟩ := hWeakHarnack t₀ x₀ R hR K hK v hv p hp hTV
    (hRange.mono fun _ hz => hz.1)
  have hJI : J ⊆ I := by
    apply Ioo_subset_Ioo <;> linarith only [hb]
  have hQI : Q ⊆ I ×ˢ (univ : Set (Space d)) := by
    apply Set.prod_mono _ (subset_univ _)
    apply Ioo_subset_Ioo <;> linarith only [hb]
  have hQOpen : IsOpen Q := isOpen_Ioo.prod isOpen_ball
  have hHeightV : ∀ᵐ z ∂volume.restrict (J' ×ˢ ball y a), c ≤ v z := by
    filter_upwards [hHeight, ae_restrict_mem (hJ'm.prod measurableSet_ball)]
      with z hz hz'
    rw [show v z = u z from hvExt z.1 z.2 (hDonor hz'.2)]
    exact hz
  have hSmall : ball x₀ (R / 8) ⊆ D := ball_subset_ball (by linarith only [hR])
  have hSep : ball y a ⊆ (ball x₀ (R / 8))ᶜ :=
    hDonor.trans (compl_subset_compl.mpr hSmall)
  have hMeas : AEStronglyMeasurable v
      (volume.restrict (J ×ˢ (univ : Set (Space d)))) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hJI le_rfl) le_rfl)
  let B : ℝ≥0∞ := ENNReal.ofReal ((R / 8) ^ (2 * s)) *
    (ENNReal.ofReal (c / M ^ ((d : ℝ) + 2 * s)) * volume (ball y a)) *
    volume J'
  have hTailBudget : B ≤ tailTimeNorm 1 J s (R / 8) x₀ v := by
    simpa only [B] using ordinary_tail_time_lower_bound_of_ae_lower_on_ball hs
      (show 0 < R / 8 by positivity) ha hc hM x₀ y hJ' hJpos hSep hDistance
      v hMeas hHeightV
  let T := tailTimeNorm 1 J s (R / 8) x₀ v
  have hBound : ∀ᵐ z ∂volume.restrict Q,
      B.toReal / (C * b) ≤ U z := by
    filter_upwards [hLower, ae_restrict_of_ae_restrict_of_subset hQI hRange,
      hU.2] with z hz hz' he
    have hTtoReal : T.toReal ≤ C * b * v z := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rw [ENNReal.toReal_ofReal
        (mul_nonneg (mul_nonneg hC.le hb.le) hz'.1)] at h
      exact h
    have hBtoReal : B.toReal ≤ T.toReal :=
      ENNReal.toReal_mono hTpastFin.ne hTailBudget
    have hvLower : B.toReal / (C * b) ≤ v z :=
      (div_le_iff₀ (mul_pos hC hb)).2
        ((hBtoReal.trans hTtoReal).trans_eq (mul_comm (C * b) (v z)))
    exact hvLower.trans (hz'.2.trans_eq he)
  have hEq : (fun z => max (U z) (B.toReal / (C * b))) =ᵐ[volume.restrict Q] U :=
    hBound.mono fun _ hz => max_eq_left hz
  have hEqOn := Measure.eqOn_open_of_ae_eq hEq hQOpen
    (hU.1.sup continuousOn_const) hU.1
  exact fun z hz => (le_max_right (U z) (B.toReal / (C * b))).trans_eq (hEqOn hz)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
