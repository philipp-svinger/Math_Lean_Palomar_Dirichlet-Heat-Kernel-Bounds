/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTailOrder
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A separated past donor gives pointwise positivity in the later Harnack window. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Transfer the positive-tail weak Harnack consequence to the nonnegative
solution with nonnegative source. A separated positive part of the true
past exterior is enough to give strict later positivity. -/
theorem nonnegative_solution_positive_later_of_separated_donor
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) {p : ℝ≥0∞} (hp : 2 ≤ p) :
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
      (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
    ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ J → 0 < (volume : Measure ℝ) J' →
    ∀ (y : Space d) (a c : ℝ), 0 < a → 0 < c → ball y a ⊆ Dᶜ →
      (∀ᵐ z ∂volume.restrict (J' ×ˢ ball y a), c ≤ u z) →
      ∀ z ∈ Q, 0 < U z := by
  intro b I D J Q hu hF hF₀ hU₀ hT hU H hH hRep J' hJ'm hJ' hJpos y a c ha hc hDonor hHeight
  have hb : 0 < b := Real.rpow_pos_of_pos hR _
  have hIpos : t₀ - b < t₀ + b := by linarith only [hb]
  have hDpos : 0 < 16 * R / 7 := by positivity
  obtain ⟨v, hv, hvExt, hRange⟩ := nonnegative_homogeneous_replacement_exists
    hd hs hs₁ hlower hupper x₀ hDpos D isOpen_ball le_rfl hIpos K hK u f H
    hu hF hF₀ hU₀ hH hRep
  have hTV : tailTimeNorm p I s (8 * R / 7) x₀ v < ∞ :=
    (ordinary_tail_time_norm_mono_of_ae_nonneg p s (8 * R / 7) x₀ I v u
      hv.2.2.2.1 hRange).trans_lt hT
  obtain ⟨C, hC, hWeakHarnack⟩ := Interior.publicWeak_physical_positive_tail_weak_harnack_exists
    hd hs hs₁ hlower hupper
  obtain ⟨hTpastFin, hLower⟩ := hWeakHarnack t₀ x₀ R hR K hK v hv p hp hTV
    (hRange.mono fun _ hz => hz.1)
  have hJI : J ⊆ I := by
    apply Ioo_subset_Ioo <;> linarith only [hb]
  have hQI : Q ⊆ I ×ˢ (univ : Set (Space d)) := by
    apply Set.prod_mono _ (subset_univ _)
    apply Ioo_subset_Ioo <;> linarith only [hb]
  have hQOpen : IsOpen Q := isOpen_Ioo.prod isOpen_ball
  have hHeightV : ∀ᵐ z ∂volume.restrict (J' ×ˢ ball y a), c ≤ v z := by
    filter_upwards [hHeight, ae_restrict_mem (hJ'm.prod measurableSet_ball)] with z hz hz'
    rw [show v z = u z from hvExt z.1 z.2 (hDonor hz'.2)]
    exact hz
  have hSmall : ball x₀ (R / 8) ⊆ D := ball_subset_ball (by linarith only [hR])
  have hSep : ball y a ⊆ (ball x₀ (R / 8))ᶜ :=
    hDonor.trans (compl_subset_compl.mpr hSmall)
  have hMeas : AEStronglyMeasurable v (volume.restrict (J ×ˢ (univ : Set (Space d)))) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hJI le_rfl) le_rfl)
  have hTailPos := ordinary_tail_time_one_pos_of_ae_lower_on_ball hs
    (show 0 < R / 8 by positivity) ha hc x₀ y hJ' hJpos hSep v hMeas hHeightV
  let T := tailTimeNorm 1 J s (R / 8) x₀ v
  have hTReal : 0 < T.toReal := ENNReal.toReal_pos hTailPos.ne' hTpastFin.ne
  let L := T.toReal / (C * b)
  have hL : 0 < L := div_pos hTReal (mul_pos hC hb)
  have hULower : ∀ᵐ z ∂volume.restrict Q, L ≤ U z := by
    filter_upwards [hLower, ae_restrict_of_ae_restrict_of_subset hQI hRange, hU.2] with z hz hz' he
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hb.le) hz'.1)] at h
    have hvL : L ≤ v z :=
      (div_le_iff₀ (mul_pos hC hb)).2 (by simpa only [mul_comm (v z)] using h)
    exact hvL.trans (hz'.2.trans_eq he)
  have hEq : (fun z => max (U z) L) =ᵐ[volume.restrict Q] U :=
    hULower.mono fun _ hz => max_eq_left hz
  have hEqOn := Measure.eqOn_open_of_ae_eq hEq hQOpen (hU.1.sup continuousOn_const) hU.1
  exact fun z hz => hL.trans_le ((le_max_right (U z) L).trans_eq (hEqOn hz))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
