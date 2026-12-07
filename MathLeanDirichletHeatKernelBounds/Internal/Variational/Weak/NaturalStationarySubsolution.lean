/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryPublicTestPair
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryPublicTimeCancellation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import Mathlib.Tactic.Linarith

/-! Stationary public subsolutions from the spatial nonnegative-test inequality,
on the regional-energy and linear-tail carrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem naturalSubsolution_test_domain_mono
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D E : Set (Space d)}
    {φ φt : SpaceTime d → ℝ} (hDE : D ⊆ E)
    (hφ : IsWeakTestFunction s I D φ φt) :
    IsWeakTestFunction s I E φ φt := by
  refine ⟨hφ.1, ?_, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩
  exact ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Subset.rfl) (compl_subset_compl.mpr hDE)) hφ.2.1

private theorem naturalSubsolution_nonpos_balance (x y z : ℝ)
    (hx : x = 0) (hy : y ≤ 0) (hz : z = 0) : -x + y ≤ z := by
  rw [hx, hz, neg_zero, zero_add]
  exact hy

/-- A stationary natural-carrier profile satisfying the spatial variational
inequality is a public weak subsolution against every nonnegative nonsmooth
admissible test on any bounded open spatial domain. -/
theorem natural_stationary_isWeakSubsolution_of_energyForm_nonpos
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hform : ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) ≤ 0) :
    ∀ a b : ℝ, a < b →
      IsWeakSubsolution s (fun _ : ℝ => K0) (Ioo a b) D
        (fun z : SpaceTime d => u z.2) 0 := by
  obtain ⟨L, hL, hDL⟩ := hbD.subset_ball_lt 1 (0 : Space d)
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hL1pos : 0 < L + 1 := by linarith only [hLpos]
  let U : Set (Space d) := ball 0 (L + 1)
  have hLU : ball (0 : Space d) L ⊆ U :=
    ball_subset_ball (by linarith)
  have hDU : D ⊆ U := hDL.trans hLU
  have huBig := huLocal (L + 1) hL1pos
  have huDU : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume hDU),
      (fractionalEnergy_mono s u hDU (Subset.rfl)).trans_lt huBig.2.2⟩
  have hclosure : closure D ⊆ U := by
    intro x hx
    have hxL := closure_mono hDL hx
    have hxnorm := mem_closedBall.mp (closure_ball_subset_closedBall hxL)
    exact mem_ball.mpr (lt_of_le_of_lt hxnorm (by linarith))
  intro a b hab
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have htimevol : ((volume : Measure ℝ).restrict (Ioo a b)) univ < ⊤ :=
    measure_lt_top _ _
  have hum : AEStronglyMeasurable (fun z : SpaceTime d => u z.2)
      (volume.restrict (Ioo a b ×ˢ univ)) :=
    (hucont.measurable.comp measurable_snd).aestronglyMeasurable.restrict
  have hnorms := energyRepresentative_mixedNorms D (a := a) (b := b)
    (fun z : SpaceTime d => u z.2)
    (fun _ : ℝ => huDU.2.1.toLp u)
    continuousOn_const (fun _ _ => ⟨huDU.2.1, rfl⟩)
  have henergy : (∫⁻ t in Ioo a b, fractionalEnergy s D U u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top huDU.2.2 htimevol
  have htail : (∫⁻ t in Ioo a b, weightedTailNorm s u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hutail htimevol
  refine ⟨isOpen_Ioo, hD, hbD, hum, ?_, hnorms.1, hnorms.2,
    ⟨U, isOpen_ball, hclosure, henergy⟩, htail, ?_⟩
  · exact stronglyMeasurable_const.aestronglyMeasurable
  · intro φ φt hφ hφnonneg
    have htime := stationary_publicTest_time_pairing_eq_zero hd hs0 hs1 hab
      D hD hbD u huDU.2.1 φ φt hφ
    have hφL : IsWeakTestFunction s (Ioo a b) (ball (0 : Space d) L) φ φt :=
      naturalSubsolution_test_domain_mono hDL hφ
    have hpair := natural_stationary_publicTest_pair_integrable hd hs0 hlower hupper
      K0 hK u hucont huLocal hutail L hLpos a b hab hφL
    have hsource : Integrable (fun z : SpaceTime d => (0 : ℝ) * φ z)
        (volume.restrict (Ioo a b ×ˢ D)) := by
      simp only [zero_mul]
      constructor
      · exact stronglyMeasurable_const.aestronglyMeasurable
      · simp [HasFiniteIntegral]
    have hsourceIntegral : (∫ t in Ioo a b, ∫ x in D, (0 : ℝ) * φ (t, x)) = 0 := by
      simp only [zero_mul, integral_zero]
    have hpositiveSlices : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ φ (t, x) := by
      have hp := hφnonneg
      rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hp
      exact Measure.ae_ae_of_ae_prod hp
    let : NormedAddCommGroup (HsZero d s D) := inferInstance
    let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    obtain ⟨v, hv⟩ := publicTest_energyPath hφ
    have hEnonpos : (fun t => energyForm (fun _ : ℝ => K0) t u (fun x => φ (t, x)))
        ≤ᵐ[volume.restrict (Ioo a b)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hv, hpositiveSlices] with t ht hsign
      have hvnonneg : (0 : Space d → ℝ) ≤ᵐ[volume]
          (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) := by
        filter_upwards [ht, hsign] with x hx hpx
        change 0 ≤ Hs.toL2 s (v t : Hs d s) x
        rw [hx]
        exact hpx
      have hrep := energyForm_congr_ae (fun _ : ℝ => K0) t
        (Filter.EventuallyEq.rfl : u =ᵐ[volume] u) ht.symm
      exact hrep.le.trans (hform (v t) hvnonneg)
    have henergyIntegral :
        (∫ t in Ioo a b, energyForm (fun _ : ℝ => K0) t u (fun x => φ (t, x))) ≤ 0 :=
      integral_nonpos_of_ae hEnonpos
    refine ⟨htime.1, ?_, hpair, ?_⟩
    · simpa only [Pi.zero_apply] using hsource
    · exact naturalSubsolution_nonpos_balance _ _ _ htime.2 henergyIntegral
        (by simpa only [Pi.zero_apply] using hsourceIntegral)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
