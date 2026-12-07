/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Extending interaction energy from an arbitrary buffer to a fixed
spatial ball on which the data are bounded. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- With a uniform bound on the larger ball, the missing pairs in the
interaction energy contribute at most a finite data-independent constant.
The buffer contains a fixed neighborhood of the closure of the active set. -/
theorem fractionalEnergy_interaction_ball_le_of_buffered_bounded
    {d : ℕ} {s R : ℝ} (hs : 0 < s)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hDball : D ⊆ ball 0 R)
    (hU : IsOpen U) (hDU : closure D ⊆ U) (M : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : Space d → ℝ,
      (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 R), |v x| ≤ M) →
      fractionalEnergy s D (ball 0 R) v ≤ fractionalEnergy s D U v + C := by
  let N := ball (0 : Space d) R
  have hDCompact : IsCompact (closure D) := (isBounded_ball.subset hDball).isCompact_closure
  obtain ⟨δ, hδ, hδU⟩ := hDCompact.exists_thickening_subset_open hU hDU
  have hSep (x y : Space d) (hx : x ∈ D) (hy : y ∉ U) : δ ≤ ‖x - y‖ := by
    by_contra! h
    apply hy
    apply hδU
    apply ball_subset_thickening (subset_closure hx) δ
    simpa only [mem_ball, dist_comm y x, dist_eq_norm] using h
  let J := energyInteraction D U
  let A := energyInteraction D N
  let B := A \ J
  have hJ : MeasurableSet J :=
    (hU.measurableSet.prod hU.measurableSet).diff (hD.compl.prod hD.compl)
  have hA : MeasurableSet A :=
    (measurableSet_ball.prod measurableSet_ball).diff (hD.compl.prod hD.compl)
  have hB : MeasurableSet B := hA.diff hJ
  let q := (d : ℝ) + 2 * s
  let C := ENNReal.ofReal ((2 * M) ^ 2 / δ ^ q)
  have hBSub : B ⊆ N ×ˢ N := fun _ hz => hz.1.1
  refine ⟨C * (volume : Measure (Space d × Space d)) B, ?_, ?_⟩
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    apply (measure_mono hBSub).trans_lt
    rw [space_pair_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  intro v hv
  have hPair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict (N ×ˢ N),
      |v z.1| ≤ M ∧ |v z.2| ≤ M := by
    rw [space_pair_restrict_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae hv] with z h₁ h₂
    exact ⟨h₁, h₂⟩
  have hMajor (z : Space d × Space d) (hz : z ∈ B)
      (hz₁ : |v z.1| ≤ M) (hz₂ : |v z.2| ≤ M) : fractionalEnergyIntegrand s v z ≤ C := by
    obtain ⟨⟨_, hzAct⟩, hzJ⟩ := hz
    have hzSep : δ ≤ ‖z.1 - z.2‖ := by
      by_cases hx : z.1 ∈ D
      · have hy : z.2 ∉ U := fun hy => hzJ ⟨⟨hDU (subset_closure hx), hy⟩, hzAct⟩
        exact hSep z.1 z.2 hx hy
      · have hy : z.2 ∈ D := by by_contra hy; exact hzAct ⟨hx, hy⟩
        have hxU : z.1 ∉ U := fun h => hzJ ⟨⟨h, hDU (subset_closure hy)⟩, hzAct⟩
        rw [norm_sub_rev]
        exact hSep z.2 z.1 hy hxU
    have hAbs := (abs_sub (v z.1) (v z.2)).trans
      (show |v z.1| + |v z.2| ≤ 2 * M by
        linarith only [hz₁, hz₂])
    have hNum : (v z.1 - v z.2) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs (v z.1 - v z.2)]
      gcongr
    have hDen := Real.rpow_le_rpow hδ.le hzSep (show 0 ≤ q from by dsimp only [q]; positivity)
    exact ENNReal.ofReal_le_ofReal
      (div_le_div₀ (sq_nonneg _) hNum (Real.rpow_pos_of_pos hδ q) hDen)
  have hFar : (∫⁻ z in B, fractionalEnergyIntegrand s v z) ≤
      C * (volume : Measure (Space d × Space d)) B := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae_restrict_of_subset hBSub hPair]
      with z hz hb
    exact hMajor z hz hb.1 hb.2
  have hNear : (∫⁻ z in A ∩ J, fractionalEnergyIntegrand s v z) ≤ fractionalEnergy s D U v :=
    lintegral_mono_set inter_subset_right
  change (∫⁻ z in A, fractionalEnergyIntegrand s v z) ≤ _
  rw [← lintegral_inter_add_sdiff _ _ hJ]
  exact add_le_add hNear hFar

/-- The original arbitrary buffer of a public weak solution can be replaced
by a fixed bounded ball enclosing the test domain, provided the solution is
essentially bounded on that ball. -/
theorem publicWeak_interaction_ball_finite_of_bounded
    {d : ℕ} {s a b R M : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hDball : D ⊆ ball 0 R) (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ ball (0 : Space d) R), |u z| ≤ M) :
    (∫⁻ t in Ioo a b, fractionalEnergy s D (ball (0 : Space d) R) (fun x => u (t, x))) < ∞ := by
  obtain ⟨U, hU, hDU, hE⟩ := hu.2.2.2.2.2.2.2.1
  obtain ⟨C, hC, hEnergy⟩ := fractionalEnergy_interaction_ball_le_of_buffered_bounded
    hs D U hu.2.1.measurableSet hDball hU hDU M
  have hS := ae_slices_of_ae_spacetime_restrict hBound
  have hLe : (∫⁻ t in Ioo a b, fractionalEnergy s D (ball (0 : Space d) R) (fun x => u (t, x))) ≤
      ∫⁻ t in Ioo a b, fractionalEnergy s D U (fun x => u (t, x)) + C := by
    apply lintegral_mono_ae
    filter_upwards [hS] with t ht
    exact hEnergy (fun x => u (t, x)) ht
  rw [lintegral_add_right _ measurable_const, lintegral_const,
    Measure.restrict_apply_univ] at hLe
  exact hLe.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hE, ENNReal.mul_lt_top hC measure_Ioo_lt_top⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
