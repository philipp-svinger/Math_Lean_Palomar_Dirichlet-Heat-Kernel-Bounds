/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend a global smooth nonnegative-test energy inequality to compactly
supported nonnegative Hˢ tests by positive convolution and local pairing
continuity. The first input remains in the actual local-energy/tail carrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter Metric
open scoped ContDiff Convolution ENNReal Topology

private theorem hsMollify_nonneg_of_ae_nonneg {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (w : Space d → ℝ) (hw : 0 ≤ᵐ[volume] w) (x : Space d) :
    0 ≤ hsMollify ε hε w x := by
  change 0 ≤ ∫ y : Space d, hsMollifierKernel ε hε y * w (x - y)
  apply integral_nonneg_of_ae
  filter_upwards [
    (quasiMeasurePreserving_sub_left_of_right_invariant
      (μ := (volume : Measure (Space d))) x).ae hw] with y hy
  exact mul_nonneg (hsMollifierKernel_nonneg ε hε y) hy

/-- A smooth global nonnegative-test inequality extends to every compactly
supported nonnegative `Hˢ` test. Mollification is performed inside a derived
bounded buffer; no density assertion at an ambient-domain boundary is needed. -/
theorem local_energy_smooth_subsolution_le_on_compact_hs_tests
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u)
    (htail : weightedTailNorm s u < ⊤)
    (hsmooth : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → energyForm (fun _ : ℝ => K0) 0 u φ ≤ 0) :
    ∀ w : Space d → ℝ, MemHs s w → HasCompactSupport w →
      0 ≤ᵐ[volume] w → energyForm (fun _ : ℝ => K0) 0 u w ≤ 0 := by
  intro w hw hcompact hw_nonneg
  obtain ⟨R, hRone, hRsupport⟩ := hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  let D : Set (Space d) := ball 0 (R + 1)
  let U : Set (Space d) := ball 0 (R + 2)
  have hRpos : 0 < R := by linarith
  have hDmeas : MeasurableSet D := measurableSet_ball
  have hDbounded : Bornology.IsBounded D := isBounded_ball
  have hUmeas : MeasurableSet U := measurableSet_ball
  have hDU : closure D ⊆ U := by
    apply (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    exact closedBall_subset_ball (by linarith)
  have hDsubU : D ⊆ U := subset_closure.trans hDU
  have hWinside : tsupport w ⊆ D := by
    exact hRsupport.trans (Metric.ball_subset_ball (by linarith))
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 / 2 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < R + 1 := by
      simpa only [D, Metric.mem_ball, dist_zero_right] using hx
    have hynorm : R + 2 ≤ ‖y‖ := by
      by_contra hnot
      have hylt : ‖y‖ < R + 2 := lt_of_not_ge hnot
      exact hy (by simpa only [U, Metric.mem_ball, dist_zero_right] using hylt)
    have htriangle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
    have hstrict : 1 < ‖x - y‖ := by linarith
    linarith
  have hbig : MemLocalEnergy s U U u := by
    simpa only [U] using hlocal (R + 2) (by linarith)
  have hlocalDU : MemLocalEnergy s D U u := by
    refine ⟨hbig.1, ?_, ?_⟩
    · exact hbig.2.1.mono_measure (Measure.restrict_mono hDsubU le_rfl)
    · exact (fractionalEnergy_mono s u hDsubU (Subset.rfl)).trans_lt hbig.2.2
  have hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) :=
    hucont.aemeasurable.mono_measure Measure.restrict_le_self
  have hzeroW : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 := by
    apply (ae_restrict_iff' hDmeas.compl).2
    exact Filter.Eventually.of_forall fun x hx => by
      have hnot : x ∉ Function.support w := by
        intro hxs
        exact hx (hWinside (subset_tsupport w hxs))
      simpa only [Function.mem_support, not_not] using hnot
  obtain ⟨⟨δ, hδ, hsmall⟩, hconv⟩ :=
    hsMollify_compact_approximation hd hs0 hs1 w hw hcompact
      D isOpen_ball hWinside
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
  have hεpos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    exact div_pos hδ (by positivity)
  have hεlt (n : ℕ) : ε n < δ := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    have hprod : 0 < δ * ((n : ℝ) + 1) := mul_pos hδ (by positivity)
    nlinarith
  let wε : ℕ → Space d → ℝ := fun n => hsMollify (ε n) (hεpos n) w
  have hprops (n : ℕ) := hsmall (ε n) (hεpos n) (hεlt n)
  have hmem (n : ℕ) : MemHs s (wε n) := (hprops n).1
  have hsmoothε (n : ℕ) : ContDiff ℝ ∞ (wε n) := (hprops n).2.1
  have hcompactε (n : ℕ) : HasCompactSupport (wε n) := (hprops n).2.2.1
  have hsupportε (n : ℕ) : Function.support (wε n) ⊆ D := (hprops n).2.2.2
  have hnonnegε (n : ℕ) : ∀ x, 0 ≤ wε n x := by
    intro x
    exact hsMollify_nonneg_of_ae_nonneg (ε n) (hεpos n) w hw_nonneg x
  have hzeroε (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, wε n x = 0 := by
    apply (ae_restrict_iff' hDmeas.compl).2
    exact Filter.Eventually.of_forall fun x hx => by
      have hnot : x ∉ Function.support (wε n) := fun hxs => hx (hsupportε n hxs)
      simpa only [Function.mem_support, not_not] using hnot
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hεzero : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε] using Filter.Tendsto.const_div_atTop hden δ
  have hεwithin : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hεzero, Filter.Eventually.of_forall hεpos⟩
  have hgraphConv := hconv.comp hεwithin
  have hseqEq (n : ℕ) :
      hsMollifyCompactAtHs hd hs0 hs1 w hw hcompact (ε n) =
        Hs.ofMemHs s (wε n) (hmem n) := by
    simp [hsMollifyCompactAtHs, wε, hεpos]
  have hHsConv : Tendsto (fun n => Hs.ofMemHs s (wε n) (hmem n))
      atTop (𝓝 (Hs.ofMemHs s w hw)) := by
    exact hgraphConv.congr' (Filter.Eventually.of_forall hseqEq)
  have hpairConv := localEnergy_testPair_tendsto hd hs0 hK hlambda hLambda
    0 D U hDbounded hDmeas hUmeas hDU (1 / 2) (by norm_num) hsep
    u hlocalDU hext htail atTop wε w hmem hw hzeroε hzeroW hHsConv
  have hineq (n : ℕ) : energyForm (fun _ : ℝ => K0) 0 u (wε n) ≤ 0 :=
    hsmooth (wε n) (hsmoothε n) (hcompactε n) (hnonnegε n)
  exact isClosed_Iic.mem_of_tendsto hpairConv (Filter.Eventually.of_forall hineq)

end MathLeanDirichletHeatKernelBounds.Internal
