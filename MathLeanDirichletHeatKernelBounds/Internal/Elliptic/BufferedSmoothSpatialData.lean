/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ExpandingBallGrowthLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BoundedRegionalFullInteraction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-! Bounded profiles smooth on a larger domain have full interaction energy on a buffered one. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

/-- A cutoff agrees with a bounded locally smooth profile throughout an
open buffer. The profile itself has finite full interaction energy on
the smaller domain and a finite weighted tail. -/
theorem exists_buffered_smooth_spatial_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (D Ω : Set (Space d)) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hΩ : IsOpen Ω) (hDΩ : closure D ⊆ Ω)
    (W : Space d → ℝ) (hW : Continuous W) (hSmooth : ContDiffOn ℝ ∞ W Ω)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, |W x| ≤ M) :
    ∃ (r : ℝ) (U : Set (Space d)) (η : Space d → ℝ),
      0 < r ∧ IsOpen U ∧ closure D ⊆ U ∧
      (∀ x ∈ D, ∀ y ∉ U, r ≤ ‖x - y‖) ∧
      ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, η x = 1) ∧
      ContDiff ℝ ∞ (fun x => η x * W x) ∧ HasCompactSupport (fun x => η x * W x) ∧
      MemLocalEnergy s D univ W ∧ weightedTailNorm s W < ⊤ := by
  obtain ⟨ε, hε, hThick⟩ := hDb.isCompact_closure.exists_cthickening_subset_open hΩ hDΩ
  let r := ε / 4
  let U := thickening r (closure D)
  let V := thickening ε (closure D)
  let A := cthickening (ε / 2) (closure D)
  have hr : 0 < r := div_pos hε (by norm_num)
  have hU : IsOpen U := isOpen_thickening
  have hClU : closure D ⊆ U := self_subset_thickening hr _
  have hSep (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∉ U) : r ≤ ‖x - y‖ := by
    apply le_of_not_gt
    intro h
    exact hy (mem_thickening_iff.mpr ⟨x, subset_closure hx, by rwa [dist_comm, dist_eq_norm]⟩)
  have hUV : U ⊆ A := thickening_subset_cthickening_of_le (by dsimp only [r]; linarith) _
  have hAV : A ⊆ V := cthickening_subset_thickening' hε (by linarith) _
  obtain ⟨η, hη, hηRange, hηSupport, hηOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening
      isClosed_cthickening hAV
  let P (x : Space d) := η x * W x
  have hVΩ : closure V ⊆ Ω :=
    (closure_thickening_subset_cthickening _ _).trans hThick
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact hη.contDiffAt.mul (hSmooth.contDiffAt (hΩ.mem_nhds hx))
    · have hOut : x ∈ (closure V)ᶜ := fun h => hx (hVΩ h)
      have hEq : P =ᶠ[𝓝 x] (fun _ : Space d => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hOut] with y hy
        have hn : y ∉ Function.support η := by
          rw [hηSupport]
          exact fun h => hy (subset_closure h)
        change η y * W y = 0
        rw [Function.notMem_support.mp hn, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hηComp : HasCompactSupport η := by
    change IsCompact (closure (Function.support η))
    rw [hηSupport]
    exact (hDb.isCompact_closure.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hPComp : HasCompactSupport P := hηComp.mul_right
  have hPhs : MemHs s P := memHs_of_contDiff_compact hd hs hs₁ P hP hPComp
  have hEqOn : EqOn P W U := by
    intro x hx
    change η x * W x = W x
    rw [(hηOne x).mp (hUV hx), one_mul]
  have hDU : D ⊆ U := subset_closure.trans hClU
  have hWL : MemLocalEnergy s D U W := by
    refine ⟨hW.measurable.aemeasurable,
      (memLp_congr_ae ((hEqOn.mono hDU).aeEq_restrict hD)).mp (hPhs.1.restrict D), ?_⟩
    rw [← fractionalEnergy_congr_ae_restrict s D U (hEqOn.aeEq_restrict hU.measurableSet)]
    exact (fractionalEnergy_mono s P (subset_univ _) (subset_univ _)).trans_lt hPhs.2
  have hFull := boundedRegional_memLocalEnergy_full hd hs hDb hD hU.measurableSet hDU hr hSep
    M hM W hW.measurable.aemeasurable hBound hWL
  have hTail := weightedTailNorm_lt_top_of_pointwise_subcritical_growth hd s 0 M hs le_rfl
    (by positivity) hM hW.measurable.aemeasurable (fun x => by
      simpa only [Real.rpow_zero, mul_one] using hBound x)
  exact ⟨r, U, η, hr, hU, hClU, hSep, hη, fun x => hηRange (mem_range_self x),
    fun x hx => (hηOne x).mp (hUV hx), hP, hPComp, hFull, hTail⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
