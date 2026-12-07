/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExteriorBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Comparison of two actual indicator barriers on nested caps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set Variational

private theorem restrict_closed_L2_trace {d : ℕ} {a b : ℝ} {D E : Set (Space d)}
    (hDE : D ⊆ E) (v : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict E))
    (hH : ContinuousOn H (Icc a b)) (hH₀ : H a = 0)
    (hTrace : ∀ t ∈ Icc a b,
      (H t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => v (t, x)) :
    ∃ J : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn J (Icc a b) ∧ J a = 0 ∧
      ∀ t ∈ Icc a b, (J t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => v (t, x) := by
  let μ : Measure (Space d) := volume.restrict E
  let P := LpToLpRestrictCLM (Space d) ℝ ℝ μ 2 D
  let J (t : ℝ) := P (H t)
  have hJ : ContinuousOn J (Icc a b) := P.continuous.comp_continuousOn hH
  have hJ₀ : J a = 0 := (congrArg P hH₀).trans (map_zero P)
  have hJrep (t : ℝ) (ht : t ∈ Icc a b) :
      (J t : Space d → ℝ) =ᵐ[μ.restrict D] fun x => v (t, x) :=
    Filter.EventuallyEq.trans (LpToLpRestrictCLM_coeFn ℝ D (H t))
      (ae_restrict_of_ae (hTrace t ht))
  have hData : ∃ J : ℝ → Lp ℝ 2 (μ.restrict D),
      ContinuousOn J (Icc a b) ∧ J a = 0 ∧
      ∀ t ∈ Icc a b, (J t : Space d → ℝ) =ᵐ[μ.restrict D] fun x => v (t, x) :=
    ⟨J, hJ, hJ₀, hJrep⟩
  rw [show μ.restrict D = volume.restrict D from Measure.restrict_restrict_of_subset hDE]
    at hData
  exact hData

/-- The solution on the larger open cap dominates the smaller one with the
same literal donor indicator and zero interior initial values. This uses
the larger solution's true trace restricted to the smaller cap. -/
theorem hopf_indicator_barriers_order_of_subset
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {D E B : Set (Space d)} (hD : IsOpen D) (hDE : D ⊆ E) (hB : B ⊆ Eᶜ)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u v : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u 0) (hv : IsWeakSolution s K (Ioo a b) E v 0)
    (huExt : ∀ t x, x ∉ D → u (t, x) = B.indicator (fun _ => (1 : ℝ)) x)
    (hvExt : ∀ t x, x ∉ E → v (t, x) = B.indicator (fun _ => (1 : ℝ)) x)
    (hv₀ : ∀ z, 0 ≤ v z)
    (H : ℝ → Lp ℝ 2 (volume.restrict D)) (J : ℝ → Lp ℝ 2 (volume.restrict E))
    (hH : ContinuousOn H (Icc a b)) (hH₀ : H a = 0)
    (hJ : ContinuousOn J (Icc a b)) (hJ₀ : J a = 0)
    (hHrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hJrep : ∀ t ∈ Icc a b, (J t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => v (t, x)) :
    u ≤ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v := by
  let I := Ioo a b
  obtain ⟨V, hV, hV₀, hVrep⟩ := restrict_closed_L2_trace hDE v J hJ hJ₀ hJrep
  have hvD := IsWeakSolution.restrict s K I I E D v 0 hv isOpen_Ioo Subset.rfl hD hDE
  have hExt : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz
    rw [huExt z.1 z.2 hz.2]
    by_cases h : z.2 ∈ E
    · rw [indicator_of_notMem (fun h' => hB h' h)]
      exact hv₀ z
    · rw [hvExt z.1 z.2 h]
  have hInit : (H a : Space d → ℝ) ≤ᵐ[volume.restrict D] (V a : Space d → ℝ) := by
    rw [hH₀, hV₀]
  have hVrepI : ∀ᵐ t ∂volume.restrict I,
      (V t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => v (t, x) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with t ht
    exact hVrep t (Ioo_subset_Icc_self ht)
  have hOn := (weakSubSup_buffered_comparison hd s a b hs hs₁ hab D u v 0 0
    (weakSolution_isWeakSubsolution hu) (weakSolution_isWeakSupersolution hvD)
    (Eventually.of_forall fun _ => le_rfl) hExt H V hH hV hHrep hVrepI hInit
    (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)).2
  change u ≤ᵐ[volume.restrict (I ×ˢ univ)] v
  rw [← union_compl_self D, Set.prod_union]
  exact (ae_restrict_union_iff _ _ _).2 ⟨hOn, hExt⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
