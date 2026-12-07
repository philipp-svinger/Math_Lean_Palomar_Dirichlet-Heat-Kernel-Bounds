/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExteriorBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CompactRepresentativeL2Trace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousReplacement
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison

/-! The maximum principle for the actual variable-kernel Hopf barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The positive donor lower bound transfers to the whole-cylinder comparison
with the actual homogeneous indicator barrier. The initial trace of the
original solution comes from its continuous representative on the closed
physical rectangle, where the original time interval is still open. -/
theorem hopf_variable_barrier_le_original
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {D B E : Set (Space d)} (hB : MeasurableSet B) (hE : IsCompact E) (hDE : D ⊆ E)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U φ : SpaceTime d → ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hu₀ : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ univ), 0 ≤ u z)
    (hf₀ : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), 0 ≤ f z)
    (hDonor : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ B), c ≤ u z)
    (hU : ContinuousOn U (Icc a b ×ˢ E))
    (hUrep : u =ᵐ[volume.restrict (Ioo a b ×ˢ D)] U)
    (hφ : IsWeakSolution s K (Ioo a b) D φ 0)
    (hExt : ∀ t x, x ∉ D → φ (t, x) = B.indicator (fun _ => (1 : ℝ)) x)
    (Hφ : ℝ → Lp ℝ 2 (volume.restrict D)) (hHφ : ContinuousOn Hφ (Icc a b))
    (hHφa : Hφ a = 0)
    (hHφRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hφ t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) :
    (fun z => c * φ z) ≤ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u := by
  let I := Ioo a b
  have hD : MeasurableSet D := hu.2.1.measurableSet
  obtain ⟨H, hH, hSections⟩ := compact_spatial_continuous_l2_trace_exists hD hE hDE U hU
  have hHRep : ∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => u (t, x) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hUrep, ae_restrict_mem measurableSet_Ioo]
      with t ht htI
    change (fun x => u (t, x)) =ᵐ[volume.restrict D] (fun x => U (t, x)) at ht
    exact (hSections t (Ioo_subset_Icc_self htI)).trans ht.symm
  have huD₀ : ∀ᵐ z ∂volume.restrict (I ×ˢ D), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Subset.rfl (subset_univ _)) hu₀
  have hInit := nonnegative_l2_trace_of_nonnegative_spacetime hab D u H hH hHRep huD₀
    a ⟨le_rfl, hab.le⟩
  let v : SpaceTime d → ℝ := fun z => c * φ z
  let Hv : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => c • Hφ t
  have hv : IsWeakSolution s K I D v 0 := by
    simpa only [Pi.zero_apply, mul_zero, show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl]
      using publicWeakSolution_const_mul_sources hφ c
  have hHv : ContinuousOn Hv (Icc a b) := by
    change ContinuousOn (fun t => c • Hφ t) (Icc a b)
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => c) (Icc a b)).smul hHφ
  have hHvRep : ∀ᵐ t ∂volume.restrict I, (Hv t : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => v (t, x) := by
    filter_upwards [hHφRep] with t ht
    filter_upwards [Lp.coeFn_smul c (Hφ t), ht] with x hx he
    change (Hv t : Space d → ℝ) x = c * Hφ t x at hx
    exact hx.trans (congrArg (c * ·) he)
  have hInitLe : (Hv a : Space d → ℝ) ≤ᵐ[volume.restrict D] (H a : Space d → ℝ) := by
    have hVa : Hv a = 0 := by simp only [Hv, hHφa, smul_zero]
    rw [hVa]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D), hInit] with x hx hHx
    exact hx.trans_le hHx
  have hLevel : ∀ᵐ z ∂volume.restrict (I ×ˢ univ),
      c * B.indicator (fun _ => (1 : ℝ)) z.2 ≤ u z := by
    have hPart : (I ×ˢ B) ∪ (I ×ˢ Bᶜ) = I ×ˢ (univ : Set (Space d)) := by
      rw [← Set.prod_union, union_compl_self]
    rw [← hPart]
    refine (ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩
    · filter_upwards [hDonor, ae_restrict_mem (measurableSet_Ioo.prod hB)] with z hz hm
      simpa only [indicator_of_mem hm.2, mul_one] using hz
    · have huB₀ := ae_restrict_of_ae_restrict_of_subset
        (prod_mono (Subset.rfl : I ⊆ I) (subset_univ Bᶜ)) hu₀
      filter_upwards [huB₀, ae_restrict_mem (measurableSet_Ioo.prod hB.compl)] with z hz hm
      rw [indicator_of_notMem hm.2, mul_zero]
      exact hz
  have hvExt : v ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono (Subset.rfl : I ⊆ I) (subset_univ Dᶜ)) hLevel,
      ae_restrict_mem (measurableSet_Ioo.prod hD.compl)] with z hz hm
    simpa only [v, hExt z.1 z.2 hm.2] using hz
  have hi := (weakSubSup_buffered_comparison hd s a b hs hs₁ hab D v u 0 f
    (weakSolution_isWeakSubsolution hv) (weakSolution_isWeakSupersolution hu)
    hf₀ hvExt Hv H hHv hH hHvRep hHRep hInitLe (hlower.le.trans hupper)
    hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)).2
  have hPart : (I ×ˢ D) ∪ (I ×ˢ Dᶜ) = I ×ˢ (univ : Set (Space d)) := by
    rw [← Set.prod_union, union_compl_self]
  rw [← hPart]
  exact (ae_restrict_union_iff _ _ _).2 ⟨hi, hvExt⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
