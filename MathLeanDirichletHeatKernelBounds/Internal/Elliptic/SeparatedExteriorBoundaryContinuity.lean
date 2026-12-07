/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorEnergySolution
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedPhysicalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Continuity of the actual separated-exterior energy profile across the boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The actual homogeneous global-energy function gives a stationary
public weak solution on any finite open time interval. -/
theorem stationary_isWeakSolution_of_homogeneous_memHs
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : Space d → ℝ) (hu : MemHs s u)
    (hForm : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) D (fun z => u z.2) 0 := by
  obtain ⟨C, _, hTail⟩ := Variational.weightedTailNorm_le_of_memLp_two hd hs
  have huTail := (hTail u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  have hLocal : MemLocalEnergy s D univ u :=
    ⟨by simpa only [Measure.restrict_univ] using hu.1.aemeasurable,
      hu.1.mono_measure (Measure.restrict_le_self),
      (fractionalEnergy_mono s u (subset_univ D) subset_rfl).trans_lt hu.2⟩
  let W : Variational.InteractionLift d s D := ⟨u, hLocal, huTail⟩
  have hSource : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
  have hEq (p : HsZero d s D) :
      energyForm (fun _ : ℝ => K₀) 0 W (Hs.toL2 s (p : Hs d s)) =
        (Variational.energyTriple hd s hs hs₁ D hD).pivot (hSource.toLp 0) p := by
    rw [hSource.toLp_zero, Variational.HilbertTriple.pivot_apply, inner_zero_left]
    exact hForm p
  intro a b hab
  change IsWeakSolution s (fun _ => K₀) (Ioo a b) D
    (fun z => W z.2) (fun _ => 0)
  exact Variational.stationary_isWeakSolution_of_energyForm_eq hd hs hs₁ hab D hD hDb
    K₀ hK hlower hupper 0 hSource W hEq

/-- A bounded harmonic energy representative continuous in its interior
and equal to continuous data outside is continuous everywhere when the
exterior datum vanishes in the boundary region of a (C¹,α) cap. -/
theorem stationary_harmonic_continuous_of_c1Alpha_zero_near_boundary
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (u g : Space d → ℝ) (hu : MemHs s u) (huCont : ContinuousOn u D)
    (hg : Continuous g) (hExt : ∀ x ∉ D, u x = g x)
    (hZero : ∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0)
    (hBound : ∀ x, |u x| ≤ 1)
    (hForm : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    Continuous u := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hWeak := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
    K₀ hK D hD.1 hDb u hu hForm
  obtain ⟨C₀, _, hTail⟩ := Variational.weightedTailNorm_le_of_memLp_two hd hs
  have hTailFin := (hTail u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  let T := (weightedTailNorm s u).toReal
  have hTailBound : weightedTailNorm s u ≤ ENNReal.ofReal T :=
    (ENNReal.ofReal_toReal hTailFin.ne).ge
  obtain ⟨_, _, _, _, _, hHolder⟩ :=
    stationary_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxD : x ∈ D
  · exact huCont.continuousAt (hD.1.mem_nhds hxD)
  by_cases hxC : x ∈ closure D
  · have hxFront : x ∈ frontier D := by rw [hD.1.frontier_eq]; exact ⟨hxC, hxD⟩
    obtain ⟨R, hR, hR₁, hChart⟩ :=
      DomainClosing.compact_patch_uniform_small_slope_dilation hD hα
        (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hxFront)
    obtain ⟨_, _, ν, hν, g₀, hg₀, hLip, hGraph⟩ := hChart x (mem_singleton _) R hR le_rfl
    have hxNorm : ‖x‖ ≤ 2 := mem_closedBall_zero_iff.mp
      (closure_ball_subset_closedBall (closure_mono hSmall hxC))
    have hBall : ball x R ⊆ ball (0 : Space d) 3 := by
      intro y hy
      have h := dist_triangle y x (0 : Space d)
      rw [dist_zero_right, dist_zero_right] at h
      exact mem_ball_zero_iff.mpr (by linarith only [h, mem_ball.mp hy, hxNorm, hR₁])
    have hSourceTime : -(R ^ (2 * s)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hR _)
    have hCap := IsWeakSolution.restrict_space s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      D (D ∩ ball x R) (fun z => u z.2) 0 (hWeak _ _ hSourceTime)
      (hD.1.inter isOpen_ball) inter_subset_left
    have hExterior : u =ᵐ[volume.restrict (ball x R \ D)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff hD.1.measurableSet)] with y hy
      exact hZero y ⟨hBall hy.1, hy.2⟩
    obtain ⟨v, hv, hRep, hZeroV, _, _⟩ := hHolder K₀ hK hTrans D hD.1 x hxFront R hR
      ν hν g₀ hg₀ hLip hGraph u 0 hCap hExterior 1 T 0 zero_le_one ENNReal.toReal_nonneg
      le_rfl (Eventually.of_forall hBound) hTailBound
      (Eventually.of_forall fun _ => abs_zero.le)
    let S := ball x (R / 32)
    have hI := hD.1.inter (isOpen_ball : IsOpen S)
    have hEqD : EqOn u v (D ∩ S) := Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hRep) hI
      (huCont.mono inter_subset_left) (hv.mono inter_subset_right)
    have hEq : EqOn u v S := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact hEqD ⟨hyD, hy⟩
      · have hS : S ⊆ ball x R := ball_subset_ball (div_le_self hR.le (by norm_num))
        exact (hZero y ⟨hBall (hS hy), hyD⟩).trans (hZeroV y hy hyD).symm
    exact (hv.congr hEq).continuousAt (isOpen_ball.mem_nhds
      (mem_ball_self (div_pos hR (by norm_num))))
  · have hNear : u =ᶠ[𝓝 x] g := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (closure D)ᶜ from hxC)] with y hy
      exact hExt y (fun h => hy (subset_closure h))
    exact hg.continuousAt.congr_of_eventuallyEq hNear

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
