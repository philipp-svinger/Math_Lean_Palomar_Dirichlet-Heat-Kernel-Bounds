/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperFactorStep
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.FixedHopfCharts
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryGrowthAffineParent
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ClampedKernelCharts

/-! A fixed finite chart family gives a uniform terminal estimate in both time directions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Elliptic
open scoped ENNReal

/-- The same constant and radius work in both time directions and for every
small parent of a bounded C¹,α domain. -/
theorem uniform_boundary_terminal_growth_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ωbuf : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hΩbuf : IsOpen Ωbuf) (hΩΩbuf : closure Ω ⊆ Ωbuf) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      UniformBoundaryTerminalGrowthOn s σ lower upper R₀ C Ω Ωbuf := by
  classical
  obtain ⟨A, hA, hA₁, F, hF, hFE, hCover, O, D, hBuf, hCenter, hDom, hCap, _, hDistance, _, _⟩ :=
    hopf_fixed_normalized_charts_exists hd hα (hαs.trans hs₁).le Ω Ωbuf
      hΩ hΩbounded hΩbuf hΩΩbuf
  let S (i : F) := spatialAffine i.val A hA (O i)
  have hAtChart (i : F) :=
    sharp_boundary_terminal_growth_on_affine_chart_exists hd hs hs₁ hds hα hαs hσ hσs
      hlower hupper Ω (D i) i.val (hFE i.property) A hA (O i) (hDom i).1
      (hCap i).1 (hCap i).2.1 (hCap i).2.2
  choose C₀ Rcap hC₀ hRcap _ hAt using hAtChart
  let : Fintype F := hF.fintype
  let C := 1 + ∑ i : F, C₀ i
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hC₀ i).le)
  have hCi (i : F) : C₀ i ≤ C :=
    (Finset.single_le_sum (fun j _ => (hC₀ j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨_, Rcommon, _, hRcommon, hMin⟩ := finite_exists_common_positive_pair
    (univ : Set F) (Set.toFinite univ) (fun i c r => c = 1 ∧ r = A * Rcap i)
    (fun i _ => ⟨1, A * Rcap i, one_pos, mul_pos hA (hRcap i), rfl, rfl⟩)
  have hRci (i : F) : Rcommon ≤ A * Rcap i := by
    obtain ⟨_, _, _, hr, _, rfl⟩ := hMin i (mem_univ _)
    exact hr
  let U := ⋃ i : F, ball i.val (A / 8)
  have hU : IsOpen U := isOpen_iUnion (fun _ => isOpen_ball)
  have hFront : frontier Ω ⊆ U := by
    intro z hz
    obtain ⟨i, hi⟩ := hCover z hz
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hCompact := boundedDomain_frontier_compact hΩbounded
  obtain ⟨δ, hδ, hInside⟩ := hCompact.exists_thickening_subset_open hU hFront
  let R₀ := min Rcommon (δ / 4)
  have hR₀ : 0 < R₀ := lt_min hRcommon (div_pos hδ (by norm_num))
  refine ⟨R₀, C, hR₀, hC, ?_⟩
  intro R hR hRmax t x hxDepth a I E K hKdata u f M hM N hWeak hZero hHeight hN hCont
  have hCompl := boundedDomain_compl_nonempty hd hΩbounded
  obtain ⟨z, hz, hzx⟩ := exists_nearest_frontier x.property hCompl
  have hDist : dist x.val z < δ := by
    rw [← hzx]
    have hRδ := hRmax.trans (min_le_right Rcommon (δ / 4))
    linarith only [hRδ, hxDepth, hδ]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hInside (mem_thickening_iff.mpr ⟨z, hz, hDist⟩))
  have hNormx : (S i).symm x.val ∈ ball (0 : Space d) (1 / 8) := by
    have h := hDistance i ((S i).symm x.val) 0
    rw [(S i).apply_symm_apply, hCenter i] at h
    apply mem_ball.mpr
    apply (mul_lt_mul_iff_of_pos_left hA).mp
    rw [← h]
    exact (mem_ball.mp hi).trans_eq (by ring)
  have hRadius : R / A ≤ Rcap i := by
    apply (div_le_iff₀ hA).2
    rw [mul_comm]
    exact (hRmax.trans (min_le_left Rcommon (δ / 4))).trans (hRci i)
  let τ := -((1 / 8 : ℝ) ^ (2 * s)) / 2
  let tA := t - A ^ (2 * s) * τ
  have hat : a < t := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hFit : ∃ L : Kernel d, (∀ v ∈ I, K v = L v) ∧
      IsEllipticKernel s lower upper L ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1)
        (rescaleKernel L s tA i.val A hA (O i)) := by
    rcases hKdata with ⟨hKE, hKH⟩ | ⟨a₀, b₀, K₀, rfl, hKE, hKH⟩
    · let L := clampKernelTime hat.le K
      obtain ⟨hKloc, _⟩ := rescale_clampKernelTime_forward_and_reverse_holder
        hat.le hs hσ (hlower.le.trans hupper) hKH tA 0 0 i.val hA hA₁ (O i) (hBuf i)
      exact ⟨L, fun v hv => (clampKernelTime_eq_of_mem hat.le K (Ioo_subset_Icc_self hv)).symm,
        clampKernelTime_elliptic hat.le hKE, hKloc⟩
    · have hOrder : a₀ + b₀ - t ≤ a₀ + b₀ - a := sub_le_sub_left hat.le _
      let Kc := clampKernelTime hOrder K₀
      let L := reverseKernel a₀ b₀ Kc
      obtain ⟨_, hKloc⟩ := rescale_clampKernelTime_forward_and_reverse_holder
        hOrder hs hσ (hlower.le.trans hupper) hKH tA a₀ b₀ i.val hA hA₁ (O i) (hBuf i)
      refine ⟨L, ?_, IsEllipticKernel.reverse (clampKernelTime_elliptic hOrder hKE) a₀ b₀, hKloc⟩
      intro v hv
      exact (clampKernelTime_eq_of_mem hOrder K₀
        ⟨sub_le_sub_left hv.2.le _, sub_le_sub_left hv.1.le _⟩).symm
  obtain ⟨L, hEq, hLE, hLH⟩ := hFit
  have hWeakL := weak_solution_congr_kernel_on_time hEq hWeak
  have hBound := hAt i L hLE t x x.property hNormx hLH R hR hRadius
    u f M hM hWeakL hZero hHeight hN hCont
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCi i)
      (Real.rpow_nonneg hR.le _))
      (add_nonneg hM (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)))
    (Real.rpow_nonneg (boundaryDistance_nonneg Ω _) _))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
