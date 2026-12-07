/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpHalfPatchLocalCover
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CompactHolderGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

/-! Sharp regularity on closed inner patches under the global kernel condition. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The sharp globally Hölder kernel estimate on any closed inner patch.
The inner radius is fixed before the kernel and data. The
representative agrees almost everywhere with the original weak solution.
The bound also controls the supremum part of the full norm. -/
theorem sharp_boundary_holder_on_inner_patch_under_global_kernel_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω η
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * N) ∧
          ∀ z ∈ closure A, z.2 ∈ frontier Ω → v z = 0 := by
  classical
  let A := cylinder s Ω η
  let S := closure A
  let a := η ^ (2 * s)
  have hA : IsOpen A := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hBounds : S ⊆ Icc (-a) 0 ×ˢ closedBall (0 : Space d) η := by
    refine closure_minimal (Set.prod_mono (fun _ ht => ⟨ht.1.le, ht.2.le⟩)
      (inter_subset_right.trans ball_subset_closedBall)) ?_
    exact isClosed_Icc.prod isClosed_closedBall
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hBounds
  have hLocal (z : S) := sharp_inner_patch_local_cover_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω hΩ hη hη₁ z.val z.property
  choose W P c hW hzW hFit hc hEstimate using hLocal
  have hCover : S ⊆ ⋃ z, W z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover W hW hCover
  let ι := {z // z ∈ t}
  let W' (i : ι) := W i.val
  have hCover' : S ⊆ ⋃ i, W' i := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  let C₀ := 1 + ∑ i ∈ t, c i
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => (hc i).le))
  have hci (i : ι) : c i.val ≤ C₀ := by
    refine (Finset.single_le_sum (fun j _ => (hc j).le) i.property).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨Cg, hCg, hGlue⟩ := parabolicHolderNorm_on_subset_of_compact_local_bounds_exists
    hs hs hS (subset_closure : A ⊆ S) W' (fun i => hW i.val) hCover'
  refine ⟨Cg * C₀, mul_pos hCg hC₀, ?_⟩
  intro J' A' K hK hKH u f B M F N hu hZero hM hF
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hLocalRep (i : ι) := hEstimate i.val K hK hKH u f hu hZero hM hF
  choose w hw hwC hwN hwTrace using hLocalRep
  let U (i : ι) := A ∩ W' i
  have hCoverA : A ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover' (subset_closure hz))
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  obtain ⟨v, hv, hEq⟩ := continuousRepresentative_glue_openCover U
    (fun i => hA.inter (hW i.val)) (fun _ => inter_subset_left) hCoverA u w
    (fun i => continuousRepresentative_restrict (hFit i.val) (hw i))
  have hIn (i : ι) : U i ⊆ closure (P i.val) := (hFit i.val).trans subset_closure
  have hNormᵢ (i : ι) : parabolicHolderNorm s s (closure (P i.val)) (w i) ≤
      ENNReal.ofReal (C₀ * N) :=
    (hwN i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hci i) hN))
  have hFinᵢ (i : ι) : parabolicHolderNorm s s (closure (P i.val)) (w i) ≠ ∞ :=
    (hNormᵢ i).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hReal (i : ι) : (parabolicHolderNorm s s (closure (P i.val)) (w i)).toReal ≤ C₀ * N := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC₀.le hN)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hNormᵢ i)
  have hHeight' (z : SpaceTime d) (hz : z ∈ A) : |v z| ≤ C₀ * N := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCoverA hz)
    rw [hEq i hi]
    exact ((parabolicHolder_pointwise_of_finite s s _ _ (hFinᵢ i)).1 z (hIn i hi)).trans (hReal i)
  have hDiff (i : ι) (z : SpaceTime d) (hz : z ∈ A ∩ W' i)
      (z' : SpaceTime d) (hz' : z' ∈ A ∩ W' i) :
      |v z - v z'| ≤ (C₀ * N) * (|z.1 - z'.1| ^ (s / (2 * s)) + ‖z.2 - z'.2‖ ^ s) := by
    rw [hEq i hz, hEq i hz']
    exact (parabolicHolder_difference_of_finite s s hs hs _ _ (hFinᵢ i) (hIn i hz)
      (hIn i hz')).trans (mul_le_mul_of_nonneg_right (hReal i) (by positivity))
  have hFull := hGlue v (C₀ * N) (mul_nonneg hC₀.le hN) hHeight' hDiff
  obtain ⟨V, hVC, hVU, _, _, hVNorm, _⟩ := parabolicHolder_extend_closure s s hs hs A v
    (hFull.trans_lt ENNReal.ofReal_lt_top).ne
  have hRep : IsContinuousRepresentativeOn A u V :=
    ⟨hVC.mono subset_closure, hv.2.trans (hVU.symm.aeEq_restrict hA.measurableSet)⟩
  refine ⟨V, hRep, hVC, hVNorm.trans ?_, ?_⟩
  · simpa only [mul_assoc] using hFull
  · intro z hz hzFront
    let i : S := ⟨z, hz⟩
    obtain ⟨Z, hZ, hZC, _, hZtrace⟩ := hEstimate i K hK hKH u f hu hZero hM hF
    have hAgree := continuous_representatives_eqOn_closure_inter hA (hW i)
      (hFit i) hRep hZ hVC hZC
    exact (hAgree ⟨hz, hzW i⟩).trans (hZtrace hzFront)

/-- Boundary `C^s` regularity on the closed half-patch under a global kernel Hölder condition. -/
theorem sharp_boundary_holder_under_global_kernel_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 2)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * N) := by
  obtain ⟨C, hC, h⟩ := sharp_boundary_holder_on_inner_patch_under_global_kernel_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω hΩ
    (η := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro J A K hK hKH u f B M F N hu hZero hM hF
  obtain ⟨v, hv, hvC, hvN, _⟩ := h K hK hKH u f hu hZero hM hF
  exact ⟨v, hv, hvC, hvN⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
