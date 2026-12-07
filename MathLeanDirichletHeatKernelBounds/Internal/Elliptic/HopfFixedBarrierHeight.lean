/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffHalfPatch
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CompactHolderGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail

/-! The checked sharp estimate gives height on a fixed comparison domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Interior Variational.Applications
open scoped ENNReal

/-- A homogeneous solution of height at most one with zero local exterior
on a fixed unit domain has sharp spatial height from the boundary origin.
The constant is chosen before the actual normalized kernel or solution. -/
theorem hopf_bounded_homogeneous_unit_height_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hFront : (0 : Space d) ∈ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let D := Ω ∩ ball (0 : Space d) 1
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K J D u 0 →
        u =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ 1) →
        ∀ᵐ z ∂volume.restrict (cylinder s (univ : Set (Space d)) (1 / 2)),
          |u z| ≤ C * ‖z.2‖ ^ s := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hGap : (d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞ < s := by
    simp only [invExponent_top, mul_zero, add_zero]
    exact hs
  obtain ⟨A, hA, hSharp⟩ := sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper (p := ∞) (q := ∞) (r := ∞)
    (by norm_num) le_top le_top hGap Ω hΩ
  obtain ⟨L, hL, hTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let M := (volume : Measure (Space d)).real (ball 0 1)
  let C := A * (M ^ (1 / 2 : ℝ) + L)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hC : 0 < C := mul_pos hA (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hM _) hL)
  refine ⟨C, hC, ?_⟩
  intro J D K hK hKH u hu hExt hU
  have hT := hTail (-1) 0 (by norm_num) (0 : Space d) (1 / 2) 1 (by norm_num)
    zero_le_one ∞ u hu.2.2.2.1 hU
  have hTailBound : tailTimeNorm ∞ J s (1 / 2) 0 u ≤ ENNReal.ofReal L :=
    ordinaryTailTimeNorm_top_le_of_ae_bound J s (1 / 2) 0 u hu.2.2.2.1 L hL.le
      (by simpa only [mul_one] using hT.1)
  have hZeroSource : mixedLpNorm ∞ ∞ J D (fun _ => 0) = 0 := by
    simp only [mixedLpNorm, eLpNorm_fun_zero]
  let P := cylinder s Ω 1
  have hPEq : P = J ×ˢ D := by simp only [P, J, D, cylinder, Real.one_rpow]
  have hPsub : P ⊆ J ×ˢ univ := hPEq ▸ prod_mono Subset.rfl (subset_univ D)
  have hNorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (hu.2.2.2.1.mono_measure (Measure.restrict_mono hPsub le_rfl))
    ((ae_restrict_of_ae_restrict_of_subset hPsub hU).mono fun z hz =>
      (Real.norm_eq_abs (u z)).symm ▸ hz)
  have hVolFin : (volume : Measure (SpaceTime d)) P ≠ ∞ := by
    simpa only [P, centeredCylinder_zero_eq] using
      centeredCylinder_volume_ne_top hd s 0 1 (0 : Space d) one_pos Ω
  have hVol : (volume : Measure (SpaceTime d)) P ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hVolFin]
    apply ENNReal.ofReal_le_ofReal
    change (volume : Measure (SpaceTime d)).real P ≤ M
    simpa only [P, M, centeredCylinder_zero_eq, Real.one_rpow, mul_one] using
      centeredCylinder_volume_real_upper hd s 0 1 (0 : Space d) one_pos Ω
  have hNormBound : eLpNorm u 2 (volume.restrict P) ≤ ENNReal.ofReal (M ^ (1 / 2 : ℝ)) := by
    have hE : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hE, Measure.restrict_apply_univ, ENNReal.ofReal_one, mul_one] at hNorm
    exact hNorm.trans ((ENNReal.rpow_le_rpow hVol (by norm_num)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)))
  obtain ⟨v, hV, _, hNormV, hBoundary⟩ :=
    hSharp K hK hKH u (fun _ => 0) hu hExt (hTailBound.trans_lt ENNReal.ofReal_lt_top)
      (hZeroSource.trans_lt (by simp))
  let A₁ := cylinder s Ω (1 / 2)
  let I := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  let B := ball (0 : Space d) (1 / 2)
  let V := cylinder s (univ : Set (Space d)) (1 / 2)
  have hN : eLpNorm u 2 (volume.restrict P) + tailTimeNorm ∞ J s (1 / 2) 0 u +
      mixedLpNorm ∞ ∞ J D (fun _ => 0) ≤ ENNReal.ofReal (M ^ (1 / 2 : ℝ) + L) := by
    rw [hZeroSource, add_zero, ENNReal.ofReal_add (Real.rpow_nonneg hM _) hL.le]
    exact add_le_add hNormBound hTailBound
  have hNormC : parabolicHolderNorm s s (closure A₁) v ≤ ENNReal.ofReal C :=
    hNormV.trans ((mul_le_mul' le_rfl hN).trans_eq (ENNReal.ofReal_mul hA.le).symm)
  have hNormFin := (hNormC.trans_lt ENNReal.ofReal_lt_top).ne
  have hReal : (parabolicHolderNorm s s (closure A₁) v).toReal ≤ C :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNormC).trans_eq (ENNReal.toReal_ofReal hC.le)
  have h₀ : (0 : Space d) ∈ closure (Ω ∩ B) :=
    closure_inter_open_subset_closure_inter isOpen_ball
      ⟨frontier_subset_closure hFront, mem_ball_self (by norm_num)⟩
  have hVHeight : ∀ z ∈ A₁, |v z| ≤ C * ‖z.2‖ ^ s := by
    intro z hz
    have hz₀ : (z.1, (0 : Space d)) ∈ closure A₁ := by
      change (z.1, (0 : Space d)) ∈ closure (I ×ˢ (Ω ∩ B))
      rw [closure_prod_eq]
      exact ⟨subset_closure hz.1, h₀⟩
    have h := parabolicHolder_difference_of_finite s s hs hs (closure A₁) v hNormFin
      (subset_closure hz) hz₀
    rw [hBoundary _ hz₀ hFront] at h
    have hsD : s / (2 * s) ≠ 0 := div_ne_zero hs.ne' (by positivity)
    simpa only [sub_zero, sub_self, abs_zero, Real.zero_rpow hsD, zero_add] using
      h.trans (mul_le_mul_of_nonneg_right hReal (by positivity))
  have hVmeas : MeasurableSet V :=
    measurableSet_Ioo.prod (MeasurableSet.univ.inter measurableSet_ball)
  have hAmeas : MeasurableSet A₁ := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter
    measurableSet_ball)
  have hAE : ∀ᵐ z ∂volume.restrict A₁, |u z| ≤ C * ‖z.2‖ ^ s := by
    filter_upwards [hV.2, ae_restrict_mem hAmeas] with z hz hzA
    rw [hz]
    exact hVHeight z hzA
  have hIJ : I ⊆ J := Ioo_subset_Ioo (by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (show 0 < 2 * s by positivity)
    linarith only [h]) le_rfl
  have hEmeas : MeasurableSet (I ×ˢ (B \ Ω)) :=
    measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.1.measurableSet)
  have hE : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono hIJ (sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))) hExt
  apply (ae_restrict_iff' hVmeas).2
  filter_upwards [(ae_restrict_iff' hAmeas).1 hAE, (ae_restrict_iff' hEmeas).1 hE] with z he hz hVZ
  by_cases hΩz : z.2 ∈ Ω
  · exact he ⟨hVZ.1, hΩz, hVZ.2.2⟩
  · have hzero := hz ⟨hVZ.1, hVZ.2.2, hΩz⟩
    change u z = 0 at hzero
    rw [hzero, abs_zero]
    positivity

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
