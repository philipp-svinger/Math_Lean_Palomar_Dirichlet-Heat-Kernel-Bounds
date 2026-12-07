/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicBoundaryPower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pass the signed comparison through the slightly enlarged domains. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- A sequence of buffered supersolutions with a common shell value,
common positive source and vanishing distance error yields the actual
boundary power estimate. The comparison uses each energy-qualified
profile before taking the almost-everywhere limit. -/
theorem parabolic_boundary_power_of_enlarging_supersolutions_exists
    {d : ℕ} (hd : 0 < d) {s lower upper κ A B Cb : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hκ : 0 < κ) (hA : 0 < A) (hB : 0 < B) (hCb : 0 < Cb) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K₀) →
      ∀ (r : ℝ), r ≤ 1 / 8 →
      ∀ (W : ℕ → Space d → ℝ) (ε : ℕ → ℝ), (∀ n, 0 ≤ ε n) →
        Tendsto ε atTop (𝓝 0) →
      let D := H ∩ ball (0 : Space d) (1 / 4)
      (∀ n, Measurable (W n) ∧ (∀ x, 0 ≤ W n x) ∧
        MemLocalEnergy s D univ (W n) ∧ weightedTailNorm s (W n) < ⊤ ∧
        (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) →
          A ≤ W n x) ∧
        (∀ x ∈ H ∩ ball (0 : Space d) r, W n x ≤ Cb * (boundaryDistance H x + ε n) ^ κ) ∧
        ∀ p : HsZero d s D, (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
          B * (∫ x in D, energyTestRep p x) ≤
            energyForm (fun _ => K₀) 0 (W n) (energyTestRep p)) →
      let I := Ioo (-1 : ℝ) 0
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
          |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) r),
          |u z| ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ := by
  obtain ⟨P, hP, hCompare⟩ := parabolic_boundary_abs_le_stationary_supersolution_exists
    hd hs hs₁ hds hlower hupper hA hB
  refine ⟨P * Cb, mul_pos hP hCb, ?_⟩
  intro H hH K₀ hK r hr W ε _ hε D hW I u f hu hZero M T L hM hT hL hBound hTail hSource
  let J := Ioo (-1 / 2 : ℝ) 0
  let E := ball (0 : Space d) r
  let Q := J ×ˢ (H ∩ E)
  let C := P * Cb * (M + T + L)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hEach (n : ℕ) : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
      |u z| ≤ C * (boundaryDistance H z.2 + ε n) ^ κ := by
    obtain ⟨hMeas, hNn, hLocal, hWTail, hShell, hPower, hForm⟩ := hW n
    have h := hCompare H hH K₀ hK (W n) hMeas hNn hLocal hWTail hShell hForm
      u f hu hZero M T L hM hT hL hBound hTail hSource
    have hSub : Q ⊆ J ×ˢ (H ∩ ball (0 : Space d) (1 / 8)) :=
      prod_mono_right (inter_subset_inter_right H (ball_subset_ball hr))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub h,
      ae_restrict_mem (measurableSet_Ioo.prod (hH.measurableSet.inter measurableSet_ball))]
      with z hz hm
    calc
      _ ≤ P * (M + T + L) * W n z.2 := hz
      _ ≤ P * (M + T + L) * (Cb * (boundaryDistance H z.2 + ε n) ^ κ) :=
        mul_le_mul_of_nonneg_left (hPower z.2 hm.2) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hInner : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
      |u z| ≤ C * boundaryDistance H z.2 ^ κ := by
    filter_upwards [ae_all_iff.mpr hEach] with z hz
    have hD : Tendsto (fun n => boundaryDistance H z.2 + ε n) atTop
        (𝓝 (boundaryDistance H z.2)) := by simpa only [add_zero] using tendsto_const_nhds.add hε
    have hLim : Tendsto (fun n => C * (boundaryDistance H z.2 + ε n) ^ κ) atTop
        (𝓝 (C * boundaryDistance H z.2 ^ κ)) :=
      tendsto_const_nhds.mul ((Real.continuous_rpow_const hκ.le).continuousAt.tendsto.comp hD)
    exact ge_of_tendsto' hLim hz
  have hOuter : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ (E \ H)),
      |u z| ≤ C * boundaryDistance H z.2 ^ κ := by
    have hSub : J ×ˢ (E \ H) ⊆ I ×ˢ (ball 0 1 \ H) :=
      prod_mono (Ioo_subset_Ioo_left (by norm_num))
        (sdiff_subset_sdiff_left (ball_subset_ball (hr.trans (by norm_num))))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hZero] with z hz
    rw [show u z = 0 from hz, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (boundaryDistance_nonneg H _) _)
  have hCover : J ×ˢ E = Q ∪ (J ×ˢ (E \ H)) := by
    dsimp only [Q]
    rw [← prod_union]
    ext z
    simp only [mem_prod, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ E),
    |u z| ≤ C * boundaryDistance H z.2 ^ κ
  rw [hCover]
  exact (ae_restrict_union_iff _ _ _).mpr ⟨hInner, hOuter⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
