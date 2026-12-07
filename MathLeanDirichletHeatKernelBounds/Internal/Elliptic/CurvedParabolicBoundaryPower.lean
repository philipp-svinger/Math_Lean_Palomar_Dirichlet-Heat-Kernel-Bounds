/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FixedBallCutoffForcedPivot
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineStationaryBarrierComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BoundedSourceQuarterCapTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first, barrier-comparison step of the parabolic boundary estimate
on an open cap with a bounded source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The affine comparison in the boundary power argument on a fixed cap.
The supremum, global weighted tail, and bounded source of the original
solution enter the same estimate. The conclusion bounds the solution by the same stationary
  supersolution. -/
theorem parabolic_boundary_le_stationary_supersolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper A B : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ => K₀) →
      ∀ (W : Space d → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
      MemLocalEnergy s (H ∩ ball 0 (1 / 4)) univ W →
      weightedTailNorm s W < ⊤ →
      (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) → A ≤ W x) →
      (∀ p : HsZero d s (H ∩ ball 0 (1 / 4)),
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (H ∩ ball 0 (1 / 4)),
          0 ≤ HsZero.toL2Domain s (H ∩ ball 0 (1 / 4)) p x) →
        B * (∫ x in H ∩ ball 0 (1 / 4), energyTestRep p x) ≤
          energyForm (fun _ => K₀) 0 W (energyTestRep p)) →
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
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8))),
        u z ≤ C * (M + T + L) * W z.2 := by
  refine Exists.elim (publicWeak_fixed_ball_cutoff_forced_pivot_exists hd hs hlower hupper
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)) ?_
  intro Cc hCData
  rcases hCData with ⟨hCc, hCutoff⟩
  let P := 1 / A + (Cc + 5) / B
  have hP : 0 < P := add_pos (div_pos one_pos hA) (div_pos (by linarith only [hCc]) hB)
  have hPA : 1 ≤ P * A := by
    dsimp only [P]
    rw [add_mul, div_mul_cancel₀ _ hA.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hPB : Cc + 5 ≤ P * B := by
    dsimp only [P]
    rw [add_mul, div_mul_cancel₀ _ hB.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨P, hP, ?_⟩
  intro H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hWForm I u f hu huZero
    M T L hM hT hL hBound hTail hSource
  let D := H ∩ ball (0 : Space d) (1 / 4)
  let U := ball (0 : Space d) (3 / 4)
  let V := H ∩ ball (0 : Space d) (1 / 8)
  let J := Ioo (-1 / 2 : ℝ) 0
  let m := P * (M + T + L)
  have hm : 0 ≤ m := mul_nonneg hP.le (add_nonneg (add_nonneg hM hT) hL)
  have hMA : M ≤ m * A := by
    calc
      M ≤ M + T + L := (le_add_of_nonneg_right hT).trans (le_add_of_nonneg_right hL)
      _ = 1 * (M + T + L) := (one_mul _).symm
      _ ≤ (P * A) * (M + T + L) := mul_le_mul_of_nonneg_right hPA (add_nonneg (add_nonneg hM hT) hL)
      _ = _ := by dsimp only [m]; ring
  have hMB : (Cc + 5) * (M + T + L) ≤ m * B := by
    calc
      _ ≤ (P * B) * (M + T + L) := mul_le_mul_of_nonneg_right hPB (add_nonneg (add_nonneg hM hT) hL)
      _ = _ := by dsimp only [m]; ring
  have hD : IsOpen D := hH.inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hDU : D ⊆ U := inter_subset_right.trans (ball_subset_ball (by norm_num))
  have hDSub : D ⊆ H ∩ ball (0 : Space d) 1 :=
    inter_subset_inter_right H (ball_subset_ball (by norm_num))
  have hDWeak := IsWeakSolution.restrict_space s (fun _ : ℝ => K₀)
    I (H ∩ ball 0 1) D u f hu hD hDSub
  have hDBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hDU) hBound
  obtain ⟨h, hh, hTrace, a, ha, haBound⟩ := bounded_source_cap_quarter_trace_and_initial_bound
    hd hs hs₁ hds hlower hupper H hH (fun _ => K₀) hK u f hu hSource huZero hDBound
  have hTerminal (b : ℝ) (hb : b ∈ J) :
      (h b : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun x => m * W x) := by
    have hab : a < b := by linarith only [ha.2, hb.1]
    let Iab := Ioo a b
    have hIab : Iab ⊆ I := Ioo_subset_Ioo ha.1.le hb.2.le
    let ρ := M / (b - a)
    have hGap := sub_pos.mpr hab
    have hρ : 0 ≤ ρ := div_nonneg hM hGap.le
    have hρM : ρ * (b - a) = M := div_mul_cancel₀ _ hGap.ne'
    have hSlope : ρ ≤ 4 * M := by
      apply (div_le_iff₀ hGap).mpr
      have h := mul_le_mul_of_nonneg_left
        (show (1 / 4 : ℝ) ≤ b - a by linarith only [ha.2, hb.1]) hM
      nlinarith only [h]
    have hBudget : Cc * T + L ≤ m * B - ρ := by
      have hCM := mul_nonneg hCc.le hM
      have hCL := mul_nonneg hCc.le hL
      nlinarith only [hSlope, hMB, hCM, hCL, hM, hT, hL]
    have hLocal := IsWeakSolution.restrict_time s (fun _ : ℝ => K₀) I Iab D u f
      hDWeak isOpen_Ioo hIab
    have hBoundAB := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIab) hBound
    have hTailAB := ae_restrict_of_ae_restrict_of_subset hIab hTail
    have hSourceAB := ae_restrict_of_ae_restrict_of_subset
      (prod_mono hIab hDSub) hSource
    obtain ⟨hw, hwL2, hwBound, hwEnergy, hwTail, k, hk, hkAbsolute, hEq⟩ :=
      hCutoff a b D inter_subset_right (fun _ => K₀) hK u f hLocal M T L
        hM hT hBoundAB hTailAB hSourceAB
    let w : SpaceTime d → ℝ := ((univ : Set ℝ) ×ˢ U).indicator u
    have hTraceW : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iab,
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hIab hTrace] with t ht
      filter_upwards [ht, ae_restrict_mem hD.measurableSet] with x hx hxD
      have hIn : (t, x) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hDU hxD⟩
      exact hx.trans (indicator_of_mem hIn u).symm
    have hkBudget : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iab,
        (k t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => m * B - ρ) :=
      hkAbsolute.mono fun _ ht => ht.mono fun _ hx => (le_abs_self _).trans (hx.trans hBudget)
    have hZeroImp : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Iab ×ˢ Dᶜ),
        z.2 ∈ ball (0 : Space d) 1 \ H → u z = 0 := by
      let S := (univ : Set ℝ) ×ˢ (ball (0 : Space d) 1 \ H)
      have hS : MeasurableSet S :=
        MeasurableSet.univ.prod (measurableSet_ball.diff hH.measurableSet)
      have hsSub : S ∩ (Iab ×ˢ Dᶜ) ⊆ I ×ˢ (ball (0 : Space d) 1 \ H) :=
        fun _ hz => ⟨hIab hz.2.1, hz.1.2⟩
      have hOnS : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Iab ×ˢ Dᶜ),
          z ∈ S → u z = 0 := by
        apply (ae_restrict_iff' hS).mp
        rw [Measure.restrict_restrict hS]
        exact ae_restrict_of_ae_restrict_of_subset hsSub huZero
      filter_upwards [hOnS] with z hz hx
      exact hz ⟨mem_univ _, hx⟩
    have hExt : w ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Iab ×ˢ Dᶜ)]
        (fun z => m * W z.2 + ρ * (b - z.1)) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl), hZeroImp,
        ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ Dᶜ)) hwBound]
        with z hz hZ hzBound
      have hq : 0 ≤ ρ * (b - z.1) := mul_nonneg hρ (sub_nonneg.mpr hz.1.2.le)
      have hWm : 0 ≤ m * W z.2 := mul_nonneg hm (hW₀ z.2)
      change w z ≤ m * W z.2 + ρ * (b - z.1)
      by_cases hU : z.2 ∈ U
      · by_cases hZH : z.2 ∈ H
        · have hOut : z.2 ∉ ball (0 : Space d) (1 / 4) := fun h => hz.2 ⟨hZH, h⟩
          have hShellBound := mul_le_mul_of_nonneg_left (hShell _ hZH hU hOut) hm
          exact (le_abs_self _).trans
            (hzBound.trans (hMA.trans (hShellBound.trans (le_add_of_nonneg_right hq))))
        · have hzBall : z.2 ∈ ball (0 : Space d) 1 :=
            ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1) hU
          have hzU : z ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hU⟩
          rw [show w z = u z from indicator_of_mem hzU _, hZ ⟨hzBall, hZH⟩]
          exact add_nonneg hWm hq
      · have hzU : z ∉ (univ : Set ℝ) ×ˢ U := fun hz => hU hz.2
        rw [show w z = 0 from indicator_of_notMem hzU _]
        exact add_nonneg hWm hq
    have hInit : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] fun x => m * W x + ρ * (b - a) := by
      filter_upwards [haBound] with x hx
      have h := (le_abs_self _).trans hx
      rw [hρM]
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hm (hW₀ x)))
    exact parabolic_compare_affine_stationary_barrier hd hs hs₁ hab hm hρ hlower hupper
      D hD hDb K₀ hK w hw hwL2 hwEnergy hwTail h
      (hh.mono (Icc_subset_Icc ha.1.le hb.2.le)) hTraceW k hk hkBudget hEq
      W hW hWLocal hWTail hWForm hExt hInit
  have hJsub : J ⊆ I := Ioo_subset_Ioo_left (by norm_num)
  have hTraceJ := ae_restrict_of_ae_restrict_of_subset hJsub hTrace
  have hUTime : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, u (t, x) ≤ m * W x := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J), hTraceJ] with t ht hUt
    filter_upwards [hTerminal t ht, hUt] with x hx he
    exact he ▸ hx
  have hUmeas := hu.2.2.2.1.aemeasurable
  let q := hUmeas.mk u
  have hUEq := ae_restrict_of_ae_restrict_of_subset
    (show J ×ˢ D ⊆ I ×ˢ univ from prod_mono hJsub (subset_univ _)) hUmeas.ae_eq_mk
  have hQTime : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, q (t, x) ≤ m * W x := by
    filter_upwards [hUTime, ae_slices_of_ae_spacetime_restrict hUEq] with t ht hEq
    filter_upwards [ht, hEq] with x hx he
    have hqEq : q (t, x) = u (t, x) := he.symm
    rw [hqEq]
    exact hx
  have hQB : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ D), q z ≤ m * W z.2 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hUmeas.measurable_mk
      (measurable_const.mul (hW.comp measurable_snd)))).mpr hQTime
  have hUAll : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ D), u z ≤ m * W z.2 := by
    filter_upwards [hQB, hUEq] with z hz he
    exact he.symm ▸ hz
  have hVSub : V ⊆ D := inter_subset_inter_right H (ball_subset_ball (by norm_num))
  exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right hVSub) hUAll

/-- The affine comparison in the boundary power argument on a fixed cap.
The supremum, global weighted tail, and bounded source of the original
solution enter the same estimate. Its stationary supersolution is supplied
with its actual energy inequality and the local distance-power bound. -/
theorem parabolic_boundary_upper_of_stationary_supersolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper κ A B Cb : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : 0 < A) (hB : 0 < B) (hCb : 0 < Cb) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ => K₀) →
      ∀ (W : Space d → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
      MemLocalEnergy s (H ∩ ball 0 (1 / 4)) univ W →
      weightedTailNorm s W < ⊤ →
      (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) → A ≤ W x) →
      (∀ x ∈ ball (0 : Space d) (1 / 8), x ∈ H → W x ≤ Cb * boundaryDistance H x ^ κ) →
      (∀ p : HsZero d s (H ∩ ball 0 (1 / 4)),
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (H ∩ ball 0 (1 / 4)),
          0 ≤ HsZero.toL2Domain s (H ∩ ball 0 (1 / 4)) p x) →
        B * (∫ x in H ∩ ball 0 (1 / 4), energyTestRep p x) ≤
          energyForm (fun _ => K₀) 0 W (energyTestRep p)) →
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
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8))),
        u z ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ := by
  obtain ⟨P, hP, hCompare⟩ := parabolic_boundary_le_stationary_supersolution_exists
    hd hs hs₁ hds hlower hupper hA hB
  refine ⟨P * Cb, mul_pos hP hCb, ?_⟩
  intro H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hPower hWForm I u f hu huZero
    M T L hM hT hL hBound hTail hSource
  have h := hCompare H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hWForm
    u f hu huZero M T L hM hT hL hBound hTail hSource
  filter_upwards [h, ae_restrict_mem
    (measurableSet_Ioo.prod (hH.measurableSet.inter measurableSet_ball))] with z hz hm
  calc
    _ ≤ P * (M + T + L) * W z.2 := hz
    _ ≤ P * (M + T + L) * (Cb * boundaryDistance H z.2 ^ κ) :=
      mul_le_mul_of_nonneg_left (hPower z.2 hm.2.2 hm.2.1) (by positivity)
    _ = _ := by ring

/-- The same stationary supersolution compares with both signs
of the bounded equation on the interior of the smaller cap. -/
theorem parabolic_boundary_abs_le_stationary_supersolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper A B : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ => K₀) →
      ∀ (W : Space d → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
      MemLocalEnergy s (H ∩ ball 0 (1 / 4)) univ W →
      weightedTailNorm s W < ⊤ →
      (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) → A ≤ W x) →
      (∀ p : HsZero d s (H ∩ ball 0 (1 / 4)),
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (H ∩ ball 0 (1 / 4)),
          0 ≤ HsZero.toL2Domain s (H ∩ ball 0 (1 / 4)) p x) →
        B * (∫ x in H ∩ ball 0 (1 / 4), energyTestRep p x) ≤
          energyForm (fun _ => K₀) 0 W (energyTestRep p)) →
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
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8))),
        |u z| ≤ C * (M + T + L) * W z.2 := by
  obtain ⟨C, hC, hUpper⟩ := parabolic_boundary_le_stationary_supersolution_exists
    hd hs hs₁ hds hlower hupper hA hB
  refine ⟨C, hC, ?_⟩
  intro H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hWForm I u f hu huZero
    M T L hM hT hL hBound hTail hSource
  have hUpperU := hUpper H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hWForm
    u f hu huZero M T L hM hT hL hBound hTail hSource
  let v : SpaceTime d → ℝ := fun z => -u z
  let g : SpaceTime d → ℝ := fun z => -f z
  have hv : IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) v g :=
    publicWeak_neg s (fun _ => K₀) I (H ∩ ball 0 1) u f hu
  have hvZero : v =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 := by
    filter_upwards [huZero] with z hz
    change -u z = 0
    rw [show u z = 0 from hz, neg_zero]
  have hvBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball (0 : Space d) (3 / 4)), |v z| ≤ M := by
    simpa only [v, abs_neg] using hBound
  have hvTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => v (t, x)) ≤ ENNReal.ofReal T := by
    simpa only [v, weightedTailNorm, abs_neg] using hTail
  have hgBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (H ∩ ball 0 1)), |g z| ≤ L := by
    simpa only [g, abs_neg] using hSource
  have hUpperV := hUpper H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hWForm
    v g hv hvZero M T L hM hT hL hvBound hvTail hgBound
  filter_upwards [hUpperU, hUpperV] with z hz hvz
  exact abs_le'.mpr ⟨hz, hvz⟩

/-- The signed distance-power bound holds on the whole smaller ball.
The same supersolution compares with both signs of the bounded equation. -/
theorem parabolic_boundary_power_of_stationary_supersolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper κ A B Cb : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : 0 < A) (hB : 0 < B) (hCb : 0 < Cb) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Set (Space d)), IsOpen H →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ => K₀) →
      ∀ (W : Space d → ℝ), Measurable W → (∀ x, 0 ≤ W x) →
      MemLocalEnergy s (H ∩ ball 0 (1 / 4)) univ W →
      weightedTailNorm s W < ⊤ →
      (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) → A ≤ W x) →
      (∀ x ∈ ball (0 : Space d) (1 / 8), x ∈ H → W x ≤ Cb * boundaryDistance H x ^ κ) →
      (∀ p : HsZero d s (H ∩ ball 0 (1 / 4)),
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (H ∩ ball 0 (1 / 4)),
          0 ≤ HsZero.toL2Domain s (H ∩ ball 0 (1 / 4)) p x) →
        B * (∫ x in H ∩ ball 0 (1 / 4), energyTestRep p x) ≤
          energyForm (fun _ => K₀) 0 W (energyTestRep p)) →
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
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 8)),
        |u z| ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ := by
  obtain ⟨C, hC, hUpper⟩ := parabolic_boundary_upper_of_stationary_supersolution_exists
    (κ := κ) hd hs hs₁ hds hlower hupper hA hB hCb
  refine ⟨C, hC, ?_⟩
  intro H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hPower hWForm I u f hu huZero
    M T L hM hT hL hBound hTail hSource
  have hUpperU := hUpper H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hPower hWForm
    u f hu huZero M T L hM hT hL hBound hTail hSource
  let v : SpaceTime d → ℝ := fun z => -u z
  let g : SpaceTime d → ℝ := fun z => -f z
  have hv : IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) v g :=
    publicWeak_neg s (fun _ => K₀) I (H ∩ ball 0 1) u f hu
  have hvZero : v =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 := by
    filter_upwards [huZero] with z hz
    change -u z = 0
    rw [show u z = 0 from hz, neg_zero]
  have hvBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball (0 : Space d) (3 / 4)), |v z| ≤ M := by
    simpa only [v, abs_neg] using hBound
  have hvTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => v (t, x)) ≤ ENNReal.ofReal T := by
    simpa only [v, weightedTailNorm, abs_neg] using hTail
  have hgBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (H ∩ ball 0 1)), |g z| ≤ L := by
    simpa only [g, abs_neg] using hSource
  have hUpperV := hUpper H hH K₀ hK W hW hW₀ hWLocal hWTail hShell hPower hWForm
    v g hv hvZero M T L hM hT hL hvBound hvTail hgBound
  let J := Ioo (-1 / 2 : ℝ) 0
  let E := ball (0 : Space d) (1 / 8)
  let S := (univ : Set ℝ) ×ˢ H
  have hS : MeasurableSet S := MeasurableSet.univ.prod hH.measurableSet
  apply ae_of_ae_restrict_of_ae_restrict_compl S
  · rw [Measure.restrict_restrict hS, show S = (univ : Set ℝ) ×ˢ H from rfl,
      prod_inter_prod, univ_inter]
    filter_upwards [hUpperU, hUpperV] with z hz hvz
    exact abs_le'.mpr ⟨hz, hvz⟩
  · have hEq : Sᶜ ∩ (J ×ˢ E) = J ×ˢ (E \ H) := by
      ext z
      simp only [S, mem_inter_iff, mem_compl_iff, mem_prod, mem_univ, true_and, Set.mem_sdiff]
      tauto
    rw [Measure.restrict_restrict hS.compl, hEq]
    have hSub : J ×ˢ (E \ H) ⊆ I ×ˢ (ball 0 1 \ H) :=
      prod_mono (Ioo_subset_Ioo_left (by norm_num))
        (sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub huZero] with z hz
    rw [show u z = 0 from hz, abs_zero]
    exact mul_nonneg (mul_nonneg hC.le (add_nonneg (add_nonneg hM hT) hL))
      (Real.rpow_nonneg (boundaryDistance_nonneg H z.2) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
