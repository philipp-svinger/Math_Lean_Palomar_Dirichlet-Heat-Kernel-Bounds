/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceCompactSupersolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FixedBallCutoffTensor
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineStationaryBarrierComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FlatBoundaryTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first, barrier-comparison step of the parabolic boundary estimate
on a flat cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The pointwise boundary power upper bound for homogeneous weak solutions
on the flat unit cap, with the original spatial mass bound and weighted tail. -/
theorem parabolic_homogeneous_flat_halfspace_boundary_upper_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8))),
        u z ≤ C * (M + T) * (inner ℝ z.2 ν) ^ s := by
  refine Exists.elim (flat_halfspace_compact_supersolution_exists hd hs hs₁ hlower hupper) ?_
  intro A hAData
  rcases hAData with ⟨B, Cb, hA, hB, hCb, hBarrier⟩
  refine Exists.elim (publicWeak_fixed_ball_cutoff_tensor_exists hd hs hlower hupper
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)) ?_
  intro Cc hCData
  rcases hCData with ⟨hCc, hCutoff⟩
  let P := 1 / A + (Cc + 4) / B
  have hP : 0 < P := add_pos (div_pos one_pos hA) (div_pos (by linarith only [hCc]) hB)
  have hPA : 1 ≤ P * A := by
    dsimp only [P]
    rw [add_mul, div_mul_cancel₀ _ hA.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hPB : Cc + 4 ≤ P * B := by
    dsimp only [P]
    rw [add_mul, div_mul_cancel₀ _ hB.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨P * Cb, mul_pos hP hCb, ?_⟩
  intro K₀ hK htrans ν hν H I u hu huZero M T hM hT hBound hTail
  let D := H ∩ ball (0 : Space d) (1 / 4)
  let U := ball (0 : Space d) (3 / 4)
  let V := H ∩ ball (0 : Space d) (1 / 8)
  let J := Ioo (-1 / 2 : ℝ) 0
  let m := P * (M + T)
  have hm : 0 ≤ m := mul_nonneg hP.le (add_nonneg hM hT)
  have hMA : M ≤ m * A := by
    calc
      M ≤ M + T := le_add_of_nonneg_right hT
      _ = 1 * (M + T) := (one_mul _).symm
      _ ≤ (P * A) * (M + T) := mul_le_mul_of_nonneg_right hPA (add_nonneg hM hT)
      _ = _ := by dsimp only [m]; ring
  have hMB : (Cc + 4) * (M + T) ≤ m * B := by
    calc
      _ ≤ (P * B) * (M + T) := mul_le_mul_of_nonneg_right hPB (add_nonneg hM hT)
      _ = _ := by dsimp only [m]; ring
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hD : IsOpen D := hH.inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hDU : D ⊆ U := inter_subset_right.trans (ball_subset_ball (by norm_num))
  have hDSub : D ⊆ H ∩ ball (0 : Space d) 1 :=
    inter_subset_inter_right H (ball_subset_ball (by norm_num))
  have hDWeak := IsWeakSolution.restrict_space s (fun _ : ℝ => K₀)
    I (H ∩ ball 0 1) D u 0 hu hD hDSub
  have hDBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hDU) hBound
  obtain ⟨h, hh, hTrace, a, ha, haBound⟩ := homogeneous_cap_quarter_trace_and_initial_bound
    hd hs hs₁ hlower hupper H hH (fun _ => K₀) hK u hu huZero hDBound
  refine Exists.elim (hBarrier K₀ hK htrans ν hν) ?_
  intro W hData
  rcases hData with ⟨hW, hW₀, hWLocal, hWTail, _hSupp, hShell, hPower, hWForm⟩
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
    have hBudget : Cc * T ≤ m * B - ρ := by
      have h₁ := mul_nonneg hCc.le hM
      have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hT
      nlinarith only [hSlope, hMB, h₁, h₂]
    have hLocal := IsWeakSolution.restrict_time s (fun _ : ℝ => K₀) I Iab D u 0
      hDWeak isOpen_Ioo hIab
    have hBoundAB := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIab) hBound
    have hTailAB := ae_restrict_of_ae_restrict_of_subset hIab hTail
    obtain ⟨hw, hwL2, hwBound, hwEnergy, hwTail, _hFMeas, hFBound, k, hk, hkRep, hTensor⟩ :=
      hCutoff a b D inter_subset_right (fun _ => K₀) hK u 0 hLocal M T hM hT hBoundAB hTailAB
    let w : SpaceTime d → ℝ := ((univ : Set ℝ) ×ˢ U).indicator u
    let F : SpaceTime d → ℝ := fun z => ∫ y in Uᶜ, u (z.1, y) * (K₀ z.2 y).toReal
    have hTraceW : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iab,
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hIab hTrace] with t ht
      filter_upwards [ht, ae_restrict_mem hD.measurableSet] with x hx hxD
      have hIn : (t, x) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hDU hxD⟩
      exact hx.trans (indicator_of_mem hIn u).symm
    have hkBudget : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iab,
        (k t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => m * B - ρ) := by
      filter_upwards [hkRep, hFBound] with t hRep hFb
      filter_upwards [hRep, ae_restrict_mem hD.measurableSet] with x hx hxD
      have hEq : k t x = F (t, x) := hx
      rw [hEq]
      exact (le_abs_self _).trans ((hFb x hxD).trans hBudget)
    have hEq (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η) (hηI : tsupport η ⊆ Iab) (p : HsZero d s D) :
        -(∫ t in Iab, deriv η t * ∫ x in D, w (t, x) * energyTestRep p x) +
          (∫ t in Iab, η t * energyForm (fun _ : ℝ => K₀) t
            (fun x => w (t, x)) (energyTestRep p)) =
          ∫ t in Iab, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ := by
      have h := hTensor η hη hc hηI p
      simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, add_zero] at h
      refine h.trans ?_
      apply integral_congr_ae
      filter_upwards [hkRep] with t ht
      exact congrArg (fun z : ℝ => η t * z)
        (domainL2_energyTest_pairing hD.measurableSet (k t) (fun x => F (t, x)) ht p).2.symm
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
          exact (le_abs_self _).trans (hzBound.trans (hMA.trans
            ((mul_le_mul_of_nonneg_left (hShell _ hU hOut) hm).trans (le_add_of_nonneg_right hq))))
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
    exact (show q (t, x) = u (t, x) from he.symm).le.trans hx
  have hQB : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ D), q z ≤ m * W z.2 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le hUmeas.measurable_mk
      (measurable_const.mul (hW.comp measurable_snd)))).mpr hQTime
  have hUAll : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ D), u z ≤ m * W z.2 := by
    filter_upwards [hQB, hUEq] with z hz he
    exact he.symm ▸ hz
  have hVSub : V ⊆ D := inter_subset_inter_right H (ball_subset_ball (by norm_num))
  have hVOpen : IsOpen V := hH.inter isOpen_ball
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_right hVSub) hUAll,
    ae_restrict_mem (measurableSet_Ioo.prod hVOpen.measurableSet)] with z hz hmV
  calc
    u z ≤ m * W z.2 := hz
    _ ≤ m * (Cb * (inner ℝ z.2 ν) ^ s) :=
      mul_le_mul_of_nonneg_left (hPower z.2 hmV.2.2 hmV.2.1) hm
    _ = (P * Cb) * (M + T) * (inner ℝ z.2 ν) ^ s := by dsimp only [m]; ring

/-- The flat parabolic boundary power bound for signed homogeneous weak
solutions. The stationary comparison is applied to both signs. -/
theorem parabolic_homogeneous_flat_halfspace_boundary_power_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8))),
        |u z| ≤ C * (M + T) * (inner ℝ z.2 ν) ^ s := by
  refine Exists.elim (parabolic_homogeneous_flat_halfspace_boundary_upper_exists
    hd hs hs₁ hlower hupper) ?_
  intro C hCData
  refine ⟨C, hCData.1, ?_⟩
  have hBound := hCData.2
  intro K₀ hK htrans ν hν H I u hu huZero M T hM hT hAmp hTail
  have hPlus := hBound K₀ hK htrans ν hν u hu huZero M T hM hT hAmp hTail
  let v : SpaceTime d → ℝ := fun z => -u z
  have hv : IsWeakSolution s (fun _ : ℝ => K₀) I (H ∩ ball 0 1) v 0 := by
    change IsWeakSolution s (fun _ : ℝ => K₀) I (H ∩ ball 0 1) v (fun _ => 0)
    simpa only [v, Pi.zero_apply, neg_zero] using
      publicWeak_neg s (fun _ => K₀) I (H ∩ ball 0 1) u 0 hu
  have hvZero : v =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 := by
    filter_upwards [huZero] with z hz
    change -u z = 0
    rw [show u z = 0 from hz, neg_zero]
  have hvAmp : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball (0 : Space d) (3 / 4)), |v z| ≤ M := by
    simpa only [v, abs_neg] using hAmp
  have hvTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => v (t, x)) ≤ ENNReal.ofReal T := by
    simpa only [v, weightedTailNorm, abs_neg] using hTail
  have hMinus := hBound K₀ hK htrans ν hν v hv hvZero M T hM hT hvAmp hvTail
  filter_upwards [hPlus, hMinus] with z h₁ h₂
  exact abs_le'.mpr ⟨h₁, h₂⟩


end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
