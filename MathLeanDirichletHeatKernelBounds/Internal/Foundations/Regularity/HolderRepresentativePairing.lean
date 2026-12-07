/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderCutoffPairingRadius
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the spatial Hölder representative's bounds to the cutoff pairing of the original
function. See the gluing step in `Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- A continuous spatial Hölder representative controls the original function's cutoff pairing for
almost every open-cylinder time. The exceptional time set may depend on the center and radius. -/
theorem holder_representative_ballCutoffSquared_pairing_ae_bound (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (TAU RHO : ℝ) (_hTAU : 0 < TAU) (hTAU1 : TAU ≤ 1 / 4)
    (hRHO : 0 < RHO) (hRHO1 : RHO ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ)
        (v : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO} → ℝ)
        (H : ℝ),
      AEStronglyMeasurable u ((volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
      Continuous v →
      (∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO}
        ∂(volume : Measure (SpaceTime d)).comap
          (Subtype.val : {z : SpaceTime d //
            z ∈ Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO} → SpaceTime d),
        u z.val = v z) →
      (∀ z, |v z| ≤ 1) → 0 ≤ H →
      (∀ (t : ℝ) (ht : t ∈ Ioc (-TAU) 0),
        ∀ (x : Space d) (hx : x ∈ ball (0 : Space d) RHO),
        ∀ (y : Space d) (hy : y ∈ ball (0 : Space d) RHO),
        |v ⟨(t, x), ⟨ht, hx⟩⟩ - v ⟨(t, y), ⟨ht, hy⟩⟩| ≤
          H * ‖x - y‖ ^ alpha) →
      ∀ (x₀ : Space d), ‖x₀‖ ≤ RHO / 4 →
      ∀ (r : ℝ) (hr : 0 < r), r ≤ min (RHO / 16) (1 / 16) →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-TAU) 0),
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2))
          (volume : Measure (Space d × Space d)) ∧
        |energyForm K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2)| ≤
          C * (H + 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal) *
            r ^ ((d : ℝ) + alpha - 2 * s) := by
  classical
  let L : ℝ := RHO / 2
  have hL : 0 < L := half_pos hRHO
  have hL1 : L ≤ (2 : ℝ) / 2 := by dsimp [L]; linarith only [hRHO1]
  obtain ⟨Cp, hCp, hPairing⟩ :=
    holder_ballCutoffSquared_pairing_integrable_bound_radius
      hd hs hs1 ha0 ha1 hlambda hLambda L hL
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let B : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let D : ℝ := A + B + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hD : 0 < D := by dsimp [D]; linarith only [hA, hB]
  refine ⟨Cp * D, mul_pos hCp hD, ?_⟩
  intro K hK u v H hu hlocal hOriginal _hv hAE hvBound hH hvHolder x₀ hx₀ r hr hrMax
  let I : Set ℝ := Ioo (-TAU) 0
  let E : Set (SpaceTime d) := Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO
  let S : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hI : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by dsimp [I] at ht; linarith only [ht.1, hTAU1], ht.2⟩
  have hTimeMeasure : (volume : Measure ℝ).restrict I ≤
      (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0) :=
    Measure.restrict_mono hI le_rfl
  have hCenter : dist x₀ (0 : Space d) ≤ (2 : ℝ) / 4 := by
    rw [dist_zero_right]
    linarith only [hx₀, hRHO1]
  have hOriginalTwo : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s ((2 : ℝ) / 2)
      (0 : Space d) u < ∞ := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hOriginal
  obtain ⟨hTailNormFinite, hTailNormBound⟩ :=
    Interior.ordinaryTailTimeNorm_top_buffered_center_bound
      (R := (2 : ℝ)) hd hs (by norm_num) (0 : Space d) x₀ hCenter hL hL1
      (Ioo (-1 : ℝ) 0) 1 (by norm_num) u hu hlocal hOriginalTwo
  have hTailNormBound' :
      (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s L x₀ u).toReal ≤ A + B * S := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, mul_one] using hTailNormBound
  obtain ⟨_, hTailPoint⟩ :=
    Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
      (Ioo (-1 : ℝ) 0) s L x₀ u hu hTailNormFinite
  -- A measurable model supplies global spatial AESM without requiring a
  -- pointwise measurable raw function. Transport the slice equality by
  -- ae_mono: rewriting dependent mk terms with broad simp is unsafe here.
  let U : SpaceTime d → ℝ := hu.mk u
  have hUm : Measurable U := hu.measurable_mk
  have hSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) volume := by
    have hSlices := ae_slices_of_ae_spacetime_restrict (D := univ) hu.ae_eq_mk
    filter_upwards [ae_mono hTimeMeasure hSlices] with t ht
    have heq : (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
      exact ae_mono (by simp only [Measure.restrict_univ]; exact le_rfl) ht
    exact (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      heq.symm
  have hEmeas : MeasurableSet E := measurableSet_Ioc.prod measurableSet_ball
  have hAmbient : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = v ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hEmeas).mpr
    filter_upwards [hAE] with z hz
    intro hmem
    exact hz
  have hOpenE : I ×ˢ ball (0 : Space d) RHO ⊆ E := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
  have hSpatialEq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball (0 : Space d) RHO),
        ∀ hz : (t, x) ∈ E, u (t, x) = v ⟨(t, x), hz⟩ :=
    ae_slices_of_ae_spacetime_restrict
      (ae_mono (Measure.restrict_mono hOpenE le_rfl) hAmbient)
  have hSmallBall : ball x₀ L ⊆ ball (0 : Space d) RHO := by
    intro x hx
    have hxL : ‖x - x₀‖ < L := by
      simpa only [mem_ball, dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
    have hxR : ‖x‖ < RHO := by
      dsimp [L] at hxL
      linarith only [hxL, htri, hx₀, hRHO]
    simpa only [mem_ball, dist_zero_right] using hxR
  have hx₀R : x₀ ∈ ball (0 : Space d) RHO :=
    hSmallBall (mem_ball_self hL)
  have hrL : r ≤ min L (1 / 8) := by
    apply le_min
    · have hh := hrMax.trans (min_le_left _ _)
      dsimp [L]
      linarith only [hh, hRHO]
    · exact (hrMax.trans (min_le_right _ _)).trans (by norm_num)
  change ∀ᵐ t ∂(volume : Measure ℝ).restrict I, _
  filter_upwards [hSections, hSpatialEq, ae_mono hTimeMeasure hTailPoint,
    ae_restrict_mem measurableSet_Ioo] with t htMeas htEq htTail htI
  have htClosed : t ∈ Ioc (-TAU) 0 := ⟨htI.1, htI.2.le⟩
  -- This patch is local proof machinery, not an exported solution definition.
  let f : Space d → ℝ := fun x =>
    if hx : x ∈ ball (0 : Space d) RHO then v ⟨(t, x), ⟨htClosed, hx⟩⟩
    else u (t, x)
  let psi : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  have hPatch : f =ᵐ[(volume : Measure (Space d))] (fun x => u (t, x)) := by
    have hh := (ae_restrict_iff' measurableSet_ball).mp htEq
    filter_upwards [hh] with x hx
    by_cases hxb : x ∈ ball (0 : Space d) RHO
    · dsimp only [f]
      rw [dite_eq_left hxb]
      exact (hx hxb ⟨htClosed, hxb⟩).symm
    · simp only [f, dite_eq_right hxb]
  have hf : AEStronglyMeasurable f volume := htMeas.congr hPatch.symm
  have hHolder : ∀ x ∈ ball x₀ L, ∀ y ∈ ball x₀ L,
      |f x - f y| ≤ H * ‖x - y‖ ^ alpha := by
    intro x hx y hy
    simpa only [f, dite_eq_left (hSmallBall hx), dite_eq_left (hSmallBall hy)] using
      hvHolder t htClosed x (hSmallBall hx) y (hSmallBall hy)
  have hfCenter : |f x₀| ≤ 1 := by
    simpa only [f, dite_eq_left hx₀R] using hvBound ⟨(t, x₀), ⟨htClosed, hx₀R⟩⟩
  have hPointFinite : tail s L x₀ u t < ∞ :=
    htTail.trans_lt ENNReal.ofReal_lt_top
  have hPointReal : (tail s L x₀ u t).toReal ≤ A + B * S := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htTail
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hh
    exact hh.trans hTailNormBound'
  have hTailEq : tail s L x₀ (fun z => f z.2) 0 = tail s L x₀ u t := by
    exact tail_congr_ae s L x₀ (u := fun z => f z.2)
      (v := fun z => u (t, z.2)) 0 hPatch
  have hFTail : tail s L x₀ (fun z => f z.2) 0 < ∞ := by
    rw [hTailEq]
    exact hPointFinite
  obtain ⟨hIntegrable, hBound⟩ :=
    hPairing hK t f H x₀ r hr hf hH hrL hHolder hFTail
  have hBudget : H + (tail s L x₀ (fun z => f z.2) 0).toReal + |f x₀| ≤
      D * (H + 1 + S) := by
    rw [hTailEq]
    calc
      _ ≤ H + (A + B * S) + 1 := add_le_add (add_le_add le_rfl hPointReal) hfCenter
      _ ≤ _ := by
        dsimp [D]
        nlinarith only [hB, mul_nonneg (add_nonneg hA hB) hH,
          mul_nonneg (add_nonneg hA (by norm_num : (0 : ℝ) ≤ 1)) hS]
  have hDifference := ae_pair_difference_product hPatch
    (Filter.EventuallyEq.rfl : psi =ᵐ[(volume : Measure (Space d))] psi)
  have hPairEq : energyIntegrand K t f psi =ᵐ[volume]
      energyIntegrand K t (fun x => u (t, x)) psi := by
    filter_upwards [hDifference] with z hz
    exact congrArg (fun a : ℝ => a * (K t z.1 z.2).toReal) hz
  refine ⟨hIntegrable.congr hPairEq, ?_⟩
  have hFormEq := energyForm_congr_ae K t hPatch
    (Filter.EventuallyEq.rfl : psi =ᵐ[(volume : Measure (Space d))] psi)
  change |energyForm K t (fun x => u (t, x)) psi| ≤
    (Cp * D) * (H + 1 + S) * r ^ ((d : ℝ) + alpha - 2 * s)
  rw [← hFormEq]
  calc
    _ ≤ Cp * (H + (tail s L x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
        r ^ ((d : ℝ) + alpha - 2 * s) := hBound
    _ ≤ Cp * (D * (H + 1 + S)) * r ^ ((d : ℝ) + alpha - 2 * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBudget hCp.le)
        (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
