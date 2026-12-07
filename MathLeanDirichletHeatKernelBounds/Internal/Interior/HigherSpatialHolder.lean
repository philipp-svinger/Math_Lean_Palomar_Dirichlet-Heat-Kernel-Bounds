/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHolderClosedTop
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizeInfinityTail
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedHalfTail
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UniformTerminalCutoffBesov
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SubtypeCutoffExtension
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpatialBesovHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Higher spatial regularity on a data-selected SMALL closed-top cylinder.
This concerns the homogeneous globally spatially invariant kernel class only.
The continuous representative comes from the original weak solution; the
improved exponent comes from actual normalized terminal translation bounds.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Canonical zero extension, multiplied by the literal cutoff. The zero
outside the ball is part of this object's definition on its whole carrier. -/
private def higherSpatialCutoff {d : ℕ} (r : ℝ) (hr : 0 < r)
    (w : {x : Space d // x ∈ ball 0 (1 / 4 : ℝ)} → ℝ) : Space d → ℝ := by
  classical
  exact fun x => if hx : x ∈ ball 0 (1 / 4 : ℝ) then
    ballCutoff 0 r hr x * w ⟨x, hx⟩ else 0

private theorem higherSpatialCutoff_zero {d : ℕ} (r : ℝ) (hr : 0 < r)
    (x : Space d) (hx : r ≤ ‖x‖) : ballCutoff 0 r hr x = 0 := by
  by_contra hn
  have hmem : x ∈ Function.support (ballCutoff 0 r hr) := hn
  rw [ballCutoff_support] at hmem
  have hnorm : ‖x‖ < 3 * r / 4 := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hmem
  linarith only [hx, hnorm, hr]

private theorem higherSpatialCutoff_congr {d : ℕ} {r : ℝ} (hr : 0 < r)
    (hrsmall : r < 1 / 4)
    (w : {x : Space d // x ∈ ball 0 (1 / 4 : ℝ)} → ℝ) (u : Space d → ℝ)
    (h : ∀ᵐ x ∂volume.restrict (ball 0 (1 / 4 : ℝ)), ∀ hx : x ∈ ball 0 (1 / 4 : ℝ),
      u x = w ⟨x, hx⟩) :
    (fun x => ballCutoff 0 r hr x * u x) =ᵐ[volume] higherSpatialCutoff r hr w := by
  filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp h] with x hx
  by_cases hmem : x ∈ ball (0 : Space d) (1 / 4 : ℝ)
  · simp only [higherSpatialCutoff, dite_eq_left hmem, hx hmem hmem]
  · have hnorm : (1 / 4 : ℝ) ≤ ‖x‖ := by
      simpa only [mem_ball, dist_eq_norm, sub_zero, not_lt] using hmem
    simp only [higherSpatialCutoff, dite_eq_right hmem,
      higherSpatialCutoff_zero r hr x (hrsmall.le.trans hnorm), zero_mul]

/-- A single ambient AE equality transfers all spatial translations. No
uncountable intersection of exceptional sets occurs here. -/
private theorem higherSpatial_transfer {d : ℕ} (p beta M : ℝ)
    (f g : Space d → ℝ) (hfg : f =ᵐ[volume] g)
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hdelta : ∀ h : Space d,
      MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (M * ‖h‖ ^ beta)) :
    MemLp g (ENNReal.ofReal p) volume ∧
      ∀ h : Space d,
        MemLp (fun x => g (x + h) - g x) (ENNReal.ofReal p) volume ∧
        eLpNorm (fun x => g (x + h) - g x) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (M * ‖h‖ ^ beta) := by
  refine ⟨(memLp_congr_ae hfg).mp hf, ?_⟩
  intro h
  have hshift :=
    (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae hfg
  have heq : (fun x => f (x + h) - f x) =ᵐ[volume]
      (fun x => g (x + h) - g x) := by
    filter_upwards [hshift, hfg] with x hx hx'
    rw [hx, hx']
  exact ⟨(memLp_congr_ae heq).mp (hdelta h).1,
    (eLpNorm_congr_ae heq).symm.le.trans (hdelta h).2⟩

/-- Rescale the actual global functions, retaining the linear source budget. -/
private theorem higherSpatial_rescale {d : ℕ} (p beta C A : ℝ)
    (hA : 0 ≤ A) (f : Space d → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hdelta : ∀ h : Space d,
      MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * ‖h‖ ^ beta)) :
    MemLp (fun x => A * f x) (ENNReal.ofReal p) volume ∧
      ∀ h : Space d,
        MemLp (fun x => A * f (x + h) - A * f x) (ENNReal.ofReal p) volume ∧
        eLpNorm (fun x => A * f (x + h) - A * f x)
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * A * ‖h‖ ^ beta) := by
  refine ⟨hf.const_mul A, ?_⟩
  intro h
  have heq : (fun x => A * f (x + h) - A * f x) =
      A • (fun x => f (x + h) - f x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [heq]
  refine ⟨(hdelta h).1.const_smul A, ?_⟩
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hA]
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (C * ‖h‖ ^ beta) := by
      gcongr
      exact (hdelta h).2
    _ = ENNReal.ofReal (C * A * ‖h‖ ^ beta) := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      ring

/-- Endpoint extension uses equality of continuous functions on the interval,
via `max`; it never assigns a raw value of the weak solution at time zero. -/
private theorem higherSpatial_le_closedTop (a b M : ℝ)
    (F : {t : ℝ // t ∈ Ioc a b} → ℝ) (hF : Continuous F)
    (hAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ ht : t ∈ Ioc a b, F ⟨t, ht⟩ ≤ M) :
    ∀ t : {t : ℝ // t ∈ Ioc a b}, F t ≤ M := by
  classical
  let f : ℝ → ℝ := fun t => if ht : t ∈ Ioc a b then F ⟨t, ht⟩ else 0
  have hf : ContinuousOn f (Ioc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (Ioc a b).domRestrict f = F := by
      funext t
      exact dite_eq_left t.property
    rw [heq]
    exact hF
  rw [volume_restrict_Ioo_eq_Ioc] at hAE
  have heq : (fun t => max (f t) M) =ᵐ[volume.restrict (Ioc a b)]
      (fun _ => M) := by
    filter_upwards [hAE, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    simp only [f, dite_eq_left hmem, max_eq_right (ht hmem)]
  have hpoint := Measure.eqOn_Ioc_of_ae_eq (volume : Measure ℝ) heq
    (hf.sup continuousOn_const) continuousOn_const
  intro t
  have h := hpoint t.property
  simpa only [f, dite_eq_left t.property, max_eq_right_iff] using h

/-- Higher spatial Hölder regularity for homogeneous equations with globally translation-invariant
kernels, using one continuous representative through the terminal time. -/
theorem publicWeak_higher_spatial_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ TAU RHO C : ℝ,
      0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
        ∃ v : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball 0 RHO} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ Ioc (-TAU) 0 ×ˢ ball 0 RHO} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (-TAU) 0 ×ˢ ball 0 RHO} → SpaceTime d), u z.val = v z) ∧
          ∀ t (ht : t ∈ Ioc (-TAU) 0),
          ∀ x (hx : x ∈ ball (0 : Space d) RHO),
          ∀ y (hy : y ∈ ball (0 : Space d) RHO),
            |v ⟨(t, x), ⟨ht, hx⟩⟩ - v ⟨(t, y), ⟨ht, hy⟩⟩| ≤
              C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
                ‖x - y‖ ^ gamma := by
  classical
  obtain ⟨p, beta, R, Cb, hR, hp, hbeta, hbeta1, hgain,
      hRsmall, hRtime, hCb, hBesov⟩ :=
    publicWeak_uniform_terminal_cutoff_besov hd hs0 hs1 hlambda hLambda
      gamma hgamma hgammaMax
  obtain ⟨Ce, hCe, hEmbed⟩ := spatial_holder_of_translation_bound
    hd p beta gamma hp hbeta hbeta1 hgamma hgain
  obtain ⟨b0, C0, hb0, hb0cap, hC0, hBaseline⟩ :=
    publicWeak_unit_bounded_parabolic_holder_closedTop_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨Ch, hCh, hHalf⟩ := publicWeak_normalized_half_tail hd hs0 hs1
  let TAU : ℝ := R ^ (2 * s) / 2
  let RHO : ℝ := R / 64
  have hTAU : 0 < TAU := div_pos (Real.rpow_pos_of_pos hR _) (by norm_num)
  have hTAUsmall : TAU ≤ (1 / 4 : ℝ) := by dsimp [TAU]; linarith only [hRtime]
  have hRHO : 0 < RHO := by dsimp [RHO]; positivity
  have hRHOsmall : RHO ≤ (1 / 4 : ℝ) := by dsimp [RHO]; linarith only [hRsmall]
  have hr : 0 < R / 16 := by positivity
  have hrsmall : R / 16 < (1 / 4 : ℝ) := by linarith only [hRsmall]
  refine ⟨TAU, RHO, Ce * Cb, hTAU, hTAUsmall, hRHO, hRHOsmall,
    mul_pos hCe hCb, ?_⟩
  intro K hK u hu htrans hlocal htail
  let A : ℝ := 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  let ubar : SpaceTime d → ℝ := fun z => A⁻¹ * u z
  obtain ⟨hAone, hA, hWeakbar, hLocalbar, hTailbar, hTailbarFin, hReconstruct⟩ :=
    publicWeak_normalize_infinity_tail u hu hlocal htail
  change 0 < A at hA
  change IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) ubar 0 at hWeakbar
  change (∀ z, A * ubar z = u z) at hReconstruct
  have hTerminal := hBesov hK hWeakbar htrans hLocalbar hTailbar
  let chi : Space d → ℝ := ballCutoff 0 (R / 16) hr
  change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-(R ^ (2 * s)) / 2) 0),
    MemLp (fun x => chi x * ubar (t, x)) (ENNReal.ofReal p) volume ∧
    ∀ h : Space d,
      MemLp (fun x => chi (x + h) * ubar (t, x + h) - chi x * ubar (t, x))
        (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => chi (x + h) * ubar (t, x + h) - chi x * ubar (t, x))
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (Cb * ‖h‖ ^ beta) at hTerminal
  have hTime : -(R ^ (2 * s)) / 2 = -TAU := by dsimp [TAU]; ring
  rw [hTime] at hTerminal
  have hWeak1 : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 1) u 0 :=
    IsWeakSolution.restrict_space s K _ _ _ u 0 hu isOpen_ball
      (ball_subset_ball (by norm_num))
  have hLocal1 : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ 1 :=
    ae_mono (Measure.restrict_mono (Set.prod_mono Subset.rfl
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))) le_rfl) hlocal
  have hHalfFin := (hHalf hu htail hlocal).2
  obtain ⟨vE, hvE, hHolderE, hAEE, hParabolicE⟩ :=
    hBaseline K hK u hWeak1 hHalfFin 1 (by norm_num) hLocal1
  let E : Set (SpaceTime d) := Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball 0 (1 / 4 : ℝ)
  let J : Set ℝ := Ioc (-TAU) 0
  let D : Set (SpaceTime d) := J ×ˢ ball 0 RHO
  have hJE : ∀ t ∈ J, t ∈ Ioc (-(1 / 4 : ℝ)) 0 := by
    intro t ht
    exact ⟨by dsimp [J] at ht; linarith only [ht.1, hTAUsmall], ht.2⟩
  have hDE : D ⊆ E := fun z hz => ⟨hJE z.1 hz.1, ball_subset_ball hRHOsmall hz.2⟩
  have hEmeas : MeasurableSet E := measurableSet_Ioc.prod isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D := measurableSet_Ioc.prod isOpen_ball.measurableSet
  have hAmbientE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = vE ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hEmeas).mpr
    filter_upwards [hAEE] with z hz
    intro hmem
    exact hz
  let v : D → ℝ := fun z => vE ⟨z.val, hDE z.property⟩
  have hv : Continuous v := hvE.comp
    (continuous_subtypeVal.subtype_mk (fun z : D => hDE z.property))
  have hAmbientD : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
      ∀ hz : z ∈ D, u z = v ⟨z, hz⟩ := by
    filter_upwards [ae_mono (Measure.restrict_mono hDE le_rfl) hAmbientE] with z hz
    intro hmem
    exact hz (hDE hmem)
  have hAED : ∀ᵐ z : D ∂((volume : Measure (SpaceTime d)).comap
      (Subtype.val : D → SpaceTime d)), u z.val = v z := by
    have hh := (ae_restrict_iff_subtype hDmeas).mp hAmbientD
    filter_upwards [hh] with z hz
    exact hz z.property
  refine ⟨v, hv, hAED, ?_⟩
  have hInnerE : Ioo (-TAU) 0 ×ˢ ball (0 : Space d) (1 / 4 : ℝ) ⊆ E := by
    intro z hz
    exact ⟨hJE z.1 ⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
  have hSlices := ae_slices_of_ae_spacetime_restrict
    (ae_mono (Measure.restrict_mono hInnerE le_rfl) hAmbientE)
  -- One common good-time set supplies ALL spatial pairs simultaneously.
  have hGood : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-TAU) 0),
      ∀ ht : t ∈ J,
      ∀ x (hx : x ∈ ball (0 : Space d) RHO),
      ∀ y (hy : y ∈ ball (0 : Space d) RHO),
        |vE ⟨(t, x), ⟨hJE t ht, ball_subset_ball hRHOsmall hx⟩⟩ -
          vE ⟨(t, y), ⟨hJE t ht, ball_subset_ball hRHOsmall hy⟩⟩| ≤
            Ce * (Cb * A) * ‖x - y‖ ^ gamma := by
    filter_upwards [hTerminal, hSlices] with t hterm hslice
    intro ht
    let w : {x : Space d // x ∈ ball 0 (1 / 4 : ℝ)} → ℝ :=
      fun x => vE ⟨(t, x.val), ⟨hJE t ht, x.property⟩⟩
    have hw : Continuous w :=
      hvE.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk
        (fun x : {x : Space d // x ∈ ball 0 (1 / 4 : ℝ)} =>
          ⟨hJE t ht, x.property⟩))
    let f : Space d → ℝ := higherSpatialCutoff (R / 16) hr w
    have hfcont : Continuous f := continuous_ballCutoff_subtype_extension hr hrsmall w hw
    have hrawEq : (fun x => A * (chi x * ubar (t, x))) =
        (fun x => chi x * u (t, x)) := by
      funext x
      rw [← hReconstruct (t, x)]
      ring
    have hsection := higherSpatialCutoff_congr hr hrsmall w (fun x => u (t, x))
      (hslice.mono fun x hx hmem => hx ⟨hJE t ht, hmem⟩)
    have hrescaled := higherSpatial_rescale p beta Cb A hA.le
      (fun x => chi x * ubar (t, x)) hterm.1 hterm.2
    have hbaseEq : (fun x => A * (chi x * ubar (t, x))) =ᵐ[volume] f := by
      rw [hrawEq]
      exact hsection
    have hdata := higherSpatial_transfer p beta (Cb * A) _ f hbaseEq
      hrescaled.1 hrescaled.2
    have hf2 : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : Space d) 2)) :=
      hdata.1.mono_measure Measure.restrict_le_self
    have hdelta : ∀ h : Space d, ‖h‖ ≤ (1 / 2 : ℝ) →
        MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ∧
        eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ≤
            ENNReal.ofReal (Cb * A * ‖h‖ ^ beta) := by
      intro h hh
      exact ⟨(hdata.2 h).1.mono_measure Measure.restrict_le_self,
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hdata.2 h).2⟩
    intro x hx y hy
    have hxnorm : ‖x‖ < R / 64 := by
      simpa only [RHO, mem_ball, dist_eq_norm, sub_zero] using hx
    have hynorm : ‖y‖ < R / 64 := by
      simpa only [RHO, mem_ball, dist_eq_norm, sub_zero] using hy
    have hxy : ‖x - y‖ ≤ (1 / 32 : ℝ) := by
      have hn := norm_sub_le x y
      linarith only [hn, hxnorm, hynorm, hRsmall]
    have hbound := hEmbed f hfcont.continuousOn hf2 (Cb * A)
      (mul_nonneg hCb.le hA.le) hdelta x (ball_subset_ball hRHOsmall hx)
      y (ball_subset_ball hRHOsmall hy) hxy
    have hone (z : Space d) (hz : z ∈ ball 0 RHO) :
        f z = w ⟨z, ball_subset_ball hRHOsmall hz⟩ := by
      have hnorm : ‖z‖ < R / 64 := by
        simpa only [RHO, mem_ball, dist_eq_norm, sub_zero] using hz
      have hchi : chi z = 1 := ballCutoff_one 0 (R / 16) hr (by
        rw [mem_closedBall, dist_eq_norm, sub_zero]
        linarith only [hnorm, hR])
      change (if hmem : z ∈ ball 0 (1 / 4 : ℝ) then chi z * w ⟨z, hmem⟩ else 0) = _
      rw [dite_eq_left (ball_subset_ball hRHOsmall hz), hchi, one_mul]
    rw [hone x hx, hone y hy] at hbound
    exact hbound
  intro t ht x hx y hy
  let F : {t : ℝ // t ∈ J} → ℝ := fun q =>
    |vE ⟨(q.val, x), ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hx⟩⟩ -
      vE ⟨(q.val, y), ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hy⟩⟩|
  have hFx : Continuous (fun q : {t : ℝ // t ∈ J} =>
      vE ⟨(q.val, x), ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hx⟩⟩) :=
    hvE.comp ((continuous_subtypeVal.prodMk continuous_const).subtype_mk
      (fun q : {t : ℝ // t ∈ J} =>
        ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hx⟩))
  have hFy : Continuous (fun q : {t : ℝ // t ∈ J} =>
      vE ⟨(q.val, y), ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hy⟩⟩) :=
    hvE.comp ((continuous_subtypeVal.prodMk continuous_const).subtype_mk
      (fun q : {t : ℝ // t ∈ J} =>
        ⟨hJE q.val q.property, ball_subset_ball hRHOsmall hy⟩))
  have hF : Continuous F := (hFx.sub hFy).abs
  have hFAE : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioo (-TAU) 0),
      ∀ hq : q ∈ J, F ⟨q, hq⟩ ≤ Ce * (Cb * A) * ‖x - y‖ ^ gamma := by
    filter_upwards [hGood] with q hq
    intro hmem
    exact hq hmem x hx y hy
  have hfinal := higherSpatial_le_closedTop (-TAU) 0
    (Ce * (Cb * A) * ‖x - y‖ ^ gamma) F hF hFAE ⟨t, ht⟩
  change F ⟨t, ht⟩ ≤ (Ce * Cb) * A * ‖x - y‖ ^ gamma
  simpa only [F, mul_assoc] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
