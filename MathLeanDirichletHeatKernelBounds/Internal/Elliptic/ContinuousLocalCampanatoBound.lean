/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalSpatialCampanatoRepresentative
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A local Campanato characterization consequence for an already continuous
raw function.  This is an ordinary conditional analytic helper. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open scoped ENNReal Topology

private theorem continuous_local_campanato_oscillation_ae_congr
    {d : ℕ} (f g : Space d → ℝ) (B : Set (Space d))
    (hfg : f =ᵐ[volume.restrict B] g) :
    (∫ x in B, |f x - ⨍ y in B, f y ∂volume| ∂volume) =
      (∫ x in B, |g x - ⨍ y in B, g y ∂volume| ∂volume) := by
  have havg : (⨍ y in B, f y ∂volume) = (⨍ y in B, g y ∂volume) :=
    average_congr hfg
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx, havg]

private theorem continuous_local_campanato_oscillation_const_mul
    {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (f : Space d → ℝ) (B : Set (Space d)) :
    (∫ x in B, |c * f x - ⨍ y in B, c * f y ∂volume| ∂volume) =
      c * (∫ x in B, |f x - ⨍ y in B, f y ∂volume| ∂volume) := by
  have havg : (⨍ y in B, c * f y ∂volume) = c * (⨍ y in B, f y ∂volume) :=
    average_const_mul (volume.restrict B) c f
  rw [havg]
  calc
    _ = ∫ x in B, c * |f x - ⨍ y in B, f y ∂volume| ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ = c * (∫ x in B, |f x - ⨍ y in B, f y ∂volume| ∂volume) := by
      rw [integral_const_mul]

private theorem continuous_on_abs_le_of_ae_restrict
    {d : ℕ} {U : Set (Space d)} {u : Space d → ℝ} {H : ℝ}
    (hU : IsOpen U) (hu : ContinuousOn u U) (hH : 0 ≤ H)
    (hae : ∀ᵐ x ∂volume.restrict U, |u x| ≤ H) :
    ∀ x ∈ U, |u x| ≤ H := by
  let clipped : Space d → ℝ := fun x => max (-H) (min (u x) H)
  have hclipCont : ContinuousOn clipped U :=
    continuousOn_const.sup (hu.inf continuousOn_const)
  have hclipAE : u =ᵐ[volume.restrict U] clipped := by
    filter_upwards [hae] with x hx
    have hinterval : -H ≤ u x ∧ u x ≤ H := abs_le.mp hx
    change u x = max (-H) (min (u x) H)
    rw [min_eq_left hinterval.2, max_eq_right hinterval.1]
  have heq := Measure.eqOn_open_of_ae_eq hclipAE hU hu hclipCont
  intro x hx
  rw [heq hx]
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith only [hH]) (min_le_right _ _)

private theorem continuous_local_campanato_normalized_data
    {d : ℕ} {β r₀ rstar H L a : ℝ} (hrstar₀ : rstar ≤ r₀) (ha' : 0 < a)
    (hHfrac : a⁻¹ * H ≤ 1) (hLfrac : a⁻¹ * L ≤ 1)
    (u g : Space d → ℝ) (hgMeas : Measurable g) (huEq : u =ᵐ[volume] g)
    (x : Space d) (hxDist : dist x 0 ≤ 3 / 4)
    (hparentSubset : ball x (1 / 2 : ℝ) ⊆ ball 0 2)
    (hbound : ∀ᵐ z ∂volume.restrict (ball (0 : Space d) 2), |u z| ≤ H)
    (hosc : ∀ z ∈ ball (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ y in ball z r, |u y - ⨍ w in ball z r, u w ∂volume| ∂volume) ≤
        L * r ^ ((d : ℝ) + β)) :
    let f := fun z => a⁻¹ * g z
    let parent := ball x (1 / 2 : ℝ)
    IntegrableOn f parent volume ∧ (∀ᵐ z ∂volume.restrict parent, |f z| ≤ 1) ∧
      ∀ z ∈ ball x (1 / 4 : ℝ), ∀ r : ℝ, 0 < r → r ≤ rstar →
        (∫ y in ball z r, |f y - ⨍ w in ball z r, f w ∂volume| ∂volume) ≤
          1 * r ^ ((d : ℝ) + β) := by
  let f : Space d → ℝ := fun z => a⁻¹ * g z
  let parent := ball x (1 / 2 : ℝ)
  have hfMeas : Measurable f := measurable_const.mul hgMeas
  have hboundParent : ∀ᵐ z ∂volume.restrict parent, |u z| ≤ H :=
    ae_restrict_of_ae_restrict_of_subset hparentSubset hbound
  have huEqParent : u =ᵐ[volume.restrict parent] g := ae_restrict_of_ae huEq
  have hfBound : ∀ᵐ z ∂volume.restrict parent, |f z| ≤ 1 := by
    filter_upwards [hboundParent, huEqParent] with z hz hzg
    change |a⁻¹ * g z| ≤ 1
    calc
      |a⁻¹ * g z| = a⁻¹ * |u z| := by
        rw [← hzg, abs_mul, abs_of_pos (inv_pos.mpr ha')]
      _ ≤ a⁻¹ * H := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ha'.le)
      _ ≤ 1 := hHfrac
  have hfInt : IntegrableOn f parent volume :=
    IntegrableOn.of_bound measure_ball_lt_top
      hfMeas.aestronglyMeasurable.restrict 1 (by
        filter_upwards [hfBound] with z hz
        simpa only [Real.norm_eq_abs] using hz)
  have hchildSubset : ball x (1 / 4 : ℝ) ⊆ ball (0 : Space d) 1 := by
    intro z hz
    have htriangle := dist_triangle z x (0 : Space d)
    have hzChild : dist z x < (1 / 4 : ℝ) := by
      simpa only [mem_ball] using hz
    rw [mem_ball]
    linarith
  have hnormalizedOsc :
      ∀ z ∈ ball x (1 / 4 : ℝ), ∀ r : ℝ, 0 < r → r ≤ rstar →
        (∫ y in ball z r,
          |f y - ⨍ w in ball z r, f w ∂volume| ∂volume) ≤
            1 * r ^ ((d : ℝ) + β) := by
    intro z hz r hr hrr
    have hzOne : z ∈ ball (0 : Space d) 1 := hchildSubset hz
    have hraw := hosc z hzOne r hr (hrr.trans hrstar₀)
    have huEqBall : u =ᵐ[volume.restrict (ball z r)] g := ae_restrict_of_ae huEq
    have hcongr := continuous_local_campanato_oscillation_ae_congr
      u g (ball z r) huEqBall
    rw [hcongr] at hraw
    have hscale := continuous_local_campanato_oscillation_const_mul
      (a⁻¹) (inv_nonneg.mpr ha'.le) g (ball z r)
    have hrpow : 0 ≤ r ^ ((d : ℝ) + β) := Real.rpow_nonneg hr.le _
    calc
      (∫ y in ball z r, |f y - ⨍ w in ball z r, f w ∂volume| ∂volume) =
          a⁻¹ * (∫ y in ball z r,
            |g y - ⨍ w in ball z r, g w ∂volume| ∂volume) := by
              exact hscale
      _ ≤ a⁻¹ * (L * r ^ ((d : ℝ) + β)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr ha'.le)
      _ = (a⁻¹ * L) * r ^ ((d : ℝ) + β) := by ring
      _ ≤ 1 * r ^ ((d : ℝ) + β) :=
        mul_le_mul_of_nonneg_right hLfrac hrpow
  exact ⟨hfInt, hfBound, hnormalizedOsc⟩

/-- A continuous raw function with an actual local unnormalized L¹ Campanato
bound is Hölder on the smaller closed ball.  The constant is selected before
the function and the two data bounds.  No minimizer or equation is assumed. -/
theorem continuous_local_campanato_holder_bound_exists
    {d : ℕ} (hd : 0 < d) (β : ℝ) (hβ : 0 < β) (hβone : β < 1)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (_hr₀le : r₀ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space d → ℝ) (H L : ℝ),
        AEMeasurable u volume →
        ContinuousOn u (ball (0 : Space d) 2) →
        0 ≤ H → 0 ≤ L →
        (∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2), |u x| ≤ H) →
        (∀ x ∈ ball (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          (∫ y in ball x r,
            |u y - ⨍ z in ball x r, u z ∂volume| ∂volume) ≤
              L * r ^ ((d : ℝ) + β)) →
        ∀ x ∈ closedBall (0 : Space d) (3 / 4),
          ∀ y ∈ closedBall (0 : Space d) (3 / 4),
            |u x - u y| ≤ C * (H + L) * ‖x - y‖ ^ β := by
  let rstar : ℝ := min r₀ (1 / 8)
  have hrstar : 0 < rstar := lt_min hr₀ (by norm_num)
  have hrstarR : rstar ≤ (1 / 2 : ℝ) / 4 := by
    change min r₀ (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) / 4
    exact (min_le_right r₀ (1 / 8 : ℝ)).trans (by norm_num)
  have hrstar₀ : rstar ≤ r₀ := by
    exact min_le_left r₀ (1 / 8 : ℝ)
  obtain ⟨Cemb, hCemb, hemb⟩ :=
    bounded_spatial_campanato_holder_representative_physical
      hd β hβ hβone (1 / 2 : ℝ) (by norm_num) rstar hrstar hrstarR
  let Cfar : ℝ := 2 / ((1 / 8 : ℝ) ^ β)
  have hbasePos : 0 < (1 / 8 : ℝ) ^ β :=
    Real.rpow_pos_of_pos (by norm_num) β
  have hCfar : 0 < Cfar := by
    dsimp [Cfar]
    exact div_pos (by norm_num) hbasePos
  let C : ℝ := max (Cemb * 2) Cfar
  have hCnear : 0 < Cemb * 2 := mul_pos hCemb (by norm_num)
  have hC : 0 < C := lt_of_lt_of_le hCnear (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro u H L huMeas huCont hH hL hbound hosc
  have hpoint := continuous_on_abs_le_of_ae_restrict isOpen_ball huCont hH hbound
  intro x hx y hy
  have hxDist : dist x (0 : Space d) ≤ 3 / 4 := by
    simpa only [mem_closedBall] using hx
  have hyDist : dist y (0 : Space d) ≤ 3 / 4 := by
    simpa only [mem_closedBall] using hy
  have hxOne : x ∈ ball (0 : Space d) 1 := by
    rw [mem_ball]
    exact hxDist.trans_lt (by norm_num)
  have hyOne : y ∈ ball (0 : Space d) 1 := by
    rw [mem_ball]
    exact hyDist.trans_lt (by norm_num)
  have hxTwo : x ∈ ball (0 : Space d) 2 := by
    rw [mem_ball]
    exact hxDist.trans_lt (by norm_num)
  have hyTwo : y ∈ ball (0 : Space d) 2 := by
    rw [mem_ball]
    exact hyDist.trans_lt (by norm_num)
  have hpointX : |u x| ≤ H := hpoint x hxTwo
  have hpointY : |u y| ≤ H := hpoint y hyTwo
  by_cases ha : 0 < H + L
  · let a : ℝ := H + L
    have ha' : 0 < a := by simpa only [a] using ha
    have hHle : H ≤ a := by dsimp [a]; linarith only [hL]
    have hLle : L ≤ a := by dsimp [a]; linarith only [hH]
    have hHfrac : a⁻¹ * H ≤ 1 := by
      have hdiv : H / a ≤ 1 := by
        apply (div_le_iff₀ ha').2
        simpa only [one_mul, a] using hHle
      calc
        a⁻¹ * H = H / a := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 := hdiv
    have hLfrac : a⁻¹ * L ≤ 1 := by
      have hdiv : L / a ≤ 1 := by
        apply (div_le_iff₀ ha').2
        simpa only [one_mul, a] using hLle
      calc
        a⁻¹ * L = L / a := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 := hdiv
    let g : Space d → ℝ := huMeas.mk u
    have hgMeas : Measurable g := huMeas.measurable_mk
    have huEq : u =ᵐ[volume] g := huMeas.ae_eq_mk
    let f : Space d → ℝ := fun z => a⁻¹ * g z
    have hfMeas : Measurable f := measurable_const.mul hgMeas
    let parent : Set (Space d) := ball x (1 / 2 : ℝ)
    have hparentSubset : parent ⊆ ball (0 : Space d) 2 := by
      intro z hz
      have htriangle := dist_triangle z x (0 : Space d)
      have hzParent : dist z x < (1 / 2 : ℝ) := by
        simpa only [parent, mem_ball] using hz
      rw [mem_ball]
      linarith
    obtain ⟨hfInt, hfBound, hnormalizedOsc⟩ := continuous_local_campanato_normalized_data
      hrstar₀ ha' hHfrac hLfrac u g hgMeas huEq x hxDist hparentSubset hbound hosc
    obtain ⟨w, hwcont, hwae, hwholder⟩ :=
      hemb x f hfMeas hfInt 1 (by norm_num) hfBound (by
        simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, f] using hnormalizedOsc)
    let small : Set (Space d) := ball x ((1 / 2 : ℝ) / 4)
    have hsmallParent : small ⊆ parent := by
      exact ball_subset_ball (by norm_num)
    have hsmallTwo : ∀ z ∈ small, z ∈ ball (0 : Space d) 2 :=
      fun z hz => hparentSubset (hsmallParent hz)
    have huSmall : Continuous (fun z : small => u z.val) :=
      huCont.comp_continuous continuous_subtypeVal (fun z => hsmallTwo z.val z.property)
    have hrawCont : Continuous (fun z : small => a⁻¹ * u z.val) :=
      continuous_const.mul huSmall
    have huEqSmallRestr : u =ᵐ[volume.restrict small] g := ae_restrict_of_ae huEq
    have huEqSmall :
        (fun z : small => u z.val) =ᵐ[volume.comap (Subtype.val : small → Space d)]
          (fun z => g z.val) :=
      (ae_restrict_iff_subtype measurableSet_ball).mp huEqSmallRestr
    have hrawW : (fun z : small => a⁻¹ * u z.val) =ᵐ[
        volume.comap (Subtype.val : small → Space d)] w := by
      filter_upwards [huEqSmall, hwae] with z hzg hfw
      change a⁻¹ * g z.val = w z at hfw
      exact (congrArg (fun q : ℝ => a⁻¹ * q) hzg).trans hfw
    let : (volume.comap (Subtype.val : small → Space d)).IsOpenPosMeasure :=
      Measure.IsOpenPosMeasure.comap volume isOpen_ball.isOpenEmbedding_subtypeVal
    have hrawEqW : (fun z : small => a⁻¹ * u z.val) = w :=
      Measure.eq_of_ae_eq hrawW hrawCont hwcont
    have hρeq : (1 / 2 : ℝ) / 4 = (1 / 8 : ℝ) := by norm_num
    have hxSmall : x ∈ small := by
      change dist x x < (1 / 2 : ℝ) / 4
      simpa only [dist_self] using (show (0 : ℝ) < (1 / 2 : ℝ) / 4 by norm_num)
    have hrepX : a⁻¹ * u x = w ⟨x, hxSmall⟩ := congrFun hrawEqW ⟨x, hxSmall⟩
    by_cases hnear : ‖x - y‖ < (1 / 8 : ℝ)
    · have hdistSmall : dist y x < (1 / 2 : ℝ) / 4 := by
        rw [dist_eq_norm]
        rw [norm_sub_rev]
        rw [hρeq]
        exact hnear
      have hySmallNear : y ∈ small := hdistSmall
      have hrepYNear : a⁻¹ * u y = w ⟨y, hySmallNear⟩ :=
        congrFun hrawEqW ⟨y, hySmallNear⟩
      have hnormDiff :
          |a⁻¹ * u x - a⁻¹ * u y| ≤ Cemb * 2 * ‖x - y‖ ^ β := by
        have h := hwholder ⟨x, hxSmall⟩ ⟨y, hySmallNear⟩
        rw [← hrepX, ← hrepYNear] at h
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using h
      have hscale : |u x - u y| = a * |a⁻¹ * u x - a⁻¹ * u y| := by
        have hmul : a * |a⁻¹ * (u x - u y)| = |u x - u y| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr ha')]
          calc
            a * (a⁻¹ * |u x - u y|) = (a * a⁻¹) * |u x - u y| := by ring
            _ = |u x - u y| := by rw [mul_inv_cancel₀ ha'.ne', one_mul]
        calc
          |u x - u y| = a * |a⁻¹ * (u x - u y)| := hmul.symm
          _ = a * |a⁻¹ * u x - a⁻¹ * u y| := by
            congr 1
            rw [← mul_sub]
      have hpowNonneg : 0 ≤ ‖x - y‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
      calc
        |u x - u y| = a * |a⁻¹ * u x - a⁻¹ * u y| := hscale
        _ ≤ a * (Cemb * 2 * ‖x - y‖ ^ β) :=
          mul_le_mul_of_nonneg_left hnormDiff ha'.le
        _ ≤ C * a * ‖x - y‖ ^ β := by
          calc
            a * (Cemb * 2 * ‖x - y‖ ^ β) ≤ a * (C * ‖x - y‖ ^ β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hpowNonneg) ha'.le
            _ = C * a * ‖x - y‖ ^ β := by ring
    · have hfar : (1 / 8 : ℝ) ≤ ‖x - y‖ := le_of_not_gt hnear
      have hpowLower : (1 / 8 : ℝ) ^ β ≤ ‖x - y‖ ^ β :=
        Real.rpow_le_rpow (by norm_num) hfar hβ.le
      have hpowNonneg : 0 ≤ ‖x - y‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
      have hfrac : 1 ≤ ‖x - y‖ ^ β / ((1 / 8 : ℝ) ^ β) :=
        (le_div_iff₀ hbasePos).2 (by simpa only [one_mul] using hpowLower)
      have hcoef : 2 ≤ Cfar * ‖x - y‖ ^ β := by
        dsimp [Cfar]
        calc
          2 = 2 * 1 := by ring
          _ ≤ 2 * (‖x - y‖ ^ β / ((1 / 8 : ℝ) ^ β)) :=
            mul_le_mul_of_nonneg_left hfrac (by norm_num)
          _ = 2 / ((1 / 8 : ℝ) ^ β) * ‖x - y‖ ^ β := by ring
      have htriangle : |u x - u y| ≤ 2 * H := by
        calc
          |u x - u y| = |u x + -u y| := by rw [sub_eq_add_neg]
          _ ≤ |u x| + |-u y| := abs_add_le _ _
          _ = |u x| + |u y| := by rw [abs_neg]
          _ ≤ H + H := add_le_add hpointX hpointY
          _ = 2 * H := by ring
      have hCfarle : Cfar ≤ C := le_max_right _ _
      calc
        |u x - u y| ≤ 2 * H := htriangle
        _ ≤ (Cfar * ‖x - y‖ ^ β) * H :=
          mul_le_mul_of_nonneg_right hcoef hH
        _ ≤ (Cfar * ‖x - y‖ ^ β) * a :=
          mul_le_mul_of_nonneg_left hHle
            (mul_nonneg hCfar.le hpowNonneg)
        _ = (Cfar * a) * ‖x - y‖ ^ β := by ring
        _ ≤ (C * a) * ‖x - y‖ ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCfarle ha'.le) hpowNonneg
        _ = C * a * ‖x - y‖ ^ β := by ring
  · have ha0 : H + L = 0 := by linarith only [ha, hH, hL]
    have hH0 : H = 0 := by linarith only [ha0, hH, hL]
    have hL0 : L = 0 := by linarith only [ha0, hH, hL]
    have hxAbs : |u x| = 0 := le_antisymm (by simpa only [hH0] using hpointX) (abs_nonneg _)
    have hyAbs : |u y| = 0 := le_antisymm (by simpa only [hH0] using hpointY) (abs_nonneg _)
    have hx0 : u x = 0 := abs_eq_zero.mp hxAbs
    have hy0 : u y = 0 := abs_eq_zero.mp hyAbs
    simp [hx0, hy0, ha0]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
