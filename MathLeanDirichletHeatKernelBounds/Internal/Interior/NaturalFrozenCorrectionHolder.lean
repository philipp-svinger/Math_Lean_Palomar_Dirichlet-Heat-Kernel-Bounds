/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: DirichletHeatKernelBounds.tex 1122–1179.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedBaselineClosedTop
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual natural frozen correction has a continuous baseline Hölder
representative. The same correction retains its full energy budget and the
same higher Hölder comparison representative. Constants precede all PDE data.
This module does not assert epsilon uniform approximation. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped Topology ENNReal

private theorem correction_holder_radius (s : ℝ) (hs : 0 < s) :
    ∃ Rmax : ℝ, 0 < Rmax ∧ Rmax ≤ 1 / 8 ∧
      (4 * Rmax) ^ (2 * s) ≤ 1 / 2 ∧ Rmax ^ (2 * s) ≤ 1 / 8 := by
  let a : ℝ := (1 / 8 : ℝ) ^ (2 * s)⁻¹
  let Rmax : ℝ := min (1 / 8) (a / 4)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hR : 0 < Rmax := lt_min (by norm_num) (div_pos ha (by norm_num))
  have hRa : 4 * Rmax ≤ a := by
    have h := min_le_right (1 / 8 : ℝ) (a / 4)
    change Rmax ≤ a / 4 at h
    linarith only [h]
  have hpow : (4 * Rmax) ^ (2 * s) ≤ 1 / 8 := by
    calc
      _ ≤ a ^ (2 * s) := Real.rpow_le_rpow (by positivity) hRa (by positivity)
      _ = 1 / 8 := Real.rpow_inv_rpow (by norm_num) (by positivity)
  refine ⟨Rmax, hR, min_le_left _ _, hpow.trans (by norm_num), ?_⟩
  exact (Real.rpow_le_rpow hR.le (by linarith only [hR]) (by positivity)).trans hpow

private theorem correction_holder_geometry
    {d : ℕ} {s TAU RHO t₀ R : ℝ} {x₀ : Space d}
    (hs : 0 < s) (hTAU : 0 < TAU) (hTAU1 : TAU ≤ 1 / 4)
    (hRHO1 : RHO ≤ 1 / 4)
    (ht₀ : t₀ ∈ Ioo (-(1 / 8 : ℝ)) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 16))
    (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hRp : R ^ (2 * s) ≤ 1 / 8) :
    let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
      ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
    D ⊆ Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8) ∧
      ∀ z p : {z : SpaceTime d // z ∈ D},
        ‖z.val.2 - p.val.2‖ / R ≤ 1 ∧
        |z.val.1 - p.val.1| / R ^ (2 * s) ≤ 1 := by
  intro D
  let L := (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)
  let b := (RHO * (1 / 4 : ℝ)) * (R / 2)
  have hquarter : (1 / 4 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hfac : TAU * (1 / 4 : ℝ) ^ (2 * s) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hquarter hTAU.le).trans (by linarith only [hTAU1])
  have hhalf : (R / 2) ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hR]) (by positivity)
  have hL : L ≤ R ^ (2 * s) :=
    (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) hfac).trans hhalf
  have hb : b ≤ R / 8 := by
    have hh := mul_le_mul_of_nonneg_right hRHO1 (by positivity : 0 ≤ (1 / 4 : ℝ) * (R / 2))
    dsimp [b]
    nlinarith only [hh, hR]
  constructor
  · intro z hz
    have hzT : t₀ - L < z.1 ∧ z.1 ≤ t₀ := hz.1
    have hzB : dist z.2 x₀ < b := hz.2
    refine ⟨⟨?_, hzT.2.trans ht₀.2.le⟩, ?_⟩
    · linarith only [hzT.1, ht₀.1, hL, hRp]
    · change dist z.2 (0 : Space d) < 1 / 8
      have hx : dist x₀ (0 : Space d) < 1 / 16 := hx₀
      calc
        _ ≤ dist z.2 x₀ + dist x₀ 0 := dist_triangle _ _ _
        _ < b + 1 / 16 := add_lt_add hzB hx
        _ ≤ 1 / 8 := by linarith only [hb, hRsmall]
  · intro z p
    have hzT : t₀ - L < z.val.1 ∧ z.val.1 ≤ t₀ := z.property.1
    have hpT : t₀ - L < p.val.1 ∧ p.val.1 ≤ t₀ := p.property.1
    have hzB : dist z.val.2 x₀ < b := z.property.2
    have hpB : dist p.val.2 x₀ < b := p.property.2
    constructor
    · apply (div_le_one hR).mpr
      rw [← dist_eq_norm]
      calc
        _ ≤ dist z.val.2 x₀ + dist x₀ p.val.2 := dist_triangle _ _ _
        _ ≤ R := by rw [dist_comm x₀ p.val.2]; linarith only [hzB, hpB, hb, hR]
    · apply (div_le_one (Real.rpow_pos_of_pos hR _)).mpr
      apply abs_le.mpr
      constructor <;> linarith only [hzT.1, hzT.2, hpT.1, hpT.2, hL]

private theorem correction_holder_physical_gap
    {s beta R a b : ℝ} (hs : 0 < s) (hbeta : 0 < beta)
    (hR : 0 < R) (hR1 : R ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ beta + b ^ (beta / (2 * s)) ≤
      (a / R) ^ beta + (b / R ^ (2 * s)) ^ (beta / (2 * s)) := by
  have hRp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hRp1 : R ^ (2 * s) ≤ 1 := Real.rpow_le_one hR.le hR1 (by positivity)
  have haR : a ≤ a / R := (le_div_iff₀ hR).mpr (mul_le_of_le_one_right ha hR1)
  have hbR : b ≤ b / R ^ (2 * s) :=
    (le_div_iff₀ hRp).mpr (mul_le_of_le_one_right hb hRp1)
  exact add_le_add (Real.rpow_le_rpow ha haR hbeta.le)
    (Real.rpow_le_rpow hb hbR (div_pos hbeta (by positivity)).le)

/-- Original forced PDE data produce the actual correction and both of its
representatives internally. The baseline exponent is the literal exponent
of the forced closed-top theorem. The source norm is exactly on B1. -/
theorem publicWeak_natural_frozen_correction_holder_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 < alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    let dimension := (d : ℝ) + 2 * s
    let forcingrho := 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q
    let m := min alpha forcingrho
    let a := (dimension + 2 * gamma) / (dimension + 2 * m + 2 * gamma)
    let beta0 := gamma * (1 - a)
    0 < beta0 ∧ beta0 < gamma ∧
    ∃ Cerr TAU RHO CH Cu CW Rmax : ℝ,
      0 < Cerr ∧ 0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < CH ∧
      0 < Cu ∧ 0 < CW ∧ CW = Cu + CH ∧ 0 < Rmax ∧ Rmax ≤ 1 / 8 ∧
      (4 * Rmax) ^ (2 * s) ≤ 1 / 2 ∧ Rmax ^ (2 * s) ≤ 1 / 8 ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
        t₀ ∈ Ioo (-(1 / 8 : ℝ)) 0 → x₀ ∈ ball (0 : Space d) (1 / 16) →
        0 < R → R ≤ Rmax →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      let Sunit := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u
      let H := M + Sunit.toReal
      let N := (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
      let beta := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
      let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
        ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
      ∃ uHolder : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn
          (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) u uHolder ∧
        parabolicHolderNorm s beta0
          (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder ≤
            ENNReal.ofReal (Cu * (H + N)) ∧
      ∃ w : SpaceTime d → ℝ,
        IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R)
          (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ ball x₀ R →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] (t₀ - R ^ (2 * s))) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        ((⨆ t : ℝ, ⨆ (_ht : t ∈ I),
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
            ENNReal.ofReal (Cerr * (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2)) ∧
        ∃ v : {z : SpaceTime d // z ∈ D} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
            u z.val - w z.val = v z) ∧
          (∀ z p : {z : SpaceTime d // z ∈ D},
            |v z - v p| ≤ CH * (H + N) *
              ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
                (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s)))) ∧
          ∃ wRep : {z : SpaceTime d // z ∈ D} → ℝ,
            Continuous wRep ∧
            (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
              (volume : Measure (SpaceTime d)).comap
                (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
              w z.val = wRep z) ∧
            (∀ z, wRep z = uHolder z.val - v z) ∧
            ∀ z p : {z : SpaceTime d // z ∈ D},
              |wRep z - wRep p| ≤ CW * (H + N) *
                ((‖z.val.2 - p.val.2‖ / R) ^ beta0 +
                  (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (beta0 / (2 * s))) := by
  intro dimension forcingrho m a beta0
  obtain ⟨hbeta0, hbetaGamma, Cu, hCu, hBaseline⟩ :=
    publicWeak_natural_forced_baseline_holder_closedTop_exists hd hs0 hs1 hds
      halpha halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  obtain ⟨Cerr, TAU, RHO, CH, hCerr, hTAU, hTAU1, hRHO, hRHO1, hCH, hComparison⟩ :=
    publicWeak_natural_frozen_comparison_higher_holder_exists hd hs0 hs1 hds
      halpha.le halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  obtain ⟨Rmax, hRmax, hRmaxSmall, hRmaxParent, hRmaxPow⟩ :=
    correction_holder_radius s hs0
  refine ⟨hbeta0, hbetaGamma, Cerr, TAU, RHO, CH, Cu, Cu + CH, Rmax,
    hCerr, hTAU, hTAU1, hRHO, hRHO1, hCH, hCu, add_pos hCu hCH, rfl,
    hRmax, hRmaxSmall, hRmaxParent, hRmaxPow, ?_⟩
  intro K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRRmax u f hu hf M hM hbound hTail
    I Sunit H N beta D
  have hRsmall : R ≤ 1 / 8 := hRRmax.trans hRmaxSmall
  have hR1 : R ≤ 1 := hRsmall.trans (by norm_num)
  have hRparent : (4 * R) ^ (2 * s) ≤ 1 / 2 :=
    (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hRRmax (by norm_num)) (by positivity)).trans hRmaxParent
  have hRpow : R ^ (2 * s) ≤ 1 / 8 :=
    (Real.rpow_le_rpow hR.le hRRmax (by positivity)).trans hRmaxPow
  have ht₀' : t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨by linarith only [ht₀.1], ht₀.2⟩
  have hx₀' : x₀ ∈ ball (0 : Space d) (1 / 4) :=
    ball_subset_ball (by norm_num) hx₀
  obtain ⟨uHolder, huHolder, huNorm⟩ :=
    hBaseline K hK hHolder u f hu hf M hM hbound hTail
  obtain ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget,
      v, hvCont, hvAE, hvGamma⟩ :=
    hComparison K hK hHolder t₀ x₀ R ht₀' hx₀' hR hRsmall hRparent
      u f hu hf M hM hbound hTail
  have hgeometry := correction_holder_geometry hs0 hTAU hTAU1 hRHO1
    ht₀ hx₀ hR hRsmall hRpow
  change D ⊆ Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8) ∧
    ∀ z p : {z : SpaceTime d // z ∈ D},
      ‖z.val.2 - p.val.2‖ / R ≤ 1 ∧
      |z.val.1 - p.val.1| / R ^ (2 * s) ≤ 1 at hgeometry
  have hHN : 0 ≤ H + N := by
    exact add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  change parabolicHolderNorm s beta0
    (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder ≤
      ENNReal.ofReal (Cu * (H + N)) at huNorm
  have huFinite : parabolicHolderNorm s beta0
      (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder ≠ ∞ :=
    (huNorm.trans_lt ENNReal.ofReal_lt_top).ne
  have huNormReal : (parabolicHolderNorm s beta0
      (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder).toReal ≤
      Cu * (H + N) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top huNorm
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hCu.le hHN)] using h
  let wRep : {z : SpaceTime d // z ∈ D} → ℝ := fun z => uHolder z.val - v z
  have huCont : Continuous (fun z : {z : SpaceTime d // z ∈ D} => uHolder z.val) :=
    huHolder.1.comp_continuous continuous_subtypeVal (fun z => hgeometry.1 z.property)
  have hwCont : Continuous wRep := huCont.sub hvCont
  have huAEambient : ∀ᵐ z ∂volume.restrict D, u z = uHolder z :=
    ae_restrict_of_ae_restrict_of_subset hgeometry.1 huHolder.2
  have huAE : ∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
      (volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
      u z.val = uHolder z.val :=
    (ae_restrict_iff_subtype (measurableSet_Ioc.prod measurableSet_ball)).mp huAEambient
  have hwAE : ∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
      (volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
      w z.val = wRep z := by
    filter_upwards [huAE, hvAE] with z hz hvz
    change u z.val - w z.val = v z at hvz
    dsimp only [wRep]
    linarith only [hz, hvz]
  refine ⟨uHolder, huHolder, huNorm, w, hwWeak, hwZero, hwTrace,
    hwEnergy, hwBudget, v, hvCont, hvAE, hvGamma, wRep, hwCont, hwAE,
    (fun _ => rfl), ?_⟩
  intro z p
  let G := (‖z.val.2 - p.val.2‖ / R) ^ beta0 +
    (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (beta0 / (2 * s))
  have huDiff : |uHolder z.val - uHolder p.val| ≤ Cu * (H + N) * G := by
    have hpoint := parabolicHolder_difference_of_finite s beta0 hs0 hbeta0
      (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) uHolder huFinite
      (hgeometry.1 z.property) (hgeometry.1 p.property)
    have hphysical := correction_holder_physical_gap hs0 hbeta0 hR hR1
      (norm_nonneg (z.val.2 - p.val.2)) (abs_nonneg (z.val.1 - p.val.1))
    have hphysical' : |z.val.1 - p.val.1| ^ (beta0 / (2 * s)) +
        ‖z.val.2 - p.val.2‖ ^ beta0 ≤ G := by
      change ‖z.val.2 - p.val.2‖ ^ beta0 +
        |z.val.1 - p.val.1| ^ (beta0 / (2 * s)) ≤ G at hphysical
      exact (le_of_eq (add_comm _ _)).trans hphysical
    exact hpoint.trans ((mul_le_mul_of_nonneg_right huNormReal (by positivity)).trans
      (mul_le_mul_of_nonneg_left hphysical' (mul_nonneg hCu.le hHN)))
  have hvDiff : |v z - v p| ≤ CH * (H + N) * G := by
    have hspace := Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hR.le) (hgeometry.2 z p).1 hbeta0.le hbetaGamma.le
    have htime := Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hR.le _))
      (hgeometry.2 z p).2 (div_pos hbeta0 (by positivity)).le
      (div_le_div_of_nonneg_right hbetaGamma.le (by positivity : 0 ≤ 2 * s))
    exact (hvGamma z p).trans
      (mul_le_mul_of_nonneg_left (add_le_add hspace htime) (mul_nonneg hCH.le hHN))
  calc
    |wRep z - wRep p| =
        |(uHolder z.val - uHolder p.val) - (v z - v p)| := by
      congr 1
      dsimp [wRep]
      ring
    _ ≤ |uHolder z.val - uHolder p.val| + |v z - v p| := abs_sub _ _
    _ ≤ Cu * (H + N) * G + CH * (H + N) * G := add_le_add huDiff hvDiff
    _ = (Cu + CH) * (H + N) * G := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
