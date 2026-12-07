/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.QuadraticOscillationComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-scale quadratic mean oscillation for the original forced equation,
using its actual natural-data frozen comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private theorem naturalForced_ofReal_integral_sq
    {a : Type*} [MeasurableSpace a] (mu : Measure a)
    (g : a → ℝ) (hg : MemLp g 2 mu) :
    ENNReal.ofReal (∫ z, (g z) ^ 2 ∂mu) = eLpNorm g 2 mu ^ (2 : ℝ) := by
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) mu := by
    simpa only [ENNReal.ofReal_ofNat] using hg
  have hh := (memLp_real_moment_integrable mu 2 (by norm_num) g hg').2
  simpa only [Real.rpow_two, sq_abs, ENNReal.ofReal_ofNat] using hh

/-- The radius is fixed using only the constants produced before PDE data by
853. This retains 853's literal nested closed-top carrier. -/
private theorem naturalForced_small_radius_geometry
    {d : ℕ} (s TAU RHO : ℝ) (hs : 0 < s)
    (hTAU : 0 < TAU) (hRHO : 0 < RHO) :
    ∃ kappa : ℝ, 0 < kappa ∧ kappa ≤ 1 / 8 ∧
      ∀ (t0 : ℝ) (x0 : Space d) (R h : ℝ),
        0 < R → 0 < h → h ≤ kappa * R →
        h ≤ R ∧
        centeredCylinder s univ t0 x0 h ⊆
          Ioc (t0 - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t0 ×ˢ
            ball x0 ((RHO * (1 / 4 : ℝ)) * (R / 2)) ∧
        (t0, x0) ∈
          Ioc (t0 - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t0 ×ˢ
            ball x0 ((RHO * (1 / 4 : ℝ)) * (R / 2)) := by
  let theta := TAU ^ (1 / (2 * s))
  let m := min 1 (min RHO theta)
  let kappa := m / 8
  have htheta : 0 < theta := Real.rpow_pos_of_pos hTAU _
  have hm : 0 < m := lt_min (by norm_num) (lt_min hRHO htheta)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmRho : m ≤ RHO := (min_le_right _ _).trans (min_le_left _ _)
  have hmtheta : m ≤ theta := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 0 < kappa := by dsimp [kappa]; positivity
  have hk8 : kappa ≤ 1 / 8 := by dsimp [kappa]; linarith only [hm1]
  refine ⟨kappa, hk, hk8, ?_⟩
  intro t0 x0 R h hR hh hsmall
  have hhR : h ≤ R := by
    calc
      h ≤ kappa * R := hsmall
      _ ≤ (1 / 8 : ℝ) * R := mul_le_mul_of_nonneg_right hk8 hR.le
      _ ≤ R := by linarith only [hR]
  have hspace : h ≤ (RHO * (1 / 4 : ℝ)) * (R / 2) := by
    calc
      h ≤ kappa * R := hsmall
      _ ≤ (RHO / 8) * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        dsimp [kappa]
        exact div_le_div_of_nonneg_right hmRho (by norm_num)
      _ = _ := by ring
  have htimeRadius : h ≤ theta * (R / 8) := by
    calc
      h ≤ kappa * R := hsmall
      _ ≤ (theta / 8) * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        dsimp [kappa]
        exact div_le_div_of_nonneg_right hmtheta (by norm_num)
      _ = _ := by ring
  have hthetaPow : theta ^ (2 * s) = TAU := by
    dsimp [theta]
    rw [← Real.rpow_mul hTAU.le]
    have he : (1 / (2 * s)) * (2 * s) = 1 := by
      field_simp [hs.ne']
    rw [he, Real.rpow_one]
  have htime : h ^ (2 * s) ≤
      (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s) := by
    calc
      h ^ (2 * s) ≤ (theta * (R / 8)) ^ (2 * s) :=
        Real.rpow_le_rpow hh.le htimeRadius (by positivity)
      _ = TAU * (R / 8) ^ (2 * s) := by
        rw [Real.mul_rpow htheta.le (by positivity), hthetaPow]
      _ = _ := by
        have he : R / 8 = (1 / 4 : ℝ) * (R / 2) := by ring
        rw [he, Real.mul_rpow (by norm_num) (by positivity)]
        ring
  have htimePos : 0 <
      (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s) := by positivity
  have hspacePos : 0 < (RHO * (1 / 4 : ℝ)) * (R / 2) := by positivity
  refine ⟨hhR, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Ioo (t0 - h ^ (2 * s)) t0 ×ˢ ball x0 h := by
      simpa only [centeredCylinder, backwardInterval, univ_inter] using hz
    exact ⟨⟨by linarith only [hz'.1.1, htime], hz'.1.2.le⟩,
      ball_subset_ball hspace hz'.2⟩
  · exact ⟨⟨by linarith only [htimePos], le_rfl⟩, mem_ball_self hspacePos⟩

/-- Actual joint L2 on the small cylinder justifies Fubini. Each spatial norm
is finite BEFORE taking toReal, by the actual all-time supremum budget on BR.
No joint L2 assumption on the entire comparison cylinder is needed. -/
private theorem naturalForced_actual_correction_integral
    {d : ℕ} (s t0 R h B : ℝ) (x0 : Space d)
    (hs : 0 < s) (_hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R) (hB : 0 ≤ B)
    (w : SpaceTime d → ℝ)
    (hw : MemLp w 2 (volume.restrict (centeredCylinder s univ t0 x0 h)))
    (hbudget :
      (⨆ t : ℝ, ⨆ (_ht : t ∈ Ioo (t0 - R ^ (2 * s)) t0),
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x0 R))) ^ 2) ≤
          ENNReal.ofReal B) :
    (∫ z in centeredCylinder s univ t0 x0 h, (w z) ^ 2) ≤ R ^ (2 * s) * B := by
  let J := Ioo (t0 - h ^ (2 * s)) t0
  let nu : Measure (Space d) := volume.restrict (ball x0 h)
  let eta : Measure ℝ := volume.restrict J
  have hQ : centeredCylinder s univ t0 x0 h = J ×ˢ ball x0 h := by
    simp only [centeredCylinder, backwardInterval, univ_inter, J]
  have hmu : volume.restrict (centeredCylinder s univ t0 x0 h) = eta.prod nu := by
    rw [hQ, spacetime_restrict_eq_prod]
  have hw' : MemLp w 2 (eta.prod nu) := by rwa [← hmu]
  have hwInt : Integrable (fun z => (w z) ^ 2) (eta.prod nu) := hw'.integrable_sq
  have hpow : h ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hh.le hhR (by positivity)
  have hJI : J ⊆ Ioo (t0 - R ^ (2 * s)) t0 := by
    intro t ht
    exact ⟨by have ht' : t0 - h ^ (2 * s) < t := ht.1; linarith only [ht', hpow], ht.2⟩
  have hSlice : ∀ᵐ t ∂eta, (∫ x, w (t, x) ^ 2 ∂nu) ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htJ
    have htI := hJI htJ
    let L := eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x0 R))
    have hL2 : L ^ 2 ≤ ENNReal.ofReal B := by
      apply le_trans _ hbudget
      apply le_iSup_of_le t
      apply le_iSup_of_le htI
      exact le_rfl
    have hLfinite : L < ∞ := by
      have hp := lt_of_le_of_lt hL2 ENNReal.ofReal_lt_top
      rcases ENNReal.pow_lt_top_iff.mp hp with hf | hz
      · exact hf
      · norm_num at hz
    have hnL : eLpNorm (fun x => w (t, x)) 2 nu ≤ L :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (ball_subset_ball hhR))
    have hMem : MemLp (fun x => w (t, x)) 2 nu :=
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 (hnL.trans_lt hLfinite)
    have hmoment := naturalForced_ofReal_integral_sq nu (fun x => w (t, x)) hMem
    have hnormSq : eLpNorm (fun x => w (t, x)) 2 nu ^ (2 : ℝ) ≤ ENNReal.ofReal B := by
      calc
        _ = eLpNorm (fun x => w (t, x)) 2 nu ^ (2 : ℕ) := by
          exact ENNReal.rpow_two _
        _ ≤ L ^ 2 := pow_le_pow_left' hnL 2
        _ ≤ _ := hL2
    rw [← hmoment] at hnormSq
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hnormSq
  have : IsFiniteMeasure eta := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmass : eta.real univ = h ^ (2 * s) := by
    rw [show eta = volume.restrict (Ioo (t0 - h ^ (2 * s)) t0) by rfl,
      measureReal_restrict_apply_univ, Measure.real_def, Real.volume_Ioo]
    have he : t0 - (t0 - h ^ (2 * s)) = h ^ (2 * s) := by ring
    rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    (∫ z in centeredCylinder s univ t0 x0 h, (w z) ^ 2) =
        ∫ t, (∫ x, w (t, x) ^ 2 ∂nu) ∂eta := by
      rw [hmu]
      exact integral_prod _ hwInt
    _ ≤ ∫ _t, B ∂eta :=
      integral_mono_ae hwInt.integral_prod_left (integrable_const B) hSlice
    _ = h ^ (2 * s) * B := by
      rw [integral_const, smul_eq_mul, hmass]
    _ ≤ R ^ (2 * s) * B := mul_le_mul_of_nonneg_right hpow hB


/-- Locally bounded forced weak solutions have a two-scale quadratic mean-oscillation bound. The
frozen correction controls the error using the source norm on the unit ball. -/
theorem publicWeak_natural_forced_two_scale_mean_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ C kappa : ℝ, 0 < C ∧ 0 < kappa ∧ kappa ≤ (1 / 8 : ℝ) ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
        t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0 → x₀ ∈ ball (0 : Space d) (1 / 4) →
        0 < R → R ≤ 1 / 8 → (4 * R) ^ (2 * s) ≤ 1 / 2 →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
      let Sunit := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u
      let H := M + Sunit.toReal
      let N := (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
      let beta := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
      ∀ h : ℝ, 0 < h → h ≤ kappa * R →
        MemLp u 2 (volume.restrict (centeredCylinder s univ t₀ x₀ h)) ∧
        (∫ z in centeredCylinder s univ t₀ x₀ h,
          (u z - cylinderAverage s univ t₀ x₀ h u) ^ 2) ≤
          C * ((H + N) ^ 2 * R ^ (-2 * gamma) *
              h ^ ((d : ℝ) + 2 * s + 2 * gamma) +
            R ^ (2 * s) *
              (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2)) := by
  classical
  obtain ⟨Cerr, TAU, RHO, CH, hCerr, hTAU, _hTAU1, hRHO, _hRHO1, hCH,
      hComparison⟩ :=
    Variational.Applications.publicWeak_natural_frozen_comparison_higher_holder_exists
      hd hs0 hs1 hds halpha halpha2s hlambda hLambda q r hq hr hgap
      gamma hgamma hgammaMax
  obtain ⟨Cdim, _hCdimFormula, hCdim, hOsc⟩ :=
    holder_representative_actual_quadratic_mean_oscillation hd
  obtain ⟨kappa, hkappa, hkappa8, hGeometry⟩ :=
    naturalForced_small_radius_geometry (d := d) s TAU RHO hs0 hTAU hRHO
  let C : ℝ := 2 * Cdim * CH ^ 2 + 2 * Cerr
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, kappa, hC, hkappa, hkappa8, ?_⟩
  intro K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRsmall hparent u f hu hf M hM
    hbound huTail Sunit H N beta
  let I := Ioo (t₀ - R ^ (2 * s)) t₀
  let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
    ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
  let B := R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2
  have hH : 0 ≤ H := add_nonneg hM ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨w, hwWeak, _hwZero, _hwTrace, _hwEnergy, hwBudget,
      vRep, _hvCont, hvEq, hvHolder⟩ :=
    hComparison K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRsmall hparent
      u f hu hf M hM hbound huTail
  have hwSup :
      (⨆ t : ℝ, ⨆ (_ht : t ∈ I),
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) ≤
        ENNReal.ofReal (Cerr * B) :=
    le_self_add.trans hwBudget
  intro h hh hsmall
  obtain ⟨hhR, hQsubD, hcenter⟩ := hGeometry t₀ x₀ R h hR hh hsmall
  let Q := centeredCylinder s univ t₀ x₀ h
  let mu : Measure (SpaceTime d) := volume.restrict Q
  let vRaw : SpaceTime d → ℝ := fun z => u z - w z
  have hQform : Q = Ioo (t₀ - h ^ (2 * s)) t₀ ×ˢ ball x₀ h := by
    simp only [Q, centeredCylinder, backwardInterval, univ_inter]
  have hQfinite : (volume : Measure (SpaceTime d)) Q ≠ ∞ :=
    centeredCylinder_volume_ne_top hd s t₀ h x₀ hh univ
  have : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hQfinite
  have hpow : h ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hh.le hhR (by positivity)
  have hRparent : R ^ (2 * s) ≤ (4 * R) ^ (2 * s) :=
    Real.rpow_le_rpow hR.le (by linarith only [hR]) (by positivity)
  have hQtime : Ioo (t₀ - h ^ (2 * s)) t₀ ⊆ I := by
    intro t ht
    exact ⟨by linarith only [ht.1, hpow], ht.2⟩
  have hItime : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by linarith only [ht.1, ht₀.1, hRparent, hparent], ht.2.trans ht₀.2⟩
  have hBR : ball x₀ R ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hx' : dist x x₀ < R := hx
    have hx₀' : dist x₀ (0 : Space d) < 1 / 4 := hx₀
    change dist x (0 : Space d) < 1
    calc
      dist x 0 ≤ dist x x₀ + dist x₀ 0 := dist_triangle _ _ _
      _ < R + 1 / 4 := add_lt_add hx' hx₀'
      _ < 1 := by linarith only [hRsmall]
  have hQlocal : Q ⊆ Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 := by
    rw [hQform]
    exact Set.prod_mono (hQtime.trans hItime) ((ball_subset_ball hhR).trans hBR)
  have hQmeasCarrier : Q ⊆ Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)) :=
    hQlocal.trans (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))
  have huMeas : AEStronglyMeasurable u mu :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hQmeasCarrier)
  have huBound : ∀ᵐ z ∂mu, |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hQlocal hbound
  have huLp : MemLp u 2 mu := by
    apply MemLp.of_bound huMeas M
    filter_upwards [huBound] with z hz
    simpa only [Real.norm_eq_abs] using hz
  have hQvCarrier : Q ⊆ I ×ˢ (univ : Set (Space d)) := by
    rw [hQform]
    exact Set.prod_mono hQtime (Set.subset_univ _)
  have hvMeas : AEStronglyMeasurable vRaw mu :=
    hwWeak.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hQvCarrier)
  have hDmeas : MeasurableSet D := measurableSet_Ioc.prod measurableSet_ball
  obtain ⟨hvLp', hvNorm⟩ :=
    hOsc s gamma R hs0 hgamma hR t₀ x₀ h hh D hDmeas hQsubD hcenter
      vRaw vRep (CH * (H + N)) hvMeas hvEq (by positivity) hvHolder
  have hvLp : MemLp vRaw 2 mu := by
    simpa only [ENNReal.ofReal_ofNat] using hvLp'
  -- Joint L2 is obtained on Q_h itself, before invoking Fubini for w.
  have hwLp : MemLp w 2 mu := by
    have heq : (fun z => u z - vRaw z) = w := by
      funext z
      dsimp [vRaw]
      ring
    rw [← heq]
    exact huLp.sub hvLp
  have hwInt : (∫ z in Q, w z ^ 2) ≤ R ^ (2 * s) * (Cerr * B) :=
    naturalForced_actual_correction_integral s t₀ R h (Cerr * B) x₀
      hs0 hR hh hhR (mul_nonneg hCerr.le hB) w hwLp hwSup
  have hvCenterLp :
      MemLp (fun z => vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) 2 mu :=
    hvLp.sub (memLp_const _)
  have hvMoment := naturalForced_ofReal_integral_sq mu
    (fun z => vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) hvCenterLp
  have hvNorm' :
      eLpNorm (fun z => vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) 2 mu ^
        (2 : ℝ) ≤ ENNReal.ofReal
          (Cdim * (CH * (H + N)) ^ 2 * R ^ (-2 * gamma) *
            h ^ ((d : ℝ) + 2 * s + 2 * gamma)) := by
    simpa only [ENNReal.ofReal_ofNat] using hvNorm
  have hvInt :
      (∫ z in Q, (vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) ^ 2) ≤
        Cdim * (CH * (H + N)) ^ 2 * R ^ (-2 * gamma) *
          h ^ ((d : ℝ) + 2 * s + 2 * gamma) := by
    rw [← hvMoment] at hvNorm'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvNorm'
  have hCompare := integral_sq_mean_oscillation_le_comparison_error mu u vRaw huLp hvLp
  have hErrorEq : (fun z => (u z - vRaw z) ^ 2) = (fun z => w z ^ 2) := by
    funext z
    dsimp [vRaw]
    ring
  rw [hErrorEq] at hCompare
  change (∫ z in Q, (u z - cylinderAverage s univ t₀ x₀ h u) ^ 2) ≤
    2 * (∫ z in Q, w z ^ 2) +
      2 * (∫ z in Q, (vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) ^ 2)
    at hCompare
  refine ⟨huLp, ?_⟩
  let A : ℝ := (H + N) ^ 2 * R ^ (-2 * gamma) *
    h ^ ((d : ℝ) + 2 * s + 2 * gamma)
  let E : ℝ := R ^ (2 * s) * B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg hR.le _) hB
  have hvInt' :
      (∫ z in Q, (vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) ^ 2) ≤
        Cdim * CH ^ 2 * A := by
    calc
      _ ≤ Cdim * (CH * (H + N)) ^ 2 * R ^ (-2 * gamma) *
          h ^ ((d : ℝ) + 2 * s + 2 * gamma) := hvInt
      _ = _ := by dsimp [A]; ring
  have hwInt' : (∫ z in Q, w z ^ 2) ≤ Cerr * E := by
    calc
      _ ≤ R ^ (2 * s) * (Cerr * B) := hwInt
      _ = _ := by dsimp [E]; ring
  calc
    _ ≤ 2 * (∫ z in Q, w z ^ 2) +
        2 * (∫ z in Q, (vRaw z - cylinderAverage s univ t₀ x₀ h vRaw) ^ 2) := hCompare
    _ ≤ 2 * (Cerr * E) + 2 * (Cdim * CH ^ 2 * A) :=
      add_le_add (mul_le_mul_of_nonneg_left hwInt' (by norm_num))
        (mul_le_mul_of_nonneg_left hvInt' (by norm_num))
    _ ≤ C * (A + E) := by
      dsimp [C]
      have hCrossA : 0 ≤ (2 * Cerr) * A := mul_nonneg (by positivity) hA
      have hCrossE : 0 ≤ (2 * Cdim * CH ^ 2) * E := mul_nonneg (by positivity) hE
      nlinarith only [hCrossA, hCrossE]
    _ = _ := by rfl

end MathLeanDirichletHeatKernelBounds.Internal.Interior
