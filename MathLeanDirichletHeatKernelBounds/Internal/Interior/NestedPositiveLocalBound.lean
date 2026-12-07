/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoupledRecurrences
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UniformGapInitialData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeCoupledIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLevelMass
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual two-radius local L² bounds with polynomial radius loss.
All norms and a.e. conclusions retain the original public representative.
L¹ interpolation, finite-Lp tails and physical scaling are separate steps. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal

private theorem nested_threshold_factorization (t0 M0 g D p sigmaNum : ℝ)
    (hM0 : 0 ≤ M0) (hg : 0 < g) :
    t0 * (M0 * g ^ (-D)) ^ (-p / sigmaNum) =
      (t0 * M0 ^ (-p / sigmaNum)) * g ^ (D * p / sigmaNum) := by
  rw [Real.mul_rpow hM0 (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le]
  have he : (-D) * (-p / sigmaNum) = D * p / sigmaNum := by ring
  rw [he]
  ring

private theorem nested_initial_cylinder_geometry {d : ℕ} {rho sigma s : ℝ}
    (hs : 0 < s) (hrho : 0 ≤ rho) (hrs : rho < sigma) (hsigma1 : sigma ≤ 1) :
    let start := (rho + sigma) / 2
    let I1 := Ioo (-1 : ℝ) 0
    let B1 := Metric.ball (0 : Space d) 1
    let Istart := Ioo (-(start ^ (2 * s))) 0
    let Bstart := Metric.ball (0 : Space d) start
    let Isigma := Ioo (-(sigma ^ (2 * s))) 0
    let Bsigma := Metric.ball (0 : Space d) sigma
    let Qrho := Ioo (-(rho ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) rho
    Istart ×ˢ Bstart ⊆ Isigma ×ˢ Bsigma ∧ Isigma ×ˢ Bsigma ⊆ I1 ×ˢ B1 ∧
      Qrho ⊆ Istart ×ˢ Bstart ∧ volume Istart ≤ 1 ∧ volume Bstart ≤ volume B1 := by
  intro start I1 B1 Istart Bstart Isigma Bsigma Qrho
  have hrho0 : 0 ≤ rho := hrho
  have hstartLower : rho < start := by dsimp [start]; linarith only [hrs]
  have hstartUpper : start < sigma := by dsimp [start]; linarith only [hrs]
  have hstart0 : 0 ≤ start := hrho0.trans hstartLower.le
  have hsigma0 : 0 ≤ sigma := hstart0.trans hstartUpper.le
  have htimeStartSigma : Istart ⊆ Isigma := Set.Ioo_subset_Ioo
    (neg_le_neg (Real.rpow_le_rpow hstart0 hstartUpper.le (by positivity))) le_rfl
  have htimeSigmaUnit : Isigma ⊆ I1 := by
    have hpow : sigma ^ (2 * s) ≤ 1 := Real.rpow_le_one hsigma0 hsigma1 (by positivity)
    intro t ht
    exact ⟨(neg_le_neg hpow).trans_lt ht.1, ht.2⟩
  have hstartSigma : Istart ×ˢ Bstart ⊆ Isigma ×ˢ Bsigma :=
    Set.prod_mono htimeStartSigma (Metric.ball_subset_ball hstartUpper.le)
  have hsigmaUnit : Isigma ×ˢ Bsigma ⊆ I1 ×ˢ B1 :=
    Set.prod_mono htimeSigmaUnit (Metric.ball_subset_ball hsigma1)
  have hrhoStart : Qrho ⊆ Istart ×ˢ Bstart := Set.prod_mono
    (Set.Ioo_subset_Ioo
      (neg_le_neg (Real.rpow_le_rpow hrho0 hstartLower.le (by positivity))) le_rfl)
    (Metric.ball_subset_ball hstartLower.le)
  have htimeVolume : volume Istart ≤ 1 := by
    calc
      volume Istart ≤ volume I1 := measure_mono (htimeStartSigma.trans htimeSigmaUnit)
      _ = 1 := by norm_num [I1, Real.volume_Ioo]
  have hspaceVolume : volume Bstart ≤ volume (Metric.ball (0 : Space d) 1) :=
    measure_mono (Metric.ball_subset_ball (hstartUpper.le.trans hsigma1))
  exact ⟨hstartSigma, hsigmaUnit, hrhoStart, htimeVolume, hspaceVolume⟩

private theorem nested_initial_threshold {y z p ε ε₀ x : ℝ}
    (hy : y ≤ ε₀ * x) (hz : z ≤ ε₀ * x) (hz0 : 0 ≤ z)
    (hp : 1 ≤ p) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hε₀ : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1) (hε : ε₀ ≤ ε / 2) :
    y + z ^ p ≤ ε * x := by
  have hinitOne : ε₀ * x ≤ 1 := (mul_le_mul_of_nonneg_left hx1 hε₀).trans
    (by simpa only [mul_one] using hε₀1)
  have hzPower := Real.rpow_le_self_of_le_one hz0 (hz.trans hinitOne) hp
  calc
    _ ≤ ε₀ * x + ε₀ * x := add_le_add hy (hzPower.trans hz)
    _ = (2 * ε₀) * x := by ring
    _ ≤ ε * x := mul_le_mul_of_nonneg_right (by linarith only [hε]) hx

/-- The actual positive two-radius bound. Both constants precede the radii,
domain, kernel, solution, source and height. The norm on the RHS is the
literal L² norm on the supplied outer cylinder. -/
theorem publicWeak_nested_positive_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ nu : ℝ, 0 < nu ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 7 / 8 →
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ H : ℝ, 0 ≤ H →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal H →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
      u ≤ᵐ[volume.restrict (Ioo (-(rho ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) rho)]
        fun _ => C * (sigma - rho) ^ (-nu) *
          ((eLpNorm u 2 (volume.restrict
            (Ioo (-(sigma ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) sigma))).toReal + H) := by
  let κ : ℝ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
  let Q : ℝ≥0∞ := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
  let P : ℝ≥0∞ := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
  let δ : ℝ := 2 * s / ((d : ℝ) + 2 * s)
  let p : ℝ := 1 + κ
  let sigmaNum : ℝ := min δ κ
  let D : ℝ := (d : ℝ) + 2
  let b : ℝ := 2 ^ ((d : ℝ) + 4)
  let beta : ℝ := b ^ p
  let t0 : ℝ := min 1 (nonlinearSmallnessThreshold 2 beta sigmaNum)
  have factory := strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds
    q r qprime rprime hgap
  rcases factory with ⟨hκ, _hqprime, _hrprime, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPmax, _hcritical, _hQT, _hPT⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have hp : 1 < p := by dsimp [p]; linarith only [hκ]
  have hSigmaNum : 0 < sigmaNum := lt_min hδ hκ
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity : 0 < (d : ℝ) + 4)
  have recurrence := publicWeak_nested_positiveLevel_coupled_recurrences hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine recurrence.elim ?_
  intro M0 hM0
  have quantitative0 := coupled_quantitative_small_data_recurrence M0 b δ κ hM0.1 hb hδ hκ
  have ht0 : 0 < t0 := quantitative0.1
  let epsilonConst : ℝ := t0 * M0 ^ (-p / sigmaNum)
  have hepsilonConst : 0 < epsilonConst :=
    mul_pos ht0 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM0.1) _)
  let epsilon0 : ℝ := min 1 (epsilonConst / 2)
  have hepsilon0 : 0 < epsilon0 := lt_min zero_lt_one (div_pos hepsilonConst zero_lt_two)
  have hepsilonOne : epsilon0 ≤ 1 := min_le_left _ _
  have hepsilonHalf : epsilon0 ≤ epsilonConst / 2 := min_le_right _ _
  let alpha : ℝ := D * p / sigmaNum
  have halpha : 0 < alpha := div_pos (mul_pos hD (zero_lt_one.trans hp)) hSigmaNum
  let m : ℝ≥0∞ := max Q P
  have hm : m < ∞ := max_lt_iff.mpr ⟨hQfin, hPfin⟩
  have hQ1 : 1 ≤ Q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hQ.le
  have hP1 : 1 ≤ P := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hP.le
  let nu : ℝ := alpha * (m.toReal + 1)
  have hnu : 0 < nu := mul_pos halpha (by positivity)
  have height := exists_uniform_gap_initial_iteration_height (d := d) Q P m hQ1 hP1 hm
    (le_max_left _ _) (le_max_right _ _) epsilon0 alpha hepsilon0 halpha
  refine height.elim ?_
  intro Mheight hMheight
  let C : ℝ := 2 * Mheight
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hMheight.1]
  refine ⟨C, hC, nu, hnu, ?_⟩
  intro rho sigma hhalf hrs hsigma Ω hΩ K hK u f hu hzero H hH hfheight htailheight
  let g : ℝ := sigma - rho
  let M : ℝ := M0 * g ^ (-D)
  let start : ℝ := (rho + sigma) / 2
  let I1 : Set ℝ := Ioo (-1) 0
  let B1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Istart : Set ℝ := Ioo (-(start ^ (2 * s))) 0
  let Bstart : Set (Space d) := Metric.ball (0 : Space d) start
  let Isigma : Set ℝ := Ioo (-(sigma ^ (2 * s))) 0
  let Bsigma : Set (Space d) := Metric.ball (0 : Space d) sigma
  let Qrho : Set (SpaceTime d) := Ioo (-(rho ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) rho
  have hg : 0 < g := sub_pos.mpr hrs
  have hg1 : g ≤ 1 := by dsimp [g]; linarith only [hhalf, hsigma]
  obtain ⟨hstartSigma, hsigmaUnit, hrhoStart, htimeVolume, hspaceVolume⟩ :=
    nested_initial_cylinder_geometry (d := d) hs0
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf) hrs (hsigma.trans (by norm_num))
  have hstartUnit := hstartSigma.trans hsigmaUnit
  have hzeroFull : u =ᵐ[volume.restrict (I1 ×ˢ (B1 \ (Ω ∩ B1)))] 0 := by
    rwa [Set.sdiff_inter_self_eq_sdiff]
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ B1) B1 u f hu Metric.isOpen_ball.measurableSet hzeroFull
  have huStart : MemLp u 2 (volume.restrict (Istart ×ˢ Bstart)) :=
    regional.1.mono_measure (Measure.restrict_mono hstartUnit le_rfl)
  have huSigma : MemLp u 2 (volume.restrict (Isigma ×ˢ Bsigma)) :=
    regional.1.mono_measure (Measure.restrict_mono hsigmaUnit le_rfl)
  let A0 : ℝ := (eLpNorm u 2 (volume.restrict (Istart ×ˢ Bstart))).toReal
  let Asigma : ℝ := (eLpNorm u 2 (volume.restrict (Isigma ×ˢ Bsigma))).toReal
  have hA0 : 0 ≤ A0 := ENNReal.toReal_nonneg
  have hAsigma : 0 ≤ Asigma := ENNReal.toReal_nonneg
  have hA0Sigma : A0 ≤ Asigma := ENNReal.toReal_mono huSigma.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure u (Measure.restrict_mono hstartSigma le_rfl))
  have hcoeff0 : 0 ≤ C * g ^ (-nu) :=
    mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hg.le _)
  change u ≤ᵐ[volume.restrict Qrho] fun _ => C * g ^ (-nu) * (Asigma + H)
  by_cases hsumZero : A0 + H = 0
  · have hnormZeroReal : A0 = 0 := by linarith only [hsumZero, hA0, hH]
    have hnormZero : eLpNorm u 2 (volume.restrict (Istart ×ˢ Bstart)) = 0 := by
      exact (ENNReal.ofReal_toReal huStart.eLpNorm_lt_top.ne).symm.trans
        ((congrArg ENNReal.ofReal hnormZeroReal).trans ENNReal.ofReal_zero)
    have hzeroStart : u =ᵐ[volume.restrict (Istart ×ˢ Bstart)] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnormZero
    have hzeroRho := ae_restrict_of_ae_restrict_of_subset hrhoStart hzeroStart
    filter_upwards [hzeroRho] with z hz
    exact hz.le.trans (mul_nonneg hcoeff0 (add_nonneg hAsigma hH))
  · have hsumPos : 0 < A0 + H := lt_of_le_of_ne (add_nonneg hA0 hH) (Ne.symm hsumZero)
    let N : ℝ := Mheight * g ^ (-nu) * (A0 + H)
    have initialData := hMheight.2 Istart Bstart htimeVolume hspaceVolume
      g hg hg1 u huStart H hH hsumPos
    have hN : 0 < N := initialData.1
    have hHN : H ≤ N := initialData.2.1
    let radius : ℕ → ℝ := fun n => rho + g * (1 / 2 : ℝ) ^ (n + 1)
    let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
    let I : ℕ → Set ℝ := fun n => Ioo (-(radius n) ^ (2 * s)) 0
    let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (radius n)
    let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
      ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
    let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
      (fun z => if level n < u z then (1 : ℝ) else 0)
    let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
    let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
    have geometry := unit_nested_iteration_geometry rho sigma N hhalf hrs hsigma hN
    have hstartEq : radius 0 = start := geometry.2.2.1
    have hlevel0 : level 0 = N := by simp only [level, pow_zero, sub_self, mul_zero, add_zero]
    have hI0 : I 0 = Istart := congrArg (fun r : ℝ => Ioo (-(r ^ (2 * s))) 0) hstartEq
    have hB0 : B 0 = Bstart := congrArg (fun r : ℝ => Metric.ball (0 : Space d) r) hstartEq
    have hYinitENN : (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass 0 ≤
        ENNReal.ofReal (epsilon0 * g ^ alpha) := by
      change (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I 0 ×ˢ B 0, ENNReal.ofReal (levelPositivePart (level 0) (u z) ^ 2)) ≤ _
      rw [hI0, hB0, hlevel0]
      exact initialData.2.2.1
    have hZinitENN : indicatorNorm 0 ^ (2 : ℕ) ≤ ENNReal.ofReal (epsilon0 * g ^ alpha) := by
      change mixedLpNorm Q P (I 0) (B 0)
        (fun z => if level 0 < u z then (1 : ℝ) else 0) ^ (2 : ℕ) ≤ _
      rw [hI0, hB0, hlevel0]
      exact initialData.2.2.2
    have hepsilonG : 0 ≤ epsilon0 * g ^ alpha := mul_nonneg hepsilon0.le (Real.rpow_nonneg hg.le _)
    have hYinit : Y 0 ≤ epsilon0 * g ^ alpha :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hYinitENN).trans_eq
        (ENNReal.toReal_ofReal hepsilonG)
    have hZinit : Z 0 ≤ epsilon0 * g ^ alpha :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hZinitENN).trans_eq
        (ENNReal.toReal_ofReal hepsilonG)
    have hgainOne : g ^ alpha ≤ 1 := Real.rpow_le_one hg.le hg1 halpha.le
    have hYnonneg (n : ℕ) : 0 ≤ Y n := ENNReal.toReal_nonneg
    have hZnonneg (n : ℕ) : 0 ≤ Z n := ENNReal.toReal_nonneg
    have hinitBound := nested_initial_threshold hYinit hZinit (hZnonneg 0) hp.le
      (Real.rpow_nonneg hg.le _) hgainOne hepsilon0.le hepsilonOne hepsilonHalf
    have hthreshold : t0 * M ^ (-p / sigmaNum) = epsilonConst * g ^ alpha :=
      nested_threshold_factorization t0 M0 g D p sigmaNum (zero_le_one.trans hM0.1) hg
    have hinitCombined : Y 0 + Z 0 ^ p ≤ t0 * M ^ (-p / sigmaNum) :=
      hinitBound.trans_eq hthreshold.symm
    have actualGeometry := hM0.2 rho sigma hhalf hrs hsigma
    have hM : 1 ≤ M := actualGeometry.1
    have hfN : mixedLpNorm q r I1 (Ω ∩ B1) f ≤ ENNReal.ofReal N :=
      hfheight.trans (ENNReal.ofReal_le_ofReal hHN)
    have htailN := htailheight.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hHN)
    have actual := actualGeometry.2 Ω hΩ K hK u f hu hzero N hN hfN htailN
    have hfinite (n : ℕ) : mass n < ∞ := (actual.1 n).1
    have quantitative := coupled_quantitative_small_data_recurrence M b δ κ hM hb hδ hκ
    have hlimits := quantitative.2.2.2 Y Z hYnonneg hZnonneg hinitCombined actual.2.1 actual.2.2
    have hmassEq (n : ℕ) : (mass n).toReal = N ^ 2 * Y n := by
      dsimp [Y]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hN.le]
      field_simp [hN.ne']
    have hmassLimit : Tendsto (fun n => (mass n).toReal) atTop (nhds 0) := by
      have hfunctions : (fun n => (mass n).toReal) = (fun n => N ^ 2 * Y n) := funext hmassEq
      rw [hfunctions]
      have hconst : Tendsto (fun _ : ℕ => N ^ 2) atTop (nhds (N ^ 2)) := tendsto_const_nhds
      simpa only [mul_zero] using hconst.mul hlimits.2.1
    have hfixedSubset : ∀ n, Qrho ⊆ I n ×ˢ B n := by
      intro n
      have hgdata := geometry.2.2.2.1 n
      have hradius : rho ≤ radius n :=
        hgdata.1.le.trans (hgdata.2.1.le.trans hgdata.2.2.1.le)
      exact Set.prod_mono (geometry.2.2.2.2.1 s hs0 n).1 (Metric.ball_subset_ball hradius)
    have hlevels : ∀ n, level n ≤ 2 * N := by
      intro n
      have hgdata := geometry.2.2.2.1 n
      exact hgdata.2.2.2.2.2.2.2.2.1.le.trans hgdata.2.2.2.2.2.2.2.2.2.1.le
    have huRho : AEStronglyMeasurable u (volume.restrict Qrho) :=
      huStart.aestronglyMeasurable.mono_measure (Measure.restrict_mono hrhoStart le_rfl)
    have hbounded := ae_le_of_level_mass_tendsto_zero volume Qrho
      (fun n => I n ×ˢ B n) hfixedSubset u huRho level (2 * N) hlevels hfinite hmassLimit
    filter_upwards [hbounded] with z hz
    calc
      u z ≤ 2 * N := hz
      _ = C * g ^ (-nu) * (A0 + H) := by dsimp [C, N]; ring
      _ ≤ C * g ^ (-nu) * (Asigma + H) :=
        mul_le_mul_of_nonneg_left (add_le_add hA0Sigma le_rfl) hcoeff0

/-- The same uniform two-radius bound for the absolute value of the original
public solution, obtained by applying the positive theorem to both signs. -/
theorem publicWeak_nested_signed_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ nu : ℝ, 0 < nu ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 7 / 8 →
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ H : ℝ, 0 ≤ H →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal H →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
      ∀ᵐ z ∂volume.restrict (Ioo (-(rho ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) rho),
        |u z| ≤ C * (sigma - rho) ^ (-nu) *
          ((eLpNorm u 2 (volume.restrict
            (Ioo (-(sigma ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) sigma))).toReal + H) := by
  have positive := publicWeak_nested_positive_local_bound hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine positive.elim ?_
  intro C hC
  refine hC.2.elim ?_
  intro nu hnu
  refine ⟨C, hC.1, nu, hnu.1, ?_⟩
  intro rho sigma hhalf hrs hsigma Ω hΩ K hK u f hu hzero H hH hfheight htailheight
  have hboundU := hnu.2 rho sigma hhalf hrs hsigma Ω hΩ K hK u f hu hzero H hH hfheight htailheight
  have hweakNeg := publicWeak_neg s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f hu
  have hzeroNeg : (fun z => -u z) =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 := by
    filter_upwards [hzero] with z hz
    simp [hz]
  have hfNeg : mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1)
      (fun z => -f z) ≤ ENNReal.ofReal H := by simpa only [mixedLpNorm_neg] using hfheight
  have htailNeg : ∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
      tail s (1 / 2) (0 : Space d) (fun z => -u z) t ≤ ENNReal.ofReal H := by
    simpa only [tail_neg] using htailheight
  have hboundNeg := hnu.2 rho sigma hhalf hrs hsigma Ω hΩ K hK
    (fun z => -u z) (fun z => -f z) hweakNeg hzeroNeg H hH hfNeg htailNeg
  let μsigma : Measure (SpaceTime d) := volume.restrict
    (Ioo (-(sigma ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) sigma)
  have hnormNeg : (eLpNorm (fun z => -u z) 2 μsigma).toReal = (eLpNorm u 2 μsigma).toReal := by
    change (eLpNorm (-u) 2 μsigma).toReal = (eLpNorm u 2 μsigma).toReal
    rw [eLpNorm_neg]
  rw [hnormNeg] at hboundNeg
  filter_upwards [hboundU, hboundNeg] with z hupper hlower
  apply abs_le.mpr
  exact ⟨by linarith only [hlower], hupper⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
