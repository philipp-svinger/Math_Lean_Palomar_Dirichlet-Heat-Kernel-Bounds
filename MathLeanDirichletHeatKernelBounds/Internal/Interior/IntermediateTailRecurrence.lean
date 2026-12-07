/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntermediateTailRawEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedTailMassCauchy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawRhs
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual two-radius intermediate-tail recurrence, before the separate
radius iteration. All local L² data, tail integrability, cutoff traces, and
the raw energy bound are obtained from the original weak solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval InnerProductSpace

private theorem intermediateTailRec_young
    (G T X epsilon : ℝ) (hepsilon : 0 < epsilon) :
    G * T * X ≤ epsilon * X ^ 2 + (G * T) ^ 2 / (4 * epsilon) := by
  have hsquare : 0 ≤ (G * T - 2 * epsilon * X) ^ 2 := sq_nonneg _
  have hmul : (4 * epsilon) * (G * T * X) ≤
      (G * T) ^ 2 + 4 * epsilon ^ 2 * X ^ 2 := by
    nlinarith only [hsquare]
  have hfactor :
      (4 * epsilon) *
          (epsilon * X ^ 2 + (G * T) ^ 2 / (4 * epsilon)) =
        (G * T) ^ 2 + 4 * epsilon ^ 2 * X ^ 2 := by
    have hden : 4 * epsilon ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden]
    ring
  rw [← hfactor] at hmul
  exact (le_of_mul_le_mul_left hmul (by positivity))

private theorem intermediateTailRec_gap_power
    (gap p kappa : ℝ) (hgap : 0 < gap) (hgap1 : gap < 1)
    (_hp : 0 ≤ p) (hpk : p ≤ kappa) :
    gap ^ (-p) ≤ gap ^ (-kappa) := by
  have hinv : 1 < gap⁻¹ := by
    have hmul : gap * gap⁻¹ < 1 * gap⁻¹ :=
      mul_lt_mul_of_pos_right hgap1 (inv_pos.mpr hgap)
    simpa only [mul_inv_cancel₀ (ne_of_gt hgap), one_mul] using hmul
  have hmono := Real.rpow_le_rpow_of_exponent_le hinv.le hpk
  calc
    gap ^ (-p) = (gap⁻¹) ^ p := by
      rw [Real.rpow_neg hgap.le, Real.inv_rpow hgap.le]
    _ ≤ (gap⁻¹) ^ kappa := hmono
    _ = gap ^ (-kappa) := by
      rw [Real.rpow_neg hgap.le, Real.inv_rpow hgap.le]

private theorem intermediateTailRec_gap_ratio_bound
    {d : ℕ} (s rho sigma : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1) :
    (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) ≤
      2 ^ ((d : ℝ) + 2) * (sigma - rho) ^ (-((d : ℝ) + 2)) := by
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
  have hp0 : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hnum : (2 * sigma) ^ ((d : ℝ) + 2 * s) ≤
      2 ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hsigma]) hp0
  have hexp : (d : ℝ) + 2 * s ≤ (d : ℝ) + 2 := by linarith only [hs1]
  have hnum' : (2 : ℝ) ^ ((d : ℝ) + 2 * s) ≤ 2 ^ ((d : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hexp
  have hupperNumNonneg : 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 2) :=
    Real.rpow_nonneg (by norm_num) _
  have hgap : (sigma - rho) ^ (-((d : ℝ) + 2 * s)) ≤
      (sigma - rho) ^ (-((d : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hs1])
  calc
    _ = (2 * sigma) ^ ((d : ℝ) + 2 * s) *
        (sigma - rho) ^ (-((d : ℝ) + 2 * s)) := by
      rw [Real.div_rpow (by positivity) hg.le,
        Real.rpow_neg hg.le, div_eq_mul_inv]
    _ ≤ 2 ^ ((d : ℝ) + 2) *
        (sigma - rho) ^ (-((d : ℝ) + 2)) := by
      exact mul_le_mul (hnum.trans hnum') hgap
        (Real.rpow_nonneg hg.le _) hupperNumNonneg

private theorem intermediateTailRec_gap_square
    (gap N kappa : ℝ) (hgap : 0 ≤ gap) (hkappa : kappa = 2 * N) :
    (gap ^ (-N)) ^ (2 : ℕ) = gap ^ (-kappa) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hgap]
  rw [hkappa]
  congr 1
  ring

private theorem intermediateTailRec_young_remainder
    (C gap N kappa eta T : ℝ) (heta : 0 < eta) (hgap : 0 ≤ gap)
    (hkappa : kappa = 2 * N) :
    ((2 * C * gap ^ (-N)) * T) ^ 2 / (4 * eta) =
      (C ^ 2 / eta) * gap ^ (-kappa) * T ^ 2 := by
  have hgapSq := intermediateTailRec_gap_square gap N kappa hgap hkappa
  rw [show (2 * C * gap ^ (-N)) * T =
      (2 * C) * gap ^ (-N) * T by ring]
  simp only [mul_pow, hgapSq]
  field_simp [ne_of_gt heta]
  ring

private theorem intermediateTailRec_sum_budget
    (cA cT gap A T : ℝ) (hcA : 0 ≤ cA) (hcT : 0 ≤ cT)
    (hgap : 0 ≤ gap) (hA : 0 ≤ A) :
    cA * gap * A + cT * gap * T ^ 2 ≤
      (cA + cT) * gap * (A + T ^ 2) := by
  have hcrossA : 0 ≤ cT * gap * A :=
    mul_nonneg (mul_nonneg hcT hgap) hA
  have hcrossT : 0 ≤ cA * gap * T ^ 2 :=
    mul_nonneg (mul_nonneg hcA hgap) (sq_nonneg T)
  nlinarith only [hcrossA, hcrossT]

private theorem intermediateTailRec_outer_mass {d : ℕ} {s : ℝ} {K : Kernel d}
    (u : SpaceTime d → ℝ) :
    let Iouter := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Bparent := Metric.ball (0 : Space d) (16 / 7)
    let A := ∫ z in Iouter ×ˢ Bunit, u z ^ 2
    IsWeakSolution s K Iouter Bparent u 0 →
    MemLp u 2 (volume.restrict (Iouter ×ˢ Bparent)) ∧ 0 ≤ A ∧
    ENNReal.ofReal A = (∫⁻ z in Iouter ×ˢ Bunit, ENNReal.ofReal (u z ^ 2)) ∧
    mixedLpNorm ∞ 2 Iouter Bunit u < ∞ := by
  intro Iouter Bunit Bparent A hweak
  let hum : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ (Set.univ : Set (Space d)))) :=
    hweak.2.2.2.1
  have hmixInf : mixedLpNorm ∞ 2 Iouter Bparent u < ∞ :=
    hweak.2.2.2.2.2.1
  have hmixTwo : mixedLpNorm 2 2 Iouter Bparent u < ∞ :=
    hweak.2.2.2.2.2.2.1
  let uModel : SpaceTime d → ℝ := hum.mk u
  have huModelMeas : Measurable uModel := hum.measurable_mk
  have huModelEq : u =ᵐ[volume.restrict
      (Iouter ×ˢ (Set.univ : Set (Space d)))] uModel := hum.ae_eq_mk
  have hBunitParent : Bunit ⊆ Bparent :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 16 / 7)
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ Bparent)) :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) (subset_univ Bparent)) le_rfl)
  have huL2Parent : MemLp u 2 (volume.restrict (Iouter ×ˢ Bparent)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl Iouter
      measure_Ioo_lt_top Bparent measure_ball_lt_top u humParent hmixTwo
  have huL2OuterUnit : MemLp u 2 (volume.restrict (Iouter ×ˢ Bunit)) :=
    huL2Parent.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) hBunitParent) le_rfl)
  have hAint : Integrable (fun z : SpaceTime d => u z ^ 2)
      (volume.restrict (Iouter ×ˢ Bunit)) := huL2OuterUnit.integrable_sq
  have hA0 : 0 ≤ A := by
    change 0 ≤ ∫ z in Iouter ×ˢ Bunit, u z ^ 2
    exact integral_nonneg (fun z => sq_nonneg (u z))
  have hAENN : ENNReal.ofReal A =
      ∫⁻ z in Iouter ×ˢ Bunit, ENNReal.ofReal (u z ^ 2) := by
    change ENNReal.ofReal (∫ z in Iouter ×ˢ Bunit, u z ^ 2) = _
    exact ofReal_integral_eq_lintegral_ofReal hAint
      (Filter.Eventually.of_forall fun z => sq_nonneg (u z))
  have humModelParent : u =ᵐ[volume.restrict
      (Iouter ×ˢ Bparent)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Set.Subset.refl Iouter) (subset_univ Bparent)) huModelEq
  have hmixModelParent : mixedLpNorm ∞ 2 Iouter Bparent uModel =
      mixedLpNorm ∞ 2 Iouter Bparent u :=
    (mixedLpNorm_congr_ae ∞ 2 Iouter Bparent humModelParent).symm
  have hunitNormFinite : mixedLpNorm ∞ 2 Iouter Bunit u < ∞ := by
    have hle : mixedLpNorm ∞ 2 Iouter Bunit u ≤
        mixedLpNorm ∞ 2 Iouter Bparent u := by
      have hAE : u =ᵐ[volume.restrict (Iouter ×ˢ Bunit)] uModel :=
        ae_restrict_of_ae_restrict_of_subset
          (Set.prod_mono (Set.Subset.refl Iouter) (subset_univ Bunit)) huModelEq
      calc
        _ = mixedLpNorm ∞ 2 Iouter Bunit uModel :=
          mixedLpNorm_congr_ae ∞ 2 Iouter Bunit hAE
        _ ≤ mixedLpNorm ∞ 2 Iouter Bparent uModel :=
          mixedLpNorm_mono_space_two ∞ Iouter hBunitParent uModel huModelMeas
        _ = mixedLpNorm ∞ 2 Iouter Bparent u := hmixModelParent
    exact hle.trans_lt hmixInf
  exact ⟨huL2Parent, hA0, hAENN, hunitNormFinite⟩

private theorem intermediateTailRec_time_tail {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (K : Kernel d) (u : SpaceTime d → ℝ) (pTail : ℝ≥0∞) (hpTail : 2 ≤ pTail) :
    let Iouter := Ioo (-1 : ℝ) 0
    let Tfun := fun t => (tail s (1 / 2) (0 : Space d) u t).toReal
    let T := ∫ t in Iouter, Tfun t
    IsWeakSolution s K Iouter (Metric.ball (0 : Space d) (16 / 7)) u 0 →
    tailTimeNorm pTail Iouter s (8 / 7) (0 : Space d) u < ⊤ →
    Integrable Tfun (volume.restrict Iouter) ∧ 0 ≤ T := by
  intro Iouter Tfun T hweak htail
  have htailParent : tailTimeNorm pTail Iouter s
      ((16 / 7 : ℝ) / 2) (0 : Space d) u < ⊤ := by
    simpa only [Iouter, show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail
  obtain ⟨_, htailTwo⟩ :=
    publicWeak_physical_ordinaryTail_memLp_two hd hs0 (-1) 0
      (0 : Space d) (16 / 7) (by norm_num) K u (fun _ => 0) hweak pTail hpTail
      htailParent (0 : Space d) (1 / 2) (by norm_num)
  have htailTwoAtHalf : MemLp Tfun 2 (volume.restrict Iouter) := by
    exact htailTwo
  have htailInt : Integrable Tfun (volume.restrict Iouter) := by
    exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) htailTwoAtHalf
  have htailNonneg : ∀ᵐ t ∂volume.restrict Iouter, 0 ≤ Tfun t :=
    Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact integral_nonneg_of_ae htailNonneg
  exact ⟨htailInt, hT0⟩

private theorem intermediateTailRec_norm_radius {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (u uModel : SpaceTime d → ℝ) (huModelMeas : Measurable uModel) :
    let Iouter := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let F := fun r => (mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
      (Metric.ball (0 : Space d) r) u).toReal ^ 2
    u =ᵐ[volume.restrict (Iouter ×ˢ univ)] uModel →
    mixedLpNorm ∞ 2 Iouter Bunit u < ∞ →
    (∀ r, 1 / 2 ≤ r → r < 1 →
      Ioo (-r ^ (2 * s)) 0 ⊆ Iouter ∧
      mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0) (Metric.ball (0 : Space d) r) u < ∞ ∧
      0 ≤ F r ∧ F r ≤ (mixedLpNorm ∞ 2 Iouter Bunit u).toReal ^ 2) := by
  intro Iouter Bunit F huModelEq hunitNormFinite
  have htimeRadius : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      Ioo (-r ^ (2 * s)) 0 ⊆ Iouter := by
    intro r hrhalf hr1 t ht
    have hr0 : 0 < r := by linarith only [hrhalf]
    have hrpow : r ^ (2 * s) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow hr0.le hr1.le (by positivity : 0 ≤ 2 * s)
    exact ⟨lt_of_le_of_lt (neg_le_neg hrpow) ht.1, ht.2⟩
  intro r hrhalf hr1
  have hradius : Metric.ball (0 : Space d) r ⊆ Bunit :=
    Metric.ball_subset_ball hr1.le
  have htime := htimeRadius r hrhalf hr1
  have hAE : u =ᵐ[volume.restrict
      (Ioo (-r ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) r)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono htime (subset_univ _)) huModelEq
  have hnormLe : mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
      (Metric.ball (0 : Space d) r) u ≤ mixedLpNorm ∞ 2 Iouter Bunit u := by
    calc
      _ = mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
          (Metric.ball (0 : Space d) r) uModel :=
        mixedLpNorm_congr_ae ∞ 2 _ _ hAE
      _ ≤ mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0) Bunit uModel :=
        mixedLpNorm_mono_space_two ∞ _ hradius uModel huModelMeas
      _ ≤ mixedLpNorm ∞ 2 Iouter Bunit uModel :=
        mixedLpNorm_mono_time ∞ 2 htime Bunit uModel
      _ = mixedLpNorm ∞ 2 Iouter Bunit u := by
        symm
        exact (mixedLpNorm_congr_ae ∞ 2 Iouter Bunit
          (ae_restrict_of_ae_restrict_of_subset
            (Set.prod_mono (Set.Subset.refl Iouter) (subset_univ Bunit)) huModelEq))
  have hrealLe := ENNReal.toReal_mono hunitNormFinite.ne hnormLe
  refine ⟨htime, hnormLe.trans_lt hunitNormFinite, sq_nonneg _, ?_⟩
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hrealLe 2

private theorem intermediateTailRec_level_mass {d : ℕ} {I : Set ℝ} {B : Set (Space d)}
    (u : SpaceTime d → ℝ) (huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ B))) :
    let v := fun z => levelPositivePart 0 (u z)
    let mass := fun t => ∫ x in B, v (t, x) ^ 2
    Integrable (fun z => v z ^ 2) (volume.restrict (I ×ˢ B)) ∧
    Integrable mass (volume.restrict I) ∧
    (∀ᵐ t ∂volume.restrict I, MemLp (fun x => v (t, x)) 2 (volume.restrict B)) := by
  intro v mass
  have huMeasB := huMeas.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Subset.refl I) (subset_univ B)) le_rfl)
  have hvSigmaMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ B)) :=
    (levelPositivePart_lipschitz 0).continuous.comp_aestronglyMeasurable
      huMeasB
  have hvSigmaLp : MemLp v 2 (volume.restrict (I ×ˢ B)) := by
    apply MemLp.of_le_mul (c := 1) huL2 hvSigmaMeas
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs 0 (u z) le_rfl
  have hvSigmaSq : Integrable (fun z => v z ^ 2)
      (volume.restrict (I ×ˢ B)) := hvSigmaLp.integrable_sq
  have hvSigmaProd : Integrable (fun z : SpaceTime d => v z ^ 2)
      ((volume.restrict I).prod (volume.restrict B)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hvSigmaSq
  have hmassInt : Integrable mass (volume.restrict I) := by
    simpa only [mass] using hvSigmaProd.integral_prod_left
  have hsections := regional_level_sections_of_spacetime_L2 I B u huMeas huL2 0 le_rfl
  exact ⟨hvSigmaSq, hmassInt, hsections.mono fun _ ht => ht.2.2⟩

private theorem intermediateTailRec_mass_budget {d : ℕ} {a : ℝ} {B : Set (Space d)}
    (u : SpaceTime d → ℝ) (ha : a < 0) :
    let Iouter := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let A := ∫ z in Iouter ×ˢ Bunit, u z ^ 2
    let I := Ioo a 0
    let v := fun z => levelPositivePart 0 (u z)
    let mass := fun t => ∫ x in B, v (t, x) ^ 2
    I ⊆ Iouter → B ⊆ Bunit → 0 ≤ A →
    ENNReal.ofReal A = (∫⁻ z in Iouter ×ˢ Bunit, ENNReal.ofReal (u z ^ 2)) →
    Integrable (fun z => v z ^ 2) (volume.restrict (I ×ˢ B)) →
    (∫ t in a..0, mass t) ≤ A := by
  intro Iouter Bunit A I v mass hIsub hBsub hA0 hAENN hvSigmaSq
  have hENN := nonnegative_slice_integral_ofReal_eq
    a 0 ha.le B (fun z => v z ^ 2) hvSigmaSq
    (Filter.Eventually.of_forall fun z => sq_nonneg (v z))
  have hsubset : I ×ˢ B ⊆ Iouter ×ˢ Bunit :=
    Set.prod_mono hIsub hBsub
  have hmono :
      (∫⁻ z in I ×ˢ B, ENNReal.ofReal (v z ^ 2)) ≤
        ∫⁻ z in Iouter ×ˢ Bunit, ENNReal.ofReal (u z ^ 2) := by
    calc
      _ ≤ ∫⁻ z in I ×ˢ B, ENNReal.ofReal (u z ^ 2) := by
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        have hlevel := levelPositivePart_abs_le_abs 0 (u z) le_rfl
        have hnonnegLevel : 0 ≤ v z := by
          dsimp [v]
          unfold levelPositivePart
          exact le_max_right _ _
        have hlevel' : |v z| ≤ |u z| := by
          simpa only [v] using hlevel
        have hle : v z ≤ |u z| := by
          rw [abs_of_nonneg hnonnegLevel] at hlevel'
          exact hlevel'
        have hsq := pow_le_pow_left₀ hnonnegLevel hle 2
        simpa only [sq_abs] using hsq
      _ ≤ ∫⁻ z in Iouter ×ˢ Bunit, ENNReal.ofReal (u z ^ 2) :=
        lintegral_mono_set hsubset
  rw [← hENN, ← hAENN] at hmono
  have hreal := (ENNReal.ofReal_le_ofReal_iff hA0).1 hmono
  simpa only [mass] using hreal

private theorem intermediateTailRec_far_integral {d : ℕ} {s sigma : ℝ}
    (u : SpaceTime d → ℝ) (zetaCut : ℝ → ℝ) (hzetaSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) zetaCut)
    (hzetaRange : ∀ t, zetaCut t ∈ Icc (0 : ℝ) 1) :
    let Iouter := Ioo (-1 : ℝ) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let Iσ := Ioo (-sigma ^ (2 * s)) 0
    let Bσ := Metric.ball (0 : Space d) sigma
    let radial := (1 / 2 : ℝ) ^ (-2 * s)
    let Tfun := fun t => (tail s (1 / 2) (0 : Space d) u t).toReal
    let T := ∫ t in Iouter, Tfun t
    let chi := fun t => zetaCut t ^ 2
    let far := fun t => (∫ x in Bσ, |levelPositivePart 0 (u (t, x))|) * (radial * Tfun t)
    let Nσ := mixedLpNorm ∞ 2 Iσ Bσ u
    Iσ ⊆ Iouter → Bσ ⊆ Bunit →
    AEStronglyMeasurable u (volume.restrict (Iσ ×ˢ Bσ)) → Nσ < ∞ →
    Integrable Tfun (volume.restrict Iouter) →
    (∀ᵐ z ∂volume.restrict (Iouter ×ˢ univ), levelPositivePart 0 (u z) = u z) →
    (∫ t, chi t * far t ∂(volume : Measure ℝ).restrict Iσ) ≤
      radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal * Nσ.toReal * T := by
  intro Iouter Bunit Iσ Bσ radial Tfun T chi far Nσ
    htimeSigma hBsig hhuSigma hNσ htailInt hrawPositive
  have hradial0 : 0 ≤ radial := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
  have hcutchi0 : ∀ t, 0 ≤ chi t := fun t => sq_nonneg _
  have hcutchi1 : ∀ t, chi t ≤ 1 := by
    intro t
    have hz := hzetaRange t
    have hzprod := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
    dsimp [chi]
    nlinarith only [hzprod, hz.2]
  have hBunitFin : (volume : Measure (Space d)) Bunit < ∞ := measure_ball_lt_top
  have hVσ : (volume : Measure (Space d)) Bσ ≤
      (volume : Measure (Space d)) Bunit := measure_mono hBsig
  have hVσreal : ((volume : Measure (Space d)) Bσ).toReal ≤
      ((volume : Measure (Space d)) Bunit).toReal :=
    ENNReal.toReal_mono hBunitFin.ne hVσ
  have hsqrtVσ : Real.sqrt ((volume : Measure (Space d)) Bσ).toReal ≤
      Real.sqrt ((volume : Measure (Space d)) Bunit).toReal :=
    Real.sqrt_le_sqrt hVσreal
  have htailI : Integrable Tfun (volume.restrict Iσ) :=
    htailInt.mono_measure (Measure.restrict_mono htimeSigma le_rfl)
  have htailLocalLe :
      (∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iσ) ≤ T := by
    change (∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iσ) ≤
      ∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iouter
    apply integral_mono_measure (Measure.restrict_mono htimeSigma le_rfl)
      _ htailInt
    exact Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  have hweighted := mixedTailMass_weighted_integrable_bound
    measurableSet_Ioo Metric.isOpen_ball.measurableSet measure_ball_lt_top
    u hhuSigma hNσ Tfun htailI
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  have hmassAbsEq : ∀ᵐ t ∂volume.restrict Iσ,
      (∫ x in Bσ, |levelPositivePart 0 (u (t, x))|) =
        (∫ x in Bσ, |u (t, x)|) := by
    have hrawLocal := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono htimeSigma (subset_univ Bσ)) hrawPositive
    have hrawSlices := ae_slices_of_ae_spacetime_restrict hrawLocal
    filter_upwards [hrawSlices] with t ht
    exact integral_congr_ae (Filter.Eventually.mono ht fun x hx =>
      congrArg abs hx)
  have hfarInt : Integrable far (volume.restrict Iσ) := by
    dsimp [far]
    have hbase := hweighted.1.const_mul radial
    have hbase' : Integrable
        (fun t => radial * ((∫ x in Bσ, |u (t, x)|) * Tfun t))
        (volume.restrict Iσ) := by
      simpa only [Iσ, Bσ, mul_comm] using hbase
    apply hbase'.congr
    filter_upwards [hmassAbsEq] with t ht
    rw [ht]
    ring
  have hchiStrong : AEStronglyMeasurable chi (volume.restrict Iσ) := by
    have hchiStrongGlobal : AEStronglyMeasurable chi (volume : Measure ℝ) := by
      change AEStronglyMeasurable (fun t => zetaCut t ^ 2) (volume : Measure ℝ)
      exact (hzetaSmooth.continuous.measurable.pow_const 2).aestronglyMeasurable
    exact hchiStrongGlobal.mono_measure Measure.restrict_le_self
  have hchiNorm : ∀ᵐ t ∂volume.restrict Iσ, ‖chi t‖ ≤ 1 := by
    filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hcutchi0 t)]
    exact hcutchi1 t
  have hfarChiInt : Integrable (fun t => chi t * far t)
      (volume.restrict Iσ) := hfarInt.bdd_mul hchiStrong hchiNorm
  have hweightedPoint : ∀ᵐ t ∂volume.restrict Iσ,
      chi t * far t ≤ radial *
        ((∫ x in Bσ, |u (t, x)|) * Tfun t) := by
    filter_upwards [hmassAbsEq] with t ht
    dsimp [far]
    rw [ht]
    have hm0 : 0 ≤ (∫ x in Bσ, |u (t, x)|) :=
      integral_nonneg (fun x => abs_nonneg (u (t, x)))
    have htail0 : 0 ≤ Tfun t := by
      change 0 ≤ (tail s (1 / 2) (0 : Space d) u t).toReal
      exact ENNReal.toReal_nonneg
    have hrad0 : 0 ≤ radial := hradial0
    have hproduct0 : 0 ≤
        (∫ x in Bσ, |u (t, x)|) * (radial * Tfun t) :=
      mul_nonneg hm0 (mul_nonneg hrad0 htail0)
    calc
      _ ≤ 1 * ((∫ x in Bσ, |u (t, x)|) * (radial * Tfun t)) :=
        mul_le_mul_of_nonneg_right (hcutchi1 t) hproduct0
      _ = radial * ((∫ x in Bσ, |u (t, x)|) * Tfun t) := by ring
  have hfarIntBound :
      (∫ t, chi t * far t ∂(volume : Measure ℝ).restrict Iσ) ≤
        radial * (∫ t, (∫ x in Bσ, |u (t, x)|) * Tfun t
          ∂(volume : Measure ℝ).restrict Iσ) := by
    calc
      _ ≤ ∫ t, radial *
          ((∫ x in Bσ, |u (t, x)|) * Tfun t)
            ∂(volume : Measure ℝ).restrict Iσ :=
        integral_mono_ae hfarChiInt (hweighted.1.const_mul radial)
          hweightedPoint
      _ = _ := by rw [integral_const_mul]
  have hfarCauchy :
      (∫ t, chi t * far t ∂(volume : Measure ℝ).restrict Iσ) ≤
        radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal *
          Nσ.toReal * T := by
    calc
      _ ≤ radial * (Real.sqrt ((volume : Measure (Space d)) Bσ).toReal *
            Nσ.toReal * (∫ t, Tfun t
              ∂(volume : Measure ℝ).restrict Iσ)) :=
        hfarIntBound.trans (mul_le_mul_of_nonneg_left hweighted.2 hradial0)
      _ ≤ radial * (Real.sqrt ((volume : Measure (Space d)) Bunit).toReal *
            Nσ.toReal * T) := by
        apply mul_le_mul_of_nonneg_left _ hradial0
        have hlocalT0 : 0 ≤ ∫ t, Tfun t
            ∂(volume : Measure ℝ).restrict Iσ :=
          integral_nonneg_of_ae
            (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        calc
          Real.sqrt ((volume : Measure (Space d)) Bσ).toReal * Nσ.toReal *
              (∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iσ) =
            (Real.sqrt ((volume : Measure (Space d)) Bσ).toReal * Nσ.toReal) *
              (∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iσ) := by ring
          _ ≤ (Real.sqrt ((volume : Measure (Space d)) Bunit).toReal * Nσ.toReal) *
              (∫ t, Tfun t ∂(volume : Measure ℝ).restrict Iσ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsqrtVσ ENNReal.toReal_nonneg) hlocalT0
          _ ≤ (Real.sqrt ((volume : Measure (Space d)) Bunit).toReal * Nσ.toReal) * T :=
            mul_le_mul_of_nonneg_left htailLocalLe
              (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
          _ = _ := by ring
      _ = _ := by ring
  exact hfarCauchy

private theorem intermediateTailRec_far_coefficient {d : ℕ} {s rho sigma Lambda T : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma)
    (hsigmaLe : sigma ≤ 1) (hLambda0 : 0 ≤ Lambda) (hT0 : 0 ≤ T)
    (Nσ : ℝ≥0∞) (chiFar : ℝ → ℝ) :
    let Iσ := Ioo (-sigma ^ (2 * s)) 0
    let Bunit := Metric.ball (0 : Space d) 1
    let radial := (1 / 2 : ℝ) ^ (-2 * s)
    let Bc := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let Nexp := (d : ℝ) + 2
    let Cfar := Lambda * 2 ^ Nexp * radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal
    (∫ t, chiFar t ∂(volume : Measure ℝ).restrict Iσ) ≤
      radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal * Nσ.toReal * T →
    Bc * (∫ t in -sigma ^ (2 * s)..0, chiFar t) ≤
      Cfar * (sigma - rho) ^ (-Nexp) * Nσ.toReal * T := by
  intro Iσ Bunit radial Bc Nexp Cfar hfarCauchy
  have hradial0 : 0 ≤ radial := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
  have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hBc0 : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hgrowth :
      Bc ≤ Lambda * 2 ^ Nexp * (sigma - rho) ^ (-Nexp) := by
    dsimp [Bc, Nexp]
    have hratio := intermediateTailRec_gap_ratio_bound (d := d)
      s rho sigma hs0 hs1 hhalf hrs hsigmaLe
    calc
      _ ≤ Lambda * (2 ^ ((d : ℝ) + 2) *
          (sigma - rho) ^ (-((d : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hratio hLambda0
      _ = Lambda * 2 ^ Nexp * (sigma - rho) ^ (-Nexp) := by
        dsimp [Nexp]
        ring
  have hfarCoeff :
      Bc * radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal ≤
        Cfar * (sigma - rho) ^ (-Nexp) := by
    calc
      Bc * radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal =
          Bc * (radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal) := by ring
      _ ≤ (Lambda * 2 ^ Nexp * (sigma - rho) ^ (-Nexp)) *
          (radial * Real.sqrt ((volume : Measure (Space d)) Bunit).toReal) :=
        mul_le_mul_of_nonneg_right hgrowth
          (mul_nonneg hradial0 (Real.sqrt_nonneg _))
      _ = Cfar * (sigma - rho) ^ (-Nexp) := by
        dsimp [Cfar]
        ring
  have hFarTerm :
      Bc * (∫ t in -sigma ^ (2 * s)..0, chiFar t) ≤
        Cfar * (sigma - rho) ^ (-Nexp) * Nσ.toReal * T := by
    have hinterval :
        (∫ t in -sigma ^ (2 * s)..0, chiFar t) =
          ∫ t, chiFar t ∂(volume : Measure ℝ).restrict Iσ := by
      rw [intervalIntegral.integral_of_le
        (show -sigma ^ (2 * s) ≤ (0 : ℝ) from
          (neg_lt_zero.mpr (Real.rpow_pos_of_pos hsigma0 _)).le)]
      exact integral_Ioc_eq_integral_Ioo
    rw [hinterval]
    calc
      _ ≤ Bc * (radial * Real.sqrt
          ((volume : Measure (Space d)) Bunit).toReal * Nσ.toReal * T) :=
        mul_le_mul_of_nonneg_left hfarCauchy hBc0
      _ = (Bc * radial *
          Real.sqrt ((volume : Measure (Space d)) Bunit).toReal) *
            (Nσ.toReal * T) := by ring
      _ ≤ (Cfar * (sigma - rho) ^ (-Nexp)) * (Nσ.toReal * T) :=
        mul_le_mul_of_nonneg_right hfarCoeff
          (mul_nonneg ENNReal.toReal_nonneg hT0)
      _ = _ := by ring
  exact hFarTerm

private theorem intermediateTailRec_near_and_time {d : ℕ} (hd : 0 < d)
    {s rho sigma Ctime Cnear Lambda A : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigmaLt : sigma < 1)
    (hCtime : 0 < Ctime) (hCnear : 0 < Cnear) (hLambda0 : 0 ≤ Lambda) (hA0 : 0 ≤ A)
    (u : SpaceTime d → ℝ)
    (etaCut : Space d → ℝ) (hetaRange : ∀ x, etaCut x ∈ Icc (0 : ℝ) 1)
    (zetaCut : ℝ → ℝ) (hzetaSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) zetaCut)
    (hzetaRange : ∀ t, zetaCut t ∈ Icc (0 : ℝ) 1)
    (hzetaDeriv : ∀ t, |deriv zetaCut t| ≤ Ctime / (sigma - rho) ^ 2) :
    let Iσ := Ioo (-sigma ^ (2 * s)) 0
    let Bσ := Metric.ball (0 : Space d) sigma
    let Bunit := Metric.ball (0 : Space d) 1
    let E := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
    ∀ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
    let v := fun z => levelPositivePart 0 (u z)
    let mass := fun t => ∫ x in Bσ, v (t, x) ^ 2
    let massUnit := fun t => ∫ x in Bunit, v (t, x) ^ 2
    let chi := fun t => zetaCut t ^ 2
    let Ac := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let kappa := 2 * ((d : ℝ) + 2)
    ContinuousOn hlevel (Icc (-sigma ^ (2 * s)) 0) →
    (∀ᵐ t ∂volume.restrict Iσ,
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => etaCut x * v (t, x))) →
    (∀ᵐ t ∂volume.restrict Iσ, MemLp (fun x => v (t, x)) 2 (volume.restrict Bunit)) →
    Integrable mass (volume.restrict Iσ) → Integrable massUnit (volume.restrict Iσ) →
    (∫ t in -sigma ^ (2 * s)..0, massUnit t) ≤ A →
    (∫ t in -sigma ^ (2 * s)..0, mass t) ≤ A →
    (∫ t in -sigma ^ (2 * s)..0, |deriv chi t| * positivePartPotential (hlevel t)) ≤
      Ctime * (sigma - rho) ^ (-kappa) * A ∧
    Ac * (∫ t in -sigma ^ (2 * s)..0, chi t * mass t) ≤
      Cnear * Lambda * (sigma - rho) ^ (-kappa) * A := by
  intro Iσ Bσ Bunit E hlevel v mass massUnit chi Ac kappa
    hlevelCont hpositiveTrace hlocal hmassInt hmassUnitInt hmassBound hmassSigmaBound
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsigmaLe := hsigmaLt.le
  have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hgap1 : sigma - rho < 1 := by linarith only [hhalf, hsigmaLt]
  have hcutchi1 : ∀ t, chi t ≤ 1 := by
    intro t
    have hz := hzetaRange t
    have hzprod := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
    dsimp [chi]
    nlinarith only [hzprod, hz.2]
  have hpotentialMass := positiveLevel_cutoff_timeDerivative_le_mass
    (-sigma ^ (2 * s)) 0 (by
      have hp : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
      linarith only [hp])
    E Bunit (by
      have hradius : (rho + 3 * sigma) / 4 ≤ 1 := by
        linarith only [hhalf, hrs, hsigmaLe]
      exact Set.inter_subset_right.trans (Metric.ball_subset_ball hradius))
    etaCut hetaRange u 0 hlevel hlevelCont hpositiveTrace hlocal
    hmassUnitInt zetaCut (hzetaSmooth.of_le (by simp)) hzetaRange
    Ctime (sigma - rho)
    hCtime.le hgap hzetaDeriv
  have hpotentialBound :
      (∫ t in -sigma ^ (2 * s)..0,
        |deriv chi t| * positivePartPotential (hlevel t)) ≤
        (Ctime / (sigma - rho) ^ 2) * A := by
    have hpositiveTerm := hpotentialMass.2
    exact hpositiveTerm.trans
      (mul_le_mul_of_nonneg_left hmassBound
        (div_nonneg hCtime.le (sq_nonneg _)))
  have hnearChiInt : Integrable (fun t => chi t * mass t)
      (volume.restrict Iσ) :=
    IntegrableOn.continuousOn_mul_of_subset
      (hzetaSmooth.continuous.pow 2).continuousOn hmassInt
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hmassI : IntervalIntegrable mass volume
      (-sigma ^ (2 * s)) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by
      have hp : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
      linarith only [hp])).2 hmassInt
  have hmassNonneg : ∀ t, 0 ≤ mass t := by
    intro t
    change 0 ≤ ∫ x in Bσ, v (t, x) ^ 2
    exact integral_nonneg (fun x => sq_nonneg (v (t, x)))
  have hnearI : IntervalIntegrable (fun t => chi t * mass t) volume
      (-sigma ^ (2 * s)) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by
      have hp : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
      linarith only [hp])).2 hnearChiInt
  have hnearMass :
      (∫ t in -sigma ^ (2 * s)..0, chi t * mass t) ≤
        ∫ t in -sigma ^ (2 * s)..0, mass t :=
    intervalIntegral.integral_mono_on (by
      have hp : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
      linarith only [hp]) hnearI hmassI
      (fun t _ => mul_le_of_le_one_left (hmassNonneg t) (hcutchi1 t))
  have hAc0 : 0 ≤ Ac := by
    dsimp [Ac]
    positivity
  have hnearTerm :
      Ac * (∫ t in -sigma ^ (2 * s)..0, chi t * mass t) ≤ Ac * A :=
    mul_le_mul_of_nonneg_left (hnearMass.trans hmassSigmaBound) hAc0
  have hgapPow2 : (sigma - rho) ^ (-2 : ℝ) ≤
      (sigma - rho) ^ (-kappa) := by
    exact intermediateTailRec_gap_power (sigma - rho) 2 kappa hgap hgap1
      (by norm_num) (by
        change (2 : ℝ) ≤ 2 * ((d : ℝ) + 2)
        nlinarith only [hdR])
  have hgapPow2s : (sigma - rho) ^ (-2 * s) ≤
      (sigma - rho) ^ (-kappa) := by
    have hpow := intermediateTailRec_gap_power
      (sigma - rho) (2 * s) kappa hgap hgap1 (by positivity) (by
        change 2 * s ≤ 2 * ((d : ℝ) + 2)
        nlinarith only [hdR, hs1])
    simpa only [neg_mul] using hpow
  have hpotentialCoeff : Ctime / (sigma - rho) ^ 2 ≤
      Ctime * (sigma - rho) ^ (-kappa) := by
    calc
      _ = Ctime * (sigma - rho) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hgap.le, Real.rpow_two, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgapPow2 hCtime.le
  have hnearCoeff : Ac ≤ (Cnear * Lambda) *
      (sigma - rho) ^ (-kappa) := by
    dsimp [Ac]
    calc
      _ = (Cnear * Lambda) * (sigma - rho) ^ (-2 * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgapPow2s
        (mul_nonneg hCnear.le hLambda0)
  have hpotentialTerm :
      (∫ t in -sigma ^ (2 * s)..0,
        |deriv chi t| * positivePartPotential (hlevel t)) ≤
        Ctime * (sigma - rho) ^ (-kappa) * A := by
    calc
      _ ≤ (Ctime / (sigma - rho) ^ 2) * A := hpotentialBound
      _ ≤ _ := mul_le_mul_of_nonneg_right hpotentialCoeff hA0
  have hnearTerm' : Ac *
      (∫ t in -sigma ^ (2 * s)..0, chi t * mass t) ≤
        Cnear * Lambda * (sigma - rho) ^ (-kappa) * A := by
    calc
      _ ≤ Ac * A := hnearTerm
      _ ≤ _ := mul_le_mul_of_nonneg_right hnearCoeff hA0
  exact ⟨hpotentialTerm, hnearTerm'⟩

private theorem intermediateTailRec_scalar_step
    {gap Nexp eta Ctime Cnear Lambda Cfar A T D : ℝ} {Finner Nσ : ℝ≥0∞}
    (hgap : 0 < gap) (heta : 0 < eta) (hCtime : 0 < Ctime) (hCnear : 0 < Cnear)
    (hLambda0 : 0 ≤ Lambda) (hA0 : 0 ≤ A) (hDnonneg' : 0 ≤ D)
    (hrawNormSq : Finner ^ (2 : ℕ) ≤ ENNReal.ofReal (2 * D)) :
    let kappa := 2 * Nexp
    let cA := 2 * (Ctime + Cnear * Lambda)
    let cT := Cfar ^ 2 / eta
    let Cstep := cA + cT
    D ≤ (Ctime + Cnear * Lambda) * gap ^ (-kappa) * A + Cfar * gap ^ (-Nexp) * Nσ.toReal * T →
    Finner.toReal ^ 2 ≤ eta * Nσ.toReal ^ 2 + Cstep * gap ^ (-kappa) * (A + T ^ 2) := by
  intro kappa cA cT Cstep hDupper
  have hrawReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrawNormSq
  rw [ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hDnonneg')] at hrawReal
  have hFinner : Finner.toReal ^ 2 ≤ 2 * D := by
    exact hrawReal
  have hYoung := intermediateTailRec_young
    (2 * Cfar * gap ^ (-Nexp)) T Nσ.toReal eta heta
  have hYoungRest :
      ((2 * Cfar * gap ^ (-Nexp)) * T) ^ 2 /
          (4 * eta) =
        (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2 := by
    exact intermediateTailRec_young_remainder Cfar gap Nexp
      kappa eta T heta hgap.le rfl
  have hFarYoung :
      2 * Cfar * gap ^ (-Nexp) * Nσ.toReal * T ≤
        eta * (Nσ.toReal) ^ 2 +
          (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2 := by
    calc
      _ = (2 * Cfar * gap ^ (-Nexp)) * T * Nσ.toReal := by ring
      _ ≤ eta * (Nσ.toReal) ^ 2 +
          ((2 * Cfar * gap ^ (-Nexp)) * T) ^ 2 /
            (4 * eta) := hYoung
      _ = _ := by rw [hYoungRest]
  have hFRec : Finner.toReal ^ 2 ≤ eta * Nσ.toReal ^ 2 +
      Cstep * gap ^ (-kappa) * (A + T ^ 2) := by
    have hbase : Finner.toReal ^ 2 ≤
        2 * ((Ctime + Cnear * Lambda) * gap ^ (-kappa) * A +
          Cfar * gap ^ (-Nexp) * Nσ.toReal * T) := by
      exact hFinner.trans
        (mul_le_mul_of_nonneg_left hDupper (by norm_num))
    have hYoungFull :
        2 * ((Ctime + Cnear * Lambda) * gap ^ (-kappa) * A +
          Cfar * gap ^ (-Nexp) * Nσ.toReal * T) ≤
          eta * Nσ.toReal ^ 2 +
            (2 * (Ctime + Cnear * Lambda) *
                gap ^ (-kappa) * A +
              (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2) := by
      calc
        _ = 2 * (Ctime + Cnear * Lambda) *
              gap ^ (-kappa) * A +
            (2 * Cfar * gap ^ (-Nexp) * Nσ.toReal * T) := by ring
        _ ≤ 2 * (Ctime + Cnear * Lambda) *
              gap ^ (-kappa) * A +
            (eta * (Nσ.toReal) ^ 2 +
              (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2) :=
          add_le_add le_rfl hFarYoung
        _ = eta * Nσ.toReal ^ 2 +
            (2 * (Ctime + Cnear * Lambda) *
                gap ^ (-kappa) * A +
              (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2) := by
          ring
    have hCexpand :
        2 * (Ctime + Cnear * Lambda) * gap ^ (-kappa) * A +
          (Cfar ^ 2 / eta) * gap ^ (-kappa) * T ^ 2 ≤
        Cstep * gap ^ (-kappa) * (A + T ^ 2) := by
      have hgapNonneg : 0 ≤ gap ^ (-kappa) :=
        Real.rpow_nonneg hgap.le _
      have hcoefA : 0 ≤ cA := by
        dsimp [cA]
        positivity
      have hcoefT : 0 ≤ cT := by
        dsimp [cT]
        positivity
      calc
        _ = cA * gap ^ (-kappa) * A +
            cT * gap ^ (-kappa) * T ^ 2 := by
          rfl
        _ ≤ (cA + cT) * gap ^ (-kappa) * (A + T ^ 2) := by
          exact intermediateTailRec_sum_budget cA cT
            (gap ^ (-kappa)) A T hcoefA hcoefT hgapNonneg hA0
        _ = Cstep * gap ^ (-kappa) * (A + T ^ 2) := by
          rfl
    exact hbase.trans (hYoungFull.trans (add_le_add le_rfl hCexpand))
  exact hFRec

/-- Actual two-radius PDE recurrence for the intermediate-tail estimate.
The data constants precede the kernel, solution, tail exponent, and radii.
The final limiting radius iteration is intentionally not part of this step. -/
theorem publicWeak_intermediateTail_twoRadius_recurrence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∀ (lambda Lambda : ℝ), 0 < lambda → lambda ≤ Lambda →
      ∃ Cstep : ℝ, 0 < Cstep ∧
        ∃ kappa : ℝ, 0 ≤ kappa ∧
          ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / (2 * 2 ^ kappa) ∧
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ (u : SpaceTime d → ℝ),
                IsWeakSolution s K (Ioo (-1) 0)
                  (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0) →
                (∀ᵐ z ∂volume.restrict
                  (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), 0 ≤ u z) →
                ∀ (pTail : ℝ≥0∞), 2 ≤ pTail →
                  tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7)
                    (0 : Space d) u < ⊤ →
                  let A : ℝ :=
                    ∫ z in Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1, u z ^ 2
                  let T : ℝ :=
                    ∫ t in Ioo (-1 : ℝ) 0,
                      (tail s (1 / 2) (0 : Space d) u t).toReal
                  let M : ℝ :=
                    (mixedLpNorm ∞ 2 (Ioo (-1 : ℝ) 0)
                      (Metric.ball (0 : Space d) 1) u).toReal ^ 2
                  let F : ℝ → ℝ := fun r =>
                    (mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
                      (Metric.ball (0 : Space d) r) u).toReal ^ 2
                  0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ M ∧
                    (∀ r, 1 / 2 ≤ r → r < 1 → 0 ≤ F r ∧ F r ≤ M) ∧
                    ∀ rho sigma, 1 / 2 ≤ rho → rho < sigma → sigma < 1 →
                      F rho ≤ eta * F sigma +
                        Cstep * (sigma - rho) ^ (-kappa) * (A + T ^ 2) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, _hCnearFormula,
    Ctime, hCtime, hraw⟩ :=
    publicWeak_twoRadius_raw_positive_energy_exists hd hs0 hs1 hds
  intro lambda Lambda hlambda hLambda
  let Nexp : ℝ := (d : ℝ) + 2
  let kappa : ℝ := 2 * Nexp
  let eta : ℝ := 1 / (2 * 2 ^ kappa)
  let radial : ℝ := (1 / 2 : ℝ) ^ (-2 * s)
  let Cfar : ℝ := Lambda * 2 ^ Nexp * radial *
    Real.sqrt ((volume : Measure (Space d))
      (Metric.ball (0 : Space d) 1)).toReal
  let cA : ℝ := 2 * (Ctime + Cnear * Lambda)
  let cT : ℝ := Cfar ^ 2 / eta
  let Cstep : ℝ := cA + cT
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hNexp : 0 < Nexp := by dsimp [Nexp]; positivity
  have hkappa : 0 ≤ kappa := by dsimp [kappa]; positivity
  have heta : 0 < eta := by
    dsimp [eta]
    positivity
  have hetaBound : eta ≤ 1 / (2 * 2 ^ kappa) := le_of_eq rfl
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hradial0 : 0 ≤ radial :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
  have hCstep : 0 < Cstep := by
    have hCA0 : 0 < cA := by
      dsimp [cA]
      positivity
    have hcT0 : 0 ≤ cT := by
      dsimp [cT]
      positivity
    change 0 < cA + cT
    linarith
  refine ⟨Cstep, hCstep, kappa, hkappa, eta, heta, hetaBound, ?_⟩
  intro K hK u hweak hnonneg pTail hpTail htail
  let Iouter : Set ℝ := Ioo (-1) 0
  let Bparent : Set (Space d) := Metric.ball (0 : Space d) (16 / 7)
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let M : ℝ := (mixedLpNorm ∞ 2 Iouter Bunit u).toReal ^ 2
  let F : ℝ → ℝ := fun r =>
    (mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
      (Metric.ball (0 : Space d) r) u).toReal ^ 2
  let hum : AEStronglyMeasurable u (volume.restrict (Iouter ×ˢ univ)) := hweak.2.2.2.1
  let uModel : SpaceTime d → ℝ := hum.mk u
  let A : ℝ := ∫ z in Iouter ×ˢ Bunit, u z ^ 2
  let Tfun : ℝ → ℝ := fun t => (tail s (1 / 2) (0 : Space d) u t).toReal
  let T : ℝ := ∫ t in Iouter, Tfun t
  obtain ⟨huL2Parent, hA0, hAENN, hunitNormFinite⟩ := intermediateTailRec_outer_mass u hweak
  obtain ⟨htailInt, hT0⟩ := intermediateTailRec_time_tail hd hs0 K u pTail hpTail hweak htail
  have hFbound := intermediateTailRec_norm_radius hs0 u uModel hum.measurable_mk
    hum.ae_eq_mk hunitNormFinite
  refine ⟨hA0, hT0, sq_nonneg _, ?_, ?_⟩
  · intro r hrhalf hr1
    exact (hFbound r hrhalf hr1).2.2
  · intro rho sigma hhalf hrs hsigma
    have hSigmaHalf := hhalf.trans hrs.le
    let Iσ : Set ℝ := Ioo (-sigma ^ (2 * s)) 0
    let Bσ : Set (Space d) := Metric.ball (0 : Space d) sigma
    let Nσ : ℝ≥0∞ := mixedLpNorm ∞ 2 Iσ Bσ u
    have htimeSigma : Iσ ⊆ Iouter := (hFbound sigma hSigmaHalf hsigma).1
    have hNσ : Nσ < ∞ := (hFbound sigma hSigmaHalf hsigma).2.1
    have hBsig : Bσ ⊆ Bunit := Metric.ball_subset_ball hsigma.le
    have hBunitParent : Bunit ⊆ Bparent := Metric.ball_subset_ball (by norm_num)
    have humSigma := hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono htimeSigma (Subset.refl (univ : Set (Space d)))) le_rfl)
    have hhuSigma := humSigma.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Subset.refl Iσ) (subset_univ Bσ)) le_rfl)
    have huL2SigmaUnit := huL2Parent.mono_measure
      (Measure.restrict_mono (Set.prod_mono htimeSigma hBunitParent) le_rfl)
    have huL2Sigma := huL2SigmaUnit.mono_measure
      (Measure.restrict_mono (Set.prod_mono (Subset.refl Iσ) hBsig) le_rfl)
    obtain ⟨hvUnitSq, hmassUnitInt, hlocal⟩ :=
      intermediateTailRec_level_mass u humSigma huL2SigmaUnit
    obtain ⟨hvSigmaSq, hmassInt, _⟩ := intermediateTailRec_level_mass u humSigma huL2Sigma
    have hcutoffs := hraw rho sigma hhalf hrs hsigma.le
    rcases hcutoffs with ⟨etaCut, hetaSmooth, hetaRange, hetaOne,
      hetaCompact, hetaSupport, hetaLip, zetaCut, hzetaSmooth, hzetaRange,
      hzetaZero, hzetaOne, hzetaDeriv, hPDE⟩
    have hpdeData := hPDE lambda Lambda K hK hlambda hLambda u hweak hnonneg
      pTail hpTail htail
    rcases hpdeData with ⟨hrawPositive, hlevel, hlevelCont, hpositiveTrace,
      hrawEnergy⟩
    rcases hrawEnergy with ⟨hDnonneg, hrawNormSq⟩
    let chi : ℝ → ℝ := fun t => zetaCut t ^ 2
    let mass : ℝ → ℝ := fun t => ∫ x in Bσ, levelPositivePart 0 (u (t, x)) ^ 2
    let far : ℝ → ℝ := fun t =>
      (∫ x in Bσ, |levelPositivePart 0 (u (t, x))|) *
        (radial * (tail s (1 / 2) (0 : Space d) u t).toReal)
    let Ac : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^
      ((d : ℝ) + 2 * s)
    let D : ℝ :=
      (∫ t in -sigma ^ (2 * s)..0,
        |deriv chi t| * positivePartPotential (hlevel t)) +
      Ac * (∫ t in -sigma ^ (2 * s)..0, chi t * mass t) +
      Bc * (∫ t in -sigma ^ (2 * s)..0, chi t * far t)
    have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
    have ha : -sigma ^ (2 * s) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hsigma0 _)
    have hmassUnitBound := intermediateTailRec_mass_budget u ha htimeSigma Subset.rfl
      hA0 hAENN hvUnitSq
    have hmassSigmaBound := intermediateTailRec_mass_budget u ha htimeSigma hBsig
      hA0 hAENN hvSigmaSq
    obtain ⟨hpotentialTerm, hnearTerm'⟩ := intermediateTailRec_near_and_time hd
      hs0 hs1 hhalf hrs hsigma hCtime hCnear hLambda0 hA0 u etaCut hetaRange
      zetaCut hzetaSmooth hzetaRange hzetaDeriv hlevel hlevelCont hpositiveTrace hlocal
      hmassInt hmassUnitInt hmassUnitBound hmassSigmaBound
    have hfarCauchy := intermediateTailRec_far_integral u zetaCut hzetaSmooth hzetaRange
      htimeSigma hBsig hhuSigma hNσ htailInt hrawPositive
    have hFarTerm := intermediateTailRec_far_coefficient (d := d) hs0 hs1 hhalf hrs
      hsigma.le hLambda0 hT0 Nσ (fun t => chi t * far t) hfarCauchy
    have hDupper : D ≤
        (Ctime + Cnear * Lambda) * (sigma - rho) ^ (-kappa) * A +
          Cfar * (sigma - rho) ^ (-Nexp) * Nσ.toReal * T := by
      dsimp [D, chi, mass, far]
      calc
        _ ≤ Ctime * (sigma - rho) ^ (-kappa) * A +
            (Cnear * Lambda) * (sigma - rho) ^ (-kappa) * A +
            Cfar * (sigma - rho) ^ (-Nexp) * Nσ.toReal * T :=
          add_le_add (add_le_add hpotentialTerm hnearTerm') hFarTerm
        _ = _ := by ring
    exact intermediateTailRec_scalar_step (sub_pos.mpr hrs) heta hCtime hCnear hLambda0
      hA0 hDnonneg hrawNormSq hDupper

end MathLeanDirichletHeatKernelBounds.Internal.Interior
