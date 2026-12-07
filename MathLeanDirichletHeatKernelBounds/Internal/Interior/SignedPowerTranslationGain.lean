/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTranslation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedPowerDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A generic global Sobolev-to-difference consequence of the signed-power
scalar inequality and the quantitative Hˢ translation bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem signed_power_translation_map_continuous (p : ℝ)
    (hp : 1 ≤ p) :
    Continuous (fun y : ℝ => |y| ^ ((p - 1) / 2) * y) := by
  have hr : 0 ≤ (p - 1) / 2 := by linarith
  exact (continuous_abs.rpow_const (fun _ => Or.inr hr)).mul continuous_id

/-- Global Hˢ regularity of the signed power gives an actual finite
`L^(p+1)` translation difference, with the displacement and exponent fixed
only after the data-dependent constant has been chosen. The hypothesis is
generic Sobolev data; this theorem does not produce that data from a PDE. -/
theorem signed_power_translation_gain_exists {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Space d → ℝ),
      AEStronglyMeasurable w (volume : Measure (Space d)) →
      MemHs s (fun x => |w x| ^ ((p - 1) / 2) * w x) →
      ∀ h : Space d,
        MemLp (fun x => w (x + h) - w x) (ENNReal.ofReal (p + 1))
          (volume : Measure (Space d)) ∧
        (eLpNorm (fun x => w (x + h) - w x)
          (ENNReal.ofReal (p + 1)) (volume : Measure (Space d))) ^ (p + 1) ≤
          ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
            (fractionalEnergy s Set.univ Set.univ
              (fun x => |w x| ^ ((p - 1) / 2) * w x)).toReal) := by
  obtain ⟨C₂, hC₂, htranslation⟩ := translation_L2_bound hd hs0 hs1
  let q : ℝ := p + 1
  let A : ℝ := (2 : ℝ) ^ (p - 1)
  let C : ℝ := A * C₂
  have hq : 0 < q := by dsimp [q]; linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg (by norm_num) _
  have hC : 0 < C := by
    dsimp [C, A]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC₂
  refine ⟨C, hC, ?_⟩
  intro w hw hVInput h
  let V : Space d → ℝ := fun x => |w x| ^ ((p - 1) / 2) * w x
  have hVae : AEStronglyMeasurable V (volume : Measure (Space d)) := by
    have hcont : Continuous (fun y : ℝ => |y| ^ ((p - 1) / 2) * y) :=
      signed_power_translation_map_continuous p hp
    exact hcont.comp_aestronglyMeasurable hw
  have hVmem : MemLp V 2 (volume : Measure (Space d)) := by
    exact hVInput.1
  have hVHs : MemHs s V := ⟨hVmem, hVInput.2⟩
  let delta : Space d → ℝ := fun x => w (h + x) - w x
  have hshift : AEStronglyMeasurable (fun x : Space d => w (h + x))
      (volume : Measure (Space d)) :=
    hw.comp_measurePreserving (measurePreserving_vadd h
      (volume : Measure (Space d)))
  have hdelta : AEStronglyMeasurable delta (volume : Measure (Space d)) := by
    exact hshift.sub hw
  have hfactorPoint (x : Space d) :
      ENNReal.ofReal (|delta x| ^ q) ≤
        ENNReal.ofReal A * ENNReal.ofReal ((V (h + x) - V x) ^ 2) := by
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simpa only [delta, V, q, A] using
      signed_power_difference_gain p (w (h + x)) (w x) hp
  have hmoment :
      (∫⁻ x : Space d, ENNReal.ofReal (|delta x| ^ q)) ≤
        ENNReal.ofReal A *
          ∫⁻ x : Space d, ENNReal.ofReal ((V (h + x) - V x) ^ 2) := by
    calc
      _ ≤ ∫⁻ x : Space d,
          ENNReal.ofReal A * ENNReal.ofReal ((V (h + x) - V x) ^ 2) :=
            lintegral_mono hfactorPoint
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hshiftSq := translation_L2_lintegral_sq_concrete s V hVHs h
  have hmomentBound :
      (∫⁻ x : Space d, ENNReal.ofReal (|delta x| ^ q)) ≤
        ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ V).toReal) := by
    calc
      _ ≤ ENNReal.ofReal A *
          ∫⁻ x : Space d, ENNReal.ofReal ((V (h + x) - V x) ^ 2) := hmoment
      _ = ENNReal.ofReal A *
          ENNReal.ofReal
            (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s V hVHs)) -
              Hs.toL2 s (Hs.ofMemHs s V hVHs)‖ ^ 2) := by rw [hshiftSq]
      _ = ENNReal.ofReal
          (A * ‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s V hVHs)) -
            Hs.toL2 s (Hs.ofMemHs s V hVHs)‖ ^ 2) :=
          (ENNReal.ofReal_mul hA).symm
      _ ≤ ENNReal.ofReal
          (A * (C₂ * ‖h‖ ^ (2 * s) *
            (fractionalEnergy s Set.univ Set.univ V).toReal)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left (htranslation V hVHs h) hA
      _ = ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ V).toReal) := by
          congr 1
          dsimp [C]
          ring
  have hmomentTop :
      (∫⁻ x : Space d, ENNReal.ofReal (|delta x| ^ q)) < ∞ :=
    hmomentBound.trans_lt ENNReal.ofReal_lt_top
  have hqReal : (ENNReal.ofReal q).toReal = q :=
    ENNReal.toReal_ofReal hq.le
  have hqZero : ENNReal.ofReal q ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hq
  have hqTop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hdeltaNormTop :
      eLpNorm delta (ENNReal.ofReal q) (volume : Measure (Space d)) < ∞ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (p := ENNReal.ofReal q) (μ := (volume : Measure (Space d)))
      hqZero hqTop hdelta).2
    rw [hqReal]
    have hmomentEq :
        (∫⁻ x : Space d, ‖delta x‖ₑ ^ q) =
          ∫⁻ x : Space d, ENNReal.ofReal (|delta x| ^ q) := by
      apply lintegral_congr
      intro x
      simp only [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rw [hmomentEq]
    exact hmomentTop
  have hdeltaMem :
      MemLp delta (ENNReal.ofReal q) (volume : Measure (Space d)) := by
    exact (memLp_iff_eLpNorm_of_ne_zero hqZero).2 hdeltaNormTop
  let qNN : NNReal := ⟨q, hq.le⟩
  have hqNN : qNN ≠ 0 := by
    change (⟨q, hq.le⟩ : NNReal) ≠ 0
    simp [hq.ne']
  have hnormPower :
      (eLpNorm delta (ENNReal.ofReal q) (volume : Measure (Space d))) ^ q =
        ∫⁻ x : Space d, ENNReal.ofReal (|delta x| ^ q) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hq.le]
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := qNN) hqNN hdelta
    convert h using 1
    · rfl
    · apply lintegral_congr
      intro x
      simp only [Real.eNorm_eq_ofReal_abs,
        show (qNN : ℝ) = q from rfl,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  have hpowerBound :
      (eLpNorm delta (ENNReal.ofReal q) (volume : Measure (Space d))) ^ q ≤
        ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ V).toReal) := by
    rw [hnormPower]
    exact hmomentBound
  refine ⟨?_, ?_⟩
  · simpa only [delta, q, add_comm] using hdeltaMem
  · simpa only [delta, q, add_comm, V] using hpowerBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
