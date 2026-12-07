/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift

/-! A full interaction-energy bound on a positive-volume active set supplies
the weighted tail, without a separate global `L²` hypothesis. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

theorem weightedTailNorm_lt_top_of_fractionalEnergy
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDvolume : 0 < (volume : Measure (Space d)) D)
    (u : Space d → ℝ)
    (hu : AEMeasurable u (volume : Measure (Space d)))
    (henergy : fractionalEnergy s D Set.univ u < ∞) :
    weightedTailNorm s u < ∞ := by
  let p : ℝ := (d : ℝ) + 2 * s
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  let v : Space d → ℝ := hu.mk u
  have henergyV : fractionalEnergy s D Set.univ v < ∞ := by
    rw [← fractionalEnergy_congr_ae s D Set.univ hu.ae_eq_mk]
    exact henergy
  let G : Space d × Space d → ℝ≥0∞ := fractionalEnergyIntegrand s v
  have hGmeas : Measurable G := by
    dsimp [G]
    exact measurable_fractionalEnergyIntegrand s hu.measurable_mk
  have hrectSet : D ×ˢ Set.univ ⊆ energyInteraction D Set.univ := by
    intro z hz
    rcases hz with ⟨hzD, _⟩
    refine ⟨⟨Set.mem_univ z.1, Set.mem_univ z.2⟩, ?_⟩
    rintro ⟨hzDcompl, _⟩
    exact hzDcompl hzD
  have hrectEnergy :
      (∫⁻ z in D ×ˢ Set.univ, G z
        ∂(volume : Measure (Space d × Space d))) ≤
        fractionalEnergy s D Set.univ v := by
    unfold fractionalEnergy
    exact lintegral_mono_set hrectSet
  have hGrect : AEMeasurable G
      ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Set.univ)) :=
    hGmeas.aemeasurable.restrict
  have hGprod : AEMeasurable G
      (((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict Set.univ)) := by
    rw [← space_pair_restrict_eq_prod D Set.univ]
    exact hGrect
  have hsectionIntegral :
      (∫⁻ x in D, ∫⁻ y, G (x, y) ∂(volume : Measure (Space d))
        ∂(volume : Measure (Space d))) =
      ∫⁻ z in D ×ˢ Set.univ, G z
        ∂(volume : Measure (Space d × Space d)) := by
    rw [space_pair_restrict_eq_prod D Set.univ]
    rw [MeasureTheory.lintegral_prod G hGprod]
    simp only [Measure.restrict_univ]
  have hsectionIntegralFinite :
      (∫⁻ x in D, ∫⁻ y, G (x, y) ∂(volume : Measure (Space d))
        ∂(volume : Measure (Space d))) < ∞ := by
    rw [hsectionIntegral]
    exact hrectEnergy.trans_lt henergyV
  have hsectionMeas : Measurable
      (fun x : Space d => ∫⁻ y, G (x, y) ∂(volume : Measure (Space d))) :=
    hGmeas.lintegral_prod_right'
  have hsectionFiniteAE : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      (∫⁻ y, G (x, y) ∂(volume : Measure (Space d))) < ∞ :=
    ae_lt_top' hsectionMeas.aemeasurable.restrict hsectionIntegralFinite.ne
  have hDrestrictNe : (volume : Measure (Space d)).restrict D ≠ 0 :=
    mt Measure.restrict_eq_zero.mp hDvolume.ne'
  let : NeZero ((volume : Measure (Space d)).restrict D) := ⟨hDrestrictNe⟩
  have hmemD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, x ∈ D :=
    ae_restrict_mem hD
  have hgood : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      x ∈ D ∧ (∫⁻ y, G (x, y) ∂(volume : Measure (Space d))) < ∞ :=
    hmemD.and hsectionFiniteAE
  obtain ⟨a, hsectionFinite⟩ := (hgood.mono fun _ hx => hx.2).exists
  let A : ℝ := (1 + ‖a‖) ^ p
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg (by positivity) p
  have hAfinite : ENNReal.ofReal A < ∞ := ENNReal.ofReal_lt_top
  have hone : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ∞ :=
    MathLeanDirichletHeatKernelBounds.Internal.Variational.weightedTailNorm_one_lt_top
      hd hs
  let K : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (1 / (1 + ‖y‖) ^ p)
  have hdenMeas : Measurable (fun y : Space d => (1 + ‖y‖) ^ p) := by
    fun_prop
  have hKmeas : Measurable K := by
    dsimp [K]
    exact ENNReal.measurable_ofReal.comp (measurable_const.div hdenMeas)
  have hKint : (∫⁻ y, K y ∂(volume : Measure (Space d))) =
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
    simp [K, weightedTailNorm, p]
  have hpoint : ∀ y : Space d,
      ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ p) ≤
        ENNReal.ofReal A * G (a, y) +
          ENNReal.ofReal (1 + |v a|) * K y := by
    intro y
    let w : ℝ := (1 + ‖y‖) ^ p
    let q : ℝ := (v a - v y) ^ 2
    have hw : 0 < w := by
      dsimp [w]
      exact Real.rpow_pos_of_pos (by positivity) p
    have hdistNonneg : 0 ≤ ‖a - y‖ := norm_nonneg _
    have htri : ‖a - y‖ ≤ (1 + ‖a‖) * (1 + ‖y‖) := by
      calc
        ‖a - y‖ ≤ ‖a‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ (1 + ‖a‖) * (1 + ‖y‖) := by
          nlinarith [norm_nonneg a, norm_nonneg y]
    have hgeom : ‖a - y‖ ^ p ≤ A * w := by
      calc
        ‖a - y‖ ^ p ≤ ((1 + ‖a‖) * (1 + ‖y‖)) ^ p :=
          Real.rpow_le_rpow hdistNonneg htri hp.le
        _ = (1 + ‖a‖) ^ p * (1 + ‖y‖) ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = A * w := rfl
    have hq : 0 ≤ q := sq_nonneg _
    have hratio : q / w ≤ A * (q / ‖a - y‖ ^ p) := by
      by_cases hdist : ‖a - y‖ = 0
      · have hay : a = y := sub_eq_zero.mp (norm_eq_zero.mp hdist)
        simp [hay, q]
      · have hdistPos : 0 < ‖a - y‖ ^ p :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne hdistNonneg (Ne.symm hdist)) p
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hw hdistPos).2
        calc
          q * ‖a - y‖ ^ p ≤ q * (A * w) :=
            mul_le_mul_of_nonneg_left hgeom hq
          _ = (A * q) * w := by ring
    have hqabs : |v a - v y| ≤ (v a - v y) ^ 2 + 1 := by
      have hqabs' : |v a - v y| ≤ |v a - v y| ^ 2 + 1 := by
        nlinarith [sq_nonneg (|v a - v y| - (1 / 2 : ℝ))]
      simpa only [sq_abs] using hqabs'
    have habs : |v y| ≤ q + (1 + |v a|) := by
      calc
        |v y| = |v a - (v a - v y)| := by congr 1; ring
        _ ≤ |v a| + |v a - v y| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (v a) (v a - v y)
        _ ≤ |v a| + ((v a - v y) ^ 2 + 1) := add_le_add le_rfl hqabs
        _ = q + (1 + |v a|) := by dsimp [q]; ring
    have hreal : |v y| / w ≤ A * (q / ‖a - y‖ ^ p) +
        (1 + |v a|) / w := by
      calc
        |v y| / w ≤ (q + (1 + |v a|)) / w :=
          div_le_div_of_nonneg_right habs hw.le
        _ = q / w + (1 + |v a|) / w := by rw [add_div]
        _ ≤ A * (q / ‖a - y‖ ^ p) + (1 + |v a|) / w :=
          add_le_add hratio le_rfl
    have henergyNonneg : 0 ≤ q / ‖a - y‖ ^ p :=
      div_nonneg hq (Real.rpow_nonneg hdistNonneg p)
    have htailFactorNonneg : 0 ≤ 1 + |v a| := by positivity
    have htailNonneg : 0 ≤ (1 + |v a|) / w :=
      div_nonneg htailFactorNonneg hw.le
    calc
      ENNReal.ofReal (|v y| / w) ≤
          ENNReal.ofReal (A * (q / ‖a - y‖ ^ p) + (1 + |v a|) / w) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal A * G (a, y) +
          ENNReal.ofReal (1 + |v a|) * K y := by
        rw [ENNReal.ofReal_add
              (mul_nonneg hA henergyNonneg) htailNonneg,
          ENNReal.ofReal_mul hA]
        rw [div_eq_mul_one_div (1 + |v a|) w, ENNReal.ofReal_mul htailFactorNonneg]
        simp [G, K, fractionalEnergyIntegrand, q, w, p]
  have hGsectionMeas : Measurable (fun y : Space d => G (a, y)) :=
    hGmeas.comp (measurable_const.prodMk measurable_id)
  have htermMeas : Measurable
      (fun y : Space d => ENNReal.ofReal A * G (a, y)) :=
    measurable_const.mul hGsectionMeas
  have htailBound : weightedTailNorm s v ≤
      ENNReal.ofReal A * (∫⁻ y, G (a, y) ∂(volume : Measure (Space d))) +
        ENNReal.ofReal (1 + |v a|) *
          weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
    unfold weightedTailNorm
    calc
      (∫⁻ y, ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ p)
        ∂(volume : Measure (Space d))) ≤
          ∫⁻ y, ENNReal.ofReal A * G (a, y) +
            ENNReal.ofReal (1 + |v a|) * K y
              ∂(volume : Measure (Space d)) := lintegral_mono hpoint
      _ = ENNReal.ofReal A *
            (∫⁻ y, G (a, y) ∂(volume : Measure (Space d))) +
          ENNReal.ofReal (1 + |v a|) *
            weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        rw [lintegral_add_left htermMeas,
          lintegral_const_mul (ENNReal.ofReal A) hGsectionMeas,
          lintegral_const_mul (ENNReal.ofReal (1 + |v a|)) hKmeas,
          hKint]
  have hsectionTop : ENNReal.ofReal A *
      (∫⁻ y, G (a, y) ∂(volume : Measure (Space d))) < ∞ :=
    ENNReal.mul_lt_top hAfinite hsectionFinite
  have htailFactorFinite : ENNReal.ofReal (1 + |v a|) < ∞ :=
    ENNReal.ofReal_lt_top
  have hconstantTop : ENNReal.ofReal (1 + |v a|) *
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ∞ :=
    ENNReal.mul_lt_top htailFactorFinite hone
  have htailV : weightedTailNorm s v < ∞ :=
    htailBound.trans_lt (ENNReal.add_lt_top.mpr ⟨hsectionTop, hconstantTop⟩)
  rw [weightedTailNorm_congr_ae s hu.ae_eq_mk]
  exact htailV

end MathLeanDirichletHeatKernelBounds.Internal
