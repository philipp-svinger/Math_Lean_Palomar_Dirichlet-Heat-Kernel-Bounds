/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.ENNReal.Real
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ExteriorTailForcingBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separated far-field relative-energy increment in convex gluing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ}

private theorem separated_increment_tail_bounds {s Cforce : ℝ}
    {D T : Set (Space d)} (K : Kernel d) (t : ℝ) (u : Space d → ℝ)
    (Tbudget : ℝ≥0∞) (hu : AEMeasurable u volume)
    (htail : weightedTailNorm s u ≤ Tbudget) (hbudget : Tbudget < ⊤)
    (hCforce : 0 < Cforce) (hOneTail : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ⊤)
    (hforce : ∀ v : Space d → ℝ, AEMeasurable v (volume.restrict Tᶜ) →
      weightedTailNorm s v < ⊤ →
      ∀ x ∈ D, |2 * ∫ y in Tᶜ, v y * (K t x y).toReal| ≤ Cforce * (weightedTailNorm s v).toReal) :
    let M := max 1 (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal
    let C := Cforce * M
    let Fabs := fun x => 2 * ∫ y in Tᶜ, |u y| * (K t x y).toReal
    (∀ x ∈ D, (∫ y in Tᶜ, (K t x y).toReal) ≤ C) ∧
    (∀ x ∈ D, Fabs x ≤ C * Tbudget.toReal) := by
  intro M C Fabs
  let ν := (volume : Measure (Space d)).restrict Tᶜ
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hCforce_le : Cforce ≤ C := by
    dsimp [C]
    calc
      Cforce = Cforce * 1 := by ring
      _ ≤ Cforce * M := mul_le_mul_of_nonneg_left hM_ge_one hCforce.le
  have huTailFinite : weightedTailNorm s u < ⊤ := lt_of_le_of_lt htail hbudget
  have huTailAbsEq :
      weightedTailNorm s (fun y : Space d => |u y|) = weightedTailNorm s u := by
    unfold weightedTailNorm
    apply lintegral_congr
    intro y
    simp only [abs_abs]
  have huTailAbsFinite : weightedTailNorm s (fun y : Space d => |u y|) < ⊤ := by
    rw [huTailAbsEq]
    exact huTailFinite
  have huExterior : AEMeasurable u ν := by
    exact hu.mono_measure Measure.restrict_le_self
  have huAbsExterior : AEMeasurable (fun y : Space d => |u y|) ν :=
    continuous_abs.measurable.comp_aemeasurable huExterior
  let one : Space d → ℝ := fun _ => 1
  have honeExterior : AEMeasurable one ν := measurable_const.aemeasurable
  let Fone : Space d → ℝ := fun x =>
    2 * ∫ y in Tᶜ, (K t x y).toReal
  have honeForce := hforce one honeExterior hOneTail
  have habsForce := hforce (fun y => |u y|) huAbsExterior huTailAbsFinite
  have hFoneAbsBound : ∀ x ∈ D,
      |Fone x| ≤ Cforce *
        (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal := by
    intro x hx
    simpa only [Fone, one, one_mul] using honeForce x hx
  have hFabsAbsBound : ∀ x ∈ D,
      |Fabs x| ≤ Cforce *
        (weightedTailNorm s (fun y : Space d => |u y|)).toReal := by
    intro x hx
    simpa only [Fabs] using habsForce x hx
  have hFabsNonneg (x : Space d) : 0 ≤ Fabs x := by
    dsimp [Fabs]
    exact mul_nonneg (by norm_num)
      (integral_nonneg (fun y =>
        mul_nonneg (abs_nonneg (u y)) (kernel_toReal_nonneg t x y)))
  have hTailAbsLe :
      weightedTailNorm s (fun y : Space d => |u y|) ≤ Tbudget := by
    rw [huTailAbsEq]
    exact htail
  have hTailAbsRealLe :
      (weightedTailNorm s (fun y : Space d => |u y|)).toReal ≤ Tbudget.toReal :=
    ENNReal.toReal_mono hbudget.ne hTailAbsLe
  have hFabsBound : ∀ x ∈ D, Fabs x ≤ C * Tbudget.toReal := by
    intro x hx
    calc
      Fabs x ≤ |Fabs x| := le_abs_self _
      _ ≤ Cforce *
          (weightedTailNorm s (fun y : Space d => |u y|)).toReal := hFabsAbsBound x hx
      _ ≤ Cforce * Tbudget.toReal :=
        mul_le_mul_of_nonneg_left hTailAbsRealLe hCforce.le
      _ ≤ C * Tbudget.toReal :=
        mul_le_mul_of_nonneg_right hCforce_le ENNReal.toReal_nonneg
  have hFoneMass : ∀ x ∈ D,
      (∫ y in Tᶜ, (K t x y).toReal) ≤ C := by
    intro x hx
    have htwo :
        2 * (∫ y in Tᶜ, (K t x y).toReal) ≤
          Cforce * (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal := by
      exact (le_abs_self (Fone x)).trans (hFoneAbsBound x hx)
    have hratio :
        (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal / 2 ≤ M := by
      dsimp [M]
      by_cases hle :
          (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal ≤ 1
      · rw [max_eq_left hle]
        have hnonneg : 0 ≤
            (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal :=
          ENNReal.toReal_nonneg
        linarith only [hnonneg, hle]
      · rw [max_eq_right (le_of_lt (lt_of_not_ge hle))]
        have hnonneg : 0 ≤
            (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal :=
          ENNReal.toReal_nonneg
        linarith only [hnonneg]
    have hscaled :
        Cforce *
            (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal / 2 ≤ C := by
      dsimp [C]
      calc
        Cforce *
            (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal / 2 =
          Cforce * ((weightedTailNorm s
            (fun _ : Space d => (1 : ℝ))).toReal / 2) := by ring
        _ ≤ Cforce * M := by
            exact mul_le_mul_of_nonneg_left hratio hCforce.le
    linarith
  exact ⟨hFoneMass, hFabsBound⟩

private theorem separated_increment_coefficients
    {D : Set (Space d)} (hD : Bornology.IsBounded D) (u q : Space d → ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hu : AEMeasurable u volume) :
    let μ := (volume : Measure (Space d)).restrict D
    let qAbs := fun x => |q x|
    let uAbs := fun x => |u x|
    let localCoeff := fun x => qAbs x * (2 * uAbs x + qAbs x)
    let localBound := ε * (2 * B + ε)
    AEMeasurable q μ → (∀ᵐ x ∂μ, |u x| ≤ B) → (∀ᵐ x ∂μ, |q x| ≤ ε) →
    AEMeasurable localCoeff μ ∧
      Integrable localCoeff μ ∧ Integrable qAbs μ ∧ (∀ᵐ x ∂μ, localCoeff x ≤ localBound) := by
  intro μ qAbs uAbs localCoeff localBound hq huBound hqBound
  let uLocal : Space d → ℝ := u
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have huLocalMeas : AEMeasurable uLocal μ := by
    exact hu.mono_measure Measure.restrict_le_self
  have hqMeas : AEMeasurable q μ := hq
  have huAbsMeas : AEMeasurable uAbs μ := by
    exact continuous_abs.measurable.comp_aemeasurable huLocalMeas
  have hqAbsMeas : AEMeasurable qAbs μ := by
    exact continuous_abs.measurable.comp_aemeasurable hqMeas
  have htwoMeas : Measurable (fun _ : Space d => (2 : ℝ)) := measurable_const
  have hlocalCoeffMeas : AEMeasurable localCoeff μ := by
    change AEMeasurable (fun x => qAbs x * (2 * uAbs x + qAbs x)) μ
    exact hqAbsMeas.mul ((htwoMeas.aemeasurable.mul huAbsMeas).add hqAbsMeas)
  have hlocalBoundNonneg : 0 ≤ localBound := by
    dsimp [localBound]
    positivity
  have hlocalCoeffNonneg (x : Space d) : 0 ≤ localCoeff x := by
    dsimp [localCoeff, qAbs, uAbs]
    positivity
  have hlocalCoeffBound : ∀ᵐ x ∂μ, localCoeff x ≤ localBound := by
    filter_upwards [huBound, hqBound] with x huBoundx hqBoundx
    have huSum : 2 * |u x| + |q x| ≤ 2 * B + ε := by
      linarith
    calc
      localCoeff x ≤ ε * (2 * |u x| + |q x|) := by
        dsimp [localCoeff, qAbs, uAbs]
        exact mul_le_mul_of_nonneg_right hqBoundx (by positivity)
      _ ≤ localBound := by
        dsimp [localBound]
        exact mul_le_mul_of_nonneg_left huSum hε
  have hlocalCoeffNormBound : ∀ᵐ x ∂μ, ‖localCoeff x‖ ≤ localBound := by
    filter_upwards [hlocalCoeffBound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hlocalCoeffNonneg x)]
    exact hx
  have hlocalCoeffInt : Integrable localCoeff μ := by
    apply Integrable.mono (integrable_const localBound)
      hlocalCoeffMeas.aestronglyMeasurable
    filter_upwards [hlocalCoeffNormBound] with x hx
    calc
      ‖localCoeff x‖ ≤ localBound := hx
      _ = ‖localBound‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hlocalBoundNonneg]
  have hqAbsNonneg (x : Space d) : 0 ≤ qAbs x := abs_nonneg _
  have hqAbsBound : ∀ᵐ x ∂μ, qAbs x ≤ ε := by
    simpa only [qAbs] using hqBound
  have hqAbsNormBound : ∀ᵐ x ∂μ, ‖qAbs x‖ ≤ ε := by
    filter_upwards [hqAbsBound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hqAbsNonneg x)]
    exact hx
  have hqAbsInt : Integrable qAbs μ := by
    apply Integrable.mono (integrable_const ε)
      hqAbsMeas.aestronglyMeasurable
    filter_upwards [hqAbsNormBound] with x hx
    calc
      ‖qAbs x‖ ≤ ε := hx
      _ = ‖ε‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hε]
  exact ⟨hlocalCoeffMeas, hlocalCoeffInt, hqAbsInt, hlocalCoeffBound⟩

private theorem separated_increment_integrable_majorants {s lower upper δ : ℝ}
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hδ : 0 < δ)
    {D T : Set (Space d)} (hDmeas : MeasurableSet D) (hTmeas : MeasurableSet T)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖) (K : Kernel d)
    (hK : IsEllipticKernel s lower upper K) (t : ℝ) (u q : Space d → ℝ) :
    let μ := (volume : Measure (Space d)).restrict D
    let ν := (volume : Measure (Space d)).restrict Tᶜ
    let P := D ×ˢ Tᶜ
    let qAbs := fun x => |q x|
    let uAbs := fun x => |u x|
    let localCoeff := fun x => qAbs x * (2 * uAbs x + qAbs x)
    let kernelReal := fun z : Space d × Space d => (K t z.1 z.2).toReal
    let localTerm := fun z => localCoeff z.1 * kernelReal z
    let exteriorTerm := fun z => 2 * qAbs z.1 * uAbs z.2 * kernelReal z
    let increment := fun z : Space d × Space d =>
      (((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) * kernelReal z)
    let exponent := (d : ℝ) + 2 * s
    let denominator := fun z : Space d × Space d => ‖z.1 - z.2‖ ^ exponent
    AEMeasurable u μ → AEMeasurable u ν → AEMeasurable q μ → AEMeasurable localCoeff μ →
    IntegrableOn (fun z => |localCoeff z.1| * (1 / denominator z)) P volume →
    IntegrableOn (fun z => |q z.1| * (|u z.2| / denominator z)) P volume →
    IntegrableOn localTerm P volume ∧ IntegrableOn exteriorTerm P volume ∧
      AEStronglyMeasurable increment (volume.restrict P) := by
  intro μ ν P qAbs uAbs localCoeff kernelReal localTerm exteriorTerm increment exponent denominator
    huLocalMeas huExterior hqMeas hlocalCoeffMeas hdenLocal hdenCross
  let pairVolume : Measure (Space d × Space d) := volume
  have hPmeas : MeasurableSet P := hDmeas.prod hTmeas.compl
  have hpair : pairVolume.restrict P = μ.prod ν := space_pair_restrict_eq_prod D Tᶜ
  have hupper0 : 0 ≤ upper := hlower.le.trans hupper
  have hlocalCoeffNonneg (x : Space d) : 0 ≤ localCoeff x := by
    dsimp [localCoeff, qAbs, uAbs]
    positivity
  have hqAbsNonneg (x : Space d) : 0 ≤ qAbs x := abs_nonneg _
  have hqAbsMeas : AEMeasurable qAbs μ :=
    continuous_abs.measurable.comp_aemeasurable hqMeas
  have huAbsExterior : AEMeasurable uAbs ν :=
    continuous_abs.measurable.comp_aemeasurable huExterior
  have hkernelMeas : Measurable kernelReal := by
    exact kernel_toReal_measurable_fixedTime hK t
  have hkernelNonneg (z : Space d × Space d) : 0 ≤ kernelReal z := by
    exact kernel_toReal_nonneg t z.1 z.2
  have hkernelUpper (x y : Space d) (hx : x ∈ D) (hy : y ∈ Tᶜ) :
      kernelReal (x, y) ≤ upper / ‖x - y‖ ^ exponent := by
    have hxy : x ≠ y := by
      intro heq
      have hdist := hsep x hx y hy
      have hz : δ ≤ 0 := by simpa [heq] using hdist
      exact (not_le_of_gt hδ) hz
    simpa only [kernelReal, exponent] using
      (kernel_toReal_bounds hK hlower hupper t hxy).2
  have hlocalTermMeasProd : AEMeasurable localTerm (μ.prod ν) := by
    change AEMeasurable
      (fun z : Space d × Space d => localCoeff z.1 * kernelReal z) (μ.prod ν)
    exact (hlocalCoeffMeas.comp_fst).mul hkernelMeas.aemeasurable
  have hexteriorTermMeasProd : AEMeasurable exteriorTerm (μ.prod ν) := by
    change AEMeasurable
      (fun z : Space d × Space d =>
        2 * qAbs z.1 * uAbs z.2 * kernelReal z) (μ.prod ν)
    exact (((aemeasurable_const.mul hqAbsMeas.comp_fst).mul
      huAbsExterior.comp_snd).mul hkernelMeas.aemeasurable)
  have hincrementMeasProd : AEMeasurable increment (μ.prod ν) := by
    have huFst : AEMeasurable (fun z : Space d × Space d => u z.1) (μ.prod ν) :=
      huLocalMeas.comp_fst
    have huSnd : AEMeasurable (fun z : Space d × Space d => u z.2) (μ.prod ν) :=
      huExterior.comp_snd
    have hqFst : AEMeasurable (fun z : Space d × Space d => q z.1) (μ.prod ν) :=
      hqMeas.comp_fst
    change AEMeasurable
      (fun z : Space d × Space d =>
        (((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) *
          kernelReal z)) (μ.prod ν)
    exact ((((huFst.add hqFst).sub huSnd).pow_const 2).sub
      ((huFst.sub huSnd).pow_const 2)).mul hkernelMeas.aemeasurable
  have hlocalTermMeas : AEStronglyMeasurable localTerm
      (pairVolume.restrict P) := by
    rw [hpair]
    exact hlocalTermMeasProd.aestronglyMeasurable
  have hexteriorTermMeas : AEStronglyMeasurable exteriorTerm
      (pairVolume.restrict P) := by
    rw [hpair]
    exact hexteriorTermMeasProd.aestronglyMeasurable
  have hincrementMeas : AEStronglyMeasurable increment
      (pairVolume.restrict P) := by
    rw [hpair]
    exact hincrementMeasProd.aestronglyMeasurable
  have hlocalTermInt : IntegrableOn localTerm P volume := by
    change Integrable localTerm (pairVolume.restrict P)
    have hdom : Integrable
        (fun z : Space d × Space d =>
          upper * (|localCoeff z.1| * (1 / denominator z)))
        (pairVolume.restrict P) := by
      simpa only [IntegrableOn, pairVolume] using
        hdenLocal.const_mul upper
    apply Integrable.mono hdom hlocalTermMeas
    filter_upwards [ae_restrict_mem hPmeas] with z hz
    change z.1 ∈ D ∧ z.2 ∈ Tᶜ at hz
    rcases hz with ⟨hx, hy⟩
    have ha0 := hlocalCoeffNonneg z.1
    have hk0 := hkernelNonneg z
    have hden0 : 0 ≤ denominator z := Real.rpow_nonneg (norm_nonneg _) _
    have hrecip : 0 ≤ 1 / denominator z := div_nonneg (by norm_num) hden0
    have hlocal0 : 0 ≤ localTerm z := mul_nonneg ha0 hk0
    have hdom0 : 0 ≤ upper * (|localCoeff z.1| * (1 / denominator z)) :=
      mul_nonneg hupper0
        (mul_nonneg (abs_nonneg _) hrecip)
    calc
      ‖localTerm z‖ = localTerm z := by
        rw [Real.norm_eq_abs, abs_of_nonneg hlocal0]
      _ ≤ upper * (|localCoeff z.1| * (1 / denominator z)) := by
        calc
          localCoeff z.1 * kernelReal z ≤
              localCoeff z.1 * (upper / denominator z) :=
            mul_le_mul_of_nonneg_left (hkernelUpper z.1 z.2 hx hy) ha0
          _ = upper * (|localCoeff z.1| * (1 / denominator z)) := by
            rw [abs_of_nonneg ha0]
            ring
      _ = ‖upper * (|localCoeff z.1| * (1 / denominator z))‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hdom0]
  have hexteriorTermInt : IntegrableOn exteriorTerm P volume := by
    change Integrable exteriorTerm (pairVolume.restrict P)
    have hdom : Integrable
        (fun z : Space d × Space d =>
          (2 * upper) * (|q z.1| * (|u z.2| / denominator z)))
        (pairVolume.restrict P) := by
      simpa only [IntegrableOn, pairVolume] using hdenCross.const_mul (2 * upper)
    apply Integrable.mono hdom hexteriorTermMeas
    filter_upwards [ae_restrict_mem hPmeas] with z hz
    change z.1 ∈ D ∧ z.2 ∈ Tᶜ at hz
    rcases hz with ⟨hx, hy⟩
    have hq0 := hqAbsNonneg z.1
    have hu0 := abs_nonneg (u z.2)
    have hk0 := hkernelNonneg z
    have hden0 : 0 ≤ denominator z := Real.rpow_nonneg (norm_nonneg _) _
    have hrecip : 0 ≤ 1 / denominator z := div_nonneg (by norm_num) hden0
    have hterm0 : 0 ≤ exteriorTerm z := by
      dsimp [exteriorTerm]
      positivity
    have hdom0 : 0 ≤ (2 * upper) *
        (|q z.1| * (|u z.2| / denominator z)) := by
      positivity
    calc
      ‖exteriorTerm z‖ = exteriorTerm z := by
        rw [Real.norm_eq_abs, abs_of_nonneg hterm0]
      _ ≤ (2 * upper) *
          (|q z.1| * (|u z.2| / denominator z)) := by
        dsimp [exteriorTerm, qAbs, uAbs]
        calc
          2 * |q z.1| * |u z.2| * kernelReal z ≤
              (2 * |q z.1| * |u z.2|) *
                (upper / denominator z) :=
            mul_le_mul_of_nonneg_left (hkernelUpper z.1 z.2 hx hy) (by positivity)
          _ = (2 * upper) *
                (|q z.1| * (|u z.2| / denominator z)) := by ring
      _ = ‖(2 * upper) *
          (|q z.1| * (|u z.2| / denominator z))‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hdom0]
  exact ⟨hlocalTermInt, hexteriorTermInt, hincrementMeas⟩

private theorem separated_increment_majorant_budgets {C B ε : ℝ}
    {D T : Set (Space d)} (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hC : 0 < C) (hε : 0 ≤ ε) (K : Kernel d) (t : ℝ) (u q : Space d → ℝ)
    (Tbudget : ℝ≥0∞) :
    let μ := (volume : Measure (Space d)).restrict D
    let P := D ×ˢ Tᶜ
    let qAbs := fun x => |q x|
    let uAbs := fun x => |u x|
    let localCoeff := fun x => qAbs x * (2 * uAbs x + qAbs x)
    let kernelReal := fun z : Space d × Space d => (K t z.1 z.2).toReal
    let localTerm := fun z => localCoeff z.1 * kernelReal z
    let exteriorTerm := fun z => 2 * qAbs z.1 * uAbs z.2 * kernelReal z
    let localBound := ε * (2 * B + ε)
    let Fabs := fun x => 2 * ∫ y in Tᶜ, |u y| * (K t x y).toReal
    (∀ x ∈ D, (∫ y in Tᶜ, (K t x y).toReal) ≤ C) →
    (∀ x ∈ D, Fabs x ≤ C * Tbudget.toReal) →
    (∀ᵐ x ∂μ, localCoeff x ≤ localBound) → (∀ᵐ x ∂μ, qAbs x ≤ ε) →
    IntegrableOn localTerm P volume → IntegrableOn exteriorTerm P volume →
    (∫ z in P, localTerm z) ≤ C * localBound * (volume.real D) ∧
      (∫ z in P, exteriorTerm z) ≤ ε * C * Tbudget.toReal * (volume.real D) := by
  intro μ P qAbs uAbs localCoeff kernelReal localTerm exteriorTerm localBound Fabs
    hFoneMass hFabsBound hlocalCoeffBound hqAbsBound hlocalTermInt hexteriorTermInt
  let ν := (volume : Measure (Space d)).restrict Tᶜ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let pairVolume : Measure (Space d × Space d) := volume
  have hpair : pairVolume.restrict P = μ.prod ν := space_pair_restrict_eq_prod D Tᶜ
  have hlocalCoeffNonneg (x : Space d) : 0 ≤ localCoeff x := by
    dsimp [localCoeff, qAbs, uAbs]
    positivity
  have hFabsNonneg (x : Space d) : 0 ≤ Fabs x := by
    dsimp [Fabs]
    exact mul_nonneg (by norm_num)
      (integral_nonneg (fun y =>
        mul_nonneg (abs_nonneg (u y)) (kernel_toReal_nonneg t x y)))
  have hlocalProd : Integrable localTerm (μ.prod ν) := by
    have hI : Integrable localTerm (pairVolume.restrict P) := hlocalTermInt
    rw [hpair] at hI
    exact hI
  have hexteriorProd : Integrable exteriorTerm (μ.prod ν) := by
    have hI : Integrable exteriorTerm (pairVolume.restrict P) := hexteriorTermInt
    rw [hpair] at hI
    exact hI
  have hsetLocalEq : (∫ z in P, localTerm z) =
      ∫ z, localTerm z ∂(μ.prod ν) := by
    change (∫ z, localTerm z ∂(pairVolume.restrict P)) = _
    rw [hpair]
  have hsetExteriorEq : (∫ z in P, exteriorTerm z) =
      ∫ z, exteriorTerm z ∂(μ.prod ν) := by
    change (∫ z, exteriorTerm z ∂(pairVolume.restrict P)) = _
    rw [hpair]
  have hlocalOuter : Integrable
      (fun x => ∫ y, localTerm (x, y) ∂ν) μ := hlocalProd.integral_prod_left
  have hexteriorOuter : Integrable
      (fun x => ∫ y, exteriorTerm (x, y) ∂ν) μ :=
    hexteriorProd.integral_prod_left
  have hlocalOuterBound :
      (∫ x, (∫ y, localTerm (x, y) ∂ν) ∂μ) ≤
        ∫ x, (C * localBound) ∂μ := by
    apply integral_mono_ae hlocalOuter (integrable_const (C * localBound))
    filter_upwards [ae_restrict_mem hDmeas, hlocalCoeffBound] with x hxD hax
    change (∫ y in Tᶜ, localCoeff x * (K t x y).toReal) ≤ C * localBound
    calc
      (∫ y in Tᶜ, localCoeff x * (K t x y).toReal) =
          localCoeff x * (∫ y in Tᶜ, (K t x y).toReal) := by
        rw [integral_const_mul]
      _ ≤ localCoeff x * C :=
        mul_le_mul_of_nonneg_left (hFoneMass x hxD) (hlocalCoeffNonneg x)
      _ ≤ localBound * C := mul_le_mul_of_nonneg_right hax hC.le
      _ = C * localBound := by ring
  have hexteriorOuterBound :
      (∫ x, (∫ y, exteriorTerm (x, y) ∂ν) ∂μ) ≤
        ∫ x, (ε * C * Tbudget.toReal) ∂μ := by
    apply integral_mono_ae hexteriorOuter
      (integrable_const (ε * C * Tbudget.toReal))
    filter_upwards [ae_restrict_mem hDmeas, hqAbsBound] with x hxD hqx
    calc
      (∫ y, exteriorTerm (x, y) ∂ν) ≤ ε * C * Tbudget.toReal := by
        calc
          (∫ y, exteriorTerm (x, y) ∂ν) = qAbs x * Fabs x := by
            change (∫ y in Tᶜ,
              2 * qAbs x * |u y| * (K t x y).toReal) = _
            calc
              _ = ∫ y in Tᶜ, (2 * qAbs x) * (|u y| * (K t x y).toReal) := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun y => by ring
              _ = (2 * qAbs x) * (∫ y in Tᶜ, |u y| * (K t x y).toReal) :=
                integral_const_mul _ _
              _ = qAbs x * Fabs x := by
                dsimp only [Fabs]
                ring
          _ ≤ ε * Fabs x :=
            mul_le_mul_of_nonneg_right hqx (hFabsNonneg x)
          _ ≤ ε * (C * Tbudget.toReal) :=
            mul_le_mul_of_nonneg_left (hFabsBound x hxD) hε
          _ = ε * C * Tbudget.toReal := by ring
      _ = ε * C * Tbudget.toReal := rfl
  have hlocalIntegralBound :
      (∫ z in P, localTerm z) ≤ C * localBound * (volume.real D) := by
    calc
      (∫ z in P, localTerm z) =
          ∫ z, localTerm z ∂(μ.prod ν) := hsetLocalEq
      _ = ∫ x, ∫ y, localTerm (x, y) ∂ν ∂μ :=
        integral_prod localTerm hlocalProd
      _ ≤ ∫ x, (C * localBound) ∂μ := hlocalOuterBound
      _ = C * localBound * (volume.real D) := by
        simp only [integral_const, smul_eq_mul, Measure.real_def, μ,
          Measure.restrict_apply_univ]
        ring
  have hexteriorIntegralBound :
      (∫ z in P, exteriorTerm z) ≤ ε * C * Tbudget.toReal * (volume.real D) := by
    calc
      (∫ z in P, exteriorTerm z) =
          ∫ z, exteriorTerm z ∂(μ.prod ν) := hsetExteriorEq
      _ = ∫ x, ∫ y, exteriorTerm (x, y) ∂ν ∂μ :=
        integral_prod exteriorTerm hexteriorProd
      _ ≤ ∫ x, (ε * C * Tbudget.toReal) ∂μ := hexteriorOuterBound
      _ = ε * C * Tbudget.toReal * (volume.real D) := by
        simp only [integral_const, smul_eq_mul, Measure.real_def, μ,
          Measure.restrict_apply_univ]
        ring
  exact ⟨hlocalIntegralBound, hexteriorIntegralBound⟩

private theorem separated_increment_integral
    {C B ε : ℝ} {D T : Set (Space d)} (hDmeas : MeasurableSet D) (hTmeas : MeasurableSet T)
    (K : Kernel d) (t : ℝ) (u q : Space d → ℝ) (Tbudget : ℝ≥0∞) :
    let P := D ×ˢ Tᶜ
    let qAbs := fun x => |q x|
    let uAbs := fun x => |u x|
    let localCoeff := fun x => qAbs x * (2 * uAbs x + qAbs x)
    let kernelReal := fun z : Space d × Space d => (K t z.1 z.2).toReal
    let localTerm := fun z => localCoeff z.1 * kernelReal z
    let exteriorTerm := fun z => 2 * qAbs z.1 * uAbs z.2 * kernelReal z
    let increment := fun z : Space d × Space d =>
      (((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) * kernelReal z)
    let localBound := ε * (2 * B + ε)
    IntegrableOn localTerm P volume → IntegrableOn exteriorTerm P volume →
    AEStronglyMeasurable increment (volume.restrict P) →
    (∫ z in P, localTerm z) ≤ C * localBound * (volume.real D) →
    (∫ z in P, exteriorTerm z) ≤ ε * C * Tbudget.toReal * (volume.real D) →
    IntegrableOn increment P volume ∧
      (∫ z in P, |increment z|) ≤ C * (volume.real D) * (localBound + ε * Tbudget.toReal) := by
  intro P qAbs uAbs localCoeff kernelReal localTerm exteriorTerm increment localBound
    hlocalTermInt hexteriorTermInt hincrementMeas hlocalIntegralBound hexteriorIntegralBound
  let pairVolume : Measure (Space d × Space d) := volume
  have hPmeas : MeasurableSet P := hDmeas.prod hTmeas.compl
  have hkernelNonneg (z : Space d × Space d) : 0 ≤ kernelReal z :=
    kernel_toReal_nonneg t z.1 z.2
  have hlocalCoeffNonneg (x : Space d) : 0 ≤ localCoeff x := by
    dsimp [localCoeff, qAbs, uAbs]
    positivity
  have hlocalTermNonneg (z : Space d × Space d) : 0 ≤ localTerm z := by
    exact mul_nonneg (hlocalCoeffNonneg z.1) (hkernelNonneg z)
  have hexteriorTermNonneg (z : Space d × Space d) : 0 ≤ exteriorTerm z := by
    dsimp [exteriorTerm]
    positivity
  have hmajor : IntegrableOn (fun z => localTerm z + exteriorTerm z)
      P volume := hlocalTermInt.add hexteriorTermInt
  have hincrementPoint (z : Space d × Space d) :
      |((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2)| ≤
        localCoeff z.1 + 2 * qAbs z.1 * uAbs z.2 := by
    have hid :
        (u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2 =
          q z.1 * (2 * (u z.1 - u z.2) + q z.1) := by
      ring
    have hlinear :
        |2 * (u z.1 - u z.2) + q z.1| ≤
          2 * |u z.1| + 2 * |u z.2| + |q z.1| := by
      calc
        _ ≤ |2 * (u z.1 - u z.2)| + |q z.1| := abs_add_le _ _
        _ = 2 * |u z.1 - u z.2| + |q z.1| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |u z.1| + 2 * |u z.2| + |q z.1| := by
          have hsub : |u z.1 - u z.2| ≤ |u z.1| + |u z.2| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le (u z.1) (u z.2)
          calc
            2 * |u z.1 - u z.2| + |q z.1| ≤
                2 * (|u z.1| + |u z.2|) + |q z.1| :=
              add_le_add
                (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
            _ = _ := by ring
    calc
      _ = |q z.1 * (2 * (u z.1 - u z.2) + q z.1)| := by rw [hid]
      _ = |q z.1| * |2 * (u z.1 - u z.2) + q z.1| := abs_mul _ _
      _ ≤ |q z.1| *
          (2 * |u z.1| + 2 * |u z.2| + |q z.1|) :=
        mul_le_mul_of_nonneg_left hlinear (abs_nonneg _)
      _ = localCoeff z.1 + 2 * qAbs z.1 * uAbs z.2 := by
        dsimp [localCoeff, qAbs, uAbs]
        ring
  have hincrementNormPoint (z : Space d × Space d) :
      ‖increment z‖ ≤ ‖localTerm z + exteriorTerm z‖ := by
    have hk0 := hkernelNonneg z
    calc
      ‖increment z‖ =
          |((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2)| *
            kernelReal z := by
        change
          |((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) * kernelReal z| = _
        rw [abs_mul, abs_of_nonneg hk0]
      _ ≤ (localCoeff z.1 + 2 * qAbs z.1 * uAbs z.2) * kernelReal z :=
        mul_le_mul_of_nonneg_right (hincrementPoint z) hk0
      _ = localTerm z + exteriorTerm z := by
        dsimp [localTerm, exteriorTerm]
        ring
      _ = ‖localTerm z + exteriorTerm z‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (add_nonneg (hlocalTermNonneg z) (hexteriorTermNonneg z))]
  have hincrementInt : IntegrableOn increment P volume := by
    change Integrable increment (pairVolume.restrict P)
    have hmajorInt : Integrable (fun z => localTerm z + exteriorTerm z)
        (pairVolume.restrict P) := by
      simpa only [IntegrableOn, pairVolume] using hmajor
    apply Integrable.mono hmajorInt hincrementMeas
    filter_upwards [ae_restrict_mem hPmeas] with z hz
    exact hincrementNormPoint z
  have hincrementAbsIntegrable : IntegrableOn (fun z => |increment z|) P volume :=
    hincrementInt.abs
  have hincrementAbsBound :
      (∫ z in P, |increment z|) ≤
        C * (volume.real D) * (localBound + ε * Tbudget.toReal) := by
    have hmono : (∫ z in P, |increment z|) ≤
        ∫ z in P, (localTerm z + exteriorTerm z) := by
      change (∫ z, |increment z| ∂(pairVolume.restrict P)) ≤
        (∫ z, localTerm z + exteriorTerm z ∂(pairVolume.restrict P))
      apply integral_mono_ae hincrementAbsIntegrable hmajor
      filter_upwards [ae_restrict_mem hPmeas] with z hz
      calc
        |increment z| = ‖increment z‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖localTerm z + exteriorTerm z‖ := hincrementNormPoint z
        _ = localTerm z + exteriorTerm z := by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (add_nonneg (hlocalTermNonneg z) (hexteriorTermNonneg z))]
    calc
      _ ≤ (∫ z in P, localTerm z) + (∫ z in P, exteriorTerm z) := by
        rw [integral_add hlocalTermInt hexteriorTermInt] at hmono
        exact hmono
      _ ≤ C * localBound * (volume.real D) +
          ε * C * Tbudget.toReal * (volume.real D) :=
        add_le_add hlocalIntegralBound hexteriorIntegralBound
      _ = C * (volume.real D) * (localBound + ε * Tbudget.toReal) := by
        ring
  exact ⟨hincrementInt, hincrementAbsBound⟩

/-- A locally bounded perturbation has an integrable relative quadratic
increment on a positively separated exterior region. The estimate is for the
literal difference of squares, so no separate exterior quadratic energies are
required to be finite. -/
theorem separated_gluing_relative_increment_integrable_bound
    (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D T : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hTmeas : MeasurableSet T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (u q : Space d → ℝ) (B ε : ℝ) (Tbudget : ℝ≥0∞),
        AEMeasurable u (volume : Measure (Space d)) →
        weightedTailNorm s u ≤ Tbudget → Tbudget < ⊤ →
        AEMeasurable q ((volume : Measure (Space d)).restrict D) →
        0 ≤ B → 0 ≤ ε →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict D), |u x| ≤ B) →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict D), |q x| ≤ ε) →
        IntegrableOn
          (fun z : Space d × Space d =>
            (((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) *
              (K t z.1 z.2).toReal))
          (D ×ˢ Tᶜ) volume ∧
        (∫ z in D ×ˢ Tᶜ,
          |((u z.1 + q z.1 - u z.2) ^ 2 - (u z.1 - u z.2) ^ 2) *
            (K t z.1 z.2).toReal|) ≤
          C * (volume.real D) *
            (ε * (2 * B + ε) + ε * Tbudget.toReal) := by
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    separated_exterior_tail_forcing_bounds hd s lower upper hs0 hlower hupper
      D T hD hDmeas hTmeas δ hδ hsep
  have hsRange : 0 < s ∧ s < 1 := ⟨hs0, hs1⟩
  have hOneTail :
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ⊤ :=
    Variational.weightedTailNorm_one_lt_top hd hsRange.1
  let M : ℝ := max 1
    (weightedTailNorm s (fun _ : Space d => (1 : ℝ))).toReal
  let C : ℝ := Cforce * M
  have hupper0 : 0 ≤ upper := le_trans hlower.le hupper
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCforce (lt_of_lt_of_le (by norm_num) hM_ge_one)
  have hCforce_le : Cforce ≤ C := by
    dsimp [C]
    calc
      Cforce = Cforce * 1 := by ring
      _ ≤ Cforce * M := mul_le_mul_of_nonneg_left hM_ge_one hCforce.le
  refine ⟨C, hC, ?_⟩
  intro K hK t u q B ε Tbudget hu htail hbudget hq hB hε huBound hqBound
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Tᶜ
  let P : Set (Space d × Space d) := D ×ˢ Tᶜ
  let pairVolume : Measure (Space d × Space d) := volume
  have hPmeas : MeasurableSet P := hDmeas.prod hTmeas.compl
  have huTailFinite : weightedTailNorm s u < ⊤ := lt_of_le_of_lt htail hbudget
  have huExterior : AEMeasurable u ν := hu.mono_measure Measure.restrict_le_self
  obtain ⟨hFoneMass, hFabsBound⟩ := separated_increment_tail_bounds K t u Tbudget hu
    htail hbudget hCforce hOneTail (fun v hv ht => (hforce K hK t v hv ht).2.1)
  let qAbs : Space d → ℝ := fun x => |q x|
  let uAbs : Space d → ℝ := fun x => |u x|
  let localCoeff : Space d → ℝ := fun x => qAbs x * (2 * uAbs x + qAbs x)
  obtain ⟨hlocalCoeffMeas, hlocalCoeffInt, hqAbsInt, hlocalCoeffBound⟩ :=
    separated_increment_coefficients hD u q hB hε hu hq huBound hqBound
  let one : Space d → ℝ := fun _ => 1
  have honeExterior : AEMeasurable one ν := measurable_const.aemeasurable
  have hdenLocalRaw := separated_exterior_tail_product_integrable
    hd s hs0 D T hD hDmeas hTmeas δ hδ hsep one localCoeff
    honeExterior hOneTail hlocalCoeffInt
  have hdenCrossRaw := separated_exterior_tail_product_integrable
    hd s hs0 D T hD hDmeas hTmeas δ hδ hsep u qAbs
    huExterior huTailFinite hqAbsInt
  have huLocalMeas : AEMeasurable u μ := hu.mono_measure Measure.restrict_le_self
  obtain ⟨hlocalTermInt, hexteriorTermInt, hincrementMeas⟩ :=
    separated_increment_integrable_majorants hlower hupper hδ hDmeas hTmeas hsep
      K hK t u q huLocalMeas huExterior hq hlocalCoeffMeas
      (by simpa only [one, abs_one] using hdenLocalRaw)
      (by simpa only [qAbs, abs_abs] using hdenCrossRaw)
  obtain ⟨hlocalIntegralBound, hexteriorIntegralBound⟩ :=
    separated_increment_majorant_budgets hD hDmeas hC hε K t u q Tbudget
      hFoneMass hFabsBound hlocalCoeffBound hqBound hlocalTermInt hexteriorTermInt
  exact separated_increment_integral (B := B) hDmeas hTmeas K t u q Tbudget
    hlocalTermInt hexteriorTermInt hincrementMeas hlocalIntegralBound hexteriorIntegralBound

/-- Uniform local boundedness, a uniform finite weighted-tail budget, and a
vanishing local perturbation force the separated relative increments to vanish.
The conclusion includes absolute-integral convergence, hence also signed
integral convergence. -/
theorem separated_gluing_relative_increment_tendsto_zero
    (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D T : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hTmeas : MeasurableSet T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ → Kernel d), (∀ n, IsEllipticKernel s lower upper (K n)) →
      ∀ (t : ℝ) (u q : ℕ → Space d → ℝ) (B : ℝ)
        (ε : ℕ → ℝ) (Tbudget : ℝ≥0∞),
        (∀ n, AEMeasurable (u n) (volume : Measure (Space d)) ) →
        (∀ n, weightedTailNorm s (u n) ≤ Tbudget) → Tbudget < ⊤ →
        (∀ n, AEMeasurable (q n)
          ((volume : Measure (Space d)).restrict D)) →
        0 ≤ B → Tendsto ε atTop (𝓝 0) →
        (∀ n, 0 ≤ ε n) →
        (∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
          |u n x| ≤ B) →
        (∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
          |q n x| ≤ ε n) →
        (∀ n, IntegrableOn
          (fun z : Space d × Space d =>
            (((u n z.1 + q n z.1 - u n z.2) ^ 2 -
              (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal))
          (D ×ˢ Tᶜ) volume) ∧
        Tendsto (fun n => ∫ z in D ×ˢ Tᶜ,
          |((u n z.1 + q n z.1 - u n z.2) ^ 2 -
            (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal|)
          atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ z in D ×ˢ Tᶜ,
          ((u n z.1 + q n z.1 - u n z.2) ^ 2 -
            (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal)
          atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    separated_gluing_relative_increment_integrable_bound
      hd hs0 hs1 hlower hupper D T hD hDmeas hTmeas δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro K hK t u q B ε Tbudget hu htail hbudget hq hB hε hεnonneg huBound hqBound
  let absoluteIncrement : ℕ → ℝ := fun n =>
    ∫ z in D ×ˢ Tᶜ,
      |((u n z.1 + q n z.1 - u n z.2) ^ 2 -
        (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal|
  let signedIncrement : ℕ → ℝ := fun n =>
    ∫ z in D ×ˢ Tᶜ,
      ((u n z.1 + q n z.1 - u n z.2) ^ 2 -
        (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal
  have hterm (n : ℕ) := hbound (K n) (hK n) t (u n) (q n) B
    (ε n) Tbudget (hu n) (htail n) hbudget (hq n) hB (hεnonneg n)
    (huBound n) (hqBound n)
  have hfactor : Tendsto
      (fun n : ℕ => ε n * (2 * B + ε n) + ε n * Tbudget.toReal)
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => 2 * B + ε n)
        atTop (𝓝 (2 * B)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := 2 * B)).add hε
    have hquadratic := hε.mul hshift
    have hbudgetFactor : Tendsto (fun n : ℕ => ε n * Tbudget.toReal)
        atTop (𝓝 (0 * Tbudget.toReal)) :=
      hε.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => Tbudget.toReal) atTop (𝓝 Tbudget.toReal))
    simpa only [zero_mul, add_zero, zero_add] using hquadratic.add hbudgetFactor
  have hEnvelope : Tendsto
      (fun n : ℕ => C * (volume.real D) *
        (ε n * (2 * B + ε n) + ε n * Tbudget.toReal))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => C * (volume.real D))
        atTop (𝓝 (C * (volume.real D)))).mul hfactor
    simpa only [mul_zero] using h
  have habsoluteNonneg (n : ℕ) : 0 ≤ absoluteIncrement n := by
    dsimp [absoluteIncrement]
    exact integral_nonneg (fun z => abs_nonneg _)
  have habsoluteUpper (n : ℕ) : absoluteIncrement n ≤
      C * (volume.real D) *
        (ε n * (2 * B + ε n) + ε n * Tbudget.toReal) := by
    simpa only [absoluteIncrement] using (hterm n).2
  have habsoluteTendsto : Tendsto absoluteIncrement atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hEnvelope
    · intro n
      exact habsoluteNonneg n
    · intro n
      exact habsoluteUpper n
  have hincrementAbsControl (n : ℕ) : |signedIncrement n| ≤ absoluteIncrement n := by
    have hnorm := norm_integral_le_integral_norm
      (μ := (volume : Measure (Space d × Space d)).restrict (D ×ˢ Tᶜ))
      (fun z : Space d × Space d =>
        ((u n z.1 + q n z.1 - u n z.2) ^ 2 -
          (u n z.1 - u n z.2) ^ 2) * (K n t z.1 z.2).toReal)
    simpa only [signedIncrement, absoluteIncrement, Real.norm_eq_abs] using hnorm
  have hnegativeTendsto : Tendsto (fun n => -absoluteIncrement n)
      atTop (𝓝 0) := by
    simpa only [neg_zero] using habsoluteTendsto.neg
  have hsignedTendsto : Tendsto signedIncrement atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      hnegativeTendsto habsoluteTendsto
    · intro n
      calc
        -absoluteIncrement n ≤ -|signedIncrement n| :=
          neg_le_neg (hincrementAbsControl n)
        _ ≤ signedIncrement n := neg_abs_le _
    · intro n
      exact (le_abs_self (signedIncrement n)).trans (hincrementAbsControl n)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hterm n).1
  · simpa only [absoluteIncrement] using habsoluteTendsto
  · simpa only [signedIncrement] using hsignedTendsto

end MathLeanDirichletHeatKernelBounds.Internal

