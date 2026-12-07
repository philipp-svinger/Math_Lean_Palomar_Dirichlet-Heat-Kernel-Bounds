/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ContinuousData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedMollificationEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RegularizedPositiveOrder

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification

/-! Actual physical ordered averages inherit the fixed-radius positive balance
inequality from their continuous interior trace and the physical tensor
inequality on nonnegative interior tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval RealInnerProductSpace InnerProductSpace Topology

private theorem timeMollifyRadius_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n, N ≤ n → timeMollifyRadius n < δ := by
  have hrad : Tendsto timeMollifyRadius atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact Filter.eventually_atTop.1 (hrad.eventually (eventually_lt_nhds hδ))

private theorem timeMollifyRadius_neighborhood_subset_Ioo
    {a r t b : ℝ}
    {n : ℕ} (hn : timeMollifyRadius n < min (r - a) (b - t)) :
    ∀ τ ∈ Icc r t, ∀ z : ℝ, ‖z‖ ≤ timeMollifyRadius n → τ - z ∈ Ioo a b := by
  intro τ hτ z hz
  have hleftRadius : timeMollifyRadius n < r - a :=
    (lt_min_iff.mp hn).1
  have hrightRadius : timeMollifyRadius n < b - t :=
    (lt_min_iff.mp hn).2
  have hzabs : |z| ≤ timeMollifyRadius n := by
    simpa only [Real.norm_eq_abs] using hz
  rcases abs_le.mp hzabs with ⟨hzleft, hzright⟩
  constructor <;> linarith [hτ.1, hτ.2]

/-- The physical ordered positive-part averages inherit the integrated
regularized positive-part inequality on every strict interior closed interval
from the physical weak inequality on the actual nonnegative interior cone. The
inequality holds for all sufficiently small radii in the actual averaging
sequence. -/
theorem orderedTimeMollify_positivePart_parabolicEnergy_balance_le
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (hweak : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) ≤
          F (EnergyIntersection.smoothTensor (parabolicEnergyInclusion d s D)
            (Ioo a b) η hη.continuous hc v)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ U : ℕ → ParabolicEnergy d s D (Ioo a b),
    ∃ U₀ : ParabolicEnergy d s D (Ioo a b),
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ n, ParabolicEnergy.Represents (U n)
        (fun z => positivePart (orderedTimeMollify (Ioo a b)
          (timeMollifyRadius n) (timeMollifyRadius_pos n) u z.1 z.2))) ∧
      ParabolicEnergy.Represents U₀ (fun z => positivePart (u z)) ∧
      (∀ n, ‖U n‖ ≤ M) ∧ ‖U₀‖ ≤ M ∧
      (∀ n, ∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D ((U n).val.1 τ) =
          positivePartTraceAverage a b D h n τ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (U₀.val.1 τ) = positivePartL2 (h τ)) ∧
      (∀ n τ,
        (positivePartTraceAverage a b D h n τ : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => positivePart (orderedTimeMollify (Ioo a b)
            (timeMollifyRadius n) (timeMollifyRadius_pos n) u τ x))) ∧
      (∀ n τ, ‖positivePartTraceAverage a b D h n τ‖ ≤ M) ∧
      Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1) ∧
      (∀ r t, a < r → r ≤ t → t < b →
        ∃ N, ∀ n, N ≤ n →
          positivePartPotential
              (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
                ((Ioo a b).indicator h) t) -
            positivePartPotential
              (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
                ((Ioo a b).indicator h) r) ≤
            F (energyTimeMollifyCLM (parabolicEnergyInclusion d s D)
              (Ioo a b) measurableSet_Ioo (timeMollifyRadius n)
              (timeMollifyRadius_pos n)
              (EnergyIntersection.timeIndicator (U n) (Ioo r t) measurableSet_Ioo))) := by
  classical
  -- Extract the physical family in the canonical instance context, before
  -- introducing the trace-transfer locals. Typed choices keep existential
  -- elimination from building a motive over the full balance conclusion.
  have hphysical :=
    orderedTimeMollify_positivePart_parabolicEnergy (d := d) s a b hab D
      hD.measurableSet u hu hL2 hEnergy hTail hExterior h hcont htrace
  let U : ℕ → ParabolicEnergy d s D (Ioo a b) := Classical.choose hphysical
  have hAfterU := Classical.choose_spec hphysical
  let U₀ : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterU
  have hAfterU₀ := Classical.choose_spec hAfterU
  let M : ℝ := Classical.choose hAfterU₀
  have hFacts := Classical.choose_spec hAfterU₀
  have hM : 0 ≤ M := hFacts.1
  have hRepU : ∀ n, ParabolicEnergy.Represents (U n)
      (fun z => positivePart (orderedTimeMollify (Ioo a b)
        (timeMollifyRadius n) (timeMollifyRadius_pos n) u z.1 z.2)) :=
    hFacts.2.1
  have hRepU₀ : ParabolicEnergy.Represents U₀
      (fun z => positivePart (u z)) := hFacts.2.2.1
  have hUnorm : ∀ n, ‖U n‖ ≤ M := hFacts.2.2.2.1
  have hU₀norm : ‖U₀‖ ≤ M := hFacts.2.2.2.2.1
  have hUdomain : ∀ n, ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D ((U n).val.1 τ) =
        positivePartTraceAverage a b D h n τ := hFacts.2.2.2.2.2.1
  have hU₀domain : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (U₀.val.1 τ) = positivePartL2 (h τ) :=
    hFacts.2.2.2.2.2.2.1
  have hTraceRep : ∀ n τ,
      (positivePartTraceAverage a b D h n τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => positivePart (orderedTimeMollify (Ioo a b)
          (timeMollifyRadius n) (timeMollifyRadius_pos n) u τ x)) :=
    hFacts.2.2.2.2.2.2.2.1
  have hTraceBound : ∀ n τ, ‖positivePartTraceAverage a b D h n τ‖ ≤ M :=
    hFacts.2.2.2.2.2.2.2.2.1
  have hconv : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1) :=
    hFacts.2.2.2.2.2.2.2.2.2
  -- Keep the typed witnesses local: clearing their values would abstract the
  -- entire dependent result and duplicate its expensive instance comparisons.
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let hmem : MemLp h 2 μ := continuousOn_Icc_memLp_Ioo hcont 2
  let U_H : Lp (Lp ℝ 2 ν) 2 μ := hmem.toLp h
  have hU_H : (U_H : ℝ → Lp ℝ 2 ν) =ᵐ[μ] h := hmem.coeFn_toLp
  have hU_H_indicator : I.indicator (U_H : ℝ → Lp ℝ 2 ν) =ᵐ[volume]
      I.indicator h := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hU_H] with τ hτ
    by_cases hτI : τ ∈ I
    · simp only [indicator_of_mem hτI, hτ hτI]
    · simp only [indicator_of_notMem hτI]
  have hweakH : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂ν,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (U_H τ) v) ≤
          F (EnergyIntersection.smoothTensor (parabolicEnergyInclusion d s D)
            I η hη.continuous hc v) := by
    intro η hη hc hsupp hηnonneg v hv
    have hintegrand :
        (fun τ : ℝ => deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (U_H τ) v) =ᵐ[μ]
        (fun τ : ℝ => deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) := by
      filter_upwards [hU_H] with τ hτ
      exact congrArg (fun w : Lp ℝ 2 ν => deriv η τ *
        (energyTriple hd s hs0 hs1 D hD).pivot w v) hτ
    exact (congrArg Neg.neg (integral_congr_ae hintegrand)).trans_le
      (hweak η hη hc hsupp hηnonneg v hv)
  refine ⟨U, U₀, M, hM, hRepU, hRepU₀, hUnorm, hU₀norm, hUdomain,
    hU₀domain, hTraceRep, hTraceBound, hconv, ?_⟩
  intro r t har hrt htb
  have hmargin : 0 < min (r - a) (b - t) :=
    lt_min (sub_pos.mpr har) (sub_pos.mpr htb)
  have hthreshold := timeMollifyRadius_eventually_lt hmargin
  let N : ℕ := Classical.choose hthreshold
  have hN : ∀ n, N ≤ n → timeMollifyRadius n < min (r - a) (b - t) :=
    Classical.choose_spec hthreshold
  refine ⟨N, fun n hn => ?_⟩
  let ε : ℝ := timeMollifyRadius n
  let hε : 0 < ε := timeMollifyRadius_pos n
  have hIcc : Icc r t ⊆ I := by
    intro τ hτ
    exact ⟨lt_of_lt_of_le har hτ.1, lt_of_le_of_lt hτ.2 htb⟩
  have hradius : ∀ τ ∈ Icc r t, ∀ z : ℝ, ‖z‖ ≤ ε → τ - z ∈ I := by
    intro τ hτ z hz
    have hz' : ‖z‖ ≤ timeMollifyRadius n := by
      simpa only [ε] using hz
    exact timeMollifyRadius_neighborhood_subset_Ioo
      (hN n hn) τ hτ z hz'
  have havgEq (τ : ℝ) :
      timeMollify ε hε ((Ioo a b).indicator (U_H : ℝ → Lp ℝ 2 ν)) τ =
        timeMollify ε hε ((Ioo a b).indicator h) τ := by
    exact congrFun (timeMollify_congr_ae ε hε hU_H_indicator) τ
  have hP : ∀ᵐ τ ∂volume.restrict I,
      (energyTriple hd s hs0 hs1 D hD).inclusion ((U n).val.1 τ) =
        positivePartL2
          (timeMollify ε hε
            ((Ioo a b).indicator (U_H : ℝ → Lp ℝ 2 ν)) τ) := by
    exact (hUdomain n).mono fun τ hτ =>
      (energyTriple_inclusion_apply hd s hs0 hs1 D hD ((U n).val.1 τ)).trans
        (hτ.trans (congrArg positivePartL2 (havgEq τ).symm))
  have hbal := regularizedPositivePart_timeMollify_balance_le ν
    (energyTriple hd s hs0 hs1 D hD)
    (parabolicEnergyInclusion d s D) I measurableSet_Ioo U_H F hweakH
    ε hε (U n) hP r t hrt hIcc hradius
  have hpotential (τ : ℝ) :
      positivePartPotential
          (timeMollify ε hε ((Ioo a b).indicator
            (U_H : ℝ → Lp ℝ 2 ν)) τ) =
        positivePartPotential
          (timeMollify ε hε ((Ioo a b).indicator h) τ) :=
    congrArg positivePartPotential (havgEq τ)
  change positivePartPotential
      (timeMollify ε hε (I.indicator h) t) -
      positivePartPotential (timeMollify ε hε (I.indicator h) r) ≤
    F (energyTimeMollifyCLM (parabolicEnergyInclusion d s D) I measurableSet_Ioo
      ε hε (EnergyIntersection.timeIndicator (U n) (Ioo r t) measurableSet_Ioo))
  calc
    _ = positivePartPotential
          (timeMollify ε hε (I.indicator (U_H : ℝ → Lp ℝ 2 ν)) t) -
        positivePartPotential
          (timeMollify ε hε (I.indicator (U_H : ℝ → Lp ℝ 2 ν)) r) := by
      rw [← hpotential t, ← hpotential r]
    _ ≤ F (energyTimeMollifyCLM (parabolicEnergyInclusion d s D) I
        measurableSet_Ioo ε hε
        (EnergyIntersection.timeIndicator (U n) (Ioo r t) measurableSet_Ioo)) := hbal

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
