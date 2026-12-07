/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1WeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A stationary spatial-mass consequence of the actual unit L¹-past weak
Harnack estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem stationary_l1_eLpNorm_one_eq_integral
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf hn]
  apply lintegral_congr_ae
  filter_upwards [hn] with x hx
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]

private theorem stationary_l1_tailTimeNorm_eq
    {d : ℕ} (I : Set ℝ) (s R : ℝ)
    (hI : (volume : Measure ℝ).restrict I ≠ 0) (v : Space d → ℝ) :
    tailTimeNorm ∞ I s R 0 (fun z : SpaceTime d => v z.2) =
      tail s R 0 (fun z : SpaceTime d => v z.2) 0 := by
  unfold tailTimeNorm
  change eLpNorm
    (fun _ : ℝ => tail s R 0 (fun z : SpaceTime d => v z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hI]
  simp

/-- An actual nonnegative stationary interaction lift satisfying the
homogeneous elliptic equation has finite spatial mass on `B_(9/20)`, and its
mass is bounded almost everywhere on `B_(1/8)` by a constant depending only
on `d`, `s`, and the ellipticity bounds. The statement covers every `d > 0`
and `0 < s < 1`, including `d = 1` with `2 * s ≥ d`. -/
theorem elliptic_stationary_l1_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball (0 : Space d) (16 / 7))),
      (∀ p : HsZero d s (ball (0 : Space d) (16 / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      Integrable u (volume.restrict (ball (0 : Space d) (9 / 20))) ∧
      0 ≤ (∫ y in ball (0 : Space d) (9 / 20), u y) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (ball (0 : Space d) (1 / 8)),
        (∫ y in ball (0 : Space d) (9 / 20), u y) ≤ C * u x := by
  obtain ⟨Cweak, hCweak, hweakFactory⟩ :=
    publicWeak_unit_l1_weak_harnack_at_radii_exists
      hd hs0 hs1 hlambda hLambda
      (9 / 10) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(10 / 9 : ℝ) * Cweak, mul_pos (by norm_num) hCweak, ?_⟩
  intro K0 hK u hform hnonneg
  let Bbig : Set (Space d) := ball (0 : Space d) (16 / 7)
  let Bmass : Set (Space d) := ball (0 : Space d) (9 / 20)
  let Binner : Set (Space d) := ball (0 : Space d) (1 / 8)
  let Ipast : Set ℝ := Ioo (-19 / 20 : ℝ) (-1 / 20)
  let Ifuture : Set ℝ := Ioo (3 / 8 : ℝ) (5 / 8)
  let Qpast : Set (SpaceTime d) := Ipast ×ˢ Bmass
  let Qfuture : Set (SpaceTime d) := Ifuture ×ˢ Binner
  let P : Set (SpaceTime d) := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d))
  let μT : Measure ℝ := (volume : Measure ℝ).restrict Ipast
  let μX : Measure (Space d) := (volume : Measure (Space d)).restrict Bmass
  let f : SpaceTime d → ℝ := fun z => u z.2
  let mass : ℝ := ∫ y in ball (0 : Space d) (9 / 20), u y
  have hf0 : MemLp (0 : Space d → ℝ) 2
      (volume.restrict (ball (0 : Space d) (16 / 7))) := MemLp.zero
  have hstationary : IsWeakSolution s (fun _ => K0) (Ioo (-1 : ℝ) 1) Bbig f 0 := by
    dsimp only [f]
    apply stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1
      (by norm_num : (-1 : ℝ) < 1)
      Bbig isOpen_ball isBounded_ball K0 hK hlambda hLambda
      (0 : Space d → ℝ) hf0 u
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (energyTriple hd s hs0 hs1 Bbig isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      simp only [Variational.HilbertTriple.pivot_apply, hz, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hnonnegST : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict P,
      0 ≤ u z.2 := by
    dsimp only [P]
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1))
      (ν := (volume : Measure (Space d)))).ae hnonneg
  have hQpastSub : Qpast ⊆ P := by
    intro z hz
    rcases hz with ⟨ht, _hx⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact (by norm_num : (-1 : ℝ) < -19 / 20).trans ht.1
    · exact lt_trans ht.2 (by norm_num : (-1 / 20 : ℝ) < 1)
  have hnonnegPast : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qpast,
      0 ≤ u z.2 :=
    ae_restrict_of_ae_restrict_of_subset hQpastSub hnonnegST
  have hparentNonzero :
      (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    norm_num
  have htailEight :
      tail s (8 / 7) (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail
      (0 : Space d) (8 / 7) (by norm_num)
  have htailInput :
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 1) s (8 / 7) 0
        (fun z : SpaceTime d => u z.2) < ∞ := by
    rw [stationary_l1_tailTimeNorm_eq (Ioo (-1 : ℝ) 1) s (8 / 7)
      hparentNonzero u]
    exact htailEight
  have hweakData := hweakFactory (fun _ => K0) hK f hstationary
    (⊤ : ℝ≥0∞) (by simp) htailInput hnonnegST
  norm_num at hweakData
  rcases hweakData with ⟨hPastFinite, hFutureBound⟩
  have hPastMem : MemLp f 1 (volume.restrict Qpast) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)]
    simpa only [Qpast, Ipast, Bmass, neg_div] using hPastFinite
  have hPastInt : Integrable f (volume.restrict Qpast) :=
    memLp_one_iff_integrable.mp hPastMem
  have hFutureBoundExact : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
      eLpNorm f 1 (volume.restrict Qpast) ≤ ENNReal.ofReal (Cweak * f z) := by
    simpa only [Qfuture, Ifuture, Binner, Qpast, Ipast, Bmass, neg_div] using hFutureBound
  let : IsFiniteMeasure (volume.restrict Bmass) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hBmassSub : Bmass ⊆ Bbig :=
    ball_subset_ball (by norm_num : (9 / 20 : ℝ) ≤ 16 / 7)
  have huL2Mass : MemLp u 2 (volume.restrict Bmass) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono hBmassSub le_rfl)
  have huL1Mass : MemLp u 1 (volume.restrict Bmass) :=
    huL2Mass.mono_exponent (by norm_num)
  have huMassInt : Integrable u (volume.restrict Bmass) :=
    memLp_one_iff_integrable.mp huL1Mass
  have hnonnegMass : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bmass,
      0 ≤ u x := by
    apply ae_restrict_of_ae_restrict_of_subset (subset_univ Bmass)
    simpa only [Measure.restrict_univ] using hnonneg
  have hmassNonneg : 0 ≤ mass := by
    dsimp only [mass]
    exact setIntegral_nonneg_of_ae_restrict hnonnegMass
  have hProductMeasure : μT.prod μX =
      (volume : Measure (SpaceTime d)).restrict Qpast := by
    dsimp only [μT, μX, Qpast, Ipast, Bmass]
    exact (spacetime_restrict_eq_prod _ _).symm
  have hPastProdInt : Integrable (fun z : ℝ × Space d => u z.2) (μT.prod μX) := by
    rw [hProductMeasure]
    exact hPastInt
  have hMassEq :
      (∫ z, f z ∂(volume : Measure (SpaceTime d)).restrict Qpast) =
        (9 / 10 : ℝ) * mass := by
    rw [← hProductMeasure]
    calc
      _ = ∫ t, ∫ x, u x ∂μX ∂μT :=
        MeasureTheory.integral_prod (fun z : ℝ × Space d => u z.2) hPastProdInt
      _ = ∫ t, mass ∂μT := rfl
      _ = (9 / 10 : ℝ) * mass := by
        rw [integral_const]
        simp only [smul_eq_mul, μT, Ipast, Measure.restrict_apply_univ,
          measureReal_def, Real.volume_Ioo]
        norm_num
  have hPastNormEq :
      eLpNorm f 1 (volume.restrict Qpast) =
        ENNReal.ofReal ((9 / 10 : ℝ) * mass) := by
    calc
      eLpNorm f 1 (volume.restrict Qpast) =
          ENNReal.ofReal (∫ z, f z ∂(volume.restrict Qpast)) :=
        stationary_l1_eLpNorm_one_eq_integral
          (volume.restrict Qpast) f hPastInt hnonnegPast
      _ = ENNReal.ofReal ((9 / 10 : ℝ) * mass) :=
        congrArg ENNReal.ofReal hMassEq
  have hFutureSlices :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Ifuture,
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
          eLpNorm f 1 (volume.restrict Qpast) ≤
            ENNReal.ofReal (Cweak * f (t, x)) :=
    ae_slices_of_ae_spacetime_restrict hFutureBoundExact
  have hFutureGood :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Ifuture,
        t ∈ Ifuture ∧
          ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
            eLpNorm f 1 (volume.restrict Qpast) ≤
              ENNReal.ofReal (Cweak * f (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hFutureSlices] with t ht hs
    exact ⟨ht, hs⟩
  have hfuturePositive : (3 / 8 : ℝ) < 5 / 8 := by norm_num
  have hfutureNonzero :
      (volume : Measure ℝ).restrict Ifuture ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Ifuture, Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr hfuturePositive))
  let : NeZero ((volume : Measure ℝ).restrict Ifuture) := ⟨hfutureNonzero⟩
  obtain ⟨_t, _ht, hslice⟩ := Filter.Eventually.exists hFutureGood
  have hnonnegInner : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
      0 ≤ u x := by
    apply ae_restrict_of_ae_restrict_of_subset (subset_univ Binner)
    simpa only [Measure.restrict_univ] using hnonneg
  have hscaledMass : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
      (9 / 10 : ℝ) * mass ≤ Cweak * u x := by
    filter_upwards [hslice, hnonnegInner] with x hx hxnonneg
    change eLpNorm f 1 (volume.restrict Qpast) ≤
      ENNReal.ofReal (Cweak * u x) at hx
    have hENN : ENNReal.ofReal ((9 / 10 : ℝ) * mass) ≤
        ENNReal.ofReal (Cweak * u x) := by
      rw [← hPastNormEq]
      exact hx
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCweak.le hxnonneg)).mp hENN
  have hmassBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
      mass ≤ ((10 / 9 : ℝ) * Cweak) * u x := by
    filter_upwards [hscaledMass] with x hx
    calc
      mass = (10 / 9 : ℝ) * ((9 / 10 : ℝ) * mass) := by ring
      _ ≤ (10 / 9 : ℝ) * (Cweak * u x) :=
        mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = ((10 / 9 : ℝ) * Cweak) * u x := by ring
  refine ⟨huMassInt, hmassNonneg, ?_⟩
  simpa only [mass, Binner] using hmassBound

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
