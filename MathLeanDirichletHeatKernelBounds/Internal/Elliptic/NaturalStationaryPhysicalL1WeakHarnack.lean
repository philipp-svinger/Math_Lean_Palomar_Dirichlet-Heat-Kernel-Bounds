/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1WeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical spatial-mass lower estimate for stationary natural-carrier
solutions, in every positive dimension and every order strictly below one. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem naturalPhysicalMass_eLpNorm_one_eq_integral
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf hn]
  apply lintegral_congr_ae
  filter_upwards [hn] with x hx
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]

private theorem naturalPhysicalMass_tailTimeNorm_top
    {d : ℕ} (I : Set ℝ) (hI : (volume : Measure ℝ).restrict I ≠ 0)
    (s r : ℝ) (x₀ : Space d) (u : Space d → ℝ) :
    tailTimeNorm ∞ I s r x₀ (fun z : SpaceTime d => u z.2) =
      tail s r x₀ (fun z : SpaceTime d => u z.2) 0 := by
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s r x₀ (fun z : SpaceTime d => u z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hI]
  simp

/-- A nonnegative stationary natural-carrier solution controls its spatial
mass at arbitrary physical center and scale. The constant precedes all
physical geometry, kernels and raw profiles; no full interaction energy of
the original profile is required. -/
theorem elliptic_natural_stationary_physical_l1_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      (∀ p : HsZero d s (ball x₀ (16 * R / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      Integrable u (volume.restrict (ball x₀ (9 * R / 20))) ∧
      0 ≤ (∫ y in ball x₀ (9 * R / 20), u y) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (R / 8)),
        (∫ y in ball x₀ (9 * R / 20), u y) ≤ C * R ^ (d : ℝ) * u x := by
  obtain ⟨Cweak, hCweak, hweakFactory⟩ :=
    publicWeak_physical_l1_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
      (9 / 10) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(10 / 9 : ℝ) * Cweak, mul_pos (by norm_num) hCweak, ?_⟩
  intro x₀ R hR K0 hK u hucont huLocal hutail hform hn
  let P : ℝ := R ^ (2 * s)
  let I : Set ℝ := Ioo (0 - P) (0 + P)
  let Ipast : Set ℝ := Ioo (P * (-19 / 20)) (P * (-1 / 20))
  let Ifuture : Set ℝ := Ioo (P * (3 / 8)) (P * (5 / 8))
  let Bmass : Set (Space d) := ball x₀ (9 * R / 20)
  let Binner : Set (Space d) := ball x₀ (R / 8)
  let Qpast : Set (SpaceTime d) := Ipast ×ˢ Bmass
  let Qfuture : Set (SpaceTime d) := Ifuture ×ˢ Binner
  let μT : Measure ℝ := (volume : Measure ℝ).restrict Ipast
  let μX : Measure (Space d) := (volume : Measure (Space d)).restrict Bmass
  let f : SpaceTime d → ℝ := fun z => u z.2
  let mass : ℝ := ∫ y in ball x₀ (9 * R / 20), u y
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  have hIpos : 0 - P < 0 + P := by linarith only [hP]
  have hIne : (volume : Measure ℝ).restrict I ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [I, Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      not_le_of_gt (sub_pos.mpr hIpos)
  have hstationary : IsWeakSolution s (fun _ => K0) I
      (ball x₀ (16 * R / 7)) f 0 :=
    natural_stationary_isWeakSolution_of_energyForm_eq_zero hd hs0 hs1 hlambda hLambda
      K0 hK u hucont huLocal hutail (ball x₀ (16 * R / 7))
      isOpen_ball isBounded_ball hform (0 - P) (0 + P) hIpos
  have hnonnegST : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (univ : Set (Space d))), 0 ≤ f z := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)))).ae hn
  have htailInput : tailTimeNorm ∞ I s (8 * R / 7) x₀ f < ∞ := by
    rw [naturalPhysicalMass_tailTimeNorm_top I hIne]
    exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hutail x₀ (8 * R / 7)
      (by positivity)
  have hweakData := hweakFactory 0 x₀ R hR (fun _ => K0) hK f hstationary
    (⊤ : ℝ≥0∞) (by simp) htailInput hnonnegST
  dsimp only at hweakData
  have hPastLeft : (-1 / 2 - (9 / 10) / 2 : ℝ) = -19 / 20 := by norm_num
  have hPastRight : (-1 / 2 + (9 / 10) / 2 : ℝ) = -1 / 20 := by norm_num
  have hFutureLeft : (1 / 2 - (1 / 4) / 2 : ℝ) = 3 / 8 := by norm_num
  have hFutureRight : (1 / 2 + (1 / 4) / 2 : ℝ) = 5 / 8 := by norm_num
  have hPastRadius : R * (9 / 10) / 2 = 9 * R / 20 := by ring
  have hFutureRadius : R * (1 / 4) / 2 = R / 8 := by ring
  simp only [zero_add, hPastLeft, hPastRight, hFutureLeft, hFutureRight,
    hPastRadius, hFutureRadius] at hweakData
  have hPastMem : MemLp f 1 (volume.restrict Qpast) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)]
    simpa only [Qpast, Ipast, Bmass, P] using hweakData.1
  have hPastInt : Integrable f (volume.restrict Qpast) :=
    memLp_one_iff_integrable.mp hPastMem
  have hFutureBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
      eLpNorm f 1 (volume.restrict Qpast) ≤
        ENNReal.ofReal (Cweak * R ^ ((d : ℝ) + 2 * s) * f z) := by
    simpa only [Qfuture, Ifuture, Binner, Qpast, Ipast, Bmass, P] using hweakData.2
  have huMassInt : Integrable u (volume.restrict Bmass) :=
    (hucont.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ (9 * R / 20))).mono_set ball_subset_closedBall
  have hnonnegMass : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bmass,
      0 ≤ u x := ae_restrict_of_ae hn
  have hmassNonneg : 0 ≤ mass := integral_nonneg_of_ae hnonnegMass
  have hnonnegPast : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qpast,
      0 ≤ f z := by
    dsimp only [Qpast]
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict Ipast)
      (ν := (volume : Measure (Space d)).restrict Bmass)).ae hnonnegMass
  have hProductMeasure : μT.prod μX =
      (volume : Measure (SpaceTime d)).restrict Qpast := by
    exact (spacetime_restrict_eq_prod Ipast Bmass).symm
  have hPastProdInt : Integrable (fun z : ℝ × Space d => u z.2) (μT.prod μX) := by
    rw [hProductMeasure]
    exact hPastInt
  have hlength : P * (-1 / 20) - P * (-19 / 20) = (9 / 10 : ℝ) * P := by ring
  have hMassEq : (∫ z, f z ∂(volume : Measure (SpaceTime d)).restrict Qpast) =
      (9 / 10 : ℝ) * P * mass := by
    rw [← hProductMeasure]
    calc
      _ = ∫ t, ∫ x, u x ∂μX ∂μT :=
        MeasureTheory.integral_prod (fun z : ℝ × Space d => u z.2) hPastProdInt
      _ = ∫ t, mass ∂μT := rfl
      _ = (9 / 10 : ℝ) * P * mass := by
        rw [integral_const]
        simp only [smul_eq_mul, μT, Ipast, Measure.restrict_apply_univ,
          measureReal_def, Real.volume_Ioo]
        rw [hlength, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hP.le)]
  have hPastNormEq : eLpNorm f 1 (volume.restrict Qpast) =
      ENNReal.ofReal ((9 / 10 : ℝ) * P * mass) :=
    (naturalPhysicalMass_eLpNorm_one_eq_integral
      (volume.restrict Qpast) f hPastInt hnonnegPast).trans
        (congrArg ENNReal.ofReal hMassEq)
  have hfuturePositive : P * (3 / 8 : ℝ) < P * (5 / 8) := by linarith only [hP]
  have hfutureNonzero : (volume : Measure ℝ).restrict Ifuture ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Ifuture, Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      not_le_of_gt (sub_pos.mpr hfuturePositive)
  let : NeZero ((volume : Measure ℝ).restrict Ifuture) := ⟨hfutureNonzero⟩
  obtain ⟨_t, hslice⟩ :=
    Filter.Eventually.exists (ae_slices_of_ae_spacetime_restrict hFutureBound)
  have hnonnegInner : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
      0 ≤ u x := ae_restrict_of_ae hn
  have hdimensionScale : R ^ ((d : ℝ) + 2 * s) = R ^ (d : ℝ) * P := by
    dsimp only [P]
    rw [Real.rpow_add hR]
  have hmassBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Binner,
      mass ≤ ((10 / 9 : ℝ) * Cweak) * R ^ (d : ℝ) * u x := by
    filter_upwards [hslice, hnonnegInner] with x hx hxnonneg
    change eLpNorm f 1 (volume.restrict Qpast) ≤
      ENNReal.ofReal (Cweak * R ^ ((d : ℝ) + 2 * s) * u x) at hx
    rw [hPastNormEq] at hx
    have hr : (9 / 10 : ℝ) * P * mass ≤
        Cweak * R ^ ((d : ℝ) + 2 * s) * u x :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hCweak.le (Real.rpow_pos_of_pos hR _).le) hxnonneg)).mp hx
    rw [hdimensionScale] at hr
    have hc : P * ((9 / 10 : ℝ) * mass) ≤
        P * (Cweak * R ^ (d : ℝ) * u x) := by
      convert hr using 1 <;> ring
    have hc' := (mul_le_mul_iff_of_pos_left hP).mp hc
    calc
      mass = (10 / 9 : ℝ) * ((9 / 10 : ℝ) * mass) := by ring
      _ ≤ (10 / 9 : ℝ) * (Cweak * R ^ (d : ℝ) * u x) :=
        mul_le_mul_of_nonneg_left hc' (by norm_num)
      _ = ((10 / 9 : ℝ) * Cweak) * R ^ (d : ℝ) * u x := by ring
  refine ⟨huMassInt, hmassNonneg, ?_⟩
  simpa only [mass, Binner] using hmassBound

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
