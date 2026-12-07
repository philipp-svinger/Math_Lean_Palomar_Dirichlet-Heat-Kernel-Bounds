/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackRadiusRecurrence
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1WeakHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unit interior Harnack estimate for unforced symmetric weak solutions. Dyadic radius iteration
bounds the past supremum, and two weak Harnack estimates control the past mass and the positive
tail by later values. See `Kassmann2024-v2-main.tex`, lines 1150–1191. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

private theorem unitFull_nonneg_norm_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (v : α → ℝ) (hv : Integrable v μ)
    (hn : ∀ᵐ z ∂μ, 0 ≤ v z) :
    eLpNorm v 1 μ = ENNReal.ofReal (∫ z, v z ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hv hn]
  apply lintegral_congr_ae
  filter_upwards [hn] with z hz
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz]

/-- The actual past supremum is controlled by the actual past mass and
positive-tail integral. The iteration exponent and all constants are chosen
before the kernel, solution, and original extended tail exponent. -/
theorem publicWeak_harnack_past_supremum_l1_tail_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cbase : ℝ, 0 < Cbase ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 1) (ball (0 : Space d) (16 / 7)) u 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) (0 : Space d) u < ⊤ →
          let Qpast : Set (SpaceTime d) :=
            Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ
              ball (0 : Space d) (9 / 20)
          let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
          let L : ℝ := ∫ z in Qpast, u z
          let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
          let S : ℝ → Set (SpaceTime d) := fun rho =>
            Ioo (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
              ball (0 : Space d) (rho / 4)
          Integrable u (volume.restrict Qpast) ∧ 0 ≤ L ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
            tail s (1 / 8) (0 : Space d) u t < ⊤) ∧
          MemLp (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
            2 (volume.restrict J) ∧
          Integrable (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
            (volume.restrict J) ∧ 0 ≤ T ∧
          eLpNorm u ∞ (volume.restrict (S (1 / 2 : ℝ))) < ⊤ ∧
          eLpNorm u ∞ (volume.restrict (S (1 / 2 : ℝ))) ≤
            ENNReal.ofReal (Cbase * (L + T)) := by
  obtain ⟨kappa, hkappa, hchoose⟩ :=
    publicWeak_harnack_radius_recurrence_exists hd hs0 hs1 hds
      lambda Lambda hlambda hLambda
  let eta : ℝ := 1 / (2 * (2 : ℝ) ^ kappa)
  have heta : 0 < eta := by
    dsimp only [eta]
    positivity
  have hetaSmall : eta ≤ 1 / (2 * (2 : ℝ) ^ kappa) := le_rfl
  obtain ⟨Ceta, hCeta, hfactory⟩ := hchoose eta heta
  let Cbase : ℝ := 2 * Ceta * (1 / 4 : ℝ) ^ (-kappa)
  have hCbase : 0 < Cbase := by
    dsimp only [Cbase]
    positivity
  refine ⟨Cbase, hCbase, ?_⟩
  intro K hK u hu hn pTail hpTail htail
  dsimp only
  let Qpast : Set (SpaceTime d) :=
    Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20)
  let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
  let L : ℝ := ∫ z in Qpast, u z
  let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
  let S : ℝ → Set (SpaceTime d) := fun rho =>
    Ioo (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
      ball (0 : Space d) (rho / 4)
  let F : ℝ → ℝ := fun rho =>
    (eLpNorm u ∞ (volume.restrict (S rho))).toReal
  obtain ⟨hLint, hL, hTailAE, hTailMem, hTint, hT, hfinite, hstep⟩ :=
    hfactory K hK u hu hn pTail hpTail htail
  let Aparameter : ℝ := Ceta * (L + T)
  have hAparameter : 0 ≤ Aparameter :=
    mul_nonneg hCeta.le (add_nonneg hL hT)
  let M : ℝ := F 1
  have hM : 0 ≤ M := by
    dsimp only [M, F]
    exact ENNReal.toReal_nonneg
  have hF : ∀ t, 1 / 2 ≤ t → t < 1 → 0 ≤ F t := by
    intro t _ht _ht1
    dsimp only [F]
    exact ENNReal.toReal_nonneg
  have hbound : ∀ t, 1 / 2 ≤ t → t < 1 → F t ≤ M := by
    intro t ht ht1
    have hsets : S t ⊆ S 1 := by
      apply Set.prod_mono
      · exact Ioo_subset_Ioo (by linarith) (by linarith)
      · exact Metric.ball_subset_ball (by linarith)
    have hnorm : eLpNorm u ∞ (volume.restrict (S t)) ≤
        eLpNorm u ∞ (volume.restrict (S 1)) :=
      eLpNorm_mono_measure u (Measure.restrict_mono hsets le_rfl)
    have hfiniteOne := hfinite 1 (by norm_num) (by norm_num)
    have hreal := ENNReal.toReal_mono hfiniteOne.ne hnorm
    simpa only [F, M] using hreal
  have hstepIteration :
      ∀ x y, 1 / 2 ≤ x → x < y → y < 1 →
        F x ≤ eta * F y + Aparameter * (y - x) ^ (-kappa) + 0 := by
    intro x y hx hxy hy
    have hrec := (hstep x y hx hxy hy.le).2
    calc
      F x ≤ eta * F y + Ceta * (y - x) ^ (-kappa) * (L + T) := hrec
      _ = eta * F y + Aparameter * (y - x) ^ (-kappa) + 0 := by
        simp only [Aparameter, add_zero]
        ring
  have hiteration :=
    radius_interpolation_iteration kappa Aparameter 0 M (1 / 2) 1 eta F
      hkappa.le hAparameter (by norm_num) hM
      (by norm_num) (by norm_num) heta.le hetaSmall hF hbound hstepIteration
  have hiteration' : F (1 / 2 : ℝ) ≤
      2 * (Aparameter * (1 / 4 : ℝ) ^ (-kappa)) := by
    simpa only [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 4 : ℝ) by norm_num,
      add_zero] using hiteration
  have hrealBound : F (1 / 2 : ℝ) ≤ Cbase * (L + T) := by
    calc
      F (1 / 2 : ℝ) ≤ 2 * (Aparameter * (1 / 4 : ℝ) ^ (-kappa)) := hiteration'
      _ = Cbase * (L + T) := by
        dsimp only [Aparameter, Cbase]
        ring
  have hhalfFinite := hfinite (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hrealHalf :
      (eLpNorm u ∞ (volume.restrict (S (1 / 2 : ℝ)))).toReal ≤
        Cbase * (L + T) := by
    simpa only [F] using hrealBound
  have hnormBound :
      eLpNorm u ∞ (volume.restrict (S (1 / 2 : ℝ))) ≤
        ENNReal.ofReal (Cbase * (L + T)) := by
    rw [← ENNReal.ofReal_toReal hhalfFinite.ne]
    exact ENNReal.ofReal_le_ofReal hrealHalf
  exact ⟨hLint, hL, hTailAE, hTailMem, hTint, hT, hhalfFinite, hnormBound⟩

/-- Buffered unit full-Harnack inequality for the original natural unforced
symmetric quadratic class. The left side is the actual essential supremum on
the past buffered cylinder; the right side uses actual future values almost
everywhere on the matching buffered inner cylinder. -/
theorem publicWeak_unit_full_harnack_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 1) (ball (0 : Space d) (16 / 7)) u 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) (0 : Space d) u < ⊤ →
          let Qpast : Set (SpaceTime d) :=
            Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ
              ball (0 : Space d) (9 / 20)
          let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
          let _L : ℝ := ∫ z in Qpast, u z
          let _T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
          let Qminus : Set (SpaceTime d) :=
            Ioo (-(17 / 32 : ℝ)) (-(15 / 32 : ℝ)) ×ˢ
              ball (0 : Space d) (1 / 8)
          let Qfuture : Set (SpaceTime d) :=
            Ioo (3 / 8 : ℝ) (5 / 8) ×ˢ ball (0 : Space d) (1 / 8)
          eLpNorm u ∞ (volume.restrict Qminus) < ⊤ ∧
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
            eLpNorm u ∞ (volume.restrict Qminus) ≤ ENNReal.ofReal (C * u z) := by
  obtain ⟨Cbase, hCbase, hpastFactory⟩ :=
    publicWeak_harnack_past_supremum_l1_tail_exists hd hs0 hs1 hds
      lambda Lambda hlambda hLambda
  obtain ⟨Cmass, hCmass, hmassFactory⟩ :=
    publicWeak_unit_l1_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
      (9 / 10) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ctail, hCtail, htailFactory⟩ :=
    publicWeak_unit_positive_tail_weak_harnack_exists hd hs0 hs1 hlambda hLambda
  let C : ℝ := Cbase * (Cmass + Ctail)
  have hC : 0 < C := mul_pos hCbase (add_pos hCmass hCtail)
  refine ⟨C, hC, ?_⟩
  intro K hK u hu hn pTail hpTail htail
  dsimp only
  let Qpast : Set (SpaceTime d) :=
    Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20)
  let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
  let L : ℝ := ∫ z in Qpast, u z
  let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
  let Qminus : Set (SpaceTime d) :=
    Ioo (-(17 / 32 : ℝ)) (-(15 / 32 : ℝ)) ×ˢ ball (0 : Space d) (1 / 8)
  let Qfuture : Set (SpaceTime d) :=
    Ioo (3 / 8 : ℝ) (5 / 8) ×ˢ ball (0 : Space d) (1 / 8)
  obtain ⟨hLint, hL, hTailAE, hTailMem, hTint, hT,
      hnormFinite, hnormBound⟩ :=
    hpastFactory K hK u hu hn pTail hpTail htail
  have hnormFiniteQ : eLpNorm u ∞ (volume.restrict Qminus) < ⊤ := by
    convert hnormFinite using 1; norm_num [Qminus]
  have hnormBoundQ :
      eLpNorm u ∞ (volume.restrict Qminus) ≤
        ENNReal.ofReal (Cbase * (L + T)) := by
    convert hnormBound using 1; norm_num [Qminus]
  have hdomainPast : Qpast ⊆
      Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d)) := by
    intro z hz
    rcases hz with ⟨⟨ht0, ht1⟩, _hx⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hnPast : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qpast,
      0 ≤ u z :=
    hn.filter_mono (ae_mono (Measure.restrict_mono hdomainPast le_rfl))
  have hnormOne :
      eLpNorm u 1 (volume.restrict Qpast) = ENNReal.ofReal L := by
    simpa only [L] using
      unitFull_nonneg_norm_one (volume.restrict Qpast) u hLint hnPast
  have hmassRaw := hmassFactory K hK u hu pTail hpTail htail hn
  have hmass :
      eLpNorm u 1 (volume.restrict Qpast) < ⊤ ∧
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
        eLpNorm u 1 (volume.restrict Qpast) ≤ ENNReal.ofReal (Cmass * u z) := by
    convert hmassRaw using 1 <;> norm_num [Qpast, Qfuture]
  have htailRaw := htailFactory K hK u hu pTail hpTail htail hn
  have htailData :
      Integrable (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
        (volume.restrict J) ∧
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
        T ≤ Ctail * u z := by
    convert htailRaw using 1 <;> norm_num [J, Qfuture, T]
  have hdomainFuture : Qfuture ⊆
      Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d)) := by
    intro z hz
    change z ∈ Ioo (3 / 8 : ℝ) (5 / 8) ×ˢ ball (0 : Space d) (1 / 8) at hz
    rcases hz with ⟨⟨ht0, ht1⟩, _hx⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hnFuture : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
      0 ≤ u z :=
    hn.filter_mono (ae_mono (Measure.restrict_mono hdomainFuture le_rfl))
  refine ⟨hnormFiniteQ, ?_⟩
  filter_upwards [hmass.2, htailData.2, hnFuture] with z hmassz htailz hnz
  have hLbound : L ≤ Cmass * u z :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCmass.le hnz)).mp
      (by simpa only [hnormOne] using hmassz)
  have hsum : L + T ≤ (Cmass + Ctail) * u z := by
    calc
      L + T ≤ Cmass * u z + Ctail * u z := add_le_add hLbound htailz
      _ = (Cmass + Ctail) * u z := by ring
  have harg : Cbase * (L + T) ≤ Cbase * ((Cmass + Ctail) * u z) :=
    mul_le_mul_of_nonneg_left hsum hCbase.le
  calc
    eLpNorm u ∞ (volume.restrict Qminus) ≤ ENNReal.ofReal (Cbase * (L + T)) :=
      hnormBoundQ
    _ ≤ ENNReal.ofReal (Cbase * ((Cmass + Ctail) * u z)) :=
      ENNReal.ofReal_le_ofReal harg
    _ = ENNReal.ofReal (C * u z) := by
      apply congrArg ENNReal.ofReal
      dsimp only [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
