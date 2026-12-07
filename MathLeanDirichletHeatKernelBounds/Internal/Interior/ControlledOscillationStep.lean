/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalOscillationStep
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TailInvariantUpdate
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.OscillationParameters
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PublicTailRelocation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An actual unforced quadratic oscillation step on standard cylinders,
including exclusion of the large-tail alternatives and propagation of the
original induction-state tails. This is a one-step auxiliary, not a Hölder
closure. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Data-only oscillation contraction on standard parabolic cylinders. Both
signed tail bounds at the parent radius are consumed internally, reduced at
the expansion radius, and propagated at the next standard radius. The finite
extended ordinary time-tail norm retains the original exponent, including
infinity. No expansion, trace, recurrence, or rescaled PDE is a caller input. -/
theorem publicWeak_controlled_oscillation_step_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ eta Gamma theta : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < Gamma ∧
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) + 1 ≤ Gamma ∧
      0 < theta ∧ theta < 1 ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ t0 : ℝ, ∀ x0 : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t0 - R ^ (2 * s)) t0)
          (ball x0 R) u (fun _ => 0) →
        tailTimeNorm p (Ioo (t0 - R ^ (2 * s)) t0) s (R / 2) x0 u < ∞ →
      ∀ m omega : ℝ, 0 < omega →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R),
          m ≤ u z ∧ u z ≤ m + omega) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (t0 - R ^ (2 * s)) t0),
          tail s R x0 (fun z => negativePart (u z - m)) t ≤
            ENNReal.ofReal (Gamma * omega)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (t0 - R ^ (2 * s)) t0),
          tail s R x0 (fun z => negativePart (m + omega - u z)) t ≤
            ENNReal.ofReal (Gamma * omega)) →
        ∃ mNew : ℝ, m ≤ mNew ∧ mNew ≤ m + (eta / 4) * omega ∧
          IsWeakSolution s K (Ioo (t0 - (theta * R) ^ (2 * s)) t0)
            (ball x0 (theta * R)) u (fun _ => 0) ∧
          tailTimeNorm p (Ioo (t0 - (theta * R) ^ (2 * s)) t0)
            s ((theta * R) / 2) x0 u < ∞ ∧
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (t0 - (theta * R) ^ (2 * s)) t0 ×ˢ ball x0 (theta * R)),
            mNew ≤ u z ∧ u z ≤ mNew + (1 - eta / 4) * omega) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict
              (Ioo (t0 - (theta * R) ^ (2 * s)) t0),
            tail s (theta * R) x0 (fun z => negativePart (u z - mNew)) t ≤
              ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega))) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict
              (Ioo (t0 - (theta * R) ^ (2 * s)) t0),
            tail s (theta * R) x0
              (fun z => negativePart (mNew + (1 - eta / 4) * omega - u z)) t ≤
              ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega))) := by
  obtain ⟨delta, eta, hdelta, hdelta1, heta, heta1, hPhysical⟩ :=
    publicWeak_physical_normalized_oscillation_step_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 < C := tail_radial_coefficient_pos hd hs0
  obtain ⟨Gamma, c, theta, hGamma, hGammaC, hc, hcQuarter, hcSmall,
      htheta, htheta1, hthetaCap, hthetaTime, hthetaTail⟩ :=
    exists_quadratic_oscillation_parameters s delta eta C hs0
      hdelta hdelta1 heta heta1 hC
  refine ⟨eta, Gamma, theta, heta, heta1, hGamma, hGammaC, htheta, htheta1, ?_⟩
  intro p hp t0 x0 R hR K hK u hWeak hTail m omega hOmega hRange hLowerTail hUpperTail
  let I : Set ℝ := Ioo (t0 - R ^ (2 * s)) t0
  let Ismall : Set ℝ := Ioo (t0 - delta * (c * R) ^ (2 * s)) t0
  let Iout : Set ℝ := Ioo (t0 - (delta / 2) * (c * R) ^ (2 * s)) t0
  let Inext : Set ℝ := Ioo (t0 - (theta * R) ^ (2 * s)) t0
  have hc1 : c ≤ 1 := by linarith only [hcQuarter]
  have h2c : 2 * c ≤ 1 := by linarith only [hcQuarter]
  have hcR : 0 < c * R := mul_pos hc hR
  have hthetaR : 0 < theta * R := mul_pos htheta hR
  have hcRadius : c * R ≤ R := by
    calc
      c * R ≤ 1 * R := mul_le_mul_of_nonneg_right hc1 hR.le
      _ = R := one_mul R
  have h2cRadius : 2 * (c * R) ≤ R := by
    calc
      2 * (c * R) = (2 * c) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right h2c hR.le
      _ = R := one_mul R
  have hsmallPow : 0 < (c * R) ^ (2 * s) := Real.rpow_pos_of_pos hcR _
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hsmallPowLe : (c * R) ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hcR.le hcRadius (by linarith only [hs0])
  have hsmallTime : delta * (c * R) ^ (2 * s) ≤ R ^ (2 * s) := by
    calc
      delta * (c * R) ^ (2 * s) ≤ 1 * (c * R) ^ (2 * s) :=
        mul_le_mul_of_nonneg_right hdelta1.le hsmallPow.le
      _ ≤ R ^ (2 * s) := by simpa only [one_mul] using hsmallPowLe
  have hSmallParent : Ismall ⊆ I := by
    intro t ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left hsmallTime t0) ht.1, ht.2⟩
  have hOutSmall : Iout ⊆ Ismall := by
    have htime : (delta / 2) * (c * R) ^ (2 * s) ≤
        delta * (c * R) ^ (2 * s) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hdelta]) hsmallPow.le
    intro t ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left htime t0) ht.1, ht.2⟩
  have hNextTime : (theta * R) ^ (2 * s) ≤
      (delta / 2) * (c * R) ^ (2 * s) := by
    rw [Real.mul_rpow htheta.le hR.le, Real.mul_rpow hc.le hR.le]
    calc
      theta ^ (2 * s) * R ^ (2 * s) ≤
          ((delta / 2) * c ^ (2 * s)) * R ^ (2 * s) :=
        mul_le_mul_of_nonneg_right hthetaTime hRpow.le
      _ = (delta / 2) * (c ^ (2 * s) * R ^ (2 * s)) := by ring
  have hNextOut : Inext ⊆ Iout := by
    intro t ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left hNextTime t0) ht.1, ht.2⟩
  have hNextParent : Inext ⊆ I := hNextOut.trans (hOutSmall.trans hSmallParent)
  have hNextRadius : theta * R ≤ (c * R) / 2 := by
    calc
      theta * R ≤ (c / 2) * R := mul_le_mul_of_nonneg_right hthetaCap hR.le
      _ = (c * R) / 2 := by ring
  have hNextRadiusParent : theta * R ≤ R := by
    have hhalf : (c * R) / 2 ≤ c * R := by linarith only [hcR]
    exact hNextRadius.trans (hhalf.trans hcRadius)
  have hSmallWeak : IsWeakSolution s K Ismall (ball x0 (2 * (c * R)))
      u (fun _ => 0) :=
    IsWeakSolution.restrict s K I Ismall (ball x0 R) (ball x0 (2 * (c * R)))
      u (fun _ => 0) hWeak isOpen_Ioo hSmallParent isOpen_ball
      (ball_subset_ball h2cRadius)
  have hSmallRange : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ismall ×ˢ ball x0 (2 * (c * R))), m ≤ u z ∧ u z ≤ m + omega :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hSmallParent (ball_subset_ball h2cRadius)) hRange
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_trans (by norm_num) hp
  have hSmallTailParent : tailTimeNorm p I s (c * R) x0 u < ∞ :=
    publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 x0 R hR K u
      (fun _ => 0) hWeak p hp1 hTail x0 (c * R) hcR
  have hSmallTail : tailTimeNorm p Ismall s (c * R) x0 u < ∞ :=
    lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hSmallParent le_rfl))
      hSmallTailParent
  have hLowerNonneg : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x0 R), 0 ≤ u z - m :=
    hRange.mono fun _ hz => sub_nonneg.mpr hz.1
  have hUpperNonneg : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x0 R), 0 ≤ m + omega - u z :=
    hRange.mono fun _ hz => sub_nonneg.mpr hz.2
  have hSmallLowerParent := negativePart_tail_small_of_radius_invariant
    s c R Gamma eta omega hc hc1 hR hOmega hcSmall x0 I
      (fun z => u z - m) hLowerNonneg hLowerTail
  have hSmallUpperParent := negativePart_tail_small_of_radius_invariant
    s c R Gamma eta omega hc hc1 hR hOmega hcSmall x0 I
      (fun z => m + omega - u z) hUpperNonneg hUpperTail
  have hSmallLower := ae_restrict_of_ae_restrict_of_subset hSmallParent hSmallLowerParent
  have hSmallUpper := ae_restrict_of_ae_restrict_of_subset hSmallParent hSmallUpperParent
  obtain ⟨mNew, hm, hmNew, hOutRange⟩ :=
    hPhysical p hp t0 x0 (c * R) hcR K hK u hSmallWeak m omega hOmega
      hSmallRange hSmallTail hSmallLower hSmallUpper
  have hNextWeak : IsWeakSolution s K Inext (ball x0 (theta * R)) u (fun _ => 0) :=
    IsWeakSolution.restrict s K I Inext (ball x0 R) (ball x0 (theta * R))
      u (fun _ => 0) hWeak isOpen_Ioo hNextParent isOpen_ball
      (ball_subset_ball hNextRadiusParent)
  have hNextTailParent : tailTimeNorm p I s ((theta * R) / 2) x0 u < ∞ :=
    publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 x0 R hR K u
      (fun _ => 0) hWeak p hp1 hTail x0 ((theta * R) / 2)
      (div_pos hthetaR (by norm_num))
  have hNextTail : tailTimeNorm p Inext s ((theta * R) / 2) x0 u < ∞ :=
    lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hNextParent le_rfl))
      hNextTailParent
  have hNextRange : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Inext ×ˢ ball x0 (theta * R)),
      mNew ≤ u z ∧ u z ≤ mNew + (1 - eta / 4) * omega :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hNextOut (ball_subset_ball hNextRadius)) hOutRange
  have hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))) :=
    hWeak.2.2.2.1
  obtain ⟨hUpdatedLower, hUpdatedUpper⟩ :=
    signed_negativeTail_invariants_update hd hs0 theta R Gamma eta omega
      htheta htheta1.le hR hGamma heta.le hOmega hthetaTail
      x0 I u m mNew hu hRange hm hmNew hLowerTail hUpperTail
  exact ⟨mNew, hm, hmNew, hNextWeak, hNextTail, hNextRange,
    ae_restrict_of_ae_restrict_of_subset hNextParent hUpdatedLower,
    ae_restrict_of_ae_restrict_of_subset hNextParent hUpdatedUpper⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
