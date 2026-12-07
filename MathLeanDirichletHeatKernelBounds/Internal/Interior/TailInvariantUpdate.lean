/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeTailLevelShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative exclusion and propagation of the two signed tail invariants.
These lemmas concern actual extended tails and do not require a PDE. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Local nonnegativity removes the inner annulus exactly; an original-scale
invariant therefore excludes the small-scale large-tail alternative. -/
theorem negativePart_tail_small_of_radius_invariant
    (s c R Gamma eta omega : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hOmega : 0 < omega)
    (hsmall : c ^ (2 * s) * Gamma ≤ eta / 4)
    (x0 : Space d) (I : Set ℝ) (v : SpaceTime d → ℝ)
    (hNonneg : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x0 R), 0 ≤ v z)
    (hTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (v z)) t ≤
        ENNReal.ofReal (Gamma * omega)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (c * R) x0 (fun z => negativePart (v z)) t ≤
        ENNReal.ofReal (eta * (omega / 4)) := by
  have hcR : c * R ≤ R := by nlinarith only [hc1, hR]
  have hEq := negativePart_tail_radius_eq_ae_time_of_ae_nonneg_cylinder
    s (c * R) R (mul_pos hc hR) hcR x0 I v hNonneg
  have hratio : c * R / R = c := mul_div_cancel_right₀ c hR.ne'
  filter_upwards [hEq, hTail] with t ht hbound
  rw [ht, hratio]
  calc
    ENNReal.ofReal (c ^ (2 * s)) *
        tail s R x0 (fun z => negativePart (v z)) t ≤
      ENNReal.ofReal (c ^ (2 * s)) * ENNReal.ofReal (Gamma * omega) :=
        mul_le_mul_of_nonneg_left hbound bot_le
    _ = ENNReal.ofReal ((c ^ (2 * s) * Gamma) * omega) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (eta * (omega / 4)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        (c ^ (2 * s) * Gamma) * omega ≤ (eta / 4) * omega :=
          mul_le_mul_of_nonneg_right hsmall hOmega.le
        _ = eta * (omega / 4) := by ring

/-- A bounded upward level move preserves the numerical tail invariant when
its radius contraction and constant-tail cost fit the chosen budget. -/
private theorem negativePart_tail_update_of_level_drift
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (theta R Gamma eta omega : ℝ)
    (htheta : 0 < theta) (htheta1 : theta ≤ 1) (hR : 0 < R)
    (hGamma : 0 < Gamma) (_heta : 0 ≤ eta) (hOmega : 0 < omega)
    (hbudget : theta ^ (2 * s) * Gamma +
      ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) *
        (eta / 4) ≤ Gamma * (1 - eta / 4))
    (x0 : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ) (a b : ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))))
    (hLower : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x0 R), a ≤ u z)
    (hab : a ≤ b) (hDrift : b - a ≤ (eta / 4) * omega)
    (hTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (u z - a)) t ≤
        ENNReal.ofReal (Gamma * omega)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (theta * R) x0 (fun z => negativePart (u z - b)) t ≤
        ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega)) := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 < C := tail_radial_coefficient_pos hd hs
  have hthetaR : theta * R ≤ R := by nlinarith only [htheta1, hR]
  have hshift := negativePart_tail_level_shift_ae_time hd hs
    (mul_pos htheta hR) hthetaR x0 I u a b hu hLower hab
  have hratio : theta * R / R = theta := mul_div_cancel_right₀ theta hR.ne'
  have hfactor : 0 ≤ theta ^ (2 * s) := Real.rpow_nonneg htheta.le _
  have hFirst : 0 ≤ theta ^ (2 * s) * (Gamma * omega) :=
    mul_nonneg hfactor (mul_pos hGamma hOmega).le
  have hSecond : 0 ≤ (b - a) * C := mul_nonneg (sub_nonneg.mpr hab) hC.le
  filter_upwards [hshift, hTail] with t ht hbound
  rw [hratio] at ht
  calc
    tail s (theta * R) x0 (fun z => negativePart (u z - b)) t ≤
        ENNReal.ofReal (theta ^ (2 * s)) *
          tail s R x0 (fun z => negativePart (u z - a)) t +
          ENNReal.ofReal ((b - a) * C) := ht
    _ ≤ ENNReal.ofReal (theta ^ (2 * s)) * ENNReal.ofReal (Gamma * omega) +
          ENNReal.ofReal ((b - a) * C) :=
      add_le_add (mul_le_mul_of_nonneg_left hbound bot_le) le_rfl
    _ = ENNReal.ofReal (theta ^ (2 * s) * (Gamma * omega) + (b - a) * C) := by
      rw [← ENNReal.ofReal_mul hfactor, ← ENNReal.ofReal_add hFirst hSecond]
    _ ≤ ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        theta ^ (2 * s) * (Gamma * omega) + (b - a) * C ≤
            theta ^ (2 * s) * (Gamma * omega) + ((eta / 4) * omega) * C :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hDrift hC.le)
        _ = (theta ^ (2 * s) * Gamma + C * (eta / 4)) * omega := by ring
        _ ≤ (Gamma * (1 - eta / 4)) * omega :=
          mul_le_mul_of_nonneg_right hbudget hOmega.le
        _ = Gamma * ((1 - eta / 4) * omega) := by ring

/-- Both original-scale signed negative-tail invariants propagate to the new
radius and interval. The upper-side proof applies the same level-shift theorem
to `-u`, with the actual new upper level, rather than raw endpoint values. -/
theorem signed_negativeTail_invariants_update
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (theta R Gamma eta omega : ℝ)
    (htheta : 0 < theta) (htheta1 : theta ≤ 1) (hR : 0 < R)
    (hGamma : 0 < Gamma) (heta : 0 ≤ eta) (hOmega : 0 < omega)
    (hbudget : theta ^ (2 * s) * Gamma +
      ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) *
        (eta / 4) ≤ Gamma * (1 - eta / 4))
    (x0 : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ) (m mNew : ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))))
    (hRange : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x0 R), m ≤ u z ∧ u z ≤ m + omega)
    (hm : m ≤ mNew) (hmNew : mNew ≤ m + (eta / 4) * omega)
    (hLowerTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (u z - m)) t ≤
        ENNReal.ofReal (Gamma * omega))
    (hUpperTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (m + omega - u z)) t ≤
        ENNReal.ofReal (Gamma * omega)) :
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (theta * R) x0 (fun z => negativePart (u z - mNew)) t ≤
        ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega))) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (theta * R) x0
        (fun z => negativePart (mNew + (1 - eta / 4) * omega - u z)) t ≤
        ENNReal.ofReal (Gamma * ((1 - eta / 4) * omega))) := by
  constructor
  · exact negativePart_tail_update_of_level_drift hd hs theta R Gamma eta omega
      htheta htheta1 hR hGamma heta hOmega hbudget x0 I u m mNew hu
      (hRange.mono fun _ hz => hz.1) hm (by linarith only [hmNew]) hLowerTail
  · have hNegLower : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ ball x0 R), -(m + omega) ≤ -u z :=
      hRange.mono fun _ hz => neg_le_neg hz.2
    have hOrder : -(m + omega) ≤ -(mNew + (1 - eta / 4) * omega) := by
      linarith only [hmNew]
    have hDrift : -(mNew + (1 - eta / 4) * omega) - -(m + omega) ≤
        (eta / 4) * omega := by linarith only [hm]
    have hOldFun : (fun z => negativePart (-u z - -(m + omega))) =
        (fun z => negativePart (m + omega - u z)) := by
      funext z
      congr 1
      ring
    have hNewFun :
        (fun z => negativePart (-u z - -(mNew + (1 - eta / 4) * omega))) =
        (fun z => negativePart (mNew + (1 - eta / 4) * omega - u z)) := by
      funext z
      congr 1
      ring
    have hOld : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s R x0 (fun z => negativePart (-u z - -(m + omega))) t ≤
          ENNReal.ofReal (Gamma * omega) := by
      rw [hOldFun]
      exact hUpperTail
    have h := negativePart_tail_update_of_level_drift hd hs theta R Gamma eta omega
      htheta htheta1 hR hGamma heta hOmega hbudget x0 I (fun z => -u z)
      (-(m + omega)) (-(mNew + (1 - eta / 4) * omega)) hu.neg
      hNegLower hOrder hDrift hOld
    simpa only [hNewFun] using h

end MathLeanDirichletHeatKernelBounds.Internal.Interior
