/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementL2
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftMaximumPrinciple
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite-InteractionLift specialization of the one-phase regional energy
budget, using the actual harmonic replacement. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

private theorem replacement_integral_sq_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hμν : μ ≤ ν) {u v : α → ℝ} (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ) (herr : Integrable (fun x => |u x - v x| ^ 2) ν) :
    (∫ x, v x ^ 2 ∂μ) ≤ 2 * (∫ x, |u x - v x| ^ 2 ∂ν) + 2 * (∫ x, u x ^ 2 ∂μ) := by
  have hErrInt := herr.mono_measure hμν
  have hErrBound :=
    integral_mono_measure hμν (Filter.Eventually.of_forall fun _ => sq_nonneg _) herr
  have hPoint (x : α) : v x ^ 2 ≤ 2 * |u x - v x| ^ 2 + 2 * u x ^ 2 := by
    rw [sq_abs]
    nlinarith only [sq_nonneg (u x - v x + u x)]
  calc
    _ ≤ ∫ x, (2 * |u x - v x| ^ 2 + 2 * u x ^ 2) ∂μ :=
      integral_mono_ae hv ((hErrInt.const_mul 2).add (hu.const_mul 2))
        (Filter.Eventually.of_forall hPoint)
    _ = 2 * (∫ x, |u x - v x| ^ 2 ∂μ) + 2 * (∫ x, u x ^ 2 ∂μ) := by
      rw [integral_add (hErrInt.const_mul 2) (hu.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hErrBound (by norm_num)) le_rfl

private theorem regional_fractionalEnergy_sum_toReal_le {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {u v w : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d))) (hw : AEMeasurable w volume)
    (hu : u =ᵐ[volume] fun x => v x + w x)
    (hV : fractionalEnergy s D D v < ∞)
    (hW : fractionalEnergy s univ univ w < ∞) :
    (fractionalEnergy s D D u).toReal ≤
      2 * (fractionalEnergy s D D v).toReal + 2 * (fractionalEnergy s univ univ w).toReal := by
  let V := fractionalEnergy s D D v
  let W := fractionalEnergy s univ univ w
  have hWmono := fractionalEnergy_mono s w (subset_univ D) (subset_univ D)
  have hU : fractionalEnergy s D D u ≤ 2 * V + 2 * W := by
    rw [fractionalEnergy_congr_ae s D D hu]
    exact (fractionalEnergy_add_le_ae s D D hv hw).trans
      (add_le_add le_rfl (mul_le_mul_right hWmono _))
  have hVFin : 2 * V < ∞ := ENNReal.mul_lt_top (by norm_num) hV
  have hWFin : 2 * W < ∞ := ENNReal.mul_lt_top (by norm_num) hW
  calc
    _ ≤ (2 * V + 2 * W).toReal :=
      ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hVFin, hWFin⟩).ne hU
    _ = _ := by
      rw [ENNReal.toReal_add hVFin.ne hWFin.ne, ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num [V, W]

private theorem replacement_scaled_regional_bound {d : ℕ} {R s Ce Cr M Iu Iv Ev : ℝ}
    (hR : 0 < R) (hCe : 0 ≤ Ce)
    (hEv : Ev ≤ Ce * R ^ (-2 * s) * Iv)
    (hIv : Iv ≤ 2 * Cr * M * R ^ ((d : ℝ) + 2 * s) + 2 * Iu) :
    2 * Ev ≤ (4 * Ce * Cr) * (M * R ^ d) + (4 * Ce) * (R ^ (-2 * s) * Iu) := by
  have hRpow : R ^ (-2 * s) * R ^ ((d : ℝ) + 2 * s) = R ^ d := by
    rw [← Real.rpow_add hR, ← Real.rpow_natCast]
    congr 1
    ring
  calc
    _ ≤ 2 * (Ce * R ^ (-2 * s) * (2 * Cr * M * R ^ ((d : ℝ) + 2 * s) + 2 * Iu)) :=
      mul_le_mul_of_nonneg_left
        (hEv.trans (mul_le_mul_of_nonneg_left hIv (mul_nonneg hCe (Real.rpow_nonneg hR.le _))))
        (by norm_num)
    _ = 4 * Ce * Cr * (M * (R ^ (-2 * s) * R ^ ((d : ℝ) + 2 * s))) +
        4 * Ce * (R ^ (-2 * s) * Iu) := by ring
    _ = _ := by rw [hRpow]

/-- An actual one-phase minimum on a bounded InteractionLift carrier has a
regional energy budget on the half ball. The constant is chosen before the
stationary kernel, carrier, center, radius, phase coefficient, and minimizer.

This is a finite-carrier conditional helper: its comparison class is exactly
the same-exterior `InteractionLift` class in
`exists_interactionLift_harmonicReplacement_l2`. -/
theorem exists_interactionLift_onePhase_regional_energy_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lambda Lambda (fun _ => K0) →
        ∀ (Omega : Set (Space d)), IsOpen Omega → Bornology.IsBounded Omega →
          ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ Omega →
            ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s Omega),
              (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
              (∀ z : InteractionLift d s Omega,
                (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Omegaᶜ]
                  (u : Space d → ℝ) →
                (∫ y in (Omegaᶜ ×ˢ Omegaᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 u u y) +
                    M * (volume (Omega ∩ {x | 0 < u x})).toReal ≤
                  (∫ y in (Omegaᶜ ×ˢ Omegaᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 z z y) +
                    M * (volume (Omega ∩ {x | 0 < z x})).toReal) →
              fractionalEnergy s (ball x₀ (R / 2)) (ball x₀ (R / 2))
                  (u : Space d → ℝ) < ∞ ∧
                (fractionalEnergy s (ball x₀ (R / 2)) (ball x₀ (R / 2))
                  (u : Space d → ℝ)).toReal ≤
                  C * (M * R ^ d +
                    R ^ (-2 * s) *
                      (∫ x in ball x₀ R, ((u : Space d → ℝ) x) ^ 2)) := by
  obtain ⟨Creplace, hCreplace, hReplacement⟩ :=
    exists_interactionLift_harmonicReplacement_l2 hd hs0 hs1 hlambda
  obtain ⟨Ce, hCe, hCaccioppoli⟩ :=
    Elliptic.stationary_caccioppoli_l2_exists hd hs0 hs1 hlambda hLambda
  let U : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let CA : ℝ := 2 * U / lambda + 4 * Ce * Creplace
  let CB : ℝ := 4 * Ce
  let C : ℝ := CA + CB
  have hU : 0 < U := by
    exact unit_ball_volume_real_pos hd
  have hCA : 0 < CA := by dsimp [CA]; positivity
  have hCB : 0 < CB := by dsimp [CB]; positivity
  have hC : 0 < C := add_pos hCA hCB
  refine ⟨C, hC, ?_⟩
  intro K0 hK Omega hOmega hOmegaBounded x₀ R hR hballOmega M hM u hu hminimum
  obtain ⟨v, w, hext, hdiff, _, hform, _, _, hbudget, hl2⟩ :=
    hReplacement Lambda (fun _ => K0) hK hLambda 0 Omega hOmega
      hOmegaBounded x₀ R hR hballOmega M hM u hu hminimum
  let B : Set (Space d) := ball x₀ R
  let Bhalf : Set (Space d) := ball x₀ (R / 2)
  let wfun : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  let Ierr : ℝ := ∫ x : Space d, |(u : Space d → ℝ) x - v x| ^ 2
  let Iu : ℝ := ∫ x in B, ((u : Space d → ℝ) x) ^ 2
  let Iv : ℝ := ∫ x in B, v x ^ 2
  let Ew : ℝ≥0∞ := fractionalEnergy s Set.univ Set.univ wfun
  let Ev : ℝ≥0∞ := fractionalEnergy s Bhalf Bhalf (v : Space d → ℝ)
  let Eu : ℝ≥0∞ := fractionalEnergy s Bhalf Bhalf (u : Space d → ℝ)
  let A : ℝ := M * R ^ d
  let Bmass : ℝ := R ^ (-2 * s) * Iu
  have hBsubset : B ⊆ Omega := hballOmega
  have huLocal : MemLocalEnergy s B Set.univ (u : Space d → ℝ) := by
    exact u.localEnergy.mono hBsubset (Set.Subset.rfl)
  let hvB : InteractionLift d s B :=
    ⟨(v : Space d → ℝ), v.localEnergy.mono hBsubset (Set.Subset.rfl), v.tail⟩
  have hvExteriorNonneg :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bᶜ, 0 ≤ hvB x := by
    filter_upwards [hext, ae_restrict_of_ae hu] with x hx hxnonneg
    change 0 ≤ v x
    rw [hx]
    exact hxnonneg
  have hvNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ hvB x :=
    interactionLift_nonnegative_of_harmonic hd hs0 hK hlambda hLambda 0 B
      isOpen_ball isBounded_ball hvB hvExteriorNonneg hform
  obtain ⟨hEvFinite, hEvBound⟩ :=
    hCaccioppoli x₀ R hR K0 hK hvB hform hvNonneg
  have hEvFinite' : Ev < ∞ := by
    simpa only [Ev] using hEvFinite
  have hEvBound' : Ev.toReal ≤ Ce * R ^ (-2 * s) * Iv := by
    simpa only [Ev, Iv] using hEvBound
  have hwHs : MemHs s wfun := Hs.memHs_rep s (w : Hs d s)
  have hEwFinite : Ew < ∞ := by
    simpa only [Ew, wfun] using hwHs.2
  have hcoercivity :=
    hsEnergyForm_lower_bound hd hK hlambda hLambda 0 (w : Hs d s)
  have hcoercivity' : (lambda / 2) * Ew.toReal ≤
      hsEnergyForm (fun _ => K0) 0 (w : Hs d s) (w : Hs d s) := by
    simpa only [Ew, wfun] using hcoercivity
  have hzeroVolume :
      (volume (B ∩ {x | (u : Space d → ℝ) x = 0})).toReal ≤ R ^ d * U := by
    have hballFinite :
        (volume : Measure (Space d)) B ≠ ∞ :=
      (ball_volume_pos_finite x₀ hR).2.ne
    have hreal := ENNReal.toReal_mono hballFinite
      (measure_mono (inter_subset_left : B ∩ {x | (u : Space d → ℝ) x = 0} ⊆ B))
    change (volume (B ∩ {x | (u : Space d → ℝ) x = 0})).toReal ≤
      (volume : Measure (Space d)).real B at hreal
    rw [ball_volume_real_eq_radius_pow hd x₀ hR] at hreal
    simpa only [U, B] using hreal
  have hEwMass : lambda * Ew.toReal ≤ M * (R ^ d * U) := by
    calc
      lambda * Ew.toReal = 2 * ((lambda / 2) * Ew.toReal) := by ring
      _ ≤ 2 * hsEnergyForm (fun _ => K0) 0 (w : Hs d s) (w : Hs d s) :=
        mul_le_mul_of_nonneg_left hcoercivity' (by norm_num)
      _ ≤ M * (volume (B ∩ {x | (u : Space d → ℝ) x = 0})).toReal := hbudget
      _ ≤ M * (R ^ d * U) := mul_le_mul_of_nonneg_left hzeroVolume hM
  have hEwBound : Ew.toReal ≤ (M * (R ^ d * U)) / lambda :=
    (le_div_iff₀ hlambda).2 (by simpa [mul_comm] using hEwMass)
  have hEwScaled : 2 * Ew.toReal ≤ (2 * U / lambda) * A := by
    calc
      2 * Ew.toReal ≤ 2 * ((M * (R ^ d * U)) / lambda) :=
        mul_le_mul_of_nonneg_left hEwBound (by norm_num)
      _ = (2 * U / lambda) * A := by
        dsimp [A]
        ring
  have hhalfB : Bhalf ⊆ B := by
    dsimp [Bhalf, B]
    exact Metric.ball_subset_ball (by linarith only [hR])
  have hvSquareIntegrable :
      Integrable (fun x : Space d => hvB x ^ 2)
        ((volume : Measure (Space d)).restrict B) :=
    by simpa only [Real.norm_eq_abs, sq_abs] using hvB.localEnergy.2.1.integrable_sq
  have huSquareIntegrable :
      Integrable (fun x : Space d => ((u : Space d → ℝ) x) ^ 2)
        ((volume : Measure (Space d)).restrict B) :=
    by simpa only [Real.norm_eq_abs, sq_abs] using huLocal.2.1.integrable_sq
  have hIvBound : Iv ≤ 2 * Ierr + 2 * Iu :=
    replacement_integral_sq_le Measure.restrict_le_self huSquareIntegrable hvSquareIntegrable hl2.1
  have hIvBudget :
      Iv ≤ 2 * Creplace * M * R ^ ((d : ℝ) + 2 * s) + 2 * Iu := by
    calc
      Iv ≤ 2 * Ierr + 2 * Iu := hIvBound
      _ ≤ 2 * (Creplace * M * R ^ ((d : ℝ) + 2 * s)) + 2 * Iu :=
        add_le_add (mul_le_mul_of_nonneg_left hl2.2.2 (by norm_num)) le_rfl
      _ = 2 * Creplace * M * R ^ ((d : ℝ) + 2 * s) + 2 * Iu := by ring
  have hEvScaled : 2 * Ev.toReal ≤ (4 * Ce * Creplace) * A + (4 * Ce) * Bmass :=
    replacement_scaled_regional_bound (d := d) hR hCe.le hEvBound' hIvBudget
  have huSum : (u : Space d → ℝ) =ᵐ[volume] (fun x => hvB x + wfun x) := by
    filter_upwards [hdiff] with x hx
    dsimp [wfun, hvB]
    rw [hx]
    ring
  have hregionalBound : Eu.toReal ≤ 2 * Ev.toReal + 2 * Ew.toReal :=
    regional_fractionalEnergy_sum_toReal_le
      (by simpa only [Measure.restrict_univ] using hvB.localEnergy.1)
      hwHs.1.aemeasurable huSum hEvFinite' hEwFinite
  have hEuFinite : Eu < ∞ := by
    have hmono :
        fractionalEnergy s Bhalf Bhalf (u : Space d → ℝ) ≤
          fractionalEnergy s B Set.univ (u : Space d → ℝ) :=
      fractionalEnergy_mono s (u : Space d → ℝ) hhalfB (Set.subset_univ _)
    simpa only [Eu, Bhalf, B] using hmono.trans_lt huLocal.2.2
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hM (pow_nonneg hR.le _)
  have hIunonneg : 0 ≤ Iu := by
    exact integral_nonneg fun x => sq_nonneg ((u : Space d → ℝ) x)
  have hBmassNonneg : 0 ≤ Bmass := by
    dsimp [Bmass]
    exact mul_nonneg (Real.rpow_nonneg hR.le _) hIunonneg
  have hCA_C : CA ≤ C := by
    change CA ≤ CA + CB
    exact le_add_of_nonneg_right hCB.le
  have hCB_C : CB ≤ C := by
    change CB ≤ CA + CB
    exact le_add_of_nonneg_left hCA.le
  have hcoefficients :
      CA * A + CB * Bmass ≤ C * (A + Bmass) := by
    calc
      CA * A + CB * Bmass ≤ C * A + C * Bmass :=
        add_le_add
          (mul_le_mul_of_nonneg_right hCA_C hAnonneg)
          (mul_le_mul_of_nonneg_right hCB_C hBmassNonneg)
      _ = C * (A + Bmass) := by ring
  have htotal : Eu.toReal ≤ C * (A + Bmass) := by
    calc
      Eu.toReal ≤ 2 * Ev.toReal + 2 * Ew.toReal := hregionalBound
      _ ≤ ((4 * Ce * Creplace) * A + (4 * Ce) * Bmass) +
          (2 * U / lambda) * A := add_le_add hEvScaled hEwScaled
      _ = CA * A + CB * Bmass := by dsimp only [CA, CB]; ring
      _ ≤ C * (A + Bmass) := hcoefficients
  refine ⟨hEuFinite, ?_⟩
  simpa only [Eu, A, Bmass, Iu] using htotal

end MathLeanDirichletHeatKernelBounds.Internal
