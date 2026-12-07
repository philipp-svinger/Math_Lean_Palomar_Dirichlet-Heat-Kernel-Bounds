/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEnergyBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A scale-correct regional energy bound at an actual zero of a bounded
finite-interaction one-phase minimum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

/-- A bounded finite-interaction one-phase minimum has regional energy growth
at a raw zero, with the scale-correct power of the radius. The same-exterior
minimum and its pointwise representative are explicit in the hypotheses. -/
theorem onePhase_bounded_minimizer_freeBoundary_energy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ (u : InteractionLift d s D),
            (∀ z : InteractionLift d s D,
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                  energyIntegrand (fun _ => K0) 0 u u q) +
                  M * (volume (D ∩ {x | 0 < u x})).toReal ≤
                (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                  energyIntegrand (fun _ => K0) 0 z z q) +
                  M * (volume (D ∩ {x | 0 < z x})).toReal) →
            (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D →
            (u : Space d → ℝ) 0 = 0 →
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
              fractionalEnergy s (ball (0 : Space d) r) (ball (0 : Space d) r)
                  (u : Space d → ℝ) < ∞ ∧
                (fractionalEnergy s (ball (0 : Space d) r)
                  (ball (0 : Space d) r) (u : Space d → ℝ)).toReal ≤ A * r ^ d := by
  obtain ⟨Ccs, hCcs, hcsFactory⟩ :=
    onePhase_bounded_minimizer_raw_cs_exists hd hs hs1 hlower hupper M hM
  obtain ⟨Ce, hCe, henergyFactory⟩ :=
    exists_interactionLift_onePhase_regional_energy_bound
      hd hs hs1 hlower hupper
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let A : ℝ := Ce * (M + Ccs ^ 2 * V) * (2 : ℝ) ^ d
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos hCe
        (add_pos_of_nonneg_of_pos hM (mul_pos (pow_pos hCcs 2) hV)))
      (pow_pos (by norm_num : (0 : ℝ) < 2) d)
  refine ⟨A, hA, ?_⟩
  intro K0 hK htrans D hD hDb hunit u hminimum hu hcont hu0 r hr hrle
  let R : ℝ := 2 * r
  let B : Set (Space d) := ball (0 : Space d) R
  have hR : 0 < R := by
    dsimp [R]
    exact mul_pos (by norm_num : (0 : ℝ) < 2) hr
  have hRle : R ≤ (1 / 2 : ℝ) := by
    dsimp [R]
    calc
      2 * r ≤ 2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hrle (by norm_num)
      _ = 1 / 2 := by norm_num
  have hRhalf : R / 2 = r := by
    dsimp [R]
    ring
  have hballD : B ⊆ D := by
    intro x hx
    apply hunit
    apply mem_closedBall.mpr
    exact (mem_ball.mp hx).le.trans (hRle.trans (by norm_num))
  have hhalfSubset : B ⊆ ball (0 : Space d) (1 / 2 : ℝ) := by
    intro x hx
    exact ball_subset_ball hRle hx
  have h0half : (0 : Space d) ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)
  have hnonneg : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (u : Space d → ℝ) x :=
    Filter.Eventually.of_forall fun x => (hu x).1
  have henergyBudget :=
    henergyFactory K0 hK D hD hDb (0 : Space d) R hR hballD M hM u hnonneg hminimum
  rw [hRhalf] at henergyBudget
  have hcs := hcsFactory K0 hK htrans D hD hDb hunit u hminimum hu hcont
  have hlocal : MemLocalEnergy s B Set.univ (u : Space d → ℝ) :=
    u.localEnergy.mono hballD (Set.Subset.rfl)
  have hballFinite : (volume : Measure (Space d)) B ≠ ∞ :=
    (ball_volume_pos_finite (0 : Space d) hR).2.ne
  let μB : Measure (Space d) := (volume : Measure (Space d)).restrict B
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hballFinite
  have huSqIntegrable : Integrable
      (fun x : Space d => ((u : Space d → ℝ) x) ^ 2) μB := by
    simpa only [Real.norm_eq_abs, sq_abs] using hlocal.2.1.integrable_sq
  have hconstantIntegrable : Integrable
      (fun _ : Space d => (Ccs * R ^ s) ^ 2) μB := integrable_const _
  have hpoint : ∀ᵐ x ∂μB,
      ((u : Space d → ℝ) x) ^ 2 ≤ (Ccs * R ^ s) ^ 2 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hxhalf : x ∈ ball (0 : Space d) (1 / 2 : ℝ) := hhalfSubset hx
    have hholder : |(u : Space d → ℝ) x| ≤ Ccs * ‖x‖ ^ s := by
      simpa [hu0] using hcs x hxhalf 0 h0half
    have hxnorm : ‖x‖ < R := by
      simpa only [dist_eq_norm, sub_zero] using (mem_ball.mp hx)
    have hrpow : ‖x‖ ^ s ≤ R ^ s :=
      Real.rpow_le_rpow (norm_nonneg x) hxnorm.le hs.le
    have hpointAbs : |(u : Space d → ℝ) x| ≤ Ccs * R ^ s := by
      calc
        |(u : Space d → ℝ) x| ≤ Ccs * ‖x‖ ^ s := hholder
        _ ≤ Ccs * R ^ s := mul_le_mul_of_nonneg_left hrpow hCcs.le
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg ((u : Space d → ℝ) x))
        (mul_nonneg hCcs.le (Real.rpow_nonneg hR.le s))).2 hpointAbs
  have hIbound :
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
        (Ccs * R ^ s) ^ 2 * (volume : Measure (Space d)).real B := by
    calc
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
          ∫ x in B, (Ccs * R ^ s) ^ 2 :=
        integral_mono_ae huSqIntegrable hconstantIntegrable hpoint
      _ = (Ccs * R ^ s) ^ 2 * (volume : Measure (Space d)).real B := by
        simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
        exact mul_comm _ _
  have hvolume : (volume : Measure (Space d)).real B = R ^ d * V := by
    dsimp [B, V]
    exact ball_volume_real_eq_radius_pow hd 0 hR
  have hIboundVolume :
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
        (Ccs * R ^ s) ^ 2 * (R ^ d * V) := by
    calc
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
          (Ccs * R ^ s) ^ 2 * (volume : Measure (Space d)).real B := hIbound
      _ = (Ccs * R ^ s) ^ 2 * (R ^ d * V) := by rw [hvolume]
  have hCspow : (Ccs * R ^ s) ^ 2 = Ccs ^ 2 * R ^ (2 * s) := by
    calc
      (Ccs * R ^ s) ^ 2 = Ccs ^ 2 * (R ^ s) ^ 2 := by ring
      _ = Ccs ^ 2 * R ^ (2 * s) := by
        rw [show (R ^ s) ^ 2 = R ^ s * R ^ s by ring,
          ← Real.rpow_add hR]
        congr 1
        ring_nf
  have hRcancel : R ^ (-2 * s) * R ^ (2 * s) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : -2 * s + 2 * s = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hIcancel : R ^ (-2 * s) *
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤ Ccs ^ 2 * V * R ^ d := by
    calc
      R ^ (-2 * s) * (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
          R ^ (-2 * s) * ((Ccs * R ^ s) ^ 2 * (R ^ d * V)) :=
        mul_le_mul_of_nonneg_left hIboundVolume (Real.rpow_nonneg hR.le _)
      _ = Ccs ^ 2 * (R ^ (-2 * s) * R ^ (2 * s)) * V * R ^ d := by
        rw [hCspow]
        ring
      _ = Ccs ^ 2 * V * R ^ d := by
        rw [hRcancel]
        ring
  have hsum : M * R ^ d + R ^ (-2 * s) *
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
        (M + Ccs ^ 2 * V) * R ^ d := by
    calc
      M * R ^ d + R ^ (-2 * s) *
          (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤
          M * R ^ d + Ccs ^ 2 * V * R ^ d := add_le_add le_rfl hIcancel
      _ = (M + Ccs ^ 2 * V) * R ^ d := by ring
  have hRpow : R ^ d = (2 : ℝ) ^ d * r ^ d := by
    dsimp [R]
    rw [mul_pow]
  refine ⟨henergyBudget.1, ?_⟩
  calc
    (fractionalEnergy s (ball (0 : Space d) r) (ball (0 : Space d) r)
        (u : Space d → ℝ)).toReal ≤
        Ce * (M * R ^ d + R ^ (-2 * s) *
          (∫ x in B, ((u : Space d → ℝ) x) ^ 2)) := henergyBudget.2
    _ ≤ Ce * ((M + Ccs ^ 2 * V) * R ^ d) :=
      mul_le_mul_of_nonneg_left hsum hCe.le
    _ = A * r ^ d := by
      dsimp [A]
      rw [hRpow]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
