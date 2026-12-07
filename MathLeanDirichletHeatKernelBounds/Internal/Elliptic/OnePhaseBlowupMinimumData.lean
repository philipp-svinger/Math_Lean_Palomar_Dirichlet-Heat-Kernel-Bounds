/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarnackNormalization
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite continuous specialization of the one-phase blow-up setup:
Harnack normalization supplies the actual point and profile data, and affine
transport supplies its actual same-exterior minimum on the normalized ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- The selected one-phase blow-up has an actual normalized interaction lift
on `B₂`, with its literal same-exterior minimum and the penalty coefficient
produced by spatial rescaling. -/
theorem exists_onePhase_blowup_minimum_data
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (Space d)) (_hDopen : IsOpen D)
        (_hDbounded : Bornology.IsBounded D)
        (_hunit : Metric.closedBall (0 : Space d) 1 ⊆ D)
        (M : ℝ) (_hM : 0 ≤ M)
        (K0 : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
        (u : Variational.InteractionLift d s D)
        (_hminimum : ∀ w : Variational.InteractionLift d s D,
          (w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K0) 0
              (u : Space d → ℝ) (u : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (u : Space d → ℝ) x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (w : Space d → ℝ) (w : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (w : Space d → ℝ) x})).toReal)
        (_hu_cont : ContinuousOn (u : Space d → ℝ)
          (Metric.closedBall (0 : Space d) 1))
        (_hu_nonneg : ∀ q : Space d, 0 ≤ (u : Space d → ℝ) q)
        (_hu_zero : (u : Space d → ℝ) 0 = 0)
        (p : Space d) (_hp : p ∈ Metric.ball 0 (1 / 8 : ℝ))
        (_hp_pos : 0 < (u : Space d → ℝ) p),
        ∃ y z : Space d, ∃ rho : ℝ, ∃ hrho : 0 < rho,
          ∃ zeta : Space d,
          rho ≤ 1 ∧
          0 < (u : Space d → ℝ) z ∧
          (u : Space d → ℝ) p ≤ C * (u : Space d → ℝ) z ∧
          ‖zeta‖ = 1 / 2 ∧
          zeta = rho⁻¹ • (z - y) ∧
          ∃ v : Variational.InteractionLift d s
              (Metric.ball (0 : Space d) 2),
            (∀ q : Space d,
              (v : Space d → ℝ) q =
                ((u : Space d → ℝ) z)⁻¹ *
                  (u : Space d → ℝ) (y + rho • q)) ∧
            (v : Space d → ℝ) 0 = 0 ∧
            (v : Space d → ℝ) zeta = 1 ∧
            (∀ q : Space d, 0 ≤ (v : Space d → ℝ) q) ∧
            (∀ q ∈ Metric.ball (0 : Space d) 2,
              (v : Space d → ℝ) q ≤ C) ∧
            ContinuousOn (v : Space d → ℝ)
              (Metric.closedBall (0 : Space d) 2) ∧
            ∀ w : Variational.InteractionLift d s
                (Metric.ball (0 : Space d) 2),
              (w : Space d → ℝ) =ᵐ[volume.restrict
                  (Metric.ball (0 : Space d) 2)ᶜ]
                (v : Space d → ℝ) →
              (∫ q in ((Metric.ball (0 : Space d) 2)ᶜ ×ˢ
                  (Metric.ball (0 : Space d) 2)ᶜ)ᶜ,
                energyIntegrand
                  (rescaleKernel (fun _ : ℝ => K0) s 0 y rho
                    hrho (LinearIsometryEquiv.refl ℝ (Space d)))
                  0 (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  (M * (((u : Space d → ℝ) z)⁻¹) ^ 2 *
                    rho ^ (2 * s)) *
                    (volume (Metric.ball (0 : Space d) 2 ∩
                      {q | 0 < (v : Space d → ℝ) q})).toReal ≤
                (∫ q in ((Metric.ball (0 : Space d) 2)ᶜ ×ˢ
                    (Metric.ball (0 : Space d) 2)ᶜ)ᶜ,
                  energyIntegrand
                    (rescaleKernel (fun _ : ℝ => K0) s 0 y rho
                      hrho (LinearIsometryEquiv.refl ℝ (Space d)))
                    0 (w : Space d → ℝ) (w : Space d → ℝ) q) +
                    (M * (((u : Space d → ℝ) z)⁻¹) ^ 2 *
                      rho ^ (2 * s)) *
                      (volume (Metric.ball (0 : Space d) 2 ∩
                        {q | 0 < (w : Space d → ℝ) q})).toReal := by
  obtain ⟨C, hC, hnormalize⟩ :=
    exists_onePhase_harnack_normalized_profile
      hd hs hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro D hDopen hDbounded hunit M hM K0 hK u hminimum hu_cont
    hu_nonneg hu_zero p hp hp_pos
  obtain ⟨x, y, r, _, _, hrEq, hr, h3r, _, _, _, _, _, _, hprofile⟩ :=
    hnormalize D hDopen hDbounded hunit M hM K0 hK u hminimum hu_cont
      hu_nonneg hu_zero p hp hp_pos
  let rho : ℝ := r / 4
  let z : Space d := (1 / 8 : ℝ) • x + (7 / 8 : ℝ) • y
  let zeta : Space d := rho⁻¹ • (z - y)
  have hprofile' := hprofile
  dsimp only [rho, z, zeta] at hprofile'
  rcases hprofile' with ⟨hrho, _, _, _, huz_pos, _, hp_bound,
    hzeta_norm, hnorm_zero, hnorm_zeta, hnorm_local⟩
  have hrho_le_one : rho ≤ 1 := by
    dsimp [rho]
    have hxnorm : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith only [h3r, hxnorm]
  have hradius : 2 * rho = r / 2 := by
    dsimp [rho]
    ring
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine y rho hrho O
  let Dsmall : Set (Space d) := Metric.ball y (2 * rho)
  let rawNorm : Space d → ℝ := fun q =>
    ((u : Space d → ℝ) z)⁻¹ *
      (u : Space d → ℝ) (y + rho • q)
  let a : ℝ := ((u : Space d → ℝ) z)⁻¹
  have hy_norm : ‖y‖ ≤ ‖x‖ + r := by
    calc
      ‖y‖ = dist y 0 := by simp
      _ ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ = dist x y + ‖x‖ := by rw [dist_comm y x]; simp
      _ = ‖x‖ + r := by rw [← hrEq]; ring
  have hsmall_subset : Dsmall ⊆ D := by
    intro q hq
    have hqy : dist q y < r / 2 := by
      have hqy' := Metric.mem_ball.mp hq
      rw [hradius] at hqy'
      exact hqy'
    have hq_norm_le : ‖q‖ ≤ ‖y‖ + dist q y := by
      calc
        ‖q‖ = dist q 0 := by simp
        _ ≤ dist q y + dist y 0 := dist_triangle q y 0
        _ = ‖y‖ + dist q y := by simp [add_comm]
    have hq_norm_lt : ‖q‖ < ‖x‖ + 3 * r / 2 := by
      linarith only [hq_norm_le, hy_norm, hqy]
    have hq_norm_lt_one : ‖q‖ < 1 := by
      have hxnorm : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith only [hq_norm_lt, h3r, hr, hxnorm]
    have hq_unit : q ∈ Metric.closedBall (0 : Space d) 1 := by
      apply Metric.mem_closedBall.mpr
      simpa only [dist_zero_right] using hq_norm_lt_one.le
    exact hunit hq_unit
  have ha : 0 < a := inv_pos.mpr huz_pos
  have htransport :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlambda hLambda
      D Dsmall hDopen hDbounded Metric.isOpen_ball.measurableSet
      hsmall_subset M u 0 y rho hrho O 0 hminimum a ha
  have hpreimage : S ⁻¹' Dsmall = Metric.ball (0 : Space d) 2 := by
    have hcenter : spatialAffine y rho hrho O (0 : Space d) = y := by
      simp [spatialAffine_apply, O]
    simpa only [S, Dsmall, hcenter, mul_comm] using
      (spatialAffine_preimage_ball y rho hrho O (0 : Space d) 2)
  rw [hpreimage] at htransport
  obtain ⟨v, hvraw, hvminimum⟩ := htransport
  have hvformula : ∀ q : Space d, (v : Space d → ℝ) q = rawNorm q := by
    intro q
    simpa [rawNorm, a, S, spatialAffine_apply, O] using hvraw q
  have hnorm_zero' : rawNorm 0 = 0 := by
    simpa [rawNorm, rho, z] using hnorm_zero
  have hnorm_zeta' : rawNorm zeta = 1 := by
    simpa [rawNorm, rho, z, zeta] using hnorm_zeta
  have hnorm_local' : ∀ q ∈ Metric.ball (0 : Space d) 2,
      0 ≤ rawNorm q ∧ rawNorm q ≤ C := by
    intro q hq
    simpa [rawNorm, rho, z] using hnorm_local q hq
  have hS_formula : ∀ q : Space d, S q = y + rho • q := by
    intro q
    simp [S, spatialAffine_apply, O]
  have hmaps : MapsTo S (Metric.closedBall (0 : Space d) 2)
      (Metric.closedBall (0 : Space d) 1) := by
    intro q hq
    have hq_norm : ‖q‖ ≤ 2 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp hq
    rw [Metric.mem_closedBall, dist_zero_right, hS_formula]
    apply (norm_add_le y (rho • q)).trans
    rw [norm_smul, Real.norm_of_nonneg hrho.le]
    nlinarith only [h3r, hy_norm, mul_le_mul_of_nonneg_left hq_norm hrho.le, hradius,
      norm_nonneg x, hr]
  have hcont_v : ContinuousOn (v : Space d → ℝ) (Metric.closedBall (0 : Space d) 2) := by
    rw [funext hvformula]
    have hcont := hu_cont.comp S.continuous.continuousOn hmaps
    have hamplitude : ContinuousOn (fun _ : Space d => a) (Metric.closedBall (0 : Space d) 2) :=
      continuousOn_const
    simpa only [rawNorm, a, Pi.mul_def, Function.comp_apply, hS_formula] using hamplitude.mul hcont
  refine ⟨y, z, rho, hrho, zeta, hrho_le_one, huz_pos, hp_bound,
    hzeta_norm, rfl, v, hvformula, ?_, ?_, ?_, ?_, hcont_v,
    ?_⟩
  · rw [hvformula 0]
    exact hnorm_zero'
  · rw [hvformula zeta]
    exact hnorm_zeta'
  · intro q
    rw [hvformula q]
    exact mul_nonneg (inv_nonneg.mpr huz_pos.le)
      (hu_nonneg (y + rho • q))
  · intro q hq
    rw [hvformula q]
    exact (hnorm_local' q hq).2
  · intro w hext
    simpa only [timeAffine_apply, zero_mul, zero_add, a] using hvminimum w hext

end MathLeanDirichletHeatKernelBounds.Internal
