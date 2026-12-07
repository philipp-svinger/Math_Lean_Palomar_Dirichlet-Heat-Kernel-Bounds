/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEnergyBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionTailBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unit-scale analytic budgets for an actual one-phase `InteractionLift` minimum.

The local bound is an input for a later normalized-profile application. The
energy and tail budgets below are derived from the actual minimum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

private theorem onePhase_weightedTailNorm_le_local_bound_add_tail_one
    {d : ℕ} {s : ℝ} (hs : 0 < s) (v : SpaceTime d → ℝ) (t M : ℝ)
    (hM : 0 ≤ M)
    (hlocal : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1),
      |v (t, x)| ≤ M) :
    weightedTailNorm s (fun x => v (t, x)) ≤
      ENNReal.ofReal (M * (volume : Measure (Space d)).real (ball 0 1)) +
        tail s 1 0 v t := by
  let B : Set (Space d) := ball 0 1
  let m : ℝ := (d : ℝ) + 2 * s
  let F : Space d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|v (t, x)| / (1 + ‖x‖) ^ m)
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have hnear : (∫⁻ x in B, F x) ≤
      ENNReal.ofReal (M * (volume : Measure (Space d)).real (ball 0 1)) := by
    calc
      _ ≤ ∫⁻ _x in B, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [hlocal] with x hx
        have hden : 1 ≤ (1 + ‖x‖) ^ m :=
          Real.one_le_rpow (by linarith only [norm_nonneg x]) hm
        have hfrac : |v (t, x)| / (1 + ‖x‖) ^ m ≤ M := by
          apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
          exact hx.trans (le_mul_of_one_le_right hM hden)
        exact ENNReal.ofReal_le_ofReal hfrac
      _ = ENNReal.ofReal M * (volume : Measure (Space d)) B := by simp
      _ = _ := by
        rw [ENNReal.ofReal_mul hM,
          ofReal_measureReal (measure_ball_lt_top.ne :
            (volume : Measure (Space d)) (ball 0 1) ≠ ∞)]
  have hfar : (∫⁻ x in Bᶜ, F x) ≤ tail s 1 0 v t := by
    have hpoint (x : Space d) (hx : x ∈ Bᶜ) :
        F x ≤ ENNReal.ofReal (|v (t, x)| / ‖x‖ ^ m) := by
      have hxnorm : 1 ≤ ‖x‖ := by
        exact le_of_not_gt (by
          simpa only [B, Set.mem_compl_iff, mem_ball, dist_zero_right] using hx)
      have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith) hm
      have hnormpow : 0 < ‖x‖ ^ m :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le hxnorm) _
      have hden : 0 < (1 + ‖x‖) ^ m :=
        Real.rpow_pos_of_pos (by positivity) _
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ hden hnormpow).2
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    calc
      _ ≤ ∫⁻ x in Bᶜ,
          ENNReal.ofReal (|v (t, x)| / ‖x‖ ^ m) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with x hx
        exact hpoint x hx
      _ = _ := by
        simp only [tail, Real.one_rpow, ENNReal.ofReal_one, one_mul,
          sub_zero, B, m]
  calc
    weightedTailNorm s (fun x => v (t, x)) =
        (∫⁻ x in B, F x) + ∫⁻ x in Bᶜ, F x :=
      (lintegral_add_compl F measurableSet_ball).symm
    _ ≤ _ := add_le_add hnear hfar

private theorem integral_le_measure_mul_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {H : ℝ}
    (hf : Integrable f μ) (hH : ∀ᵐ x ∂μ, f x ≤ H) :
    (∫ x, f x ∂μ) ≤ H * μ.real univ := by
  calc
    _ ≤ ∫ _, H ∂μ := integral_mono_ae hf (integrable_const H) hH
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

private theorem onePhase_square_mass_le
    {d : ℕ} {x₀ : Space d} {R H : ℝ} {u : Space d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball x₀ R)))
    (hbound : ∀ᵐ x ∂volume.restrict (ball x₀ R), |u x| ≤ H) :
    IntegrableOn (fun x => u x ^ 2) (ball x₀ R) volume ∧
      (∫ x in ball x₀ R, u x ^ 2) ≤ H ^ 2 * (volume : Measure (Space d)).real (ball x₀ R) := by
  let : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have huSq := hu.integrable_sq
  refine ⟨huSq, ?_⟩
  simpa only [Measure.real_def, Measure.restrict_apply_univ] using
    integral_le_measure_mul_bound huSq (hbound.mono fun x hx => by
      rw [← sq_abs (u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)

/-- A unit-scale normalized one-phase minimum has uniform energy and tail
budgets. The constant depends only on dimension, order, and ellipticity; it is
chosen before the kernel, carrier, phase coefficient, minimizer, and local
bound. -/
theorem exists_onePhase_normalized_energy_tail_budgets
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lambda Lambda (fun _ => K0) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ball (0 : Space d) 2 ⊆ D →
          ∀ (M : ℝ), 0 ≤ M → M ≤ 1 →
            ∀ (u : InteractionLift d s D),
              (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
              (∀ z : InteractionLift d s D,
                (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                  (u : Space d → ℝ) →
                (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 u u y) +
                    M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
                  (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 z z y) +
                    M * (volume (D ∩ {x | 0 < (z : Space d → ℝ) x})).toReal) →
              ∀ (H : ℝ), 0 ≤ H →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict
                    (ball (0 : Space d) 2),
                  |(u : Space d → ℝ) x| ≤ H) →
                (fractionalEnergy s (ball 0 1) (ball 0 1)
                    (u : Space d → ℝ) < ∞ ∧
                  (fractionalEnergy s (ball 0 1) (ball 0 1)
                    (u : Space d → ℝ)).toReal ≤ C * (1 + H ^ 2)) ∧
                (IntegrableOn (fun x : Space d => ((u : Space d → ℝ) x) ^ 2)
                    (ball 0 1) volume ∧
                  (∫ x in ball 0 1, ((u : Space d → ℝ) x) ^ 2) ≤ C * H ^ 2) ∧
                (tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0 < ∞ ∧
                  (tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal ≤
                    C * (1 + H)) ∧
                (weightedTailNorm s (u : Space d → ℝ) < ∞ ∧
                  (weightedTailNorm s (u : Space d → ℝ)).toReal ≤ C * (1 + H)) := by
  obtain ⟨Ce, hCe, hEnergyFactory⟩ :=
    exists_interactionLift_onePhase_regional_energy_bound
      hd hs0 hs1 hlambda hLambda
  obtain ⟨Ct, hCt, hTailFactory⟩ :=
    exists_interactionLift_onePhase_tail_bound
      hd hs0 hs1 hlambda hLambda
  let U1 : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let U2 : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 2)
  have hU1 : 0 < U1 := unit_ball_volume_real_pos hd
  have hU2 : 0 < U2 := by
    dsimp [U2]
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d) (by norm_num : (0 : ℝ) < 2)]
    positivity
  let a : ℝ := (2 : ℝ) ^ (-2 * s)
  let E0 : ℝ := Ce * (2 : ℝ) ^ d
  let E2 : ℝ := Ce * a * U2
  let T0 : ℝ := Ct * max (1 : ℝ) U1
  let W0 : ℝ := U1 + T0
  let C : ℝ := 1 + E0 + E2 + W0
  have ha : 0 < a := by
    dsimp [a]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hE0 : 0 < E0 := by
    dsimp [E0]
    exact mul_pos hCe (by positivity)
  have hE2 : 0 < E2 := by
    dsimp [E2]
    exact mul_pos (mul_pos hCe ha) hU2
  have hT0 : 0 < T0 := by
    dsimp [T0]
    exact mul_pos hCt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hW0 : 0 < W0 := by
    dsimp [W0]
    exact add_pos hU1 hT0
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hE0leC : E0 ≤ C := by dsimp [C]; linarith
  have hE2leC : E2 ≤ C := by dsimp [C]; linarith
  have hT0leC : T0 ≤ C := by
    have hT0W0 : T0 ≤ W0 := by dsimp [W0]; linarith
    exact hT0W0.trans (by dsimp [C]; linarith)
  have hW0leC : W0 ≤ C := by dsimp [C]; linarith
  have hU1leC : U1 ≤ C := by
    have hU1W0 : U1 ≤ W0 := by dsimp [W0]; linarith
    exact hU1W0.trans hW0leC
  refine ⟨C, hC, ?_⟩
  intro K0 hK D hD hDb hballD M hM hM1 u hu hminimum H hH hlocal
  let B1 : Set (Space d) := ball (0 : Space d) 1
  let B2 : Set (Space d) := ball (0 : Space d) 2
  have hB1B2 : B1 ⊆ B2 := by
    dsimp [B1, B2]
    exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)
  have hB1D : B1 ⊆ D := hB1B2.trans hballD
  have hLocalB1 : MemLocalEnergy s B1 B1 (u : Space d → ℝ) :=
    u.localEnergy.mono hB1D (Set.subset_univ _)
  have hLocalB2 : MemLocalEnergy s B2 B2 (u : Space d → ℝ) :=
    u.localEnergy.mono hballD (Set.subset_univ _)
  let : IsFiniteMeasure (volume.restrict B1) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hlocalB1 := ae_restrict_of_ae_restrict_of_subset hB1B2 hlocal
  obtain ⟨hB1SqIntegrable, hB1SquareBound⟩ := onePhase_square_mass_le hLocalB1.2.1 hlocalB1
  have hB2SquareBound := (onePhase_square_mass_le hLocalB2.2.1 hlocal).2
  have hB1IntegrableOn := integrableOn_ball_of_memLocalEnergy (by norm_num : (0 : ℝ) < 1) hLocalB1
  have hB1MassBound : (∫ x in B1, (u : Space d → ℝ) x) ≤ H * U1 := by
    simpa only [B1, U1, Measure.real_def, Measure.restrict_apply_univ] using
      integral_le_measure_mul_bound hB1IntegrableOn
        (hlocalB1.mono fun _ hx => (le_abs_self _).trans hx)
  have hEnergy := hEnergyFactory K0 hK D hD hDb (0 : Space d) 2
    (by norm_num : (0 : ℝ) < 2) hballD M hM u hu hminimum
  have hEnergyB1 :
      fractionalEnergy s B1 B1 (u : Space d → ℝ) < ∞ ∧
        (fractionalEnergy s B1 B1 (u : Space d → ℝ)).toReal ≤
          Ce * (M * (2 : ℝ) ^ d + a * (∫ x in B2, ((u : Space d → ℝ) x) ^ 2)) := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, B1, B2, a] using hEnergy
  have hTail := hTailFactory K0 hK D hD hDb (0 : Space d) 1
    (by norm_num : (0 : ℝ) < 1)
    ((ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)).trans hballD) M hM u hu hminimum
  have hsqrtM : Real.sqrt M ≤ 1 := by
    nlinarith [Real.sqrt_nonneg M, Real.sq_sqrt hM]
  have htailSimplified :
      (tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal ≤
        Ct * (Real.sqrt M + (∫ x in B1, (u : Space d → ℝ) x)) := by
    simpa only [Real.one_rpow, one_mul, mul_one, B1] using hTail.2
  have htailMass := htailSimplified.trans
    (mul_le_mul_of_nonneg_left (add_le_add hsqrtM hB1MassBound) hCt.le)
  have hmaxFactor : 1 + H * U1 ≤ max (1 : ℝ) U1 * (1 + H) := by
    rw [mul_add, mul_one, mul_comm (max (1 : ℝ) U1) H]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hH)
  have htailByT0 : (tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal ≤
      T0 * (1 + H) :=
    htailMass.trans (by
      simpa only [T0, mul_assoc] using mul_le_mul_of_nonneg_left hmaxFactor hCt.le)
  have htailLinear :
      (tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal ≤
        C * (1 + H) :=
    htailByT0.trans (mul_le_mul_of_nonneg_right hT0leC (by linarith))
  have hweightedENN : weightedTailNorm s (u : Space d → ℝ) ≤
      ENNReal.ofReal (H * U1) +
        tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0 := by
    exact onePhase_weightedTailNorm_le_local_bound_add_tail_one hs0
      (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0 H hH hlocalB1
  have hweightedFinite : weightedTailNorm s (u : Space d → ℝ) < ∞ :=
    lt_of_le_of_lt hweightedENN
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hTail.1⟩)
  have hweightedToReal :
      (weightedTailNorm s (u : Space d → ℝ)).toReal ≤
        H * U1 + (tail s 1 0
          (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal := by
    have hsumFinite : ENNReal.ofReal (H * U1) +
        tail s 1 0 (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0 < ∞ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hTail.1⟩
    have hmono := ENNReal.toReal_mono hsumFinite.ne hweightedENN
    rw [ENNReal.toReal_add ENNReal.ofReal_lt_top.ne hTail.1.ne,
      ENNReal.toReal_ofReal (mul_nonneg hH hU1.le)] at hmono
    exact hmono
  have hweightedLinear :
      (weightedTailNorm s (u : Space d → ℝ)).toReal ≤ C * (1 + H) := by
    have hHmass : H * U1 ≤ U1 * (1 + H) := by nlinarith [hU1.le]
    calc
      _ ≤ H * U1 + T0 * (1 + H) :=
        hweightedToReal.trans (add_le_add le_rfl htailByT0)
      _ ≤ U1 * (1 + H) + T0 * (1 + H) :=
        add_le_add hHmass le_rfl
      _ = W0 * (1 + H) := by dsimp [W0]; ring
      _ ≤ C * (1 + H) :=
        mul_le_mul_of_nonneg_right hW0leC (by linarith)
  have hEnergyLinear :
      (fractionalEnergy s B1 B1 (u : Space d → ℝ)).toReal ≤ C * (1 + H ^ 2) := by
    have henergySmall :
        Ce * (M * (2 : ℝ) ^ d + a *
          (∫ x in B2, ((u : Space d → ℝ) x) ^ 2)) ≤
        E0 + E2 * H ^ 2 := by
      calc
        _ ≤ Ce * ((2 : ℝ) ^ d + a * (H ^ 2 * U2)) := by
          apply mul_le_mul_of_nonneg_left _ hCe.le
          exact add_le_add
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ (2 : ℝ) ^ d))
            (mul_le_mul_of_nonneg_left hB2SquareBound ha.le)
        _ = E0 + E2 * H ^ 2 := by dsimp [E0, E2, a]; ring
    calc
      _ ≤ Ce * (M * (2 : ℝ) ^ d + a *
          (∫ x in B2, ((u : Space d → ℝ) x) ^ 2)) := hEnergyB1.2
      _ ≤ E0 + E2 * H ^ 2 := henergySmall
      _ ≤ C + C * H ^ 2 := by
        exact add_le_add hE0leC
          (mul_le_mul_of_nonneg_right hE2leC (sq_nonneg H))
      _ = C * (1 + H ^ 2) := by ring
  refine ⟨⟨hEnergyB1.1, hEnergyLinear⟩,
    ⟨⟨?_, ?_⟩, ⟨⟨hTail.1, htailLinear⟩,
      ⟨hweightedFinite, hweightedLinear⟩⟩⟩⟩
  · exact hB1SqIntegrable
  · calc
      _ ≤ H ^ 2 * U1 := hB1SquareBound
      _ = U1 * H ^ 2 := by ring
      _ ≤ C * H ^ 2 := mul_le_mul_of_nonneg_right hU1leC (sq_nonneg H)

end MathLeanDirichletHeatKernelBounds.Internal
