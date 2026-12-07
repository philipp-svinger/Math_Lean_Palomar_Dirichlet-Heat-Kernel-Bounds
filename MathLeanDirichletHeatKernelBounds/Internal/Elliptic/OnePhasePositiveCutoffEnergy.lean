/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryFullHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth cutoff energy in the positive phase

Interior Harnack and stationary Caccioppoli bound the global fractional energy of the cutoff at
radius `1/32` by a structural constant times `u(0)^2`.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Variational Elliptic
open scoped ENNReal Topology

private theorem integral_sq_le_ball_volume_mul {d : ℕ} {r : ℝ} {x₀ : Space d}
    {u : Space d → ℝ} {M : ℝ} (hu : MemLp u 2 (volume.restrict (Metric.ball x₀ r)))
    (h : ∀ x ∈ Metric.ball x₀ r, u x ^ 2 ≤ M) :
    (∫ x in Metric.ball x₀ r, u x ^ 2) ≤
      (volume : Measure (Space d)).real (Metric.ball x₀ r) * M := by
  let μ : Measure (Space d) := volume.restrict (Metric.ball x₀ r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huSq : Integrable (fun x => u x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.integrable_sq
  have hPoint : ∀ᵐ x ∂μ, u x ^ 2 ≤ M := (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono h
  simpa only [μ, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ] using
    integral_mono_ae huSq (integrable_const M) hPoint

private theorem onePhase_cutoff_energy_scalar {E F A B M N V W H R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : F ≤ 2 * E + B * N) (hE : E ≤ A * M)
    (hM : M ≤ V * (H ^ 2 * R ^ 2)) (hN : N ≤ W * (H ^ 2 * R ^ 2)) :
    F ≤ (H ^ 2 * (2 * A * V + B * W) + 1) * R ^ 2 := by
  calc
    F ≤ 2 * (A * (V * (H ^ 2 * R ^ 2))) + B * (W * (H ^ 2 * R ^ 2)) :=
      hF.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hM hA)) (by norm_num))
        (mul_le_mul_of_nonneg_left hN hB))
    _ = (H ^ 2 * (2 * A * V + B * W)) * R ^ 2 := by ring
    _ ≤ _ := by nlinarith only [sq_nonneg R]

/-- An actual positive-phase minimum has a globally finite cutoff with the
quadratic energy bound supplied by stationary Harnack and Caccioppoli. The
structural constant is chosen before the static kernel, domain, phase
coefficient, and minimizer. -/
theorem onePhase_positive_ball_cutoff_energy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
        Metric.ball (0 : Space d) 4 ⊆ D →
      ∀ M : ℝ, 0 ≤ M →
      ∀ u : InteractionLift d s D,
        (∀ v : InteractionLift d s D,
          (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
              (u : Space d → ℝ) →
            (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ => K0) 0 u u z) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ => K0) 0 v v z) +
                M * (volume (D ∩ {x | 0 < v x})).toReal) →
        (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (Metric.ball (0 : Space d) 4), 0 < u x) →
        ContinuousOn (u : Space d → ℝ) (Metric.ball (0 : Space d) 1) →
        MemHs s (fun x => ballCutoff (0 : Space d) (1 / 32) (by norm_num) x * u x) ∧
        fractionalEnergy s Set.univ Set.univ
            (fun x => ballCutoff (0 : Space d) (1 / 32) (by norm_num) x * u x) <
          ∞ ∧
        (fractionalEnergy s Set.univ Set.univ
            (fun x => ballCutoff (0 : Space d) (1 / 32) (by norm_num) x * u x)).toReal ≤
          C * (u 0) ^ 2 := by
  obtain ⟨CH, hCH, hHarnackFactory⟩ :=
    elliptic_stationary_full_harnack_exists hd hs0 hs1 hlower hupper
  obtain ⟨CA, hCA, hCaccioppoliFactory⟩ :=
    stationary_caccioppoli_l2_exists hd hs0 hs1 hlower hupper
  obtain ⟨Ccut, hCcut, hCutoffFactory⟩ :=
    ballCutoff_regional_energy_bound hd hs0 hs1
  let V18 : ℝ := (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) (1 / 8))
  let V116 : ℝ := (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) (1 / 16))
  let C0 : ℝ := CH ^ 2 *
    (2 * CA * (1 / 8 : ℝ) ^ (-2 * s) * V18 +
      Ccut * (1 / 32 : ℝ) ^ (-2 * s) * V116)
  let C : ℝ := C0 + 1
  have hV18 : 0 ≤ V18 := by
    dsimp [V18]
    exact ENNReal.toReal_nonneg
  have hV116 : 0 ≤ V116 := by
    dsimp [V116]
    exact ENNReal.toReal_nonneg
  have hpow18 : 0 ≤ (1 / 8 : ℝ) ^ (-2 * s) :=
    Real.rpow_nonneg (by norm_num) _
  have hpow32 : 0 ≤ (1 / 32 : ℝ) ^ (-2 * s) :=
    Real.rpow_nonneg (by norm_num) _
  have hC0 : 0 ≤ C0 := by
    have hterm18 : 0 ≤ 2 * CA * (1 / 8 : ℝ) ^ (-2 * s) * V18 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCA.le) hpow18) hV18
    have hterm116 : 0 ≤ Ccut * (1 / 32 : ℝ) ^ (-2 * s) * V116 :=
      mul_nonneg (mul_nonneg hCcut.le hpow32) hV116
    dsimp [C0]
    exact mul_nonneg (sq_nonneg CH) (add_nonneg hterm18 hterm116)
  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro K0 hK D hD hDbounded hB4 M hM u hminimum hnonneg hpositive hcontinuous
  have hparentB4 :
      Metric.ball (0 : Space d) (16 / 7) ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_ball (by norm_num)
  have hsmallB4 :
      Metric.ball (0 : Space d) (1 / 8) ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_ball (by norm_num)
  have hcutB4 :
      Metric.ball (0 : Space d) (1 / 16) ⊆ Metric.ball 0 4 :=
    Metric.ball_subset_ball (by norm_num)
  have hparentD : Metric.ball (0 : Space d) (16 / 7) ⊆ D :=
    hparentB4.trans hB4
  have hsmallD : Metric.ball (0 : Space d) (1 / 8) ⊆ D :=
    hsmallB4.trans hB4
  have hcutD : Metric.ball (0 : Space d) (1 / 16) ⊆ D :=
    hcutB4.trans hB4
  have hsmallB1 :
      Metric.ball (0 : Space d) (1 / 8) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hpositiveParent :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (Metric.ball (0 : Space d) (16 / 7)), 0 < u x :=
    ae_restrict_of_ae_restrict_of_subset hparentB4 hpositive
  have hpositiveSmall :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (Metric.ball (0 : Space d) (1 / 8)), 0 < u x :=
    ae_restrict_of_ae_restrict_of_subset hsmallB4 hpositive
  have hformParentRaw :=
    onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
      hd hs0 hs1 hK hlower hupper 0 D hD hDbounded M hM u hminimum
      (Metric.ball (0 : Space d) (16 / 7)) Metric.isOpen_ball hparentD hpositiveParent
  have hformSmallRaw :=
    onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
      hd hs0 hs1 hK hlower hupper 0 D hD hDbounded M hM u hminimum
      (Metric.ball (0 : Space d) (1 / 8)) Metric.isOpen_ball hsmallD hpositiveSmall
  let uParent : InteractionLift d s (Metric.ball (0 : Space d) (16 / 7)) :=
    ⟨u.toFun, u.localEnergy.mono hparentD subset_rfl, u.tail⟩
  let uSmall : InteractionLift d s (Metric.ball (0 : Space d) (1 / 8)) :=
    ⟨u.toFun, u.localEnergy.mono hsmallD subset_rfl, u.tail⟩
  have hHarnack := hHarnackFactory K0 hK uParent hformParentRaw hnonneg hcontinuous
  have hnonnegOnB1 :
      ∀ x ∈ Metric.ball (0 : Space d) 1, 0 ≤ (u : Space d → ℝ) x := by
    have hmaxAE :
        (fun x : Space d => max 0 ((u : Space d → ℝ) x)) =ᵐ[
          (volume : Measure (Space d)).restrict (Metric.ball 0 1)]
          (fun x => (u : Space d → ℝ) x) := by
      filter_upwards [ae_restrict_of_ae hnonneg] with x hx
      exact max_eq_right hx
    have hevery := Measure.eqOn_open_of_ae_eq hmaxAE Metric.isOpen_ball
      (continuousOn_const.sup hcontinuous) hcontinuous
    intro x hx
    exact max_eq_right_iff.mp (hevery hx)
  have hzeroInB18 :
      (0 : Space d) ∈ Metric.ball 0 (1 / 8 : ℝ) := by
    norm_num [Metric.mem_ball]
  have hsquareBound (x : Space d) (hx : x ∈ Metric.ball (0 : Space d) (1 / 8)) :
      ((u : Space d → ℝ) x) ^ 2 ≤ CH ^ 2 * ((u : Space d → ℝ) 0) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hnonnegOnB1 x (hsmallB1 hx)) (hHarnack x hx 0 hzeroInB18) 2
  have hmassBound (r : ℝ) (hr : r ≤ 1 / 8) :
      (∫ x in Metric.ball (0 : Space d) r, ((u : Space d → ℝ) x) ^ 2) ≤
        (volume : Measure (Space d)).real (Metric.ball 0 r) *
          (CH ^ 2 * ((u : Space d → ℝ) 0) ^ 2) :=
    integral_sq_le_ball_volume_mul
      (u.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume
        ((Metric.ball_subset_ball hr).trans hsmallD)))
      (fun x hx => hsquareBound x (Metric.ball_subset_ball hr hx))
  obtain ⟨_, hregionalBoundRaw⟩ :=
    hCaccioppoliFactory (0 : Space d) (1 / 8) (by norm_num) K0 hK uSmall hformSmallRaw hnonneg
  have hregionalBound :
      (fractionalEnergy s (Metric.ball (0 : Space d) (1 / 16))
        (Metric.ball 0 (1 / 16)) (u : Space d → ℝ)).toReal ≤
        CA * (1 / 8 : ℝ) ^ (-2 * s) *
          (∫ x in Metric.ball (0 : Space d) (1 / 8), ((u : Space d → ℝ) x) ^ 2) := by
    simpa only [uSmall, show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] using hregionalBoundRaw
  have hlocalAtCutoff :=
    u.localEnergy.mono hcutD (Set.subset_univ (Metric.ball (0 : Space d) (1 / 16)))
  let rCut : ℝ := 1 / 32
  have hrCut : 0 < rCut := by
    dsimp [rCut]
    norm_num
  have hlocalCut :
      MemLocalEnergy s (Metric.ball (0 : Space d) (2 * rCut))
        (Metric.ball (0 : Space d) (2 * rCut)) (u : Space d → ℝ) := by
    simpa only [rCut, show 2 * (1 / 32 : ℝ) = 1 / 16 by norm_num] using
      hlocalAtCutoff
  let eta : Space d → ℝ := ballCutoff (0 : Space d) rCut hrCut
  let w : Space d → ℝ := fun x => eta x * (u : Space d → ℝ) x
  have hmemHs : MemHs s w := by
    simpa only [w, eta] using
      hlocalCut.mul_cutoff_memHs hd hs0 hs1 (0 : Space d) rCut hrCut
  have hglobalFinite : fractionalEnergy s Set.univ Set.univ w < ∞ := hmemHs.2
  have hcutoffBoundRaw :=
    hCutoffFactory (0 : Space d) rCut hrCut (u : Space d → ℝ) hlocalCut
  have hcutoffBound :
      (fractionalEnergy s Set.univ Set.univ w).toReal ≤
        2 * (fractionalEnergy s (Metric.ball (0 : Space d) (1 / 16))
          (Metric.ball 0 (1 / 16)) (u : Space d → ℝ)).toReal +
        Ccut * (1 / 32 : ℝ) ^ (-2 * s) *
          (∫ y in Metric.ball (0 : Space d) (1 / 16),
            ((u : Space d → ℝ) y) ^ 2) := by
    simpa only [w, eta, rCut,
      show 2 * (1 / 32 : ℝ) = 1 / 16 by norm_num] using hcutoffBoundRaw
  refine ⟨hmemHs, hglobalFinite, ?_⟩
  simpa only [C, C0, V18, V116, mul_assoc] using
    onePhase_cutoff_energy_scalar (mul_nonneg hCA.le hpow18) (mul_nonneg hCcut.le hpow32)
      hcutoffBound hregionalBound (hmassBound (1 / 8) le_rfl) (hmassBound (1 / 16) (by norm_num))

end MathLeanDirichletHeatKernelBounds.Internal
