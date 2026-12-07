/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementL2
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftMaximumPrinciple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The harmonic replacement is nonnegative and has a local L² bound controlled by the local upper
bound on the minimum. See Ros-Oton–Weidner, lines 845–985. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

/-- An actual nonnegative one-phase minimum has an actual harmonic replacement
with the same exterior values, global nonnegativity, a global L² error bound,
and a local L² mass bound from a local almost-everywhere bound on the minimum.
The constant is chosen from `d`, `s`, and the lower ellipticity bound before
the kernel, domain, ball, minimum, penalty, or local bound. -/
theorem exists_interactionLift_harmonicReplacement_mass
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
            ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s D),
              (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
              (∀ z : InteractionLift d s D,
                (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
                  (u : Space d → ℝ) →
                (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 u u y) +
                    M * (volume (D ∩ {x | 0 < u x})).toReal ≤
                  (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 z z y) +
                    M * (volume (D ∩ {x | 0 < z x})).toReal) →
              ∀ (H : ℝ), 0 ≤ H →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R),
                  |(u : Space d → ℝ) x| ≤ H) →
                  ∃ v : InteractionLift d s D,
                    (v : Space d → ℝ) =ᵐ[volume.restrict (ball x₀ R)ᶜ]
                      (u : Space d → ℝ) ∧
                    (∀ p : HsZero d s (ball x₀ R),
                      energyForm (fun _ => K0) 0 (v : Space d → ℝ)
                        (Hs.toL2 s (p : Hs d s)) = 0) ∧
                    (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x) ∧
                    Integrable
                      (fun x => |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2)
                      volume ∧
                    (∫ x : Space d,
                      |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) ≤
                      C * M * R ^ ((d : ℝ) + 2 * s) ∧
                    (∫ x in ball x₀ R, (v : Space d → ℝ) x ^ 2) ≤
                      C * (H ^ 2 + M * R ^ (2 * s)) * R ^ d := by
  obtain ⟨Creplace, hCreplace, hreplacement⟩ :=
    exists_interactionLift_harmonicReplacement_l2 hd hs hs1 hlower
  let U : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let C : ℝ := max (2 * U) (2 * Creplace)
  have hU : 0 < U := unit_ball_volume_real_pos hd
  have hCU : 2 * U ≤ C := le_max_left _ _
  have hCerr : 2 * Creplace ≤ C := le_max_right _ _
  have hCreplaceC : Creplace ≤ C := by
    calc
      Creplace ≤ 2 * Creplace := by linarith only [hCreplace]
      _ ≤ C := hCerr
  have hC : 0 < C := lt_of_lt_of_le
    (mul_pos (by norm_num : (0 : ℝ) < 2) hU) hCU
  refine ⟨C, hC, ?_⟩
  intro K0 hK D hD hbD x₀ R hR hBD M hM u hu hminimum H _hH hlocal
  obtain ⟨v, _, hext, _, _, hform, _, _, _, hinterr, _, herror⟩ :=
    hreplacement upper (fun _ => K0) hK hupper 0 D hD hbD x₀ R hR hBD
      M hM u hu hminimum
  let B : Set (Space d) := ball x₀ R
  let : IsFiniteMeasure (volume.restrict B : Measure (Space d)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let vB : InteractionLift d s B :=
    ⟨(v : Space d → ℝ), v.localEnergy.mono hBD (Subset.refl _), v.tail⟩
  have hvExteriorNonneg :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bᶜ, 0 ≤ vB x := by
    filter_upwards [hext, ae_restrict_of_ae hu] with x hx hux
    change 0 ≤ (v : Space d → ℝ) x
    rw [hx]
    exact hux
  have hformB : ∀ p : HsZero d s B,
      energyForm (fun _ => K0) 0 vB (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    exact hform p
  have hvNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x :=
    interactionLift_nonnegative_of_harmonic hd hs hK hlower hupper 0 B
      isOpen_ball isBounded_ball vB hvExteriorNonneg hformB
  have huL2 : MemLp (u : Space d → ℝ) 2 (volume.restrict B) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hBD)
  have hvL2 : MemLp (v : Space d → ℝ) 2 (volume.restrict B) :=
    v.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hBD)
  have huSqInt : Integrable (fun x => ((u : Space d → ℝ) x) ^ 2)
      (volume.restrict B) := huL2.integrable_sq
  have hvSqInt : Integrable (fun x => ((v : Space d → ℝ) x) ^ 2)
      (volume.restrict B) := hvL2.integrable_sq
  have herrSqInt : Integrable
      (fun x => |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2)
      (volume.restrict B) := hinterr.mono_measure Measure.restrict_le_self
  have huMass :
      (∫ x in B, ((u : Space d → ℝ) x) ^ 2) ≤ H ^ 2 * U * R ^ d := by
    calc
      _ ≤ ∫ x, H ^ 2 ∂(volume.restrict B) := by
        apply integral_mono_ae huSqInt (integrable_const _)
        filter_upwards [hlocal] with x hx
        simpa only [sq_abs] using
          (pow_le_pow_left₀ (abs_nonneg ((u : Space d → ℝ) x)) hx 2)
      _ = H ^ 2 * U * R ^ d := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          ball_volume_real_eq_radius_pow hd x₀ hR]
        simp only [U]
        ring
  have herrMass :
      (∫ x in B,
        |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) ≤
        Creplace * M * R ^ ((d : ℝ) + 2 * s) := by
    have hrestrict := integral_mono_measure
      (μ := (volume : Measure (Space d)).restrict B) Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => sq_nonneg _)) hinterr
    exact hrestrict.trans herror
  have hmassSplit :
      (∫ x in B, ((v : Space d → ℝ) x) ^ 2) ≤
        2 * (∫ x in B, ((u : Space d → ℝ) x) ^ 2) +
          2 * (∫ x in B,
            |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) := by
    calc
      _ ≤ ∫ x, 2 * ((u : Space d → ℝ) x ^ 2) +
          2 * |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2
            ∂(volume.restrict B) := by
        apply integral_mono_ae hvSqInt
          ((huSqInt.const_mul 2).add (herrSqInt.const_mul 2))
        filter_upwards with x
        simp only [Pi.add_apply, sq_abs]
        nlinarith only [sq_nonneg
          (2 * (u : Space d → ℝ) x - (v : Space d → ℝ) x)]
      _ = _ := by
        rw [integral_add (huSqInt.const_mul 2) (herrSqInt.const_mul 2),
          integral_const_mul, integral_const_mul]
  have hscaledUMass : 2 * (H ^ 2 * U * R ^ d) ≤ C * H ^ 2 * R ^ d := by
    calc
      2 * (H ^ 2 * U * R ^ d) = (2 * U) * (H ^ 2 * R ^ d) := by ring
      _ ≤ C * (H ^ 2 * R ^ d) :=
        mul_le_mul_of_nonneg_right hCU
          (mul_nonneg (sq_nonneg H) (pow_nonneg hR.le d))
      _ = C * H ^ 2 * R ^ d := by ring
  have hscaledError :
      2 * (Creplace * M * R ^ ((d : ℝ) + 2 * s)) ≤
        C * M * R ^ (2 * s) * R ^ d := by
    calc
      2 * (Creplace * M * R ^ ((d : ℝ) + 2 * s)) =
          (2 * Creplace) * (M * R ^ (2 * s) * R ^ d) := by
        rw [Real.rpow_add hR, Real.rpow_natCast]
        ring
      _ ≤ C * (M * R ^ (2 * s) * R ^ d) :=
        mul_le_mul_of_nonneg_right hCerr
          (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hR.le _))
            (pow_nonneg hR.le d))
      _ = C * M * R ^ (2 * s) * R ^ d := by ring
  have hlocalMass :
      (∫ x in B, ((v : Space d → ℝ) x) ^ 2) ≤
        C * (H ^ 2 + M * R ^ (2 * s)) * R ^ d := by
    calc
      _ ≤ 2 * (∫ x in B, ((u : Space d → ℝ) x) ^ 2) +
          2 * (∫ x in B,
            |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) := hmassSplit
      _ ≤ 2 * (H ^ 2 * U * R ^ d) +
          2 * (Creplace * M * R ^ ((d : ℝ) + 2 * s)) := add_le_add
            (mul_le_mul_of_nonneg_left huMass (by norm_num))
            (mul_le_mul_of_nonneg_left herrMass (by norm_num))
      _ ≤ C * H ^ 2 * R ^ d + C * M * R ^ (2 * s) * R ^ d :=
        add_le_add hscaledUMass hscaledError
      _ = C * (H ^ 2 + M * R ^ (2 * s)) * R ^ d := by ring
  have herrorC :
      (∫ x : Space d,
        |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) ≤
        C * M * R ^ ((d : ℝ) + 2 * s) := by
    calc
      _ ≤ Creplace * M * R ^ ((d : ℝ) + 2 * s) := herror
      _ ≤ C * M * R ^ ((d : ℝ) + 2 * s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCreplaceC hM)
          (Real.rpow_nonneg hR.le _)
  exact ⟨v, hext, hform, hvNonneg, hinterr, herrorC, hlocalMass⟩

end MathLeanDirichletHeatKernelBounds.Internal
