/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementGap
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import Mathlib.Tactic.Linarith

/-! Scaled L² bounds for the one-phase harmonic replacement. See `eq:I2-est` in Ros-Oton–Weidner,
lines 935–945. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

-- Keep arithmetic independent of kernels, representatives and real powers.
private theorem harmonicReplacement_poincare_budget
    {I P Q F E A lower : ℝ} (hlower : 0 < lower)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hI : I ≤ P * Q * F) (hF : (lower / 2) * F ≤ E)
    (hE : 2 * E ≤ A) : I ≤ (P / lower) * Q * A := by
  have hFA : F ≤ A / lower := by
    apply (le_div_iff₀ hlower).2
    linarith only [hF, hE]
  calc
    I ≤ P * Q * F := hI
    _ ≤ P * Q * (A / lower) :=
      mul_le_mul_of_nonneg_left hFA (mul_nonneg hP hQ)
    _ = (P / lower) * Q * A := by ring

/-- The scaled zero-exterior Poincaré step, with a constant chosen before the
kernel, time, ball and displacement. The budget here is a generic helper
input; the actual replacement theorem below derives it from the minimum. -/
theorem hsZero_ball_l2_le_energy_budget
    {d : ℕ} (hd : 0 < d) {s lower : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : ℝ) (K : Kernel d),
        IsEllipticKernel s lower upper K → lower ≤ upper →
        ∀ (t : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ (w : HsZero d s (ball x₀ R)) (A : ℝ),
            2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) ≤ A →
            (∫ x : Space d, (Hs.toL2 s (w : Hs d s) x) ^ 2) ≤
              C * R ^ (2 * s) * A := by
  let P : ℝ := (4 : ℝ) ^ ((d : ℝ) + 2 * s) /
    (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
      (volume : Measure (Space d)).real (ball (0 : Space d) 1))
  have hpow : (2 : ℝ) ^ d < (3 : ℝ) ^ d := by
    gcongr
    norm_num
  have hP : 0 < P := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (sub_pos.mpr hpow) (unit_ball_volume_real_pos hd))
  refine ⟨P / lower, div_pos hP hlower, ?_⟩
  intro upper K hK hupper t x₀ R hR w A hA
  have hI := poincare_zeroExterior_ball hd hs x₀ hR
    (Hs.toL2 s (w : Hs d s)) (Hs.memHs_rep s (w : Hs d s))
    (HsZero.exterior_ae_zero s (ball x₀ R) w)
  exact harmonicReplacement_poincare_budget hlower hP.le
    (Real.rpow_nonneg hR.le _) hI
    (hsEnergyForm_lower_bound hd hK hlower hupper t (w : Hs d s)) hA

private theorem harmonicReplacement_difference_sq
    {d : ℕ} {s : ℝ} {B : Set (Space d)}
    (w : HsZero d s B) (u v : Space d → ℝ)
    (hdiff : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => u x - v x)) :
    Integrable (fun x => |u x - v x| ^ 2) volume ∧
      (∫ x : Space d, |u x - v x| ^ 2) =
        ∫ x : Space d, (Hs.toL2 s (w : Hs d s) x) ^ 2 := by
  have heq : (fun x => (Hs.toL2 s (w : Hs d s) x) ^ 2) =ᵐ[volume]
      (fun x => |u x - v x| ^ 2) := by
    filter_upwards [hdiff] with x hx
    rw [hx, sq_abs]
  exact ⟨((Hs.memHs_rep s (w : Hs d s)).1.integrable_sq).congr heq,
    integral_congr_ae heq.symm⟩

-- Finiteness is established on the actual ball before passing to real measure.
private theorem harmonicReplacement_zeroSet_volume_le
    {d : ℕ} (hd : 0 < d) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : Space d → ℝ) :
    (volume (ball x₀ R ∩ {x | u x = 0})).toReal ≤
      R ^ d * (volume : Measure (Space d)).real (ball (0 : Space d) 1) := by
  have hball : (volume : Measure (Space d)) (ball x₀ R) ≠ ∞ :=
    (ball_volume_pos_finite x₀ hR).2.ne
  have hreal := ENNReal.toReal_mono hball
    (measure_mono (inter_subset_left : ball x₀ R ∩ {x | u x = 0} ⊆ ball x₀ R))
  change (volume (ball x₀ R ∩ {x | u x = 0})).toReal ≤
    (volume : Measure (Space d)).real (ball x₀ R) at hreal
  rw [ball_volume_real_eq_radius_pow hd x₀ hR] at hreal
  exact hreal

private theorem harmonicReplacement_bulk_bound
    {d : ℕ} {s R C₀ C U M Z I : ℝ} (hR : 0 < R)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    (hZ : Z ≤ R ^ d * U) (hC : C₀ * U ≤ C)
    (hI : I ≤ C₀ * R ^ (2 * s) * (M * Z)) :
    I ≤ C * M * R ^ ((d : ℝ) + 2 * s) := by
  have hp : 0 ≤ R ^ (2 * s) := Real.rpow_nonneg hR.le _
  calc
    I ≤ C₀ * R ^ (2 * s) * (M * Z) := hI
    _ ≤ C₀ * R ^ (2 * s) * (M * (R ^ d * U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ hM)
        (mul_nonneg hC₀ hp)
    _ = (C₀ * U) * M * R ^ ((d : ℝ) + 2 * s) := by
      rw [Real.rpow_add hR, Real.rpow_natCast]
      ring
    _ ≤ C * M * R ^ ((d : ℝ) + 2 * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM)
        (Real.rpow_nonneg hR.le _)

-- Choose the uniform constant and prove the quantitative conclusion without
-- an InteractionLift/minimizer context. The final producer consumer below
-- only passes its opaque witnesses to this plain-function leaf.
private theorem harmonicReplacement_l2_factory
    {d : ℕ} (hd : 0 < d) {s lower : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : ℝ) (K : Kernel d),
        IsEllipticKernel s lower upper K → lower ≤ upper →
        ∀ (t : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ (M : ℝ), 0 ≤ M → ∀ (u v : Space d → ℝ)
            (w : HsZero d s (ball x₀ R)),
            (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
              (fun x => u x - v x) →
            2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) ≤
              M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal →
            Integrable (fun x => |u x - v x| ^ 2) volume ∧
            (∫ x : Space d, |u x - v x| ^ 2) ≤
              C * R ^ (2 * s) *
                (M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal) ∧
            (∫ x : Space d, |u x - v x| ^ 2) ≤
              C * M * R ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨C₀, hC₀, hPoincare⟩ := hsZero_ball_l2_le_energy_budget hd hs hlower
  let U : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let C : ℝ := max C₀ (C₀ * U)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hCU : C₀ * U ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le hC₀ hC₀C, ?_⟩
  intro upper K hK hupper t x₀ R hR M hM u v w hdiff hbudget
  obtain ⟨hint, hintegral⟩ := harmonicReplacement_difference_sq w u v hdiff
  have herror : (∫ x : Space d, |u x - v x| ^ 2) ≤
      C₀ * R ^ (2 * s) *
        (M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal) := by
    rw [hintegral]
    exact hPoincare upper K hK hupper t x₀ R hR w _ hbudget
  have hstrong : (∫ x : Space d, |u x - v x| ^ 2) ≤
      C * R ^ (2 * s) *
        (M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal) :=
    herror.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hR.le _))
      (mul_nonneg hM ENNReal.toReal_nonneg))
  exact ⟨hint, hstrong, harmonicReplacement_bulk_bound hR hC₀.le hM
    (harmonicReplacement_zeroSet_volume_le hd x₀ hR u) hCU herror⟩

/-- An actual nonnegative one-phase minimum has an actual harmonic replacement
with both the zero-set L² error bound and the uniform radius-only bound. The
constant depends only on `d`, `s`, `lower`, and precedes all geometric and
variational data. No global L² assumption is imposed on the original `u`. -/
theorem exists_interactionLift_harmonicReplacement_l2
    {d : ℕ} (hd : 0 < d) {s lower : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : ℝ) (K : Kernel d),
        IsEllipticKernel s lower upper K → lower ≤ upper →
        ∀ (t : ℝ) (D : Set (Space d)),
          IsOpen D → Bornology.IsBounded D →
          ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
            ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s D),
              (∀ᵐ x ∂volume, 0 ≤ u x) →
              (∀ z : InteractionLift d s D,
                (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
                (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u y) +
                    M * (volume (D ∩ {x | 0 < u x})).toReal ≤
                  (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t z z y) +
                    M * (volume (D ∩ {x | 0 < z x})).toReal) →
              ∃ v : InteractionLift d s D, ∃ w : HsZero d s (ball x₀ R),
                (v : Space d → ℝ) =ᵐ[volume.restrict (ball x₀ R)ᶜ]
                  (u : Space d → ℝ) ∧
                (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => u x - v x) ∧
                (w : Hs d s) ∈ HsZero d s D ∧
                (∀ p : HsZero d s (ball x₀ R),
                  energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) ∧
                ((∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u y) -
                    (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v y) =
                  2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) ∧
                ((∫ y in ((ball x₀ R)ᶜ ×ˢ (ball x₀ R)ᶜ)ᶜ,
                    energyIntegrand K t u u y) -
                    (∫ y in ((ball x₀ R)ᶜ ×ˢ (ball x₀ R)ᶜ)ᶜ,
                      energyIntegrand K t v v y) =
                  2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) ∧
                2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) ≤
                  M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal ∧
                Integrable (fun x => |u x - v x| ^ 2) volume ∧
                (∫ x : Space d, |u x - v x| ^ 2) ≤
                  C * R ^ (2 * s) *
                    (M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal) ∧
                (∫ x : Space d, |u x - v x| ^ 2) ≤
                  C * M * R ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨C, hC, hestimate⟩ := harmonicReplacement_l2_factory hd hs hlower
  refine ⟨C, hC, ?_⟩
  intro upper K hK hupper t D hD hbD x₀ R hR hBD M hM u hu hminimum
  obtain ⟨v, w, hext, hdiff, hwD, heq, hgapD, hgapB, hbudget⟩ :=
    exists_interactionLift_harmonicReplacement_zeroSet_gap hd hs hs1 hK
      hlower hupper t D (ball x₀ R) hD hbD isOpen_ball isBounded_ball
      hBD M hM u hu hminimum
  have hl2 : Integrable (fun x => |u x - v x| ^ 2) volume ∧
      (∫ x : Space d, |u x - v x| ^ 2) ≤
        C * R ^ (2 * s) *
          (M * (volume (ball x₀ R ∩ {x | u x = 0})).toReal) ∧
      (∫ x : Space d, |u x - v x| ^ 2) ≤
        C * M * R ^ ((d : ℝ) + 2 * s) :=
    hestimate upper K hK hupper t x₀ R hR M hM u v w hdiff hbudget
  exact ⟨v, w, hext, hdiff, hwD, heq, hgapD, hgapB, hbudget, hl2⟩

end MathLeanDirichletHeatKernelBounds.Internal
