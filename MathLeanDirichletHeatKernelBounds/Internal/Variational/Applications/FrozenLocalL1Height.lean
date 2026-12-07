/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalDataTails
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound

/-! The local boundedness step of the L¹-data freezing estimate at the
actual radii (8R) and (4R). -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- At radius (4R) the local height is linear in the original mass, the
modified tail at (4R), the actual outer tail, and the mixed source norm.
All data in the budget come from the parent cylinder. -/
theorem frozen_parent_local_l1_height_exists
    {d : ℕ} (hd : 0 < d) {s σ lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ)) (hσ : 0 ≤ σ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R →
      ∀ (u f : SpaceTime d → ℝ) (T S : ℝ), 0 ≤ T → 0 ≤ S →
      let I₈ := backwardInterval s t₀ (8 * R)
      let I₄ := backwardInterval s t₀ (4 * R)
      let B₈ := ball x₀ (8 * R)
      let B₄ := ball x₀ (4 * R)
      let D₈ := Ω ∩ B₈
      let F := (mixedLpNorm q r I₈ D₈ f).toReal
      let M := (eLpNorm u 1 (volume.restrict (I₈ ×ˢ B₈))).toReal
      let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
      let X := R ^ (-(d : ℝ) - 2 * s) * M + T + R ^ (2 * s) * S + R ^ (2 * s - k) * F
      IsWeakSolution s K I₈ D₈ u f →
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      mixedLpNorm q r I₈ D₈ f < ∞ →
      (∀ᵐ t ∂volume.restrict I₈, modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T) →
      (∀ᵐ t ∂volume.restrict I₈, tail s 1 0 u t ≤ ENNReal.ofReal S) →
        (∀ᵐ t ∂volume.restrict I₈, tail s (4 * R) x₀ u t ≤
          ENNReal.ofReal (T + (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (2 * s) * S)) ∧
        (∀ᵐ z ∂volume.restrict (I₄ ×ˢ B₄), |u z| ≤ C * X) := by
  let q' := q.conjExponent
  let r' := r.conjExponent
  let : ENNReal.HolderConjugate q q' := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr
  obtain ⟨C₀, hC₀, hLocal⟩ := Interior.publicWeak_physical_L1_local_bound hd hs hs₁ hds
    q r q' r' hq hr hgap lambda Lambda hlambda hLambda
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let p := -(d : ℝ) - 2 * s
  let Ct := (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let C₁ := 1 + (8 : ℝ) ^ p + Ct + (8 : ℝ) ^ (2 * s - k)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have h₈p : 0 ≤ (8 : ℝ) ^ p := by positivity
  have h₈k : 0 ≤ (8 : ℝ) ^ (2 * s - k) := by positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; linarith
  refine ⟨C₀ * C₁, mul_pos (one_pos.trans_le hC₀) hC₁, ?_⟩
  intro Ω hΩ K hK t₀ x₀ hx₀ R hR u f T S hT hS I₈ I₄ B₈ B₄ D₈ F M k' X
    hweak hzero hsource hmodified horigin
  let T₄ := T + Ct * R ^ (2 * s) * S
  have hT₄ : 0 ≤ T₄ := by dsimp only [T₄]; positivity
  have hTail : ∀ᵐ t ∂volume.restrict I₈, tail s (4 * R) x₀ u t ≤ ENNReal.ofReal T₄ := by
    filter_upwards [hmodified, horigin] with t hmod hfar
    have h := tail_le_modifiedTail_add_origin_tail hs hσ x₀ hx₀
      (show 0 < 4 * R by positivity) u t
    refine h.trans ((add_le_add hmod (mul_le_mul_of_nonneg_left hfar bot_le)).trans_eq ?_)
    have hcoef : 0 ≤ (4 * R) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s) := by positivity
    rw [← ENNReal.ofReal_mul hcoef, ← ENNReal.ofReal_add hT (mul_nonneg hcoef hS)]
    congr 1
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le]
    dsimp only [Ct, T₄]
    ring
  refine ⟨hTail, ?_⟩
  have hlocal := hLocal Ω hΩ K hK t₀ x₀ (8 * R) (by positivity) u f hweak hzero
    T₄ hT₄ hsource (by simpa only [show 8 * R / 2 = 4 * R by ring] using hTail)
  have hnorm₈ : 0 ≤ M := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hsmall :
      (8 * R) ^ p * M + T₄ + (8 * R) ^ (2 * s - k) * F ≤ C₁ * X := by
    have hp₁ : (8 : ℝ) ^ p ≤ C₁ := by dsimp only [C₁]; linarith
    have h₁ : 1 ≤ C₁ := by dsimp only [C₁]; linarith
    have hCt₁ : Ct ≤ C₁ := by dsimp only [C₁]; linarith
    have hk₁ : (8 : ℝ) ^ (2 * s - k) ≤ C₁ := by dsimp only [C₁]; linarith
    dsimp only [X, T₄]
    change _ ≤ C₁ * (R ^ p * M + T + R ^ (2 * s) * S + R ^ (2 * s - k) * F)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hR.le,
      Real.mul_rpow (z := 2 * s - k) (by norm_num : (0 : ℝ) ≤ 8) hR.le]
    nlinarith only [mul_le_mul_of_nonneg_right hp₁
        (show 0 ≤ R ^ p * M by positivity),
      mul_le_mul_of_nonneg_right h₁ hT,
      mul_le_mul_of_nonneg_right hCt₁ (show 0 ≤ R ^ (2 * s) * S by positivity),
      mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ R ^ (2 * s - k) * F by positivity)]
  let μ : Measure (SpaceTime d) := volume.restrict (I₄ ×ˢ B₄)
  have hnorm : eLpNorm u ∞ μ ≤ ENNReal.ofReal ((C₀ * C₁) * X) := by
    refine (show eLpNorm u ∞ μ ≤ ENNReal.ofReal
      (C₀ * ((8 * R) ^ p * M + T₄ + (8 * R) ^ (2 * s - k) * F)) from ?_).trans ?_
    · simpa only [centeredCylinder, univ_inter, show 8 * R / 2 = 4 * R by ring,
        p, k, show 2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r =
          2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) by ring] using hlocal
    · rw [mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hC₀))
  have hmeas : AEStronglyMeasurable u μ := aestronglyMeasurable_of_eLpNorm_ne_top
    (hnorm.trans_lt ENNReal.ofReal_lt_top).ne
  rw [eLpNorm_exponent_top hmeas] at hnorm
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((Real.eNorm_eq_ofReal_abs (u z)).symm.trans_le (hz.trans hnorm))

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
