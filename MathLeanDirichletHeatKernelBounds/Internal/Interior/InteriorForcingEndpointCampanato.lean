/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The critical-forcing interior Campanato estimate on physical cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- On a physical cylinder, the normalized L¹ input is bounded by the
normalized product L² mass, with the unit-ball volume factor displayed. -/
theorem physical_cylinder_normalized_l1_le_l2
    {d : ℕ} (hd : 0 < d) {s : ℝ} (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (u : SpaceTime d → ℝ)
    (hu : MemLp u 2 (volume.restrict
      (backwardInterval s t₀ R ×ˢ ball x₀ R))) :
    R ^ (-(d : ℝ) - 2 * s) *
        (eLpNorm u 1 (volume.restrict
          (backwardInterval s t₀ R ×ˢ ball x₀ R))).toReal ≤
      ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ) *
        R ^ (-(d : ℝ) / 2 - s) *
          (eLpNorm u 2 (volume.restrict
            (backwardInterval s t₀ R ×ˢ ball x₀ R))).toReal := by
  let I := backwardInterval s t₀ R
  let B := ball x₀ R
  let ν := (volume : Measure (SpaceTime d)).restrict (I ×ˢ B)
  let p := (d : ℝ) + 2 * s
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hν : ν Set.univ = ENNReal.ofReal (R ^ p * V) := by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ]
    simpa only [I, B, p, V] using interior_cylinder_volume_eq hd s t₀ x₀ hR
  have hcmp : eLpNorm u 1 ν ≤ eLpNorm u 2 ν * ν Set.univ ^ (1 / 2 : ℝ) := by
    convert (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := u) (μ := ν) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hu.aestronglyMeasurable) using 1; norm_num
  have hfactorTop : ν Set.univ ^ (1 / 2 : ℝ) < ∞ := by
    rw [hν, ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hprodTop : eLpNorm u 2 ν * ν Set.univ ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.mul_lt_top hu.eLpNorm_lt_top hfactorTop
  have hcmpReal : (eLpNorm u 1 ν).toReal ≤
      (eLpNorm u 2 ν).toReal * (ν Set.univ ^ (1 / 2 : ℝ)).toReal := by
    have h := ENNReal.toReal_mono hprodTop.ne hcmp
    rw [ENNReal.toReal_mul] at h
    exact h
  have hfactorReal : (ν Set.univ ^ (1 / 2 : ℝ)).toReal =
      V ^ (1 / 2 : ℝ) * R ^ (p / 2) := by
    rw [hν, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    rw [Real.mul_rpow (by positivity) hV.le,
      ← Real.rpow_mul hR.le]
    rw [show p * (1 / 2 : ℝ) = p / 2 by ring]
    ring
  have hL1 : R ^ (-p) * (eLpNorm u 1 ν).toReal ≤
      V ^ (1 / 2 : ℝ) * R ^ (-p / 2) * (eLpNorm u 2 ν).toReal := by
    calc
      _ ≤ R ^ (-p) *
          ((eLpNorm u 2 ν).toReal * (V ^ (1 / 2 : ℝ) * R ^ (p / 2))) :=
        mul_le_mul_of_nonneg_left (hcmpReal.trans_eq (by rw [hfactorReal]))
          (Real.rpow_nonneg hR.le _)
      _ = (R ^ (-p) * R ^ (p / 2)) * V ^ (1 / 2 : ℝ) *
          (eLpNorm u 2 ν).toReal := by ring
      _ = R ^ (-p + p / 2) * V ^ (1 / 2 : ℝ) *
          (eLpNorm u 2 ν).toReal := by rw [← Real.rpow_add hR]
      _ = V ^ (1 / 2 : ℝ) * R ^ (-p / 2) *
          (eLpNorm u 2 ν).toReal := by rw [show -p + p / 2 = -p / 2 by ring]; ring
  have hp : -p / 2 = -(d : ℝ) / 2 - s := by dsimp only [p]; ring
  simpa only [I, B, ν, V, p, hp, show -((d : ℝ) + 2 * s) = -(d : ℝ) - 2 * s by ring,
    show (-(d : ℝ) - 2 * s) / 2 = -(d : ℝ) / 2 - s by ring] using hL1

/-- A centered Campanato estimate for physical weak solutions, including equality in the
forcing-exponent constraint and retaining the half-radius tail. -/
theorem publicWeak_physical_interior_forcing_endpoint_campanato_exists
    {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hEndpointPos : 0 < 2 * s -
      ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (hEndpointMax : 2 * s -
      ((d : ℝ) * invExponent r + 2 * s * invExponent q) < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
        IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let F := mixedLpNorm q r I B f
        let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
        let A := R ^ (-(d : ℝ) / 2 - s) *
            (eLpNorm u 2 (volume.restrict (I ×ˢ B))).toReal +
          T + R ^ β * F.toReal
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ t ∂volume.restrict I,
          tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
          cylinderMeanOscillation s univ t₀ x₀ ρ u ≤
            C * (ρ / R) ^ β * A := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  obtain ⟨C₀, hC₀, hCamp⟩ :=
    publicWeak_physical_interior_campanato_exists
      (d := d)
      (γ := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
      hs hs₁ hds hσ hσs hlower hupper hEndpointPos hEndpointMax hq hr le_rfl
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let Vhalf := V ^ (1 / 2 : ℝ)
  let Cmass := max 1 Vhalf
  let C := C₀ * Cmass
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hCmass : 0 < Cmass := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := mul_pos hC₀ hCmass
  refine ⟨C, hC, ?_⟩
  intro K hK t₀ x₀ R hR hR₁ hKH u f T hT I B F β A hu hF hTail ρ hρ hρR
  have hu₂ : MemLp u 2 (volume.restrict (I ×ˢ B)) := by
    have hzero : u =ᵐ[volume.restrict (I ×ˢ (B \ B))] 0 := by
      simp only [Set.sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
      exact eventually_bot
    exact (Variational.publicWeak_localZero_regionalData hd hs
      (t₀ - R ^ (2 * s)) t₀ K B B u f hu measurableSet_ball hzero).1
  let U := R ^ (-(d : ℝ) / 2 - s) * (eLpNorm u 2 (volume.restrict (I ×ˢ B))).toReal
  let S := R ^ β * F.toReal
  have hL1 := physical_cylinder_normalized_l1_le_l2 hd t₀ x₀ R hR u hu₂
  have hL1' : R ^ (-(d : ℝ) - 2 * s) *
      (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal ≤ Vhalf * U := by
    simpa only [U, Vhalf, V, I, B, backwardInterval, mul_assoc] using hL1
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hVhalf : 0 ≤ Vhalf := by dsimp only [Vhalf]; positivity
  have hVle : Vhalf ≤ Cmass := le_max_right _ _
  have hOne : 1 ≤ Cmass := le_max_left _ _
  have hBudget :
      R ^ (-(d : ℝ) - 2 * s) *
          (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal + T + S ≤
        Cmass * A := by
    dsimp only [A]
    calc
      _ ≤ Vhalf * U + T + S := add_le_add_left (add_le_add_left hL1' T) S
      _ ≤ Cmass * (U + T + S) := by
        calc
          _ ≤ Cmass * U + Cmass * T + Cmass * S := by
            exact add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_right hVle hU)
                (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hT))
              (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hS)
          _ = _ := by ring
  have hOsc := hCamp K hK t₀ x₀ R hR hR₁ hKH u f T hT hu hF hTail ρ hρ hρR
  calc
    _ ≤ C₀ * (ρ / R) ^ β *
        (R ^ (-(d : ℝ) - 2 * s) *
          (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal + T + S) := hOsc
    _ ≤ C₀ * (ρ / R) ^ β * (Cmass * A) :=
      mul_le_mul_of_nonneg_left hBudget
        (mul_nonneg hC₀.le (Real.rpow_nonneg (div_nonneg hρ.le hR.le) _))
    _ = C * (ρ / R) ^ β * A := by dsimp only [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
