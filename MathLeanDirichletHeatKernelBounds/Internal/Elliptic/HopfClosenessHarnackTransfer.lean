/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An L¹ error bound transfers the frozen barrier's lower bound to an early integral. On the
later open cylinder, continuity upgrades an almost-everywhere lower bound to a pointwise one. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set
open scoped ENNReal

/-- Smallness of the error coefficient bounds the scaled defect by half the frozen lower bound
times the lower volume estimate for the early set. -/
theorem hopf_closeness_scaled_error_smallness
    {d : ℕ} {s σ ε ρ c₂ cA C : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ)
    (hCoeff : C * ε ^ σ ≤ c₂ * cA / 2) :
    C * ε ^ (-s + σ) * ρ ^ ((d : ℝ) + 3 * s) ≤
      (c₂ * ε ^ (-s) * ρ ^ s) * (cA * ρ ^ ((d : ℝ) + 2 * s)) / 2 := by
  have hExp : (d : ℝ) + 3 * s = s + ((d : ℝ) + 2 * s) := by ring
  calc
    C * ε ^ (-s + σ) * ρ ^ ((d : ℝ) + 3 * s) =
        (C * ε ^ σ) * (ε ^ (-s) * ρ ^ s * ρ ^ ((d : ℝ) + 2 * s)) := by
          rw [Real.rpow_add hε, hExp, Real.rpow_add hρ]
          ring
    _ ≤ (c₂ * cA / 2) *
          (ε ^ (-s) * ρ ^ s * ρ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = (c₂ * ε ^ (-s) * ρ ^ s) *
          (cA * ρ ^ ((d : ℝ) + 2 * s)) / 2 := by ring

/-- The literal L¹ defect and the volume of an early interior set give a
positive integral of the original solution. The error is the actual signed
difference `φ - φ₀`; only its absolute integral over the containing cap is
used. -/
theorem hopf_closeness_positive_early_mass
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A cap patch : Set α) (hA : MeasurableSet A)
    (hApatch : A ⊆ patch) (hAcap : A ⊆ cap)
    (u φ φ₀ : α → ℝ) (c floor volumeFloor defectBudget : ℝ)
    (hc : 0 < c) (hFloor : 0 < floor) (hVolumeFloor : 0 < volumeFloor)
    (hAfinite : μ A ≠ ∞)
    (hVolume : volumeFloor ≤ μ.real A)
    (hOrder : (fun z => c * φ z) ≤ᵐ[μ.restrict patch] u)
    (hFrozen : ∀ᵐ z ∂(μ.restrict A), floor ≤ φ₀ z)
    (hUInt : IntegrableOn u A μ)
    (hDefectInt : IntegrableOn (fun z => φ z - φ₀ z) cap μ)
    (hDefect : (∫ z in cap, |φ z - φ₀ z| ∂μ) ≤ defectBudget)
    (hDefectSmall : defectBudget ≤ floor * volumeFloor / 2) :
    c * (floor * volumeFloor / 2) ≤ (∫ z in A, u z ∂μ) ∧
      0 < (∫ z in A, u z ∂μ) := by
  let E : α → ℝ := fun z => φ z - φ₀ z
  let g : α → ℝ := fun z => c * (floor - |E z|)
  have hEAbsIntCap : IntegrableOn (fun z => |E z|) cap μ := by
    simpa only [E, IntegrableOn, Real.norm_eq_abs] using hDefectInt.norm
  have hEIntA : IntegrableOn (fun z => |E z|) A μ :=
    hEAbsIntCap.mono_set hAcap
  have hEConstInt : IntegrableOn (fun z => c * |E z|) A μ :=
    hEIntA.const_mul c
  have hFloorInt : IntegrableOn (fun _ : α => c * floor) A μ :=
    integrableOn_const hAfinite
  have hgInt : IntegrableOn g A μ := by
    have h := hFloorInt.sub hEConstInt
    convert h using 1
    ext z
    simp only [g, Pi.sub_apply]
    ring
  have hOrderA : (fun z => c * φ z) ≤ᵐ[μ.restrict A] u :=
    ae_restrict_of_ae_restrict_of_subset hApatch hOrder
  have hPoint : g ≤ᵐ[μ.restrict A] u := by
    filter_upwards [hOrderA, hFrozen] with z hOrderz hFrozenz
    have hPhi : floor - |E z| ≤ φ z := by
      have hAbs : -|φ z - φ₀ z| ≤ φ z - φ₀ z := neg_abs_le _
      change floor - |φ z - φ₀ z| ≤ φ z
      linarith only [hFrozenz, hAbs]
    have hScaled := mul_le_mul_of_nonneg_left hPhi hc.le
    exact hScaled.trans hOrderz
  have hIntegralOrder : (∫ z in A, g z ∂μ) ≤ (∫ z in A, u z ∂μ) :=
    integral_mono_ae hgInt hUInt hPoint
  have hDefectA : (∫ z in A, |E z| ∂μ) ≤ (∫ z in cap, |E z| ∂μ) :=
    setIntegral_mono_set hEAbsIntCap
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun z hz => hAcap hz)
  have hFloorIntegral :
      (∫ z in A, c * floor ∂μ) = c * floor * μ.real A := by
    rw [setIntegral_const, smul_eq_mul]
    ring
  have hScaledDefectIntegral :
      (∫ z in A, c * |E z| ∂μ) = c * (∫ z in A, |E z| ∂μ) := by
    rw [integral_const_mul]
  have hGIntegral :
      (∫ z in A, g z ∂μ) =
        c * (floor * μ.real A - (∫ z in A, |E z| ∂μ)) := by
    calc
      (∫ z in A, g z ∂μ) =
          (∫ z in A, (c * floor - c * |E z|) ∂μ) := by
            apply setIntegral_congr_fun hA
            intro z hz
            dsimp only [g]
            ring
      _ = (∫ z in A, c * floor ∂μ) -
            (∫ z in A, c * |E z| ∂μ) :=
              integral_sub hFloorInt hEConstInt
      _ = c * floor * μ.real A -
            c * (∫ z in A, |E z| ∂μ) := by
              rw [hFloorIntegral, hScaledDefectIntegral]
      _ = c * (floor * μ.real A - (∫ z in A, |E z| ∂μ)) := by ring
  have hFloorVolume : floor * volumeFloor ≤ floor * μ.real A :=
    mul_le_mul_of_nonneg_left hVolume hFloor.le
  have hDefectCap : (∫ z in A, |E z| ∂μ) ≤ defectBudget := hDefectA.trans hDefect
  have hBracket :
      floor * volumeFloor / 2 ≤ floor * μ.real A - (∫ z in A, |E z| ∂μ) := by
    linarith
  have hScaledBracket := mul_le_mul_of_nonneg_left hBracket hc.le
  have hMass : c * (floor * volumeFloor / 2) ≤ (∫ z in A, u z ∂μ) := by
    calc
      c * (floor * volumeFloor / 2) ≤
          c * (floor * μ.real A - (∫ z in A, |E z| ∂μ)) := hScaledBracket
      _ = (∫ z in A, g z ∂μ) := hGIntegral.symm
      _ ≤ (∫ z in A, u z ∂μ) := hIntegralOrder
  refine ⟨hMass, ?_⟩
  exact (lt_of_lt_of_le (by positivity : 0 < c * (floor * volumeFloor / 2)) hMass)

/-- An a.e. lower bound on an open cylinder holds at every point for a
continuous representative on that cylinder. This is the final step after a
weak-Harnack estimate has supplied the a.e. lower bound. -/
theorem continuous_lower_bound_of_ae_on_open
    {d : ℕ} {A : Set (SpaceTime d)} (hA : IsOpen A)
    (U : SpaceTime d → ℝ) (hU : ContinuousOn U A) (level : ℝ)
    (hLower : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict A,
      level ≤ U z) :
    ∀ z ∈ A, level ≤ U z := by
  have hMaxAE : (fun z => max level (U z)) =ᵐ[volume.restrict A] U := by
    filter_upwards [hLower] with z hz
    simp only [max_eq_right hz]
  have hMaxContinuous : ContinuousOn (fun z => max level (U z)) A :=
    continuousOn_const.sup hU
  have hMaxEq : Set.EqOn (fun z => max level (U z)) U A :=
    Measure.eqOn_open_of_ae_eq hMaxAE hA hMaxContinuous hU
  intro z hz
  rw [← hMaxEq hz]
  exact le_max_left level (U z)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
