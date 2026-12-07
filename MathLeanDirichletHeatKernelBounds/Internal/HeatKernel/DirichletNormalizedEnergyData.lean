/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine

/-! The homogeneous unit data on fitted caps of the Dirichlet evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open Elliptic
open scoped ENNReal

/-- Rescaling a fitted cap of a zero-exterior weak solution transports the
uniform section energy to the normalized unit L² and ordinary-tail data.
The L² part scales exactly by `R^(-d/2)` against the section bound. -/
theorem dirichlet_normalized_energy_data_le
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (a b t₀ R : ℝ) (x₀ : Space d) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hTime : backwardInterval s t₀ R ⊆ Ioo a b)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) Ω u 0)
    (hZero : ∀ z, z.2 ∉ Ω → u z = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hSec : ∀ t ∈ Ioo a b,
      MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
        (eLpNorm (fun x => u (t, x)) 2 (volume.restrict Ω)).toReal ≤ M) :
    let J := Ioo (-1 : ℝ) 0
    let P := spacetimeAffine t₀ x₀ R s hR O
    let X := spatialAffine x₀ R hR O
    let Ω₁ := X ⁻¹' Ω
    let U (z : SpaceTime d) := u (P z)
    let C := R ^ (-(d : ℝ) / 2) + (R / 2) ^ (-(d : ℝ)) *
      Real.sqrt ((volume : Measure (Space d)) Ω).toReal
    eLpNorm U 2 (volume.restrict (cylinder s Ω₁ 1)) +
      tailTimeNorm ∞ J s (1 / 2) 0 U ≤ ENNReal.ofReal (C * M) := by
  intro J P X Ω₁ U C
  let I := backwardInterval s t₀ R
  let E := Ω ∩ ball x₀ R
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let G := fun z : SpaceTime d => R ^ (2 * s) * (0 : SpaceTime d → ℝ) (P z)
  let Q := centeredCylinder s (univ : Set (Space d)) t₀ x₀ R
  let A := cylinder s (univ : Set (Space d)) 1
  obtain ⟨hL, hTail, _⟩ := dirichlet_evolution_local_data hs Ω hΩ hBounded a b t₀ R x₀
    hR hTime u M hM hu.2.2.2.1 hZero hSec
  have hWeak : IsWeakSolution s K I E u 0 :=
    IsWeakSolution.restrict s K (Ioo a b) I Ω E u 0 hu isOpen_Ioo hTime
      (hΩ.inter isOpen_ball) inter_subset_left
  have hZeroLocal : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_ball.diff hΩ.measurableSet))] with z hz
    exact hZero z hz.2.2
  obtain ⟨hWeak₁, hZero₁, _⟩ := sharp_boundary_equation_affine_data hd hs Ω hΩ K
    t₀ x₀ R hR O ∞ ∞ u 0 hWeak hZeroLocal
  obtain ⟨hBallEq, hBallFin⟩ := unit_weak_l2_norm_eq_and_finite Ω₁ (hΩ.preimage X.continuous)
    K₁ U G hWeak₁ hZero₁
  have hAUnit : A = Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1 := by
    simp only [A, cylinder, Real.one_rpow, univ_inter]
  have hMem : MemLp U 2 (volume.restrict A) := by
    rw [hAUnit, memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    exact hBallEq.trans_lt hBallFin
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod (MeasurableSet.univ.inter measurableSet_ball)
  have hPre : P ⁻¹' Q = A := by
    have h := spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O
      (univ : Set (Space d)) (ρ := 1) (by norm_num)
    simpa only [Q, P, A, mul_one, preimage_univ] using h
  have hScale := spacetime_eLpNorm_affine_of_memLp t₀ x₀ R s hR O Q hQ u 2
    (by rw [hPre]; exact hMem)
  have hLScale : eLpNorm U 2 (volume.restrict A) =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent (2 : ℝ≥0∞) *
      eLpNorm u 2 (volume.restrict Q) := by
    have h := hScale.2
    rw [hPre] at h
    exact h
  have hFactor : ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent (2 : ℝ≥0∞) =
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) := by
    have hInv : invExponent (2 : ℝ≥0∞) = 1 / 2 := by norm_num [invExponent]
    rw [hInv, ENNReal.ofReal_rpow_of_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]
    congr 2
    ring
  have hMass : eLpNorm U 2 (volume.restrict (cylinder s Ω₁ 1)) ≤
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2) * M) := by
    rw [← hBallEq, ← hAUnit, hLScale, hFactor]
    calc
      _ ≤ ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) * ENNReal.ofReal (R ^ s * M) :=
        mul_le_mul' le_rfl hL
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← mul_assoc,
          ← Real.rpow_add hR, sub_add_cancel]
  have hTailEq := ordinary_tail_time_norm_affine hd hs ∞ t₀ x₀ hR O
    (ρ := 1 / 2) (by norm_num) u hWeak.2.2.2.1
  have hTail₁ : tailTimeNorm ∞ J s (1 / 2) 0 U ≤ ENNReal.ofReal
      ((R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M) := by
    change tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s (1 / 2) 0 U = _ at hTailEq
    rw [hTailEq]
    simpa only [invExponent_top, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      show R * (1 / 2) = R / 2 by ring] using hTail
  calc
    _ ≤ ENNReal.ofReal (R ^ (-(d : ℝ) / 2) * M) + ENNReal.ofReal
        ((R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M) :=
      add_le_add hMass hTail₁
    _ = _ := by
      dsimp only [C]
      rw [add_mul, ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hR.le _) hM)
        (by positivity)]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
