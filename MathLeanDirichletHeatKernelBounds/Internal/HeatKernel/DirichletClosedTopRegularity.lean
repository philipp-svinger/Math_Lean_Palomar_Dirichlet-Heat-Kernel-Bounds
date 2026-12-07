/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffHalfPatch
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback

/-! A physical closed-top boundary Holder estimate for actual homogeneous
Dirichlet weak solutions, with the normalized L2 and tail budget. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic
open scoped ENNReal

/-- A normalized unit-scale homogeneous estimate gives a representative on
the physical half-cylinder closure, with the parabolic Holder scaling. -/
theorem dirichlet_closed_top_holder_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper
        (cylinder s (univ : Set (Space d)) 1)
        (rescaleKernel K s t₀ x₀ R hR O) →
      ∀ (u : SpaceTime d → ℝ) (M : ℝ),
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let E := Ω ∩ B
        let X := spatialAffine x₀ R hR O
        let P := spacetimeAffine t₀ x₀ R s hR O
        let Ω₀ := X ⁻¹' Ω
        let J := Ioo (-1 : ℝ) 0
        let U (z : SpaceTime d) := u (P z)
        IsWeakSolution s K I E u (fun _ => 0) →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        eLpNorm U 2 (volume.restrict (cylinder s Ω₀ 1)) +
            tailTimeNorm ∞ J s (1 / 2) 0 U ≤ ENNReal.ofReal M →
        ∃ V : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn
            (centeredCylinder s Ω t₀ x₀ (R * (1 / 2))) u V ∧
          ContinuousOn V
            (closure (centeredCylinder s Ω t₀ x₀ (R * (1 / 2)))) ∧
          parabolicHolderNorm s s
            (closure (centeredCylinder s Ω t₀ x₀ (R * (1 / 2)))) V ≤
            ENNReal.ofReal (R ^ (-s) * (C * M)) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  let X := spatialAffine x₀ R hR O
  let Ω₀ := X ⁻¹' Ω
  have hΩ₀ : IsC1AlphaDomain α Ω₀ :=
    hΩ.preimage_spatialAffine hα.le x₀ R hR O
  have hGap : (d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞ < s := by
    simpa only [invExponent_top, mul_zero, zero_add, add_zero] using hs
  obtain ⟨C, hC, hSharp⟩ :=
    sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper
      (p := ∞) (q := ∞) (r := ∞)
      (hp := by norm_num) (hq := by simp) (hr := by simp) hGap Ω₀ hΩ₀
  refine ⟨C, hC, ?_⟩
  intro K hK hKH u M I B E X P Ω₀ J U hWeak hZero hBudget
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  have hK₁ : IsEllipticKernel s lower upper K₁ :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hAffine :=
    sharp_boundary_equation_affine_data
      hd hs Ω hΩ.1 K t₀ x₀ R hR O ∞ ∞ u (fun _ => 0) hWeak hZero
  have hWeak₁ : IsWeakSolution s K₁ J (Ω₀ ∩ ball (0 : Space d) 1) U (fun _ => 0) := by
    simpa only [mul_zero] using hAffine.1
  have hZero₁ : U =ᵐ[volume.restrict
      (J ×ˢ (ball (0 : Space d) 1 \ Ω₀))] 0 := hAffine.2.1
  let L₂ := eLpNorm U 2 (volume.restrict (cylinder s Ω₀ 1))
  let T := tailTimeNorm ∞ J s (1 / 2) 0 U
  have hBudget' : L₂ + T ≤ ENNReal.ofReal M := hBudget
  have hSumFinite : L₂ + T < ∞ := hBudget'.trans_lt ENNReal.ofReal_lt_top
  have hT : T < ∞ := (ENNReal.add_lt_top.mp hSumFinite).2
  have hFzero : mixedLpNorm ∞ ∞ J (Ω₀ ∩ ball (0 : Space d) 1)
      (fun _ : SpaceTime d => 0) = 0 := by
    simp [mixedLpNorm]
  obtain ⟨V₀, hV₀, hV₀C, hV₀Norm, _hTrace⟩ :=
    hSharp K₁ hK₁ hKH U (fun _ => 0) hWeak₁ hZero₁ hT (by
      rw [hFzero]
      exact ENNReal.zero_lt_top)
  have hV₀Norm' : parabolicHolderNorm s s
      (closure (cylinder s Ω₀ (1 / 2))) V₀ ≤
      ENNReal.ofReal C * (L₂ + T) := by
    simpa [L₂, T, J, Ω₀, mixedLpNorm] using hV₀Norm
  have hV₀Norm'' : parabolicHolderNorm s s
      (closure (cylinder s Ω₀ (1 / 2))) V₀ ≤ ENNReal.ofReal (C * M) := by
    refine hV₀Norm'.trans ?_
    calc
      ENNReal.ofReal C * (L₂ + T) ≤ ENNReal.ofReal C * ENNReal.ofReal M :=
        mul_le_mul' le_rfl hBudget'
      _ = ENNReal.ofReal (C * M) := (ENNReal.ofReal_mul hC.le).symm
  obtain ⟨hRep, hCont, hNorm⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.closed_cylinder_holder_affine_pushforward
      hs hs.le Ω t₀ x₀ hR hR₁ O (ρ := 1 / 2) (by norm_num)
      u V₀ (C * M) hV₀ hV₀C hV₀Norm''
  exact ⟨fun z => V₀ ((spacetimeAffine t₀ x₀ R s hR O).symm z), hRep, hCont, hNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
