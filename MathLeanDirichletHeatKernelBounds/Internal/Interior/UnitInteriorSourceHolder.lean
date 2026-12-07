/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitInteriorHolderFromBuffer
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitInteriorDataBuffer
import Mathlib.Basic.Real.ConjExponents

/-! Interior Hölder representatives from the original unit-cylinder data. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The solution has a continuous representative with a full Hölder norm on
the closed half-cylinder, up to and including the mixed-forcing endpoint. -/
theorem publicWeak_unit_interior_source_holder_exists
    {d : ℕ} {s σ lower upper γ : ℝ} {q r : ℝ≥0∞}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
  ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper
        (centeredCylinder s (univ : Set (Space d)) 0 0 1) K →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
        ∀ T : ℝ, 0 ≤ T →
          mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
          (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
            tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T) →
          ∃ v : SpaceTime d → ℝ,
            IsContinuousRepresentativeOn
              (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 2)) u v ∧
            ContinuousOn v
              (closure (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 2))) ∧
            parabolicHolderNorm s γ
              (closure (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 2))) v ≤
              ENNReal.ofReal (C * ((eLpNorm u 2
                (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))).toReal +
                T + (mixedLpNorm q r (Ioo (-1 : ℝ) 0)
                  (ball (0 : Space d) 1) f).toReal)) := by
  have hd : 0 < d := by
    have hTwoS : 0 < 2 * s := by positivity
    exact_mod_cast hTwoS.trans hds
  have hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    simpa only [add_comm] using sub_pos.mp (hγ.trans_le hγF)
  let : ENNReal.HolderConjugate q (ENNReal.conjExponent q) := .conjExponent hq
  let : ENNReal.HolderConjugate r (ENNReal.conjExponent r) := .conjExponent hr
  obtain ⟨a, C, ha, ha₈, hC, hBufferedHolder⟩ :=
    unit_interior_holder_from_buffer_exists (d := d) hs hs₁ hds hσ hσs hlower hupper
      hγ hγmax hq hr hγF
  obtain ⟨M, hM, hBuffer⟩ := publicWeak_unit_interior_buffer_exists hd hs hs₁ hds
    q r (ENNReal.conjExponent q) (ENNReal.conjExponent r) hq hr hgap lower upper hlower hupper
  obtain ⟨Ca, hCa, hData⟩ := hBuffer a ha ha₈
  refine ⟨C * (M + Ca + 1), by positivity, ?_⟩
  intro K hK hKH u f hWeak T hT hF hTail
  let J := Ioo (-1 : ℝ) 0
  let B := ball (0 : Space d) 1
  let F := mixedLpNorm q r J B f
  let N := (eLpNorm u 2 (volume.restrict (J ×ˢ B))).toReal + T + F.toReal
  have hN : 0 ≤ N := by
    dsimp only [N]
    positivity
  have hKH' : IsHolderKernelOn s σ upper (J ×ˢ B) K := by
    simpa only [centeredCylinder, backwardInterval, Real.one_rpow, zero_sub, univ_inter]
      using hKH
  obtain ⟨hHeight, hTailLocal⟩ := hData K hK u f hWeak T hT hTail hF
  have hHeight' : ∀ᵐ z ∂volume.restrict (cylinder s (univ : Set (Space d)) (3 / 4)),
      |u z| ≤ M * N := by
    simpa only [cylinder, univ_inter, N, J, B, F] using hHeight
  have hTailLocal' (x : Space d) (hx : x ∈ ball 0 (5 / 8)) :
      ∀ᵐ t ∂volume.restrict (backwardInterval s 0 (3 / 4)),
        tail s (a / 2) x u t ≤ ENNReal.ofReal (Ca * N) := by
    have hx' : ‖x‖ ≤ 5 / 8 := le_of_lt (by
      simpa only [dist_eq_norm, sub_zero] using mem_ball.mp hx)
    simpa only [backwardInterval, zero_sub, N, J, B, F] using hTailLocal x hx'
  obtain ⟨V, hVRep, hVCont, hVNorm⟩ :=
    hBufferedHolder K hK hKH' u f (M * N) (Ca * N) (mul_nonneg hM.le hN)
      (mul_nonneg hCa.le hN) hWeak hHeight' hF hTailLocal'
  have hBudget : C * (M * N + Ca * N + F.toReal) ≤ C * (M + Ca + 1) * N := by
    have hFN : F.toReal ≤ N := by
      have hMass : 0 ≤ (eLpNorm u 2 (volume.restrict (J ×ˢ B))).toReal :=
        ENNReal.toReal_nonneg
      exact le_add_of_nonneg_left (add_nonneg hMass hT)
    calc
      _ ≤ C * (M * N + Ca * N + N) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hFN) hC.le
      _ = _ := by ring
  refine ⟨V, ?_, ?_, ?_⟩
  · simpa only [centeredCylinder_zero_eq] using hVRep
  · simpa only [centeredCylinder_zero_eq] using hVCont
  · simpa only [centeredCylinder_zero_eq, N, J, B, F] using
      hVNorm.trans (ENNReal.ofReal_le_ofReal hBudget)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
