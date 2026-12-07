/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! Localized L² duality from an order bound on the adjoint. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set
open scoped InnerProductSpace

/-- An order bound for the adjoint on functions supported in `D` gives the
localized L² bound for the forward operator on nonnegative data supported in
`B`. The test is the actual indicator of the forward image on `D`. -/
theorem localized_l2_bound_of_adjoint_order
    {d : ℕ}
    (P Q : (Lp ℝ 2 (volume : Measure (Space d))) →
      (Lp ℝ 2 (volume : Measure (Space d))))
    (hAdj : ∀ v w : Lp ℝ 2 (volume : Measure (Space d)),
      ⟪P v, w⟫_ℝ = ⟪v, Q w⟫_ℝ)
    {f : Space d → ℝ} (hf2 : MemLp f 2 volume) (hf1 : Integrable f volume)
    (hf0 : 0 ≤ᵐ[volume] f)
    (B D : Set (Space d)) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hfSupport : ∀ᵐ x ∂volume, x ∉ B → f x = 0)
    {A : ℝ} (hA : 0 ≤ A)
    (hOrder : ∀ g : Lp ℝ 2 (volume : Measure (Space d)),
      (g : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] 0 →
      (Q g : Space d → ℝ) ≤ᵐ[volume.restrict B] fun _ => A * ‖g‖) :
    Real.sqrt (∫ x in D,
      ((P (hf2.toLp f) : Space d → ℝ) x) ^ 2 ∂volume) ≤
      A * ∫ x, f x ∂volume := by
  let F : Lp ℝ 2 (volume : Measure (Space d)) := hf2.toLp f
  let p : Lp ℝ 2 (volume : Measure (Space d)) := P F
  let u : Space d → ℝ := p
  let G : Space d → ℝ := D.indicator u
  have hG : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 ((Lp.memLp p).restrict D)
  let g : Lp ℝ 2 (volume : Measure (Space d)) := hG.toLp G
  have hgSupport : (g : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [ae_restrict_mem hD.compl, ae_restrict_of_ae hG.coeFn_toLp] with x hx hxg
    rw [hxg]
    exact Set.indicator_of_notMem (by simpa using hx) u
  have hInnerPG : ⟪p, g⟫_ℝ = ∫ x in D, u x ^ 2 ∂volume := by
    rw [L2.inner_def]
    calc
      (∫ x, ⟪p x, g x⟫_ℝ ∂volume) =
          ∫ x, D.indicator (fun y => u y ^ 2) x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp] with x hxg
        change g x = D.indicator u x at hxg
        by_cases hx : x ∈ D
        · rw [Real.inner_apply, hxg]
          simp [hx, pow_two, u]
        · rw [Real.inner_apply, hxg]
          simp [hx]
      _ = ∫ x in D, u x ^ 2 ∂volume := integral_indicator hD
  have hInnerGG : ⟪g, g⟫_ℝ = ∫ x in D, u x ^ 2 ∂volume := by
    rw [L2.inner_def]
    calc
      (∫ x, ⟪g x, g x⟫_ℝ ∂volume) =
          ∫ x, D.indicator (fun y => u y ^ 2) x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp] with x hxg
        change g x = D.indicator u x at hxg
        rw [Real.inner_apply, hxg]
        by_cases hx : x ∈ D
        · simp [hx, pow_two]
        · simp [hx]
      _ = ∫ x in D, u x ^ 2 ∂volume := integral_indicator hD
  have hNormSq : (∫ x in D, u x ^ 2 ∂volume) = ‖g‖ ^ 2 := by
    calc
      _ = ⟪g, g⟫_ℝ := hInnerGG.symm
      _ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have hPairInt : Integrable (fun x => f x * (Q g) x) volume :=
    (L2.integrable_inner F (Q g)).congr (by
      filter_upwards [hf2.coeFn_toLp] with x hFx
      change ⟪F x, (Q g) x⟫_ℝ = f x * (Q g) x
      rw [Real.inner_apply, hFx, mul_comm])
  have hInnerFQ : ⟪F, Q g⟫_ℝ = ∫ x, f x * (Q g) x ∂volume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp] with x hFx
    change ⟪F x, (Q g) x⟫_ℝ = f x * (Q g) x
    rw [Real.inner_apply, hFx, mul_comm]
  have hQOrder := hOrder g hgSupport
  have hProductOrder : ∀ᵐ x ∂volume.restrict B,
      f x * (Q g) x ≤ (A * ‖g‖) * f x := by
    filter_upwards [ae_restrict_of_ae hf0, hQOrder] with x hfx hQx
    calc
      f x * (Q g) x ≤ f x * (A * ‖g‖) :=
        mul_le_mul_of_nonneg_left hQx hfx
      _ = (A * ‖g‖) * f x := by ring
  have hPairIndicator : B.indicator (fun x => f x * (Q g) x) =ᵐ[volume]
      fun x => f x * (Q g) x := by
    filter_upwards [hfSupport] with x hfx
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hfx hx]
  have hPairSet :
      (∫ x in B, f x * (Q g) x ∂volume) =
        ∫ x, f x * (Q g) x ∂volume := by
    calc
      _ = ∫ x, B.indicator (fun y => f y * (Q g) y) x ∂volume :=
        (integral_indicator hB).symm
      _ = _ := integral_congr_ae hPairIndicator
  have hMassIndicator : B.indicator f =ᵐ[volume] f := by
    filter_upwards [hfSupport] with x hfx
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hfx hx]
  have hMassSet :
      (∫ x in B, f x ∂volume) = ∫ x, f x ∂volume := by
    calc
      _ = ∫ x, B.indicator f x ∂volume := (integral_indicator hB).symm
      _ = _ := integral_congr_ae hMassIndicator
  have hIntegralOn :
      (∫ x in B, f x * (Q g) x ∂volume) ≤
        ∫ x in B, (A * ‖g‖) * f x ∂volume := by
    exact integral_mono_ae
      (hPairInt.mono_measure Measure.restrict_le_self)
      ((hf1.const_mul (A * ‖g‖)).mono_measure Measure.restrict_le_self)
      hProductOrder
  have hIntegralBound :
      (∫ x, f x * (Q g) x ∂volume) ≤
        (A * ‖g‖) * ∫ x, f x ∂volume := by
    calc
      _ = ∫ x in B, f x * (Q g) x ∂volume := hPairSet.symm
      _ ≤ ∫ x in B, (A * ‖g‖) * f x ∂volume := hIntegralOn
      _ = (A * ‖g‖) * ∫ x in B, f x ∂volume := integral_const_mul _ _
      _ = (A * ‖g‖) * ∫ x, f x ∂volume := by rw [hMassSet]
  have hMassNonneg : 0 ≤ ∫ x, f x ∂volume := integral_nonneg_of_ae hf0
  have hSqBound : ‖g‖ ^ 2 ≤ A * ‖g‖ * ∫ x, f x ∂volume := by
    calc
      _ = ∫ x in D, u x ^ 2 ∂volume := hNormSq.symm
      _ = ⟪p, g⟫_ℝ := hInnerPG.symm
      _ = ⟪F, Q g⟫_ℝ := hAdj F g
      _ = ∫ x, f x * (Q g) x ∂volume := hInnerFQ
      _ ≤ (A * ‖g‖) * ∫ x, f x ∂volume := hIntegralBound
      _ = A * ‖g‖ * ∫ x, f x ∂volume := by ring
  have hNormLe : ‖g‖ ≤ A * ∫ x, f x ∂volume := by
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0]
      exact mul_nonneg hA hMassNonneg
    · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      have hProduct : ‖g‖ * ‖g‖ ≤
          (A * ∫ x, f x ∂volume) * ‖g‖ := by
        calc
          _ = ‖g‖ ^ 2 := by ring
          _ ≤ A * ‖g‖ * ∫ x, f x ∂volume := hSqBound
          _ = (A * ∫ x, f x ∂volume) * ‖g‖ := by ring
      exact le_of_mul_le_mul_right hProduct hgpos
  calc
    Real.sqrt (∫ x in D, u x ^ 2 ∂volume) = Real.sqrt (‖g‖ ^ 2) := by
      rw [hNormSq]
    _ = ‖g‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ A * ∫ x, f x ∂volume := hNormLe

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
