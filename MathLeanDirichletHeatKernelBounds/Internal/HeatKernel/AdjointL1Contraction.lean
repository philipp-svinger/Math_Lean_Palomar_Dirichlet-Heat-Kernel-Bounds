/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.L2Space

/-! The positive L² evolution loses no more than the mass allowed by its adjoint. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- A positive operator whose adjoint preserves the upper bound one is
L¹-contracting on its nonnegative L¹∩L² data. Only finite-measure
indicator functions are tested in the adjoint identity. -/
theorem l1_contraction_of_adjoint_le_one
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    let H := Lp ℝ 2 μ
    ∀ (P Q : H →L[ℝ] H),
      (∀ f g : H, ⟪P f, g⟫_ℝ = ⟪f, Q g⟫_ℝ) →
      (∀ f : H, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ (P f) x) →
      (∀ g : H, (∀ᵐ x ∂μ, g x ≤ 1) → ∀ᵐ x ∂μ, (Q g) x ≤ 1) →
      ∀ f : H, Integrable (f : X → ℝ) μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
        Integrable (P f : X → ℝ) μ ∧ (∫ x, (P f) x ∂μ) ≤ ∫ x, f x ∂μ := by
  intro H P Q hAdj hP hQ f hf hfPos
  classical
  have huPos := hP f hfPos
  let S := spanningSets μ
  have hMass (n : ℕ) :
      IntegrableOn (P f : X → ℝ) (S n) μ ∧ (∫ x in S n, (P f) x ∂μ) ≤ ∫ x, f x ∂μ := by
    have hS : MeasurableSet (S n) := measurableSet_spanningSets μ n
    let : IsFiniteMeasure (μ.restrict (S n)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
    have hu : IntegrableOn (P f : X → ℝ) (S n) μ :=
      ((Lp.memLp (P f)).restrict (S n)).integrable (by norm_num)
    let G : X → ℝ := (S n).indicator (fun _ => 1)
    have hg : MemLp G 2 μ := (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (memLp_const 1)
    let g : H := hg.toLp G
    have hgOne : ∀ᵐ x ∂μ, g x ≤ 1 := by
      filter_upwards [hg.coeFn_toLp] with x hx
      change g x = G x at hx
      rw [hx]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) x
    have hGh : (fun x => (S n).indicator (P f : X → ℝ) x) =ᵐ[μ] fun x => (P f) x * g x := by
      filter_upwards [hg.coeFn_toLp] with x hx
      change g x = G x at hx
      rw [hx]
      by_cases hmem : x ∈ S n <;> simp [G, hmem]
    have hInner (u v : H) : ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.inner_apply, mul_comm]
    refine ⟨hu, ?_⟩
    calc
      (∫ x in S n, (P f) x ∂μ) = ∫ x, (S n).indicator (P f : X → ℝ) x ∂μ :=
        (integral_indicator hS).symm
      _ = ∫ x, (P f) x * g x ∂μ := integral_congr_ae hGh
      _ = ⟪P f, g⟫_ℝ := (hInner _ _).symm
      _ = ⟪f, Q g⟫_ℝ := hAdj f g
      _ = ∫ x, f x * (Q g) x ∂μ := hInner _ _
      _ ≤ ∫ x, f x ∂μ := by
        have hInt : Integrable (fun x => f x * (Q g) x) μ :=
          (L2.integrable_inner f (Q g)).congr (ae_of_all _ fun x => by
            change ⟪f x, (Q g) x⟫_ℝ = f x * (Q g) x
            rw [Real.inner_apply, mul_comm])
        apply integral_mono_ae hInt hf
        filter_upwards [hfPos, hQ g hgOne] with x hx hqx
        exact (mul_le_mul_of_nonneg_left hqx hx).trans_eq (mul_one _)
  have hLin : (∫⁻ x, ENNReal.ofReal ((P f) x) ∂μ) ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
    rw [← setLIntegral_univ, ← iUnion_spanningSets μ,
      setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le]
    apply iSup_le
    intro n
    have hn := hMass n
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_restrict_of_ae huPos)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have huInt : Integrable (P f : X → ℝ) μ := by
    refine ⟨(Lp.memLp (P f)).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(P f) x‖ₑ ∂μ) < ∞
    rw [lintegral_congr_ae (huPos.mono fun x hx => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx])]
    exact hLin.trans_lt ENNReal.ofReal_lt_top
  have hIntLe := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLin
  rw [← ofReal_integral_eq_lintegral_ofReal huInt huPos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae huPos),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hfPos)] at hIntLe
  exact ⟨huInt, hIntLe⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
