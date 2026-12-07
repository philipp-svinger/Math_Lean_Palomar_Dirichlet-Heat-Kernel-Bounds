/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.MeasurableL2EvaluationKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

import Mathlib.Topology.Order.Lattice

/-! Pointwise bounded linear evaluation from the Dirichlet energy sections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal

/-- An almost-everywhere order on an open spacetime or spatial patch is
the pointwise order of the continuous representatives. -/
theorem leOn_of_ae_le_continuousOn
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [μ.IsOpenPosMeasure] {A : Set Y} (hA : IsOpen A)
    {f g : Y → ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (h : ∀ᵐ z ∂μ.restrict A, f z ≤ g z) : ∀ z ∈ A, f z ≤ g z := by
  have hEq : (fun z => min (f z) (g z)) =ᵐ[μ.restrict A] f :=
    h.mono fun _ hz => min_eq_left hz
  have hPoint := Measure.eqOn_open_of_ae_eq hEq hA (hf.inf hg) hf
  intro z hz
  exact (hPoint hz).symm.le.trans (min_le_right _ _)

/-- Exact sections of a linear L² evolution define bounded linear
point evaluations wherever their continuous representatives have a
local L² evaluation bound. -/
theorem continuous_sections_point_evaluation_exists
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) (J : Set ℝ) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := J ×ˢ Ω
    ∀ (E : (t : ℝ) → t ∈ J → H →ₗ[ℝ] H) (U : H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (U g) Q) →
      (∀ (t : ℝ) (ht : t ∈ J) (g : H),
        (fun x => U g (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ)) →
      (∀ z ∈ Q, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H, ‖U g z‖ ≤ C * ‖g‖) →
      ∃ ev : Q → (H →L[ℝ] ℝ), ∀ z g, ev z g = U g z := by
  intro μ H Q E U hU hSections hBound
  have hSectionCont (t : ℝ) (ht : t ∈ J) (g : H) :
      ContinuousOn (fun x => U g (t, x)) Ω :=
    (hU g).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)
  have hAdd (z : Q) (g h : H) : U (g + h) z = U g z + U h z := by
    let t := z.val.1
    have ht : t ∈ J := z.property.1
    have hEq : (fun x => U (g + h) (t, x)) =ᵐ[μ] fun x => U g (t, x) + U h (t, x) := by
      have hSum := hSections t ht (g + h)
      rw [map_add] at hSum
      filter_upwards [hSum, hSections t ht g, hSections t ht h,
        Lp.coeFn_add (E t ht g) (E t ht h)] with x hx hxg hxh hadd
      rw [hx, hadd, Pi.add_apply, ← hxg, ← hxh]
    exact Measure.eqOn_open_of_ae_eq hEq hΩ (hSectionCont t ht _)
      ((hSectionCont t ht g).add (hSectionCont t ht h)) z.property.2
  have hSmul (z : Q) (c : ℝ) (g : H) : U (c • g) z = c * U g z := by
    let t := z.val.1
    have ht : t ∈ J := z.property.1
    have hEq : (fun x => U (c • g) (t, x)) =ᵐ[μ] fun x => c * U g (t, x) := by
      have hScale := hSections t ht (c • g)
      rw [map_smul] at hScale
      filter_upwards [hScale, hSections t ht g, Lp.coeFn_smul c (E t ht g)] with x hx hxg hsmul
      rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, ← hxg]
    exact Measure.eqOn_open_of_ae_eq hEq hΩ (hSectionCont t ht _)
      (continuousOn_const.mul (hSectionCont t ht g)) z.property.2
  let L (z : Q) : H →ₗ[ℝ] ℝ := {
    toFun := fun g => U g z
    map_add' := hAdd z
    map_smul' := hSmul z
  }
  choose C hC hB using fun z : Q => hBound z z.property
  let ev (z : Q) : H →L[ℝ] ℝ := (L z).mkContinuous (C z) (hB z)
  exact ⟨ev, fun _ _ => rfl⟩

/-- The continuous energy representatives define pointwise linear
evaluations on the open cylinder. Their local L² bounds yield a single
jointly measurable density representing all data at every evaluation
point. Positivity is inherited from the energy evolution. -/
theorem dirichlet_point_evaluation_density_exists
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (a b : ℝ) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo a b ×ˢ Ω
    ∀ (E : (t : ℝ) → t ∈ Ioo a b → H →ₗ[ℝ] H)
      (U : H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (U g) Q) →
      (∀ (t : ℝ) (ht : t ∈ Ioo a b) (g : H),
        (fun x => U g (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ)) →
      (∀ (t : ℝ) (ht : t ∈ Ioo a b) (g : H),
        (∀ᵐ x ∂μ, 0 ≤ g x) → ∀ᵐ x ∂μ, 0 ≤ E t ht g x) →
      (∀ z ∈ Q, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H, ‖U g z‖ ≤ C * ‖g‖) →
      ∃ k : Q → Space d → ℝ, Measurable (Function.uncurry k) ∧
        (∀ z x, 0 ≤ k z x) ∧
        ∀ z : Q, MemLp (k z) 2 μ ∧ ∀ g : H,
          Integrable (fun x => k z x * g x) μ ∧
          U g z = ∫ x, k z x * g x ∂μ := by
  intro μ H Q E U hU hSections hPos hBound
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  obtain ⟨ev, heval⟩ := continuous_sections_point_evaluation_exists Ω hΩ (Ioo a b)
    E U hU hSections hBound
  have hMeas (g : H) : Measurable fun z => ev z g := by
    have hEq : (fun z : Q => ev z g) = Q.domRestrict (U g) :=
      funext fun z => heval z g
    rw [hEq]
    exact (continuousOn_iff_continuous_domRestrict.mp (hU g)).measurable
  have hEvPos (z : Q) (g : H) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) : 0 ≤ ev z g := by
    let t := z.val.1
    have ht : t ∈ Ioo a b := z.property.1
    have hp : ∀ᵐ x ∂μ, 0 ≤ U g (t, x) := by
      filter_upwards [hPos t ht g hg, hSections t ht g] with x hx he
      exact hx.trans_eq he.symm
    have hCont : ContinuousOn (fun x => U g (t, x)) Ω :=
      (hU g).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)
    rw [heval]
    exact leOn_of_ae_le_continuousOn volume hΩ continuousOn_const hCont hp z.val.2 z.property.2
  obtain ⟨k, hMeasK, hKPos, hKRep⟩ :=
    measurable_positive_l2_evaluation_density_exists μ ev hMeas hEvPos
  exact ⟨k, hMeasK, hKPos, fun z => ⟨(hKRep z).1, fun g =>
    ⟨((hKRep z).2 g).1, (heval z g).symm.trans ((hKRep z).2 g).2⟩⟩⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
