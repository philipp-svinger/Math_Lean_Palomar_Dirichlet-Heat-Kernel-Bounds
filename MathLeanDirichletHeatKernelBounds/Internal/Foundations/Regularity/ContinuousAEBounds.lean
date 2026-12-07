/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Lattice

/-! Generic extension of an almost-everywhere bound for a continuous
subtype representative, together with the closed-top-cylinder specialization.
The geometric closure condition is proved for that cylinder; no PDE statement
or representative value outside the subtype is assumed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal

/-- A continuous function on a measurable set inherits any almost-everywhere
upper bound on that set, provided the measure is positive on nonempty opens
and the set is contained in the closure of its interior. The ambient extension
used in the proof is auxiliary and is not part of the exported interface. -/
theorem continuous_le_of_ae_le
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure]
    (A : Set α) (hAmeas : MeasurableSet A)
    (hA : A ⊆ closure (interior A))
    (v : A → ℝ) (hv : Continuous v) (M : ℝ)
    (hAE : ∀ᵐ z : A ∂μ.comap (Subtype.val : A → α), v z ≤ M) :
    ∀ z : A, v z ≤ M := by
  classical
  let F : α → ℝ := fun x => if hx : x ∈ A then v ⟨x, hx⟩ else 0
  have hF : ContinuousOn F A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : A.domRestrict F = v := by
      funext z
      exact dite_eq_left z.property
    rw [hEq]
    exact hv
  have hAEambient :
      ∀ᵐ x ∂μ.restrict A, ∀ hx : x ∈ A, v ⟨x, hx⟩ ≤ M := by
    apply (ae_restrict_iff_subtype hAmeas).2
    filter_upwards [hAE] with z hz
    intro hx
    simpa using hz
  have hMax : (fun x => max (F x) M) =ᵐ[μ.restrict A] fun _ => M := by
    filter_upwards [hAEambient, ae_restrict_mem hAmeas] with x hx hmem
    simp only [F, dite_eq_left hmem, max_eq_right (hx hmem)]
  have hEqOn := Measure.eqOn_of_ae_eq (μ := μ) hMax (hF.sup continuousOn_const)
    continuousOn_const hA
  intro z
  have hz : max (v z) M = M := by
    simpa only [F, dite_eq_left z.property] using hEqOn z.property
  exact (max_eq_right_iff).mp hz

/-- The interval form used when a time trace is given almost everywhere on
the open interval and is continuous on its terminal-half-open subtype. -/
theorem continuous_le_of_ae_le_Ioc
    (a b M : ℝ) (F : {t : ℝ // t ∈ Ioc a b} → ℝ) (hF : Continuous F)
    (hAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ ht : t ∈ Ioc a b, F ⟨t, ht⟩ ≤ M) :
    ∀ t : {t : ℝ // t ∈ Ioc a b}, F t ≤ M := by
  rw [MathLeanDirichletHeatKernelBounds.Internal.volume_restrict_Ioo_eq_Ioc a b] at hAE
  have hAEsub :
      ∀ᵐ t : {t : ℝ // t ∈ Ioc a b}
        ∂(volume : Measure ℝ).comap (Subtype.val : {t : ℝ // t ∈ Ioc a b} → ℝ),
        F t ≤ M := by
    have h := (ae_restrict_iff_subtype measurableSet_Ioc).mp hAE
    filter_upwards [h] with t ht
    simpa using ht t.property
  exact continuous_le_of_ae_le (volume : Measure ℝ) (Ioc a b)
    measurableSet_Ioc (Ioc_subset_closure_interior a b) F hF M hAEsub

/-- A continuous representative on a closed-top spacetime cylinder inherits
an almost-everywhere absolute bound at every subtype point, including time
`b`. The input uses the actual comap of spacetime volume to the cylinder. -/
theorem continuous_abs_le_closedTopCylinder
    {d : ℕ} (a b : ℝ) (_hab : a < b) (x₀ : Space d) (r : ℝ) (_hr : 0 < r)
    (v : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ r} → ℝ)
    (hv : Continuous v) (M : ℝ)
    (hAE : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ r}
      ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ r} → SpaceTime d),
      |v z| ≤ M) :
    ∀ z : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ r}, |v z| ≤ M := by
  let A : Set (SpaceTime d) := Ioc a b ×ˢ Metric.ball x₀ r
  have hAmeas : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hball : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
  have hA : A ⊆ closure (interior A) := by
    dsimp [A]
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change (t, x) ∈ closure (interior (Ioc a b ×ˢ Metric.ball x₀ r))
    rw [interior_prod_eq, closure_prod_eq, hball.interior_eq]
    exact ⟨Ioc_subset_closure_interior a b ht, subset_closure hx⟩
  exact continuous_le_of_ae_le (volume : Measure (SpaceTime d)) A hAmeas hA
    (fun z => |v z|) hv.abs M hAE

end MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity
