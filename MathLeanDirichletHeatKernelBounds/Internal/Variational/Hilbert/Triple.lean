/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyDensity
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! The zero-exterior energy space, its L² pivot, and the dual pairing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure
open MathLeanDirichletHeatKernelBounds.Internal
open scoped RealInnerProductSpace
open scoped InnerProductSpace

/-- A real Hilbert triple is specified by its dense, injective inclusion. -/
structure HilbertTriple (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  completeV : CompleteSpace V
  completeH : CompleteSpace H
  separableV : SecondCountableTopology V
  separableH : SecondCountableTopology H
  inclusion : V →L[ℝ] H
  inclusion_injective : Function.Injective inclusion
  inclusion_denseRange : DenseRange inclusion

namespace HilbertTriple

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert pivot maps an L² vector to its functional on the energy space. -/
def pivot (T : HilbertTriple V H) (h : H) : V →L[ℝ] ℝ :=
  (innerSL ℝ h).comp T.inclusion

/-- The pivot as a bounded linear map into the real continuous dual. -/
def pivotCLM (T : HilbertTriple V H) : H →L[ℝ] (V →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip T.inclusion).comp (innerSL ℝ)

@[simp] theorem pivotCLM_apply (T : HilbertTriple V H) (h : H) :
    T.pivotCLM h = T.pivot h := rfl

@[simp] theorem pivot_apply (T : HilbertTriple V H) (h : H) (v : V) :
    T.pivot h v = ⟪h, T.inclusion v⟫_ℝ := rfl

theorem norm_pivot_le (T : HilbertTriple V H) (h : H) :
    ‖T.pivot h‖ ≤ ‖T.inclusion‖ * ‖h‖ := by
  calc
    ‖T.pivot h‖ ≤ ‖innerSL ℝ h‖ * ‖T.inclusion‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖T.inclusion‖ * ‖h‖ := by
      rw [innerSL_apply_norm]
      ring

theorem norm_pivotCLM_apply_le (T : HilbertTriple V H) (h : H) :
    ‖T.pivotCLM h‖ ≤ ‖T.inclusion‖ * ‖h‖ := by
  simpa only [pivotCLM_apply] using T.norm_pivot_le h

theorem pivot_injective (T : HilbertTriple V H) : Function.Injective T.pivot := by
  intro h k heq
  apply T.inclusion_denseRange.eq_of_inner_left (𝕜 := ℝ)
  intro v
  exact congrArg (fun f : V →L[ℝ] ℝ => f v) heq

end HilbertTriple

instance instSecondCountableTopologyHsZero {d : ℕ} (s : ℝ) (D : Set (Space d)) :
    SecondCountableTopology (HsZero d s D) :=
  TopologicalSpace.Subtype.secondCountableTopology (HsZero d s D : Set (Hs d s))

instance instSecondCountableTopologyDomainL2 {d : ℕ} (D : Set (Space d)) :
    SecondCountableTopology (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) := by
  have : MeasurableSpace.CountablyGenerated (Space d) := inferInstance
  have : SFinite ((volume : Measure (Space d)).restrict D) := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : IsSeparable ((volume : Measure (Space d)).restrict D) := inferInstance
  infer_instance

/-- The complete separable zero-exterior energy space, densely embedded in domain L². -/
def energyTriple {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) :
    HilbertTriple (HsZero d s D) (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) where
  completeV := inferInstance
  completeH := inferInstance
  separableV := inferInstance
  separableH := inferInstance
  inclusion := HsZero.toL2DomainCLM s D
  inclusion_injective := HsZero.toL2Domain_injective s D
  inclusion_denseRange := HsZero_toL2_denseRange hd s hs0 hs1 D hD

@[simp] theorem energyTriple_inclusion_apply {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).inclusion v = HsZero.toL2Domain s D v := rfl

/-- Evaluation of the concrete pivot on a genuine zero-exterior test. -/
theorem pivot_apply {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    (h : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).pivot h v =
      ⟪h, HsZero.toL2Domain s D v⟫_ℝ := by
  rfl

/-- The concrete pivot is injective because zero-exterior energy functions are L²-dense. -/
theorem pivot_injective {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) :
    Function.Injective (energyTriple hd s hs0 hs1 D hD).pivot :=
  (energyTriple hd s hs0 hs1 D hD).pivot_injective

end MathLeanDirichletHeatKernelBounds.Internal.Variational
