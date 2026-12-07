/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelRows

/-! Continuous densities obtained at different split times agree on overlaps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped Topology

open Classical in
/-- Continuous pieces that represent the same functional on every overlap
glue to a single continuous density on the open time interval. -/
theorem continuous_kernel_pieces_glue_with_overlap
    {d : ℕ} {a b : ℝ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo a b ×ˢ Ω
    let Γ (τ : Ioo a b) := Ioc τ.val b ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ),
      ∀ (p : (τ : Ioo a b) → Γ τ × Ω → ℝ), (∀ τ, Continuous (p τ)) →
      (∀ τ : Ioo a b,
        (let row : Γ τ → Space d → ℝ := fun z y =>
          if hy : y ∈ Ω then p τ (z, ⟨y, hy⟩) else 0
         ∀ z, MemLp (row z) 2 μ ∧
           ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
             (z.val.1 < b → U f z.val = ∫ y, row z y * f y ∂μ))) →
      ∃ k : Q → Space d → ℝ,
        Continuous (fun z : Q × Ω => k z.1 z.2) ∧
        (∀ z y, y ∉ Ω → k z y = 0) ∧
        (∀ (τ : Ioo a b) (z : Q) (ht : τ.val < z.val.1) (y : Ω),
          k z y = p τ (⟨z.val, ⟨⟨ht, z.property.1.2.le⟩, z.property.2⟩⟩, y)) ∧
        ∀ z, MemLp (k z) 2 μ ∧
          ∀ f : H, Integrable (fun y => k z y * f y) μ ∧
            U f z.val = ∫ y, k z y * f y ∂μ := by
  intro μ H Q Γ U p hp hRows
  let row (τ : Ioo a b) (z : Γ τ) (y : Space d) :=
    if hy : y ∈ Ω then p τ (z, ⟨y, hy⟩) else 0
  let lift (τ : Ioo a b) (z : Q) (ht : τ.val < z.val.1) : Γ τ :=
    ⟨z.val, ⟨⟨ht, z.property.1.2.le⟩, z.property.2⟩⟩
  let mid (z : Q) : Ioo a b := ⟨(a + z.val.1) / 2,
    ⟨by linarith only [z.property.1.1], by linarith only [z.property.1.1, z.property.1.2]⟩⟩
  have hMid (z : Q) : (mid z).val < z.val.1 := by
    change (a + z.val.1) / 2 < z.val.1
    linarith only [z.property.1.1]
  let k (z : Q) (y : Space d) := row (mid z) (lift (mid z) z (hMid z)) y
  have hRowCont (τ : Ioo a b) (z : Γ τ) : ContinuousOn (row τ z) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := (hp τ).comp (continuous_const (y := z) |>.prodMk continuous_id)
    convert h using 1
    funext y
    exact dite_eq_left y.property
  have hData (z : Q) (τ : Ioo a b) (ht : τ.val < z.val.1) :
      MemLp (row τ (lift τ z ht)) 2 μ ∧
        ∀ f : H, Integrable (fun y => row τ (lift τ z ht) y * f y) μ ∧
          U f z.val = ∫ y, row τ (lift τ z ht) y * f y ∂μ := by
    have h := hRows τ (lift τ z ht)
    exact ⟨h.1, fun f => ⟨(h.2 f).1, (h.2 f).2 z.property.1.2⟩⟩
  have hOverlap (z : Q) (τ : Ioo a b) (ht : τ.val < z.val.1) :
      EqOn (k z) (row τ (lift τ z ht)) Ω := by
    have h₁ := hData z (mid z) (hMid z)
    have h₂ := hData z τ ht
    have hae : k z =ᵐ[μ] row τ (lift τ z ht) :=
      kernel_row_ae_eq_of_integrals_eq h₁.1 h₂.1
        (fun f => (h₁.2 f).2.symm.trans (h₂.2 f).2)
    exact Measure.eqOn_open_of_ae_eq hae hΩ
      (hRowCont _ _) (hRowCont _ _)
  have hOverlap' (τ : Ioo a b) (z : Q) (ht : τ.val < z.val.1) (y : Ω) :
      k z y = p τ (lift τ z ht, y) :=
    (hOverlap z τ ht y.property).trans (dite_eq_left y.property)
  refine ⟨k, continuous_iff_continuousAt.mpr ?_, ?_, hOverlap',
    fun z => hData z (mid z) (hMid z)⟩
  · intro z₀
    let τ := mid z₀.1
    let W : Set (Q × Ω) := {z | τ.val < z.1.val.1}
    have hW : IsOpen W :=
      isOpen_lt continuous_const ((continuous_subtypeVal.comp continuous_fst).fst)
    have hz₀ : z₀ ∈ W := hMid z₀.1
    let F (z : W) : Γ τ × Ω := (lift τ z.val.1 z.property, z.val.2)
    have hF : Continuous F := by
      have hv : Continuous (Subtype.val : W → Q × Ω) := continuous_subtypeVal
      exact ((continuous_subtypeVal.comp hv.fst).subtype_mk _).prodMk hv.snd
    have hEq (z : W) : k z.val.1 z.val.2 = p τ (F z) :=
      hOverlap' τ z.val.1 z.property z.val.2
    have hOn : ContinuousOn (fun z : Q × Ω => k z.1 z.2) W := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hp τ |>.comp hF).congr (fun z => (hEq z).symm)
    exact hOn.continuousAt (hW.mem_nhds hz₀)
  · intro z y hy
    exact dite_eq_right hy

open Classical in
/-- The jointly continuous kernel density given by all the fixed splits. -/
theorem continuous_kernel_pieces_glue
    {d : ℕ} {a b : ℝ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo a b ×ˢ Ω
    let Γ (τ : Ioo a b) := Ioc τ.val b ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ),
      (∀ τ : Ioo a b, ∃ p : Γ τ × Ω → ℝ, Continuous p ∧
        (let row : Γ τ → Space d → ℝ := fun z y =>
          if hy : y ∈ Ω then p (z, ⟨y, hy⟩) else 0
         ∀ z, MemLp (row z) 2 μ ∧
           ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
             (z.val.1 < b → U f z.val = ∫ y, row z y * f y ∂μ))) →
      ∃ k : Q → Space d → ℝ,
        Continuous (fun z : Q × Ω => k z.1 z.2) ∧
        (∀ z y, y ∉ Ω → k z y = 0) ∧
        ∀ z, MemLp (k z) 2 μ ∧
          ∀ f : H, Integrable (fun y => k z y * f y) μ ∧
            U f z.val = ∫ y, k z y * f y ∂μ := by
  intro μ H Q Γ U hPieces
  choose p hp hRows using hPieces
  obtain ⟨k, hkC, hkZ, _, hkR⟩ := continuous_kernel_pieces_glue_with_overlap Ω hΩ U p hp hRows
  exact ⟨k, hkC, hkZ, hkR⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
