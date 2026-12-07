/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelRows

/-! Pointwise composition of continuous kernels with exact endpoint evaluations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped InnerProductSpace

open Classical in
/-- Extend a continuous spatial section of a kernel to the ambient space. -/
noncomputable def kernelSectionZero {d : ℕ} {Ω : Set (Space d)}
    (f : Ω → ℝ) (x : Space d) : ℝ :=
  if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

open Classical in
theorem kernelSectionZero_of_mem {d : ℕ} {Ω : Set (Space d)}
    (f : Ω → ℝ) {x : Space d} (hx : x ∈ Ω) : kernelSectionZero f x = f ⟨x, hx⟩ :=
  dite_eq_left hx

theorem continuousOn_kernelSectionZero {d : ℕ} {Ω : Set (Space d)}
    {f : Ω → ℝ} (hf : Continuous f) : ContinuousOn (kernelSectionZero f) Ω := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext x
  exact kernelSectionZero_of_mem f x.property

/-- A continuous kernel representing a pair of adjoint endpoint operators.
The row and column formulas use every L² datum at each spatial point. -/
structure ContinuousEndpointKernel {d : ℕ} (Ω : Set (Space d))
    (P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) where
  density : Ω × Ω → ℝ
  forward : Ω → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] ℝ
  backward : Ω → Lp ℝ 2 (volume.restrict Ω) →L[ℝ] ℝ
  continuous_density : Continuous density
  continuous_forward : Continuous forward
  continuous_backward : Continuous backward
  nonnegative : ∀ z, 0 ≤ density z
  forward_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ Ω, forward ⟨x, hx⟩ f = (P f) x
  backward_ae (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ᵐ y ∂volume.restrict Ω, ∀ hy : y ∈ Ω, backward ⟨y, hy⟩ f = (Q f) y
  row_data (x : Ω) :
    let row := kernelSectionZero (fun y => density (x, y))
    MemLp row 2 (volume.restrict Ω) ∧ (∫ y in Ω, row y) ≤ 1 ∧
      ∀ g : Lp ℝ 2 (volume.restrict Ω),
        Integrable (fun y => row y * g y) (volume.restrict Ω) ∧
          forward x g = ∫ y in Ω, row y * g y
  column_data (y : Ω) :
    let col := kernelSectionZero (fun x => density (x, y))
    MemLp col 2 (volume.restrict Ω) ∧ (∫ x in Ω, col x) ≤ 1 ∧
      ∀ g : Lp ℝ 2 (volume.restrict Ω),
        Integrable (fun x => col x * g x) (volume.restrict Ω) ∧
          backward y g = ∫ x in Ω, col x * g x

namespace ContinuousEndpointKernel

variable {d : ℕ} {Ω : Set (Space d)}
  {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}

/-- The row of an endpoint kernel, with the original exterior zero. -/
noncomputable def row (k : ContinuousEndpointKernel Ω P Q) (x : Ω) : Space d → ℝ :=
  kernelSectionZero (fun y => k.density (x, y))

/-- The column of an endpoint kernel, with the original exterior zero. -/
noncomputable def column (k : ContinuousEndpointKernel Ω P Q) (y : Ω) : Space d → ℝ :=
  kernelSectionZero (fun x => k.density (x, y))

theorem continuousOn_row (k : ContinuousEndpointKernel Ω P Q) (x : Ω) :
    ContinuousOn (k.row x) Ω :=
  continuousOn_kernelSectionZero (k.continuous_density.comp (continuous_const.prodMk continuous_id))

end ContinuousEndpointKernel

/-- Continuous spatial evaluations agree pointwise when their physical
representatives agree almost everywhere on the open domain. -/
theorem continuous_spatial_values_eq_of_ae {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ Ω, f ⟨x, hx⟩ = g ⟨x, hx⟩)
    (x : Ω) : f x = g x := by
  have hAE : kernelSectionZero f =ᵐ[volume.restrict Ω] kernelSectionZero g := by
    filter_upwards [h, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
    simpa only [kernelSectionZero_of_mem _ hyΩ] using hy hyΩ
  have hEq := Measure.eqOn_open_of_ae_eq hAE hΩ
    (continuousOn_kernelSectionZero hf) (continuousOn_kernelSectionZero hg)
  simpa only [kernelSectionZero_of_mem _ x.property] using hEq x.property

/-- Continuous L² densities for exact continuous evaluations of the same
operator agree pointwise. The comparison is made at a fixed time. -/
theorem ContinuousEndpointKernel.density_eq_of_representative
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ {P Q : H →L[ℝ] H} (k : ContinuousEndpointKernel Ω P Q)
      (r : Ω → Space d → ℝ) (U : H → Ω → ℝ),
      (∀ f : H, Continuous (U f)) →
      (∀ f : H, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, U f ⟨x, hx⟩ = (P f) x) →
      (∀ x : Ω, ContinuousOn (r x) Ω ∧ MemLp (r x) 2 μ ∧
        ∀ f : H, U f x = ∫ y, r x y * f y ∂μ) →
      ∀ x y : Ω, k.density (x, y) = r x y := by
  intro μ H P Q k r U hUCont hUSec hRow x y
  have hEval (f : H) : k.forward x f = U f x := by
    apply continuous_spatial_values_eq_of_ae hΩ
      (k.continuous_forward.clm_apply continuous_const) (hUCont f) _ x
    filter_upwards [k.forward_ae f, hUSec f] with w hw hk hwΩ
    exact (hw hwΩ).trans (hk hwΩ).symm
  have hEq : k.row x =ᵐ[μ] r x :=
    kernel_row_ae_eq_of_integrals_eq (k.row_data x).1 (hRow x).2.1
      (fun f => (((k.row_data x).2.2 f).2.symm.trans (hEval f)).trans ((hRow x).2.2 f))
  have h := Measure.eqOn_open_of_ae_eq hEq hΩ (k.continuousOn_row x) (hRow x).1
  simpa only [ContinuousEndpointKernel.row, kernelSectionZero_of_mem _ y.property] using
      h y.property

/-- The Chapman–Kolmogorov identity for one triple of exact endpoint
operators, holding at every pair of spatial points. The integral is
absolutely convergent by the actual L² row and column bounds. -/
theorem continuous_endpoint_kernel_compose
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ {P₁ Q₁ P₂ Q₂ P Q : H →L[ℝ] H}
      (k₁ : ContinuousEndpointKernel Ω P₁ Q₁)
      (k₂ : ContinuousEndpointKernel Ω P₂ Q₂)
      (k : ContinuousEndpointKernel Ω P Q),
      (∀ g f : H, ⟪g, P₁ f⟫_ℝ = ⟪Q₁ g, f⟫_ℝ) →
      (∀ f : H, P₂ (P₁ f) = P f) →
      ∀ x y : Ω, Integrable (fun z => k₂.row x z * k₁.column y z) μ ∧
        k.density (x, y) = ∫ z, k₂.row x z * k₁.column y z ∂μ := by
  intro μ H P₁ Q₁ P₂ Q₂ P Q k₁ k₂ k hAdj hComp x y
  obtain ⟨p, hp, _, _, hPair, hRows⟩ := continuous_kernel_composition_density_and_columns_exists
    Ω hΩ k₂.forward k₂.continuous_forward P₁ Q₁ hAdj k₁.backward k₁.continuous_backward
    k₁.backward_ae
  let row := kernelSectionZero (fun w : Ω => p (x, w))
  have hP : MemLp row 2 μ ∧ ∀ f : H,
      Integrable (fun w => row w * f w) μ ∧
        k₂.forward x (P₁ f) = ∫ w, row w * f w ∂μ :=
    hRows x
  have hE (f : H) : k₂.forward x (P₁ f) = k.forward x f := by
    apply continuous_spatial_values_eq_of_ae hΩ
      (k₂.continuous_forward.clm_apply continuous_const)
      (k.continuous_forward.clm_apply continuous_const) _ x
    filter_upwards [k₂.forward_ae (P₁ f), k.forward_ae f] with w h₁ h₂ hw
    exact (h₁ hw).trans ((congrArg (fun a : H => a w) (hComp f)).trans (h₂ hw).symm)
  have hEq : k.row x =ᵐ[μ] row :=
    kernel_row_ae_eq_of_integrals_eq (k.row_data x).1 hP.1
      (fun f => (((k.row_data x).2.2 f).2.symm.trans (hE f).symm).trans ((hP.2 f).2))
  have hy : k.density (x, y) = p (x, y) := by
    have hCont : ContinuousOn row Ω := continuousOn_kernelSectionZero
      (hp.comp (continuous_const.prodMk continuous_id))
    have h := Measure.eqOn_open_of_ae_eq hEq hΩ (k.continuousOn_row x) hCont
    simpa only [ContinuousEndpointKernel.row, row, kernelSectionZero_of_mem _ y.property] using
      h y.property
  let hm : MemLp (k₁.column y) 2 μ := (k₁.column_data y).1
  let g : H := hm.toLp (k₁.column y)
  have hProd : (fun w => k₂.row x w * g w) =ᵐ[μ] fun w => k₂.row x w * k₁.column y w :=
    hm.coeFn_toLp.mono fun w hw => congrArg (fun r : ℝ => k₂.row x w * r) hw
  have hVal : p (x, y) = k₂.forward x g := by
    let r : H := (InnerProductSpace.toDual ℝ H).symm (k₂.forward x)
    calc
      p (x, y) = k₁.backward y r := hPair x y
      _ = ∫ w, k₁.column y w * r w ∂μ := ((k₁.column_data y).2.2 r).2
      _ = ⟪r, g⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hm.coeFn_toLp] with w hw
        rw [Real.inner_apply, hw, mul_comm]
      _ = k₂.forward x g := InnerProductSpace.toDual_symm_apply (x := g) (y := k₂.forward x)
  exact ⟨((k₂.row_data x).2.2 g).1.congr hProd,
    ((hy.trans hVal).trans ((k₂.row_data x).2.2 g).2).trans (integral_congr_ae hProd)⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
