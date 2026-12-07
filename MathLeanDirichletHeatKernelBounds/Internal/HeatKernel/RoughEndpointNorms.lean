/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletSharpPointEvaluation

/-! Endpoint evaluation norms and the midpoint bound for rough Dirichlet transitions. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace

/-- The Chapman integral is a pairing of the later forward evaluation and the earlier
backward evaluation. Its norm is bounded by the product of the two operator norms. -/
theorem abs_chapman_integral_le_evaluation_norms
    {d : ℕ} (Ω : Set (Space d)) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ {P₁ Q₁ P₂ Q₂ : H →L[ℝ] H}
      (k₁ : ContinuousEndpointKernel Ω P₁ Q₁) (k₂ : ContinuousEndpointKernel Ω P₂ Q₂)
      (x y : Ω),
      |∫ z in Ω, k₂.row x z * k₁.column y z| ≤ ‖k₂.forward x‖ * ‖k₁.backward y‖ := by
  intro μ H P₁ Q₁ P₂ Q₂ k₁ k₂ x y
  let r := (InnerProductSpace.toDual ℝ H).symm (k₂.forward x)
  have hm : MemLp (k₁.column y) 2 μ := (k₁.column_data y).1
  let g : H := hm.toLp (k₁.column y)
  have hprod : (fun z => k₂.row x z * g z) =ᵐ[μ] fun z => k₂.row x z * k₁.column y z :=
    hm.coeFn_toLp.mono fun z hz => congrArg (fun a : ℝ => k₂.row x z * a) hz
  have hswap : k₁.backward y r = k₂.forward x g := by
    calc
      _ = ∫ z, k₁.column y z * r z ∂μ := ((k₁.column_data y).2.2 r).2
      _ = ⟪r, g⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hm.coeFn_toLp] with z hz
        rw [Real.inner_apply, hz, mul_comm]
      _ = _ := InnerProductSpace.toDual_symm_apply (x := g) (y := k₂.forward x)
  have heq : (∫ z in Ω, k₂.row x z * k₁.column y z) = k₁.backward y r :=
    ((integral_congr_ae hprod).symm.trans ((k₂.row_data x).2.2 g).2.symm).trans hswap.symm
  rw [heq, ← Real.norm_eq_abs, mul_comm]
  exact ((k₁.backward y).le_opNorm r).trans_eq (by
    rw [show ‖r‖ = ‖k₂.forward x‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map _])

/-- Any continuous spatial evaluation representing the terminal evolution agrees at every
interior point with the terminal section of the continuous positive-time evaluation. -/
theorem dirichlet_endpoint_evaluation_le_sharp_norm
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {a b : ℝ} (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let S := Ioc a b ×ˢ Ω
    let E := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    ∀ (ev : S → H →L[ℝ] ℝ), Continuous ev →
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : H), ∀ᵐ z ∂μ, ∀ hz : z ∈ Ω,
        ev ⟨(t, z), ⟨ht, hz⟩⟩ g = E a t ht.1.le g z) →
      ∀ (F : Ω → H →L[ℝ] ℝ), Continuous F →
        (∀ g : H, ∀ᵐ z ∂μ, ∀ hz : z ∈ Ω, F ⟨z, hz⟩ g = E a b hab.le g z) →
        ∀ x : Ω, ‖F x‖ ≤ dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper *
            (b - a) ^ (-(d : ℝ) / (4 * s)) := by
  intro μ H S E ev hev hsections F hF hFsec x
  let θ (y : Ω) : S := ⟨(b, y.val), ⟨⟨hab, le_rfl⟩, y.property⟩⟩
  have hθ : Continuous θ := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have hEq : F x = ev (θ x) := by
    ext g
    apply continuous_spatial_values_eq_of_ae hΩ (hF.clm_apply continuous_const)
      ((hev.comp hθ).clm_apply continuous_const) _ x
    filter_upwards [hFsec g, hsections b ⟨hab, le_rfl⟩ g] with y hy hv hyΩ
    exact (hy hyΩ).trans (hv hyΩ).symm
  rw [hEq]
  exact dirichlet_closed_point_evaluation_sharp_bound hd hs hs₁ hds hlower hupper
    a b hab Ω hΩ hBounded K hK ev hev hsections (θ x)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
