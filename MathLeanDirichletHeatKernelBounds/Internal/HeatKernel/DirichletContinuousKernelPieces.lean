/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvolutionPaths

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelComposition
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletSharpPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedEvolutionFamily
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedKernelCharts
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint

/-! Continuous pieces obtained by splitting the original evolution at a fixed time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped InnerProductSpace

open Classical in
/-- A jointly continuous transition density on a positive-time piece for a bounded open domain. -/
theorem dirichlet_continuous_transition_piece_on_interval_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b τ : ℝ}
    (hτ : τ ∈ Ioo a b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Γ := Ioc τ b ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (U g) (Ioo a b ×ˢ Ω)) →
      (∀ (t : ℝ) (ht : t ∈ Ioo a b) (g : H),
        (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) →
      ∃ p : Γ × Ω → ℝ, Continuous p ∧
        (∀ y : Ω, ∃ v : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo τ b) Ω v 0 ∧
          (∀ z, z ∉ Ioo τ b ×ˢ Ω → v z = 0) ∧
          ∀ z : Γ, z.val.1 < b → v z.val = p (z, y)) ∧
        (∀ (z : Γ) (y : Ω), |p (z, y)| ≤
          (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
            ((z.val.1 - τ) ^ (-(d : ℝ) / (4 * s)) * (τ - a) ^ (-(d : ℝ) / (4 * s)))) ∧
        (let row : Γ → Space d → ℝ := fun z y =>
          if hy : y ∈ Ω then p (z, ⟨y, hy⟩) else 0
         ∀ z, MemLp (row z) 2 μ ∧
           ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
             (z.val.1 < b → U f z.val = ∫ y, row z y * f y ∂μ)) := by
  intro μ H Γ U hU hSec
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let Form := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let A := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a τ hτ.1.le
  let Kr := reverseKernel a τ K
  have hKr : IsEllipticKernel s lower upper Kr := IsEllipticKernel.reverse hK a τ
  let B := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hKr hlower hupper a τ hτ.1.le
  have ev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ hBounded
  obtain ⟨F, hF, hFSec⟩ := ev τ b hτ.2 K hK
  obtain ⟨G, hG, hGSec⟩ := ev a τ hτ.1 Kr hKr
  let D (y : Ω) := G ⟨(τ, y.val), ⟨⟨hτ.1, le_rfl⟩, y.property⟩⟩
  have hD : Continuous D :=
    hG.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)
  have hDSection (g : H) : ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ g = (B g) y :=
    hGSec τ ⟨hτ.1, le_rfl⟩ g
  have hAdj (g f : H) : ⟪g, A f⟫_ℝ = ⟪B g, f⟫_ℝ := by
    rw [← real_inner_comm g (A f), ← real_inner_comm (B g) f]
    exact dirichlet_evolution_adjoint hd hs hs₁ hτ.1 Ω hΩ hBounded hK hlower hupper f g
  obtain ⟨p, hp, hColumn, hBound, _, hRow⟩ :=
    continuous_kernel_composition_density_and_columns_exists Ω hΩ F hF
    A B hAdj D hD hDSection
  let row (z : Γ) (y : Space d) := if hy : y ∈ Ω then p (z, ⟨y, hy⟩) else 0
  have hEval (g : H) (v : SpaceTime d → ℝ) (z : Γ)
      (hvCont : ContinuousOn (fun x => v (z.val.1, x)) Ω)
      (hvAE : (fun x => v (z.val.1, x)) =ᵐ[μ]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          τ z.val.1 z.property.1.1.le g : Space d → ℝ)) :
      v z.val = F z g := by
    let t := z.val.1
    have ht : t ∈ Ioc τ b := z.property.1
    let u (x : Space d) := if hx : x ∈ Ω then F ⟨(t, x), ⟨ht, hx⟩⟩ g else 0
    have hu : ContinuousOn u Ω := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun x : Ω => F ⟨(t, x.val), ⟨ht, x.property⟩⟩ g :=
        ((hF.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)).clm_apply
          continuous_const)
      convert hc using 1
      funext x
      exact dite_eq_left x.property
    have huAE : u =ᵐ[μ] (fun x => v (t, x)) := by
      filter_upwards [hFSec t ht g, hvAE, ae_restrict_mem hΩ.measurableSet] with x hx hxV hxΩ
      simpa only [u, dite_eq_left hxΩ] using (hx hxΩ).trans hxV.symm
    have he := Measure.eqOn_open_of_ae_eq huAE hΩ hu hvCont
    have hEq := (he z.property.2).symm
    simpa only [u, dite_eq_left z.property.2] using hEq
  obtain ⟨V, hV, _⟩ := dirichlet_bounded_open_evolution_family_exists hd hτ.2 hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  have hFN := dirichlet_closed_point_evaluation_sharp_bound hd hs hs₁ hds hlower hupper
    τ b hτ.2 Ω hΩ hBounded K hK F hF hFSec
  have hGN := dirichlet_closed_point_evaluation_sharp_bound hd hs hs₁ hds hlower hupper
    a τ hτ.1 Ω hΩ hBounded Kr hKr G hG hGSec
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := hColumn y
    refine ⟨V g, (hV g).1, (hV g).2.1, fun z hz => ?_⟩
    have ht : z.val.1 ∈ Ioo τ b := ⟨z.property.1.1, hz⟩
    have hVC : ContinuousOn (fun x => V g (z.val.1, x)) Ω :=
      (hV g).2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    exact (hEval g (V g) z hVC ((hV g).2.2.2.2 z.val.1 ht)).trans (hg z).symm
  · intro z y
    let C := dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper
    let e : ℝ := -(d : ℝ) / (4 * s)
    have hGNorm : ‖D y‖ ≤ C * (τ - a) ^ e :=
      hGN ⟨(τ, y.val), ⟨⟨hτ.1, le_rfl⟩, y.property⟩⟩
    calc
      |p (z, y)| ≤ ‖F z‖ * ‖D y‖ := hBound z y
      _ ≤ (C * (z.val.1 - τ) ^ e) * (C * (τ - a) ^ e) :=
        mul_le_mul (hFN z) hGNorm (norm_nonneg _) ((norm_nonneg _).trans (hFN z))
      _ = C ^ 2 * ((z.val.1 - τ) ^ e * (τ - a) ^ e) := by ring
  · change ∀ z : Γ, MemLp (row z) 2 μ ∧
      ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
        (z.val.1 < b → U f z.val = ∫ y, row z y * f y ∂μ)
    intro z
    refine ⟨(hRow z).1, fun f => ⟨((hRow z).2 f).1, fun hz => ?_⟩⟩
    let t := z.val.1
    have ht : t ∈ Ioc τ b := z.property.1
    have hat : t ∈ Ioo a b := ⟨hτ.1.trans ht.1, hz⟩
    have hUC : ContinuousOn (fun x => U f (t, x)) Ω :=
      (hU f).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hat, hx⟩)
    have hCompose :
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          τ t ht.1.le) (A f) =
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t hat.1.le) f :=
      evolution_compose T Form a τ t hτ.1.le ht.1.le f
    have huAE : (fun x => U f (t, x)) =ᵐ[μ]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          τ t ht.1.le (A f) : Space d → ℝ) := by
      rw [hCompose]
      exact hSec t hat f
    exact (hEval (A f) (U f) z hUC huAE).trans ((hRow z).2 f).2

open Classical in
/-- A fixed intermediate time yields a jointly continuous density for the
original evolution at every later time. Its evaluation on each datum agrees
pointwise with the continuous representative of the original energy evolution. -/
theorem dirichlet_continuous_transition_piece_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b τ : ℝ}
    (_ha : 0 ≤ a) (_hb : b ≤ 1) (hτ : τ ∈ Ioo a b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (_hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Γ := Ioc τ b ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (U g) (Ioo a b ×ˢ Ω)) →
      (∀ (t : ℝ) (ht : t ∈ Ioo a b) (g : H),
        (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) →
      ∃ p : Γ × Ω → ℝ, Continuous p ∧
        (∀ y : Ω, ∃ v : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo τ b) Ω v 0 ∧
          (∀ z, z ∉ Ioo τ b ×ˢ Ω → v z = 0) ∧
          ∀ z : Γ, z.val.1 < b → v z.val = p (z, y)) ∧
        (∀ (z : Γ) (y : Ω), |p (z, y)| ≤
          (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
            ((z.val.1 - τ) ^ (-(d : ℝ) / (4 * s)) * (τ - a) ^ (-(d : ℝ) / (4 * s)))) ∧
        (let row : Γ → Space d → ℝ := fun z y =>
          if hy : y ∈ Ω then p (z, ⟨y, hy⟩) else 0
         ∀ z, MemLp (row z) 2 μ ∧
           ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
             (z.val.1 < b → U f z.val = ∫ y, row z y * f y ∂μ)) := by
  exact dirichlet_continuous_transition_piece_on_interval_exists hd hτ hs hs₁ hds hlower hupper Ω
    hΩ.1 hBounded K hK

open Classical in
/-- The fixed-start piece of the original heat kernel represents every L² datum. -/
theorem dirichlet_continuous_kernel_piece_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Γ := Ioc τ (1 : ℝ) ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (U g) (Ioo (0 : ℝ) 1 ×ˢ Ω)) →
      (∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (g : H),
        (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
            0 t ht.1.le g : Space d → ℝ)) →
      ∃ p : Γ × Ω → ℝ, Continuous p ∧
        (let row : Γ → Space d → ℝ := fun z y =>
          if hy : y ∈ Ω then p (z, ⟨y, hy⟩) else 0
         ∀ z, MemLp (row z) 2 μ ∧
           ∀ f : H, Integrable (fun y => row z y * f y) μ ∧
             (z.val.1 < 1 → U f z.val = ∫ y, row z y * f y ∂μ)) := by
  intro μ H Γ U hU hSec
  obtain ⟨p, hp, _, _, hRows⟩ := dirichlet_continuous_transition_piece_exists hd
    le_rfl le_rfl hτ hs hs₁ hds hα hαs hσ hσs hlower hupper
    Ω Ω' hΩ hBounded hΩ' hSub K hK hKH U hU hSec
  exact ⟨p, hp, hRows⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
