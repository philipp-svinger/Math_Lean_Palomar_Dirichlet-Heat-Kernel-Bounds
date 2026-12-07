/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvolutionPaths
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ShiftedPublicUniqueness

/-! The arbitrary-initial-time Dirichlet kernel representation of Proposition 9.1. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open MeasureTheory Set Filter Variational
open scoped Topology

/-- The Dirichlet Cauchy problem on a physical interval. The integral solution
has a strong trace on the full domain. Uniqueness requires only the local
initial trace of the competing weak solution. -/
def dirichlet_evolution_solution {d : ℕ} (s : ℝ) (K : Kernel d) (Ω : Set (Space d))
    (a b : ℝ) (g : Lp ℝ 2 (volume.restrict Ω)) (u : SpaceTime d → ℝ) : Prop :=
  IsWeakSolution s K (Ioo a b) Ω u 0 ∧
  (∀ t ∈ Ioo a b, ∀ x ∉ Ω, u (t,x) = 0) ∧ ContinuousOn u (Ioo a b ×ˢ Ω) ∧
  (∀ D : Set (Space d), D ⊆ Ω →
    Tendsto (fun t => eLpNorm (fun x => u (t,x) - g x) 2 (volume.restrict D)) (𝓝[>] a) (𝓝 0)) ∧
  ∀ v : SpaceTime d → ℝ, IsWeakSolution s K (Ioo a b) Ω v 0 →
    v =ᵐ[volume.restrict (Ioo a b ×ˢ Ωᶜ)] 0 →
    (∀ D : Set (Space d), IsCompact D → D ⊆ Ω →
      Tendsto (fun t => eLpNorm (fun x => v (t,x) - g x) 2 (volume.restrict D)) (𝓝[>] a) (𝓝 0)) →
    v =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u

/-- Continuous spatial sections of the actual energy evolution determine its
space-time representative uniquely, including the strong initial trace. -/
theorem dirichlet_weak_evolution_of_spatial_sections
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ)) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (g : Lp ℝ 2 (volume.restrict Ω)) (u : SpaceTime d → ℝ)
    (hZero : ∀ t ∈ Ioo a b, ∀ x ∉ Ω, u (t, x) = 0)
    (hContinuous : ∀ t ∈ Ioo a b, ContinuousOn (fun x => u (t, x)) Ω)
    (hSections : ∀ t, ∀ ht : t ∈ Ioo a b, (fun x => u (t,x)) =ᵐ[volume.restrict Ω]
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a t ht.1.le g :
        Space d → ℝ)) : dirichlet_evolution_solution s K Ω a b g u := by
  obtain ⟨U, hFamily, _⟩ := dirichlet_bounded_open_evolution_family_exists hd hab hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  obtain ⟨hw,hz,hInitial,hC,hSec⟩ := hFamily g
  have hEq (t : ℝ) (ht : t ∈ Ioo a b) (x : Space d) : u (t,x) = U g (t,x) := by
    by_cases hx : x ∈ Ω
    · have hCt : ContinuousOn (fun x => U g (t,x)) Ω :=
        hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
      exact Measure.eqOn_open_of_ae_eq ((hSections t ht).trans (hSec t ht).symm) hΩ
        (hContinuous t ht) hCt hx
    · exact (hZero t ht x hx).trans (hz (t,x) (fun hz => hx hz.2)).symm
  have hAE : U g =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] u := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
        MeasurableSet (Ioo a b ×ˢ (univ : Set (Space d))))] with z hz
    exact (hEq z.1 hz.1 z.2).symm
  have hW := IsWeakSolution.congr_ae s K _ Ω _ u 0 0 hw hAE EventuallyEq.rfl
  have hTrace (D : Set (Space d)) (hD : D ⊆ Ω) :
      Tendsto (fun t => eLpNorm (fun x => u (t,x) - g x) 2 (volume.restrict D)) (𝓝[>] a) (𝓝 0) := by
    refine (hInitial D hD).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    simp only [fun x => hEq t ht x]
  refine ⟨hW, hZero, hC.congr (fun z hz => hEq z.1 hz.1 z.2), hTrace, ?_⟩
  intro v hv hvz hvi
  apply public_commonSource_dirichlet_unique_shifted hd hs hs₁ hab hK hlower hupper
    (Lp.memLp g) hW _ (fun D _ hD => hTrace D hD) hv hvz hvi
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl :
    MeasurableSet (Ioo a b ×ˢ Ωᶜ))] with z hz
  exact hZero z.1 hz.1 z.2 hz.2

open Classical in
/-- For an arbitrary ordered-time family of the canonical endpoint densities,
the forward row integral itself solves the Cauchy problem for every L² load. -/
theorem dirichlet_interval_row_integral_solution
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let S : Set (ℝ × ℝ) := {ab | ab.1 < ab.2}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
      hlower hupper ab.val.1 ab.val.2 ab.property.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
      hlower hupper ab.val.1 ab.val.2 ab.property.le
    ∀ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
    ∀ (a b : ℝ), a < b → ∀ g : Lp ℝ 2 (volume.restrict Ω),
      let u (z : SpaceTime d) := if ht : a < z.1 then
        kernelSectionZero (fun x : Ω => ∫ y in Ω, (k ⟨(a,z.1),ht⟩).row x y * g y) z.2 else 0
      dirichlet_evolution_solution s K Ω a b g u := by
  intro S P Q k a b hab g u
  have hValue (t : ℝ) (ht : a < t) (x : Space d) :
      u (t,x) = kernelSectionZero (fun y : Ω => (k ⟨(a,t),ht⟩).forward y g) x := by
    rw [show u (t,x) = _ from dite_eq_left ht]
    apply congrArg (fun F : Ω → ℝ => kernelSectionZero F x)
    funext y
    exact (((k ⟨(a,t),ht⟩).row_data y).2.2 g).2.symm
  apply dirichlet_weak_evolution_of_spatial_sections hd hs hs₁ hds hab hlower hupper
    Ω hΩ hBounded K hK g u
  · intro t ht x hx
    rw [hValue t ht.1, kernelSectionZero, dite_eq_right hx]
  · intro t ht
    simp only [hValue t ht.1]
    exact continuousOn_kernelSectionZero ((k ⟨(a,t),ht.1⟩).continuous_forward.clm_apply
      continuous_const)
  · intro t ht
    filter_upwards [(k ⟨(a,t),ht.1⟩).forward_ae g, ae_restrict_mem hΩ.measurableSet] with x he hx
    rw [hValue t ht.1, kernelSectionZero_of_mem _ hx]
    exact he hx

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
