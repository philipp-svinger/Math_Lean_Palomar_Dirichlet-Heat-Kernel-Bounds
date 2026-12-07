/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAllIntervalKernel

/-! The dual density and its physical terminal integral in Proposition 9.1. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Filter Set
open scoped Topology

/-- A single pair of densities satisfies the two integral representations,
the pointwise Chapman identity, mass, positivity and exterior conditions. -/
theorem bounded_open_dirichlet_dual_integrals_with_properties
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    ∃ p q : ℝ → ℝ → Space d → Space d → ℝ,
      (∀ (a b : ℝ), a < b →
        ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
          (Ioo a b ×ˢ (Ω ×ˢ Ω))) ∧
      (∀ (a b : ℝ), a < b → ∀ x y, 0 ≤ p a b x y) ∧
      (∀ (a b : ℝ), a < b → ∀ x y, x ∉ Ω ∨ y ∉ Ω → p a b x y = 0) ∧
      (∀ (a b : ℝ), a < b → ∀ x, (∫ y in Ω, p a b x y) ≤ 1) ∧
      (∀ (a m b : ℝ), a < m → m < b → ∀ x y,
        Integrable (fun z => p m b x z * p a m z y) (volume.restrict Ω) ∧
          p a b x y = ∫ z in Ω, p m b x z * p a m z y) ∧
      (∀ a b, a < b → ∀ x y, p a b x y = q b a y x) ∧
      (∀ a b, a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        dirichlet_evolution_solution s K Ω a b f
          (fun z => ∫ y in Ω, p a z.1 z.2 y * f y)) ∧
      ∀ a b, a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        let v := fun z : SpaceTime d => ∫ y in Ω, q b z.1 z.2 y * f y
        dirichlet_evolution_solution s (reverseKernel 0 b K) Ω 0 (b-a) f
          (fun z => v (b-z.1,z.2)) ∧ ContinuousOn v (Ioo a b ×ˢ Ω) ∧
        (∀ t ∈ Ioo a b, ∀ x ∉ Ω, v (t,x) = 0) ∧
        Tendsto (fun t => eLpNorm (fun x => v (t,x) - f x) 2 (volume.restrict Ω))
          (𝓝[<] b) (𝓝 0) := by
  obtain ⟨p, hCont, hPos, hZero, hMass, hCK, hfwd, hadj, _⟩ :=
    bounded_open_dirichlet_interval_kernel_exists hd hs hs₁ hds hlower hupper Ω hΩ hBounded K hK
  refine ⟨p, fun b a y x => p a b x y, hCont, hPos, hZero, hMass, hCK, fun _ _ _ _ _ => rfl, hfwd,
    ?_⟩
  intro a b hab f
  dsimp only
  obtain ⟨u, hval, hu, htrace⟩ := hadj a b hab f
  let v := fun z : SpaceTime d => ∫ y in Ω, p z.1 b y z.2 * f y
  let J := Ioo (0 : ℝ) (b-a)
  let r := fun z : SpaceTime d => (b-z.1,z.2)
  have hJ (t : ℝ) (ht : t ∈ Ioo a b) : b-t ∈ J :=
    ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 b⟩
  have he (τ : ℝ) (hτ : τ ∈ J) (x : Space d) : u (τ,x) = v (b-τ,x) :=
    hval τ hτ x
  have hAE : u =ᵐ[volume.restrict (J ×ˢ (univ : Set (Space d)))] (fun z => v (r z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (J ×ˢ (univ : Set (Space d))))] with z hz
    exact he z.1 hz.1 z.2
  have hphys (t : ℝ) (ht : t ∈ Ioo a b) (x : Space d) : v (t,x) = u (b-t,x) := by
    simpa only [sub_sub_cancel] using (he (b-t) (hJ t ht) x).symm
  obtain ⟨hweak, hzero, hcont, hinit, hunique⟩ := hu
  have hr : Continuous r := (continuous_const.sub continuous_fst).prodMk continuous_snd
  refine ⟨⟨IsWeakSolution.congr_ae s _ _ Ω u _ 0 0 hweak hAE EventuallyEq.rfl, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro τ hτ x hx
    exact (he τ hτ x).symm.trans (hzero τ hτ x hx)
  · exact hcont.congr (fun z hz => (he z.1 hz.1 z.2).symm)
  · intro D hD
    apply (hinit D hD).congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with τ hτ
    simp only [fun x => he τ hτ x, v]
  · intro w hw hwz hwi
    exact (hunique w hw hwz hwi).trans hAE
  · have hmap : MapsTo r (Ioo a b ×ˢ Ω) (J ×ˢ Ω) := fun z hz => ⟨hJ z.1 hz.1, hz.2⟩
    exact (hcont.comp hr.continuousOn hmap).congr (fun z hz => hphys z.1 hz.1 z.2)
  · intro t ht x hx
    exact (hphys t ht x).trans (hzero _ (hJ t ht) x hx)
  · apply htrace.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    simp only [fun x => (hphys t ht x).symm, v]

/-- The forward and terminal density formulas of Proposition 9.1, with the
pointwise transpose at all spatial points. The actual terminal integral,
viewed in elapsed time, is a Dirichlet weak solution with compact-local
uniqueness. In the original clock it has a strong terminal trace. -/
theorem bounded_open_dirichlet_dual_integrals_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    ∃ p q : ℝ → ℝ → Space d → Space d → ℝ,
      (∀ a b, a < b → ∀ x y, p a b x y = q b a y x) ∧
      (∀ a b, a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        dirichlet_evolution_solution s K Ω a b f
          (fun z => ∫ y in Ω, p a z.1 z.2 y * f y)) ∧
      ∀ a b, a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        let v := fun z : SpaceTime d => ∫ y in Ω, q b z.1 z.2 y * f y
        dirichlet_evolution_solution s (reverseKernel 0 b K) Ω 0 (b-a) f
          (fun z => v (b-z.1,z.2)) ∧ ContinuousOn v (Ioo a b ×ˢ Ω) ∧
        (∀ t ∈ Ioo a b, ∀ x ∉ Ω, v (t,x) = 0) ∧
        Tendsto (fun t => eLpNorm (fun x => v (t,x) - f x) 2 (volume.restrict Ω))
          (𝓝[<] b) (𝓝 0) := by
  obtain ⟨p,q,_,_,_,_,_,hTranspose,hForward,hDual⟩ :=
    bounded_open_dirichlet_dual_integrals_with_properties hd hs hs₁ hds hlower hupper
      Ω hΩ hBounded K hK
  exact ⟨p,q,hTranspose,hForward,hDual⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
