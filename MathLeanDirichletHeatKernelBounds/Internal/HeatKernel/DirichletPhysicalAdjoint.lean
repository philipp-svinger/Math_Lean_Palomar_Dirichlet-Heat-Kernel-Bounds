/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletDualIntegral
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockEquation

/-! The original-time terminal Cauchy problem in Proposition 9.1. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Proposition 9.1 in the two physical time variables. The same forward
density satisfies the mass, positivity, exterior, and composition identities
and its transpose solves the physical terminal problem for every signed load. -/
theorem bounded_open_dirichlet_kernel_representation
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
        ContinuousOn v (Ioo a b ×ˢ Ω) ∧ (∀ t ∈ Ioo a b, ∀ x ∉ Ω, v (t,x) = 0) ∧
        Tendsto (fun t => eLpNorm (fun x => v (t,x) - f x) 2 (volume.restrict Ω))
          (𝓝[<] b) (𝓝 0) ∧
        (AEStronglyMeasurable v
           ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ)) ∧
         mixedLpNorm ∞ 2 (Ioo a b) Ω v < ∞ ∧
         mixedLpNorm 2 2 (Ioo a b) Ω v < ∞ ∧
         (∃ U : Set (Space d), IsOpen U ∧ closure Ω ⊆ U ∧
           (∫⁻ t in Ioo a b,
             fractionalEnergy s Ω U (fun x => v (t, x))) < ∞) ∧
         (∫⁻ t in Ioo a b,
           weightedTailNorm s (fun x => v (t, x))) < ∞) ∧
        ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s (Ioo a b) Ω φ φt →
          Integrable (fun z : SpaceTime d => v z * φt z)
            ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) ∧
          Integrable (fun z : ℝ × (Space d × Space d) =>
            (v (z.1,z.2.1) - v (z.1,z.2.2)) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
            ((volume : Measure (ℝ × (Space d × Space d))).restrict (Ioo a b ×ˢ univ)) ∧
          Integrable (fun t => energyForm K t (fun x => v (t,x))
            (fun x => φ (t, x))) ((volume : Measure ℝ).restrict (Ioo a b)) ∧
          (∫ z, v z * φt z
            ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) +
            ∫ t in Ioo a b, energyForm K t (fun x => v (t,x))
              (fun x => φ (t, x)) = 0 := by
  obtain ⟨p, q, hContP, hPos, hZeroP, hMass, hCK, hTranspose, hForward, hDual⟩ :=
    bounded_open_dirichlet_dual_integrals_with_properties hd hs hs₁ hds hlower hupper Ω hΩ
      hBounded K hK
  refine ⟨p, q, hContP, hPos, hZeroP, hMass, hCK, hTranspose, hForward, ?_⟩
  intro a b hab f
  let v := fun z : SpaceTime d => ∫ y in Ω, q b z.1 z.2 y * f y
  obtain ⟨hu,hCont,hZero,hTrace⟩ := hDual a b hab f
  let u := fun z : SpaceTime d => v (b-z.1,z.2)
  have hw : IsWeakSolution s (reverseKernel 0 b K) (Ioo 0 (b-a)) Ω u 0 := hu.1
  refine ⟨hCont,hZero,hTrace,?_,?_⟩
  · have he := terminalClock_energyClass s a b K Ω u hw
    have hInv : terminalClockPhysicalProfile b u = v := by
      funext z
      change v (b-(b-z.1),z.2) = v z
      rw [sub_sub_cancel]
    rwa [hInv] at he
  · intro φ φt hφ
    have he := dirichlet_interval_adjoint_terminal_clock_equation (a := a) (b := b) Ω K u hw hφ
    simpa only [u,sub_sub_cancel] using he

/-- The actual transposed-kernel integral solves the physical adjoint problem,
with the complete energy class, the signed weak identity and its left terminal
trace. The companion forward density propagates each signed initial load. -/
theorem bounded_open_dirichlet_physical_adjoint_exists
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
        ContinuousOn v (Ioo a b ×ˢ Ω) ∧ (∀ t ∈ Ioo a b, ∀ x ∉ Ω, v (t,x) = 0) ∧
        Tendsto (fun t => eLpNorm (fun x => v (t,x) - f x) 2 (volume.restrict Ω))
          (𝓝[<] b) (𝓝 0) ∧
        (AEStronglyMeasurable v
           ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ)) ∧
         mixedLpNorm ∞ 2 (Ioo a b) Ω v < ∞ ∧
         mixedLpNorm 2 2 (Ioo a b) Ω v < ∞ ∧
         (∃ U : Set (Space d), IsOpen U ∧ closure Ω ⊆ U ∧
           (∫⁻ t in Ioo a b,
             fractionalEnergy s Ω U (fun x => v (t, x))) < ∞) ∧
         (∫⁻ t in Ioo a b,
           weightedTailNorm s (fun x => v (t, x))) < ∞) ∧
        ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s (Ioo a b) Ω φ φt →
          Integrable (fun z : SpaceTime d => v z * φt z)
            ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) ∧
          Integrable (fun z : ℝ × (Space d × Space d) =>
            (v (z.1,z.2.1) - v (z.1,z.2.2)) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
            ((volume : Measure (ℝ × (Space d × Space d))).restrict (Ioo a b ×ˢ univ)) ∧
          Integrable (fun t => energyForm K t (fun x => v (t,x))
            (fun x => φ (t, x))) ((volume : Measure ℝ).restrict (Ioo a b)) ∧
          (∫ z, v z * φt z
            ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) +
            ∫ t in Ioo a b, energyForm K t (fun x => v (t,x))
              (fun x => φ (t, x)) = 0 := by
  obtain ⟨p,q,_,_,_,_,_,hTranspose,hForward,hDual⟩ :=
    bounded_open_dirichlet_kernel_representation hd hs hs₁ hds hlower hupper Ω hΩ hBounded K hK
  exact ⟨p,q,hTranspose,hForward,hDual⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
