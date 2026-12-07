/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

/-! Regional cutoff commutators for an actual multiplier and a separated
auxiliary domain. These are conditional spatial ingredients; the public
solution consumers must construct the two product energy classes.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Actual regional energy and the weighted tail give both full pair
integrabilities in the cutoff commutator. Only the two multiplied functions
belong to the global energy space; the original `u` stays regional. -/
theorem regional_cutoff_energy_commutator_of_memHs
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (E N : Set (Space d))
    (hbE : Bornology.IsBounded E) (hE : MeasurableSet E)
    (hN : MeasurableSet N) (hclosure : closure E ⊆ N)
    (delta : ℝ) (hdelta : 0 < delta)
    (hsep : ∀ x ∈ E, ∀ y ∈ Nᶜ, delta ≤ ‖x - y‖)
    (eta u : Space d → ℝ)
    (hu : MemLocalEnergy s E N u)
    (hext : AEMeasurable u (volume.restrict Nᶜ))
    (htail : weightedTailNorm s u < ∞)
    (heta : ∀ x ∉ N, eta x = 0)
    (hcut : MemHs s (fun x => eta x * u x))
    (hmul : ∀ v : HsZero d s E,
      MemHs s (fun x => eta x * energyTestRep v x)) :
    ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => eta x * u x)
        (energyTestRep v)) volume ∧
      Integrable (energyIntegrand K t u
        (fun x => eta x * energyTestRep v x)) volume ∧
      IntegrableOn
        (fun x => eta x * (∫ y in Nᶜ, u y * (K t x y).toReal) *
          energyTestRep v x) E volume ∧
      energyForm K t (fun x => eta x * u x) (energyTestRep v) -
          energyForm K t u (fun x => eta x * energyTestRep v x) =
        localInteractionPair K t N N (fun x => eta x * u x)
            (energyTestRep v) -
          localInteractionPair K t N N u
            (fun x => eta x * energyTestRep v x) +
          ∫ x in E, eta x * (∫ y in Nᶜ, u y * (K t x y).toReal) *
            energyTestRep v x := by
  intro v
  have hv := energyTestRep_spec hE v
  have hEN : E ⊆ N := subset_closure.trans hclosure
  have htestZero : (fun x => eta x * energyTestRep v x)
      =ᵐ[volume.restrict Eᶜ] 0 := by
    apply ae_restrict_of_forall_mem hE.compl
    intro x hx
    exact (congrArg (fun r : ℝ => eta x * r) (hv.2.2 x hx)).trans (mul_zero _)
  have hcutPair := energyIntegrand_integrable hd hK hlambda hLambda t
    (fun x => eta x * u x) (energyTestRep v) hcut hv.2.1
  have hrawPair := localEnergy_testPair_integrable hd hs hK hlambda hLambda t
    E N hbE hE hN hclosure delta hdelta hsep u
    (fun x => eta x * energyTestRep v x) hu hext htail (hmul v) htestZero
  have hid := energyForm_cutoff_commutator hK t E N hE hN hEN
    eta u (energyTestRep v) heta hv.2.2 hcutPair hrawPair
  exact ⟨hcutPair, hrawPair, hid.1, hid.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
