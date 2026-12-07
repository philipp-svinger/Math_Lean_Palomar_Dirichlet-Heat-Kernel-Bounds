/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughBufferedMaximumPrinciple
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Ring

/-! Stationary comparison on one regional buffer for measurable profiles. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter
open Variational
open scoped ENNReal

/-- The regional energy and finite weighted tail of a linear combination
are controlled on the same buffer. -/
theorem buffered_local_energy_linear_combination
    {d : ℕ} {s : ℝ} {D U : Set (Space d)} (u v : Space d → ℝ)
    (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huLocal : MemLocalEnergy s D U u) (hvLocal : MemLocalEnergy s D U v)
    (huTail : weightedTailNorm s u < ⊤) (hvTail : weightedTailNorm s v < ⊤)
    (a b : ℝ) :
    MemLocalEnergy s D U (fun x => a * u x + b * v x) ∧
      weightedTailNorm s (fun x => a * u x + b * v x) < ⊤ := by
  have ha : AEMeasurable (fun x => a * u x) volume := aemeasurable_const.mul hu
  have hb : AEMeasurable (fun x => b * v x) volume := aemeasurable_const.mul hv
  have hE := fractionalEnergy_add_le_ae s D U ha hb
  rw [fractionalEnergy_smul, fractionalEnergy_smul] at hE
  have hT := weightedTailNorm_add_le_ae s ha hb
  rw [weightedTailNorm_smul, weightedTailNorm_smul] at hT
  refine ⟨⟨(ha.add hb).restrict, (huLocal.2.1.const_mul a).add (hvLocal.2.1.const_mul b), ?_⟩, ?_⟩
  · exact hE.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top huLocal.2.2),
       ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvLocal.2.2)⟩)
  · exact hT.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top huTail, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hvTail⟩)

/-- Linearity of the actual pairing follows from integrability against the
same zero-exterior test. Only the test needs to lie in global Sobolev space. -/
theorem buffered_energyForm_linear_combination {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    {D U : Set (Space d)} (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u v : Space d → ℝ) (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huLocal : MemLocalEnergy s D U u) (hvLocal : MemLocalEnergy s D U v)
    (huTail : weightedTailNorm s u < ⊤) (hvTail : weightedTailNorm s v < ⊤)
    (p : HsZero d s D) (a b : ℝ) :
    let w := (Hs.toL2 s (p : Hs d s) : Space d → ℝ)
    energyForm K t (fun x => a * u x + b * v x) w =
      a * energyForm K t u w + b * energyForm K t v w := by
  intro w
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hbD hU hDU
  have pair (g : Space d → ℝ) (hg : AEMeasurable g volume)
      (hLoc : MemLocalEnergy s D U g) (hTail : weightedTailNorm s g < ⊤) :
      Integrable (energyIntegrand K t g w) (volume : Measure (Space d × Space d)) :=
    localEnergy_testPair_integrable hd hs hK hlower hupper t D U hbD hD hU.measurableSet
      hDU δ hδ hsep g w hLoc hg.restrict hTail (Hs.memHs_rep s (p : Hs d s))
      (HsZero.exterior_ae_zero s D p)
  have huP := pair u hu huLocal huTail
  have hvP := pair v hv hvLocal hvTail
  have heq : energyIntegrand K t (fun x => a * u x + b * v x) w =
      fun z => a * energyIntegrand K t u w z + b * energyIntegrand K t v w z := by
    funext z
    dsimp [energyIntegrand]
    ring
  have hsum : Integrable (energyIntegrand K t (fun x => a * u x + b * v x) w)
      (volume : Measure (Space d × Space d)) := by
    rw [heq]
    exact (huP.const_mul a).add (hvP.const_mul b)
  have prodEq (g : Space d → ℝ) (h : Integrable (energyIntegrand K t g w)
      (volume : Measure (Space d × Space d))) :
      energyForm K t g w = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t g w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ h]
    rfl
  rw [prodEq _ hsum, prodEq _ huP, prodEq _ hvP, heq,
    integral_add (huP.const_mul a) (hvP.const_mul b), integral_const_mul, integral_const_mul]
  ring

/-- Order on the exterior and on nonnegative graph tests implies order
almost everywhere inside the domain. Both profiles only have regional energy. -/
theorem buffered_elliptic_comparison_ae {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    {D U : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u v : Space d → ℝ) (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huLocal : MemLocalEnergy s D U u) (hvLocal : MemLocalEnergy s D U v)
    (huTail : weightedTailNorm s u < ⊤) (hvTail : weightedTailNorm s v < ⊤)
    (a b : ℝ) (hExterior : ∀ᵐ x ∂volume.restrict Dᶜ, a * u x ≤ b * v x)
    (hForm : ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
        a * energyForm K t u (Hs.toL2 s (p : Hs d s)) ≤
          b * energyForm K t v (Hs.toL2 s (p : Hs d s))) :
    ∀ᵐ x ∂volume, a * u x ≤ b * v x := by
  let g := fun x => a * u x + (-b) * v x
  obtain ⟨hgL, hgT⟩ :=
    buffered_local_energy_linear_combination u v hu hv huLocal hvLocal huTail hvTail a (-b)
  have hg : AEMeasurable g volume := (aemeasurable_const.mul hu).add (aemeasurable_const.mul hv)
  have hNonpos := buffered_elliptic_subsolution_ae_nonpos hd hs hlower hupper K hK t
    hD hbD hU hDU g hgL hg.restrict hgT
    (by simpa only [g, neg_mul, ← sub_eq_add_neg, sub_nonpos] using hExterior) (by
      intro p hp
      rw [show energyForm K t g (Hs.toL2 s (p : Hs d s)) = _ from
        buffered_energyForm_linear_combination hd hs hlower hupper K hK t hD.measurableSet
          hbD hU hDU u v hu hv huLocal hvLocal huTail hvTail p a (-b)]
      simpa only [neg_mul, ← sub_eq_add_neg, sub_nonpos] using hForm p hp)
  simpa only [g, neg_mul, ← sub_eq_add_neg, sub_nonpos] using hNonpos

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
end
