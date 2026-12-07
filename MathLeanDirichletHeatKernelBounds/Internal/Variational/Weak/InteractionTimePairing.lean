/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExteriorPaths
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing

/-! Time-integrable kernel pairings for interaction-energy paths and supported
finite-energy tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem interaction_time_pair_projections {d : ℕ} (I : Set ℝ) :
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ univ) = (volume.restrict I).prod
        (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ,
    space_pair_volume_eq_prod]
  exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst,
    QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_snd⟩

/-- Finite integrated interaction energy of `u` pairs with a full-energy path
`p` supported in `D`. The conclusion is absolute integrability on the full
time/pair product. Only the fractional upper bound for the measurable kernel
is used; no full-space energy of `u`, kernel symmetry, lower bound, or
positive-dimension hypothesis is required. -/
theorem interaction_fullPair_integrable
    {d : ℕ} {s Λ : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u p : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hΛ : 0 ≤ Λ)
    (hKm : Measurable
      (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hp : AEStronglyMeasurable p (volume.restrict (I ×ˢ univ)))
    (huE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞)
    (hpE : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => p (t, x))) < ∞)
    (hpzero : p =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (p (z.1, z.2.1) - p (z.1, z.2.2)) *
          (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := by
  let μ : Measure (ℝ × Space d × Space d) := volume.restrict (I ×ˢ univ)
  let C : Set (ℝ × Space d × Space d) := univ ×ˢ energyInteraction D univ
  have hS : MeasurableSet (energyInteraction D (univ : Set (Space d))) :=
    (MeasurableSet.univ.prod MeasurableSet.univ).diff (hD.compl.prod hD.compl)
  have hC : MeasurableSet C := MeasurableSet.univ.prod hS
  have hμC : μ.restrict C =
      volume.restrict (I ×ˢ energyInteraction D univ) := by
    rw [Measure.restrict_restrict hC]
    congr 1
    ext z
    simp only [C, mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    tauto
  have hGU := memLp_spacetime_interaction_gagliardo s I D u hu huE
  have hGUI : MemLp (C.indicator (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2)) 2 μ := by
    apply (memLp_indicator_iff_restrict hC.nullMeasurableSet).mpr
    rwa [hμC]
  have hGP := memLp_spacetime_gagliardo s I p hp hpE
  have hproj := interaction_time_pair_projections (d := d) I
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Space d × Space d =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (p (z.1, z.2.1) - p (z.1, z.2.2)) *
            (K z.1 z.2.1 z.2.2).toReal) μ := by
    exact (((hu.comp_quasiMeasurePreserving hproj.1).sub
        (hu.comp_quasiMeasurePreserving hproj.2)).mul
      ((hp.comp_quasiMeasurePreserving hproj.1).sub
        (hp.comp_quasiMeasurePreserving hproj.2))).mul
          hKm.ennreal_toReal.aestronglyMeasurable
  let ν : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  have hzRestriction : ν.restrict (univ ×ˢ Dᶜ) =
      volume.restrict (I ×ˢ Dᶜ) := by
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD.compl)]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    tauto
  have hz : ∀ᵐ z ∂ν, z.2 ∉ D → p z = 0 := by
    have hr : p =ᵐ[ν.restrict (univ ×ˢ Dᶜ)] 0 := by
      rw [hzRestriction]
      exact hpzero
    have ha := (ae_restrict_iff' (MeasurableSet.univ.prod hD.compl)).mp hr
    filter_upwards [ha] with z hz
    intro hnot
    exact hz ⟨mem_univ z.1, hnot⟩
  have hprod := hGUI.integrable_mul hGP
  apply (hprod.abs.const_mul Λ).mono hm
  filter_upwards [hproj.1.ae hz, hproj.2.ae hz] with z hx hy
  change |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
      (p (z.1, z.2.1) - p (z.1, z.2.2)) *
        (K z.1 z.2.1 z.2.2).toReal| ≤
    ‖Λ * |C.indicator (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) z *
        gagliardoDifference s (fun x => p (z.1, x)) z.2|‖
  by_cases hzC : z ∈ C
  · rw [indicator_of_mem hzC]
    simpa only [energyIntegrand, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg hΛ] using
      upperKernel_energyIntegrand_abs_le hΛ z.1
        (fun x y hxy => hK z.1 x y hxy)
        (fun x => u (z.1, x)) (fun x => p (z.1, x)) z.2
  · have hxy : z.2.1 ∉ D ∧ z.2.2 ∉ D := by
      simpa only [C, energyInteraction, mem_prod, mem_univ, mem_sdiff,
        mem_compl_iff, true_and, not_not] using hzC
    rw [hx hxy.1, hy hxy.2, sub_self, mul_zero, zero_mul]
    simp only [abs_zero]
    exact norm_nonneg _

/-- The interaction-region pairing theorem immediately supplies time
integrability of the public half-normalized `energyForm` through the existing
Fubini bridge. -/
theorem interaction_pair_time_energyForm
    {d : ℕ} {s Λ : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u p : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hΛ : 0 ≤ Λ)
    (hKm : Measurable
      (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hp : AEStronglyMeasurable p (volume.restrict (I ×ˢ univ)))
    (huE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞)
    (hpE : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => p (t, x))) < ∞)
    (hpzero : p =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => p (t, x))) (volume.restrict I) ∧
    (∫ t in I, energyForm K t (fun x => u (t, x))
      (fun x => p (t, x))) =
      (1 / 2 : ℝ) * ∫ z : ℝ × Space d × Space d,
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (p (z.1, z.2.1) - p (z.1, z.2.2)) *
            (K z.1 z.2.1 z.2.2).toReal
        ∂volume.restrict (I ×ˢ univ) := by
  exact energyForm_integrable_of_fullPair
    (interaction_fullPair_integrable hD hΛ hKm hK hu hp huE hpE hpzero)

/-- Ordered exterior paths yield an actual time-integrable pairing with their
positive-part comparison test. The full energy of that test is obtained from
the interaction bounds; it is not an input assumption. -/
theorem orderedExterior_positivePart_fullPair_integrable
    {d : ℕ} {s Λ : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u v : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hΛ : 0 ≤ Λ)
    (hKm : Measurable
      (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hLu : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hLv : MemLp v 2 (volume.restrict (I ×ˢ D)))
    (hEu : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞)
    (hEv : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => v (t, x))) < ∞)
    (horder : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (positivePart (u (z.1, z.2.1) - v (z.1, z.2.1)) -
          positivePart (u (z.1, z.2.2) - v (z.1, z.2.2))) *
          (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := by
  let p : SpaceTime d → ℝ := fun z => positivePart (u z - v z)
  let U : SpaceTime d → ℝ := hu.mk u
  let V : SpaceTime d → ℝ := hv.mk v
  let P : SpaceTime d → ℝ := fun z => positivePart (U z - V z)
  have hU : Measurable U := hu.measurable_mk
  have hV : Measurable V := hv.measurable_mk
  have hP : Measurable P :=
    positivePart_lipschitz.continuous.measurable.comp (hU.sub hV)
  have heq : p =ᵐ[volume.restrict (I ×ˢ univ)] P := by
    filter_upwards [hu.ae_eq_mk, hv.ae_eq_mk] with z hUz hVz
    change positivePart (u z - v z) = positivePart (U z - V z)
    rw [hUz, hVz]
  have hp : AEStronglyMeasurable p (volume.restrict (I ×ˢ univ)) :=
    hP.aestronglyMeasurable.congr heq.symm
  have hpzero : p =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [horder] with z hz
    change positivePart (u z - v z) = 0
    exact max_eq_right (sub_nonpos.mpr hz)
  have hpEbound := (orderedExterior_positivePart_energyPath s I D hD
    u v hu hv hLu hLv hEu hEv horder).1
  have hpE : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => p (t, x))) < ∞ := by
    apply lt_of_le_of_lt hpEbound
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hEu,
        ENNReal.mul_lt_top (by norm_num) hEv⟩
  exact interaction_fullPair_integrable hD hΛ hKm hK hu hp hEu hpE hpzero

/-- The ordered-exterior positive-part pairing also has an integrable time
`energyForm`, with the exact half-normalized product-integral identity. -/
theorem orderedExterior_positivePart_time_energyForm
    {d : ℕ} {s Λ : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u v : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hΛ : 0 ≤ Λ)
    (hKm : Measurable
      (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hLu : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hLv : MemLp v 2 (volume.restrict (I ×ˢ D)))
    (hEu : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞)
    (hEv : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => v (t, x))) < ∞)
    (horder : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v) :
    Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => positivePart (u (t, x) - v (t, x))))
      (volume.restrict I) ∧
    (∫ t in I, energyForm K t (fun x => u (t, x))
      (fun x => positivePart (u (t, x) - v (t, x)))) =
      (1 / 2 : ℝ) * ∫ z : ℝ × Space d × Space d,
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (positivePart (u (z.1, z.2.1) - v (z.1, z.2.1)) -
            positivePart (u (z.1, z.2.2) - v (z.1, z.2.2))) *
            (K z.1 z.2.1 z.2.2).toReal
        ∂volume.restrict (I ×ˢ univ) := by
  have hpair := orderedExterior_positivePart_fullPair_integrable
    (u := u) (v := v) hD hΛ hKm hK hu hv hLu hLv hEu hEv horder
  exact energyForm_integrable_of_fullPair (u := u)
    (v := fun z => positivePart (u z - v z)) hpair

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
