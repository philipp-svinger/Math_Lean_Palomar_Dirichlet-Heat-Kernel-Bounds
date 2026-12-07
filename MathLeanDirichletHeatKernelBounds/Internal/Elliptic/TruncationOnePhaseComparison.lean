/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.TruncationRelativeEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionCompactness

/-! Literal one-phase comparisons under indicator truncation.

The actual forcing is twice the exterior integral, and its coefficient in
the unhalved relative energy is two. Relative increments are integrated as
differences, without assuming that either separate energy is finite. The
last theorem separately converts a fixed-domain, finite active-energy
interaction-lift minimum into a literal unforced relative comparison.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A literal unforced one-phase comparison transfers to the indicator
truncation with the actual exterior forcing and coefficient two. Both active
relative increments and both forcing products below are integrable. No
separate self-energy, forcing L² membership, positivity of the functions, or
measurability of their positivity sets is required. -/
theorem localEnergy_indicator_relative_onePhase_comparison
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D T : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hT : MeasurableSet T) (hDT : closure D ⊆ T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D T u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Tᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (M ε c : ℝ)
    (hmin : 0 ≤
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
          energyIntegrand K t u u z) +
      M * ((volume (D ∩ {x | 0 < u x + c * w x})).toReal -
        (volume (D ∩ {x | 0 < u x})).toReal) + ε) :
    Integrable (fun x =>
      (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x)
      ((volume : Measure (Space d)).restrict D) ∧
    Integrable (fun x =>
      (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) *
        ((T.indicator u x + c * w x) - T.indicator u x))
      ((volume : Measure (Space d)).restrict D) ∧
    Integrable (fun z =>
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z)
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
    Integrable (fun z =>
      energyIntegrand K t (fun x => T.indicator u x + c * w x)
        (fun x => T.indicator u x + c * w x) z -
        energyIntegrand K t (T.indicator u) (T.indicator u) z)
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
    0 ≤
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (fun x => T.indicator u x + c * w x)
          (fun x => T.indicator u x + c * w x) z -
          energyIntegrand K t (T.indicator u) (T.indicator u) z) -
        2 * ∫ x in D,
          (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) *
            ((T.indicator u x + c * w x) - T.indicator u x)) +
      M * ((volume (D ∩ {x | 0 < T.indicator u x + c * w x})).toReal -
        (volume (D ∩ {x | 0 < T.indicator u x})).toReal) + ε := by
  have hpair := (localEnergy_indicator_pairing hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep u w hu hext hutail hw hwzero).1
  have hinc := localEnergy_indicator_relative_increment hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep u w hu hext hutail hw hwzero c
  have hproduct :
      (fun x => (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) *
        ((T.indicator u x + c * w x) - T.indicator u x)) =
      (fun x => c * ((2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x)) := by
    funext x
    ring
  have hforce : (∫ x in D,
      (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) *
        ((T.indicator u x + c * w x) - T.indicator u x)) =
      c * ∫ x in D, (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x := by
    rw [hproduct, integral_const_mul]
  have hphase0 : D ∩ {x | 0 < T.indicator u x} = D ∩ {x | 0 < u x} := by
    ext x
    constructor
    · rintro ⟨hxD, hx⟩
      refine ⟨hxD, ?_⟩
      simpa only [Set.mem_ofPred_eq,
        Set.indicator_of_mem (hDT (subset_closure hxD))] using hx
    · rintro ⟨hxD, hx⟩
      refine ⟨hxD, ?_⟩
      simpa only [Set.mem_ofPred_eq,
        Set.indicator_of_mem (hDT (subset_closure hxD))] using hx
  have hphasec : D ∩ {x | 0 < T.indicator u x + c * w x} =
      D ∩ {x | 0 < u x + c * w x} := by
    ext x
    constructor
    · rintro ⟨hxD, hx⟩
      refine ⟨hxD, ?_⟩
      simpa only [Set.mem_ofPred_eq,
        Set.indicator_of_mem (hDT (subset_closure hxD))] using hx
    · rintro ⟨hxD, hx⟩
      refine ⟨hxD, ?_⟩
      simpa only [Set.mem_ofPred_eq,
        Set.indicator_of_mem (hDT (subset_closure hxD))] using hx
  refine ⟨hpair, ?_, hinc.2.1, hinc.2.2.2.1, ?_⟩
  · rw [hproduct]
    exact hpair.const_mul c
  · rw [hforce, hphase0, hphasec]
    have henergy := hinc.2.2.2.2
    rw [show 2 * (c * (∫ x in D,
        (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x)) =
        2 * c * (∫ x in D,
          (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x) by ring,
      henergy]
    exact hmin

/-- A genuine same-exterior interaction-lift minimum gives the literal
relative one-phase comparison for every scalar multiple of a supported Hs
test. The two individual active energies are integrable here because this
adapter is restricted to a fixed finite-energy interaction lift. -/
theorem interactionLift_relative_onePhase_comparison_of_minimum
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (M : ℝ) (u : Variational.InteractionLift d s D)
    (hminimum : ∀ v : Variational.InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal)
    (w : HsZero d s D) :
    ∀ c : ℝ,
      Integrable (fun z =>
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z)
        ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
      0 ≤ (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z) +
        M * ((volume (D ∩ {x | 0 < u x +
          c * Hs.toL2 s (w : Hs d s) x})).toReal -
          (volume (D ∩ {x | 0 < u x})).toReal) := by
  intro c
  have hadm := interactionLift_add_HsZero_admissible hd hs D hD hb u (c • w)
  let v : Variational.InteractionLift d s D :=
    ⟨(fun x => u x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x),
      hadm.2.1, hadm.2.2⟩
  have hrep :
      (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => c * Hs.toL2 s (w : Hs d s) x) := by
    change (Hs.toL2 s (c • (w : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_smul]
    filter_upwards [Lp.coeFn_smul c (Hs.toL2 s (w : Hs d s))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hv : (v : Space d → ℝ) =ᵐ[volume]
      (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) := by
    filter_upwards [hrep] with x hx
    change u x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x = _
    rw [hx]
  have hp := ae_pair_of_ae hv hv
  rw [← space_pair_volume_eq_prod] at hp
  have heq : energyIntegrand K t v v =ᵐ[
      (volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)]
      energyIntegrand K t
        (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
        (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) := by
    filter_upwards [ae_restrict_of_ae hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have huI := interactionLift_activeEnergy_integrable hd hK hlower hupper
    t D hD.measurableSet u
  have hvI := (interactionLift_activeEnergy_integrable hd hK hlower hupper
    t D hD.measurableSet v).congr heq
  have henergy := integral_congr_ae heq
  have hsets : (D ∩ {x | 0 < v x}) =ᵐ[volume]
      (D ∩ {x | 0 < u x + c * Hs.toL2 s (w : Hs d s) x}) := by
    filter_upwards [hv] with x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx]
  have hmin := hminimum v hadm.1
  rw [henergy, measure_congr hsets] at hmin
  refine ⟨hvI.sub huI, ?_⟩
  rw [integral_sub hvI huI]
  linarith only [hmin]

end MathLeanDirichletHeatKernelBounds.Internal
