/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEulerOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison with same-exterior competitors gives the first variation on the positive phase.
Harmonicity on an open subset uses positivity there as a separate hypothesis. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open Variational
open scoped ENNReal Topology

private theorem onePhaseVariation_nonpos_of_small_linear_bound (a b : ℝ)
    (h : ∀ e : ℝ, 0 < e → a ≤ e * b) : a ≤ 0 := by
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * b) atTop (𝓝 0) := by
    simpa only [zero_mul, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b)
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n => h _ (by positivity)

private theorem onePhaseVariation_nonneg_of_small_linear_bound (a b : ℝ)
    (h : ∀ e : ℝ, 0 < e → -(e * b) ≤ a) : 0 ≤ a := by
  have hneg : -a ≤ 0 :=
    onePhaseVariation_nonpos_of_small_linear_bound (-a) b (by
      intro e he
      have := h e he
      linarith only [this])
  linarith only [hneg]

private theorem onePhaseVariation_positivePart_sub_negativePart (a : ℝ) :
    positivePart a - negativePart a = a := by
  unfold positivePart negativePart
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    simp
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [max_eq_right ha', max_eq_left (neg_nonneg.mpr ha')]
    ring

/-- A nonzero zero-exterior test on an open set is supported there almost
everywhere. Positivity on that set therefore gives the support premise needed
for the upward first variation. -/
private theorem onePhaseVariation_nonzero_inside_open
    {d : ℕ} {s : ℝ} {B : Set (Space d)} (hB : IsOpen B)
    (u : Space d → ℝ)
    (hpositive : ∀ᵐ x ∂(volume : Measure (Space d)).restrict B, 0 < u x)
    (p : HsZero d s B) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x ≠ 0 → 0 < u x := by
  have hpositive' : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ B → 0 < u x :=
    (ae_restrict_iff' hB.measurableSet).mp hpositive
  have hexterior' : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ Bᶜ → (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x = 0 :=
    (ae_restrict_iff' hB.measurableSet.compl).mp
      (HsZero.exterior_ae_zero s B p)
  filter_upwards [hpositive', hexterior'] with x hxpositive hxoutside
  intro hp
  have hxB : x ∈ B := by
    by_contra hxnot
    exact hp (hxoutside hxnot)
  exact hxpositive hxB

/-- A literal regional one-phase minimum has zero first variation in every
nonnegative zero-exterior direction whose nonzero set lies in the positive
phase almost everywhere. The lower bound comes from the upward competitor
`u + e p`: nonnegativity and the support condition keep its positive phase
exactly unchanged. The upper bound is the existing Euler inequality for the
same actual minimum. -/
theorem onePhase_interactionLift_minimizer_harmonic_test_of_nonnegative_and_supported
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (M : ℝ) (hM : 0 ≤ M)
    (u : InteractionLift d s D)
    (hminimum : ∀ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal) :
    ∀ p : HsZero d s D,
      (∀ᵐ x ∂(volume : Measure (Space d)),
        0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      (∀ᵐ x ∂(volume : Measure (Space d)),
        (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x ≠ 0 → 0 < u x) →
      energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p hp hsupport
  let f : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let Q : ℝ := hsEnergyForm K t (p : Hs d s) (p : Hs d s)
  let L : ℝ := energyForm K t u f
  have hnonpos : L ≤ 0 :=
    onePhase_interactionLift_minimizer_subsolution hd hs hs1 hK hlower hupper t
      D hD hb M hM u hminimum p hp
  have hsmall : ∀ e : ℝ, 0 < e → -(e * (Q / 2)) ≤ L := by
    intro e he
    let w : HsZero d s D := e • p
    let v : InteractionLift d s D :=
      ⟨(fun x => u x + Hs.toL2 s (w : Hs d s) x),
        (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.1,
        (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.2⟩
    have hwrep : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => e * f x) := by
      change (Hs.toL2 s (e • (p : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
      rw [Hs.toL2_smul]
      filter_upwards [Lp.coeFn_smul e (Hs.toL2 s (p : Hs d s))] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    have hvrep : (v : Space d → ℝ) =ᵐ[volume]
        (fun x => u x + e * f x) := by
      filter_upwards [hwrep] with x hx
      change u x + Hs.toL2 s (w : Hs d s) x = _
      rw [hx]
    have hphase : (D ∩ {x | 0 < (v : Space d → ℝ) x}) =ᵐ[volume]
        (D ∩ {x | 0 < u x}) := by
      filter_upwards [hvrep, hp, hsupport] with x hx hpx hpxsupport
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxin, hvpos⟩
        refine ⟨hxin, ?_⟩
        by_cases hzero : f x = 0
        · simpa only [hx, hzero, mul_zero, add_zero] using hvpos
        · exact hpxsupport hzero
      · rintro ⟨hxin, hu⟩
        refine ⟨hxin, ?_⟩
        rw [hx]
        exact add_pos_of_pos_of_nonneg hu (mul_nonneg he.le hpx)
    have hphaseMeasure : volume (D ∩ {x | 0 < (v : Space d → ℝ) x}) =
        volume (D ∩ {x | 0 < u x}) := measure_congr hphase
    have hext : (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) :=
      (interactionLift_add_HsZero_admissible hd hs D hD hb u w).1
    have hmin := hminimum v hext
    rw [hphaseMeasure] at hmin
    have hJu : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤
        ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z := by
      linarith only [hmin]
    have haff := interactionLift_activeEnergy_affine hd hK hlower hupper t D
      hD.measurableSet u w
    change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) = _ at haff
    have hwself : hsEnergyForm K t (w : Hs d s) (w : Hs d s) = e ^ 2 * Q := by
      change hsEnergyForm K t (e • (p : Hs d s)) (e • (p : Hs d s)) = _
      rw [hsEnergyForm_smul_left hd hK hlower hupper t e,
        hsEnergyForm_smul_right hd hK hlower hupper t e]
      ring
    have hwcross : energyForm K t u (Hs.toL2 s (w : Hs d s)) = e * L := by
      simpa only [L, f] using
        interactionLift_smul_right hd hK hlower hupper t e u p
    rw [hwself, hwcross] at haff
    have hproduct : 0 ≤ e * (2 * L + e * Q) := by
      nlinarith only [hJu, haff]
    have hlinear : 0 ≤ 2 * L + e * Q := by
      by_contra hn
      have hnegative : e * (2 * L + e * Q) < 0 :=
        mul_neg_of_pos_of_neg he (lt_of_not_ge hn)
      exact (not_lt_of_ge hproduct) hnegative
    nlinarith only [hlinear]
  have hnonneg : 0 ≤ L :=
    onePhaseVariation_nonneg_of_small_linear_bound L (Q / 2) hsmall
  change L = 0
  exact le_antisymm hnonpos hnonneg

private theorem onePhaseVariation_zero_enlarge
    {d : ℕ} {s : ℝ} {B D : Set (Space d)} (hBD : B ⊆ D)
    (w : HsZero d s B) : (w : Hs d s) ∈ HsZero d s D := by
  apply Lp.ext
  have hz : (Hs.toL2 s (w : Hs d s) : Space d → ℝ)
      =ᵐ[volume.restrict Dᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hBD)
      (HsZero.exterior_ae_zero s B w)
  exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s (w : Hs d s))).trans
    (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)).restrict Dᶜ)).symm)

/-- On any supplied open subset where the minimizer is positive almost
everywhere, the actual interaction form vanishes against every zero-exterior
test. The positive and negative parts are separately admissible nonnegative
tests, and their difference recovers the original signed test. -/
theorem onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (M : ℝ) (hM : 0 ≤ M)
    (u : InteractionLift d s D)
    (hminimum : ∀ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal)
    (B : Set (Space d)) (hB : IsOpen B) (hBD : B ⊆ D)
    (hpositive : ∀ᵐ x ∂(volume : Measure (Space d)).restrict B, 0 < u x) :
    ∀ p : HsZero d s B,
      energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  let pPos : HsZero d s B := HsZero.positivePart s B p
  let pNeg : HsZero d s B := HsZero.negativePart s B p
  let qD : HsZero d s D := ⟨(p : Hs d s), onePhaseVariation_zero_enlarge hBD p⟩
  let qPosD : HsZero d s D :=
    ⟨(pPos : Hs d s), onePhaseVariation_zero_enlarge hBD pPos⟩
  let qNegD : HsZero d s D :=
    ⟨(pNeg : Hs d s), onePhaseVariation_zero_enlarge hBD pNeg⟩
  have hposRep :
      (Hs.toL2 s (pPos : Hs d s) : Space d → ℝ) =ᵐ[volume]
        positivePart ∘ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
    simpa only [pPos] using HsZero.positivePart_ae s B p
  have hnegRep :
      (Hs.toL2 s (pNeg : Hs d s) : Space d → ℝ) =ᵐ[volume]
        negativePart ∘ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
    simpa only [pNeg, HsZero.negativePart] using
      HsZero.comp_lipschitz_ae s B p negativePart_lipschitz (by
        simp only [negativePart, neg_zero, max_self])
  have hposNonneg : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (Hs.toL2 s (qPosD : Hs d s) : Space d → ℝ) x := by
    change ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (Hs.toL2 s (pPos : Hs d s) : Space d → ℝ) x
    filter_upwards [hposRep] with x hx
    rw [hx]
    exact le_max_right _ _
  have hnegNonneg : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (Hs.toL2 s (qNegD : Hs d s) : Space d → ℝ) x := by
    change ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (Hs.toL2 s (pNeg : Hs d s) : Space d → ℝ) x
    filter_upwards [hnegRep] with x hx
    rw [hx]
    exact le_max_right _ _
  have hposSupport := onePhaseVariation_nonzero_inside_open hB u hpositive pPos
  have hnegSupport := onePhaseVariation_nonzero_inside_open hB u hpositive pNeg
  have hzeroPos :=
    onePhase_interactionLift_minimizer_harmonic_test_of_nonnegative_and_supported
      hd hs hs1 hK hlower hupper t D hD hb M hM u hminimum qPosD hposNonneg hposSupport
  have hzeroNeg :=
    onePhase_interactionLift_minimizer_harmonic_test_of_nonnegative_and_supported
      hd hs hs1 hK hlower hupper t D hD hb M hM u hminimum qNegD hnegNonneg hnegSupport
  have hparts : Hs.toL2 s (p : Hs d s) =
      Hs.toL2 s (pPos : Hs d s) - Hs.toL2 s (pNeg : Hs d s) := by
    apply Lp.ext
    filter_upwards [hposRep, hnegRep,
      Lp.coeFn_sub (Hs.toL2 s (pPos : Hs d s)) (Hs.toL2 s (pNeg : Hs d s))]
      with x hxpos hxneg hsub
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hxpos, hxneg]
    exact (onePhaseVariation_positivePart_sub_negativePart
      ((Hs.toL2 s (p : Hs d s) : Space d → ℝ) x)).symm
  have hpartsGraph : (p : Hs d s) =
      (pPos : Hs d s) - (pNeg : Hs d s) := Hs.toL2_injective s hparts
  have hpartsD : qD = qPosD - qNegD := by
    apply Subtype.ext
    exact hpartsGraph
  let F : HsZero d s D →L[ℝ] ℝ :=
    interactionLiftFunctional hd hK hlower hupper t u
  have hlinear : F qD = F qPosD - F qNegD := by
    rw [hpartsD]
    exact map_sub F qPosD qNegD
  calc
    energyForm K t u (Hs.toL2 s (p : Hs d s)) = F qD := by
      change energyForm K t u (Hs.toL2 s (qD : Hs d s)) = F qD
      exact (interactionLiftFunctional_apply hd hK hlower hupper t u qD).symm
    _ = F qPosD - F qNegD := hlinear
    _ = energyForm K t u (Hs.toL2 s (pPos : Hs d s)) -
        energyForm K t u (Hs.toL2 s (pNeg : Hs d s)) := by
      rw [interactionLiftFunctional_apply hd hK hlower hupper t u qPosD,
        interactionLiftFunctional_apply hd hK hlower hupper t u qNegD]
    _ = 0 := by rw [hzeroPos, hzeroNeg]; ring

end MathLeanDirichletHeatKernelBounds.Internal
