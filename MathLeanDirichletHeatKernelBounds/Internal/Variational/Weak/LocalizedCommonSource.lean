/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple

/-! Localized pairings for a common source represented on all energy tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- Pairing a measurable time cutoff with a linear functional restricts its
actual integral. No integrability premise is needed for this identity. -/
theorem EnergyIntersection.timeIndicator_pair_integral
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I S : Set ℝ}
    (U : EnergyIntersection Q I) (F : ℝ → V →L[ℝ] ℝ)
    (hS : MeasurableSet S) (hSI : S ⊆ I) :
    (∫ t in I, F t (((timeIndicator U S hS).val.1 : ℝ → V) t)) =
      ∫ t in S, F t ((U.val.1 : ℝ → V) t) := by
  have heq : (fun t => F t (((timeIndicator U S hS).val.1 : ℝ → V) t))
      =ᵐ[volume.restrict I] S.indicator (fun t => F t ((U.val.1 : ℝ → V) t)) := by
    filter_upwards [timeIndicator_fst_ae U S hS] with t ht
    refine (congrArg (F t) ht).trans ?_
    by_cases hs : t ∈ S <;> simp [Set.indicator, hs]
  calc
    _ = ∫ t in I, S.indicator (fun t => F t ((U.val.1 : ℝ → V) t)) t :=
      integral_congr_ae heq
    _ = ∫ t in S, F t ((U.val.1 : ℝ → V) t) := by
      rw [setIntegral_indicator hS, inter_eq_right.mpr hSI]

private theorem localizedCommon_product_indicator
    {d : ℕ} {I S : Set ℝ} {D : Set (Space d)}
    (hS : MeasurableSet S) (hSI : S ⊆ I) (c φ : SpaceTime d → ℝ) :
    (∫ z in I ×ˢ D, c z * ((S ×ˢ univ).indicator φ) z) =
      ∫ z in S ×ˢ D, c z * φ z := by
  have heq : (fun z => c z * ((S ×ˢ univ).indicator φ) z) =
      (S ×ˢ univ).indicator (fun z => c z * φ z) := by
    funext z
    by_cases ht : z.1 ∈ S <;> simp [Set.indicator, ht]
  have hset : (I ×ˢ D) ∩ (S ×ˢ univ) = S ×ˢ D := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hx⟩, ht⟩
      exact ⟨ht, hx⟩
    · rintro ⟨ht, hx⟩
      exact ⟨⟨hSI ht, hx⟩, ht⟩
  rw [heq, setIntegral_indicator (hS.prod MeasurableSet.univ), hset]

/-- A source characterization on all represented energy tests determines the
actual source integral on every smaller measurable time set. The Hilbert
pairing uses the supplied compatible trace, without assuming a derivative or
an endpoint energy identity. -/
theorem parabolicEnergy_commonSource_timeIndicator
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I S : Set ℝ} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (k : ℝ → Lp ℝ 2 (volume.restrict D)) (c : SpaceTime d → ℝ),
    (∀ (W : ParabolicEnergy d s D I) (χ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W χ →
      Integrable (fun z => c z * χ z) (volume.restrict (I ×ˢ D)) ∧
      (∫ t in I, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
        (∫ t in I, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
          ∫ z in I ×ˢ D, c z * χ z) →
    ∀ (U : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U φ →
    ∀ (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      h =ᵐ[volume.restrict I]
        (fun t => T.inclusion ((U.val.1 : ℝ → HsZero d s D) t)) →
      MeasurableSet S → S ⊆ I →
      Integrable (fun z => c z * φ z) (volume.restrict (S ×ˢ D)) ∧
      (∫ t in S, F₀ t ((U.val.1 : ℝ → HsZero d s D) t)) +
        (∫ t in S, ⟪k t, h t⟫_ℝ) = ∫ z in S ×ˢ D, c z * φ z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T F₀ k c hcommon U φ hrep h hae hS hSI
  have hcutrep := EnergyIntersection.represents_timeIndicator
    (parabolicEnergyInclusion d s D) hrep S hS
  have hcut := (hcommon (EnergyIntersection.timeIndicator U S hS)
    ((S ×ˢ univ).indicator φ) hcutrep).2
  have hF := EnergyIntersection.timeIndicator_pair_integral U
    (F₀ : ℝ → HsZero d s D →L[ℝ] ℝ) hS hSI
  have hK := EnergyIntersection.timeIndicator_pair_integral U
    (fun t => T.pivot (k t)) hS hSI
  have htrace :
      (fun t => T.pivot (k t) ((U.val.1 : ℝ → HsZero d s D) t))
        =ᵐ[volume.restrict S] (fun t => ⟪k t, h t⟫_ℝ) := by
    filter_upwards [hae.filter_mono
      (ae_mono (Measure.restrict_mono hSI le_rfl))] with t ht
    exact congrArg (fun z : Lp ℝ 2 (volume.restrict D) => ⟪k t, z⟫_ℝ) ht.symm
  have hsum := congrArg₂ (fun x y : ℝ => x + y) hF
    (hK.trans (integral_congr_ae htrace))
  have hsource := localizedCommon_product_indicator (D := D) hS hSI c φ
  have hint := (hcommon U φ hrep).1.mono_measure
    (Measure.restrict_mono (prod_mono hSI (Subset.refl D)) le_rfl)
  exact ⟨hint, hsum.symm.trans (hcut.trans hsource)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
