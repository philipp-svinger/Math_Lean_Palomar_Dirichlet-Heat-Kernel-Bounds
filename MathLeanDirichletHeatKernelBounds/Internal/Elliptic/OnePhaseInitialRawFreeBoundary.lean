/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialFreeBoundary
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousInteractionMinimum
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A continuous pointwise-bounded representative of the actual initial
one-dimensional interval minimum retains its free-boundary zero. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

/-- The actual initial interval minimum has a continuous pointwise-bounded
representative with a zero on the ambient frontier of its positive phase.
The minimum remains the original unhalved active-energy plus phase-volume
functional, against every same-exterior interaction lift. -/
theorem exists_one_phase_initial_interval_raw_free_boundary
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
      ∀ M : ℝ, M₀ < M →
      let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
      ∃ (v : InteractionLift 1 s D),
        (∀ᵐ x ∂volume.restrict Dᶜ,
          v x = if 0 ≤ x 0 then 1 else 0) ∧
        (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
        ContinuousOn (v : Space 1 → ℝ) D ∧
        (∀ z : InteractionLift 1 s D,
          (z : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (v : Space 1 → ℝ) →
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ => K0) 0 v v y) +
              M * (volume (D ∩ {x | 0 < v x})).toReal ≤
            (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ => K0) 0 z z y) +
              M * (volume (D ∩ {x | 0 < z x})).toReal) ∧
        ∃ x : Space 1,
          x ∈ D ∧ v x = 0 ∧
            x ∈ frontier (D ∩ {y : Space 1 | 0 < v y}) := by
  obtain ⟨M₀, hM₀, hfamily⟩ :=
    exists_one_phase_initial_interval_free_boundary hs0 hs1 hlower hupper
  refine ⟨M₀, hM₀, ?_⟩
  intro K0 hK htrans M hM
  dsimp only
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hbD : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have hMnonneg : 0 ≤ M := by linarith only [hM₀, hM]
  obtain ⟨u, w, hext, hAEbound, hminimum, hwcontinuous, hwAE,
      _hwpointwiseRange, xold, _hxoldFrontier, hwzero, hxoldAmbient⟩ :=
    hfamily K0 hK htrans M hM
  obtain ⟨v, hglobalAE, hvcontinuous, hvpointwiseRange, hminimumV⟩ :=
    onePhase_bounded_minimizer_continuous_interactionLift_exists
      (d := 1) (by norm_num) hs0 hs1 hlower hupper K0 hK htrans
      D hD hbD u hAEbound M hMnonneg hminimum
  let μD : Measure D :=
    (volume : Measure (Space 1)).comap (Subtype.val : D → Space 1)
  have hμDopen : μD.IsOpenPosMeasure := by
    dsimp [μD]
    exact Measure.IsOpenPosMeasure.comap (volume : Measure (Space 1))
      hD.isOpenEmbedding_subtypeVal
  let : μD.IsOpenPosMeasure := hμDopen
  have hvuD : ∀ᵐ x : D ∂μD, (v : Space 1 → ℝ) x.val = u x.val := by
    have hvuRestrict : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict D,
        (v : Space 1 → ℝ) x = u x := ae_restrict_of_ae hglobalAE
    exact (ae_restrict_iff_subtype hD.measurableSet).mp hvuRestrict
  have hdom : D.domRestrict (v : Space 1 → ℝ) =
      (fun x : D => (v : Space 1 → ℝ) x.val) := by
    rfl
  have hvcontinuousD :
      Continuous (fun x : D => (v : Space 1 → ℝ) x.val) := by
    rw [← hdom]
    exact continuousOn_iff_continuous_domRestrict.mp hvcontinuous
  have hvwAE :
      (fun x : D => (v : Space 1 → ℝ) x.val) =ᵐ[μD] w := by
    filter_upwards [hvuD, hwAE] with x hvu huw
    exact hvu.trans huw
  have hvw (x : D) : (v : Space 1 → ℝ) x.val = w x :=
    congrFun (Measure.eq_of_ae_eq (μ := μD) hvwAE hvcontinuousD hwcontinuous) x
  have hpositiveSet :
      Subtype.val '' {y : D | 0 < w y} = D ∩ {y : Space 1 | 0 < v y} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      change 0 < (v : Space 1 → ℝ) y.val
      rw [hvw y]
      exact hy
    · rintro ⟨hzD, hzv⟩
      refine ⟨⟨z, hzD⟩, ?_, rfl⟩
      change 0 < w ⟨z, hzD⟩
      rw [← hvw ⟨z, hzD⟩]
      exact hzv
  have hvzero : (v : Space 1 → ℝ) xold.val = 0 := by
    rw [hvw xold, hwzero]
  have hxambient :
      xold.val ∈ frontier (D ∩ {y : Space 1 | 0 < v y}) := by
    rw [hpositiveSet] at hxoldAmbient
    exact hxoldAmbient
  have hvExterior : ∀ᵐ x ∂volume.restrict Dᶜ,
      v x = if 0 ≤ x 0 then 1 else 0 := by
    filter_upwards [ae_restrict_of_ae hglobalAE, hext] with x hvu hu
    rw [hvu, hu]
  exact ⟨v, hvExterior, hvpointwiseRange, hvcontinuous, hminimumV,
    xold.val, xold.property, hvzero, hxambient⟩

end MathLeanDirichletHeatKernelBounds.Internal
