/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A direct domain-pivot bound for an actual cutoff path representative.

The estimate uses only the representative equality, the original mixed
L∞(L²) norm, and the actual compatible Hilbert-triple inclusion. It does not
construct or rewrite a parabolic energy object. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private instance cutoffDomainPivotBound_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance cutoffDomainPivotBound_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance cutoffDomainPivotBound_normedHsZero (d : ℕ) (s : ℝ)
    (E : Set (Space d)) : NormedAddCommGroup (HsZero d s E) := inferInstance

private instance cutoffDomainPivotBound_innerHsZero (d : ℕ) (s : ℝ)
    (E : Set (Space d)) : InnerProductSpace ℝ (HsZero d s E) := inferInstance

-- Identify the actual triple image before comparing representatives. In
-- particular, the equality of the L² classes is transported before taking
-- their function representatives.
private theorem cutoffDomainPivotBound_inclusion_rep {d : ℕ} {s : ℝ}
    {E : Set (Space d)}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v : HsZero d s E) (w : Space d → ℝ)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] w) :
    (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] w := by
  have heq : T.inclusion v = HsZero.toL2Domain s E v :=
    (congrArg (fun L : HsZero d s E →L[ℝ] Lp ℝ 2 (volume.restrict E) => L v) hT).trans
      (HsZero.toL2DomainCLM_apply s E v)
  have hrep : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E]
      (HsZero.toL2Domain s E v : Space d → ℝ) :=
    Filter.Eventually.of_forall fun x =>
      congrArg (fun z : Lp ℝ 2 (volume.restrict E) => z x) heq
  exact hrep.trans ((LpToLpRestrictCLM_coeFn ℝ E
    (Hs.toL2 s (v : Hs d s))).trans
      (hv.filter_mono (ae_mono Measure.restrict_le_self)))

/-- The actual domain L² norm of a cutoff path is bounded almost everywhere
by the original mixed L∞(L²) norm. The cutoff multiplier is only assumed
measurable and pointwise bounded by one; the scalar representative itself is
only AEStronglyMeasurable on the restricted spacetime cylinder. -/
theorem cutoffDomainPivotBound_actualAE
    {d : ℕ} {s : ℝ} {I : Set ℝ} {E : Set (Space d)}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ E)))
    (eta : Space d → ℝ) (heta : Measurable eta)
    (hetaBound : ∀ x, ‖eta x‖ ≤ 1)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((((W : ℝ → HsZero d s E) t) : HsZero d s E) : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)))
    (hN : mixedLpNorm ∞ 2 I E u < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      ‖T.inclusion (((W : ℝ → HsZero d s E) t))‖ ≤ (mixedLpNorm ∞ 2 I E u).toReal := by
  let uModel : SpaceTime d → ℝ := hu.mk u
  have huModel : Measurable uModel := hu.measurable_mk
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => uModel (t, x)) 2 (volume.restrict E)
  have hFmeas : AEStronglyMeasurable F (volume.restrict I) := by
    have hFm : Measurable F := by
      simpa only [F] using measurable_spatial_eLpNorm_two E uModel huModel
    exact hFm.aestronglyMeasurable.restrict
  have hFessEq : eLpNormEssSup F (volume.restrict I) =
      mixedLpNorm ∞ 2 I E u := by
    rw [← eLpNorm_exponent_top hFmeas]
    calc
      eLpNorm F ∞ (volume.restrict I) = mixedLpNorm ∞ 2 I E uModel := rfl
      _ = mixedLpNorm ∞ 2 I E u :=
        (mixedLpNorm_congr_ae ∞ 2 I E hu.ae_eq_mk).symm
  have hFbound : ∀ᵐ t ∂volume.restrict I,
      F t ≤ mixedLpNorm ∞ 2 I E u := by
    filter_upwards [ae_le_eLpNormEssSup (f := F)
      (μ := volume.restrict I)] with t ht
    rw [hFessEq] at ht
    simpa only [eNorm_eq_self] using ht
  have hmodelSlices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume.restrict E]
        (fun x => uModel (t, x)) :=
    ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hcutNorm : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => eta x * u (t, x)) 2 (volume.restrict E) =
        eLpNorm (fun x => eta x * uModel (t, x)) 2 (volume.restrict E) := by
    filter_upwards [hmodelSlices] with t ht
    apply eLpNorm_congr_ae
    exact ht.mono fun x hx => congrArg (fun y : ℝ => eta x * y) hx
  have hmodelCutMeas (t : ℝ) :
      AEStronglyMeasurable (fun x => eta x * uModel (t, x))
        (volume.restrict E) := by
    exact (heta.mul
      (huModel.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable.restrict
  have hcutLe (t : ℝ) :
      eLpNorm (fun x => eta x * uModel (t, x)) 2 (volume.restrict E) ≤ F t := by
    apply eLpNorm_mono_ae (hmodelCutMeas t)
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg (uModel (t, x))) (hetaBound x)
  have hcutBound : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => eta x * u (t, x)) 2 (volume.restrict E) ≤
        mixedLpNorm ∞ 2 I E u := by
    filter_upwards [hcutNorm, hFbound] with t hcut ht
    calc
      eLpNorm (fun x => eta x * u (t, x)) 2 (volume.restrict E) =
          eLpNorm (fun x => eta x * uModel (t, x)) 2 (volume.restrict E) := hcut
      _ ≤ F t := hcutLe t
      _ ≤ mixedLpNorm ∞ 2 I E u := ht
  filter_upwards [hrep, hcutBound] with t ht hbound
  have hnorm : ‖T.inclusion (((W : ℝ → HsZero d s E) t))‖ =
      (eLpNorm (fun x => eta x * u (t, x)) 2 (volume.restrict E)).toReal := by
    calc
      ‖T.inclusion (((W : ℝ → HsZero d s E) t))‖ =
          (eLpNorm (fun x => (T.inclusion (((W : ℝ → HsZero d s E) t)) : Space d → ℝ) x) 2
            (volume.restrict E)).toReal := Lp.norm_def (T.inclusion (((W : ℝ → HsZero d s E) t)))
      _ = _ := congrArg ENNReal.toReal (eLpNorm_congr_ae
        (cutoffDomainPivotBound_inclusion_rep T hT (((W : ℝ → HsZero d s E) t))
          (fun x => eta x * u (t, x)) ht))
  rw [hnorm]
  exact ENNReal.toReal_mono hN.ne hbound

end MathLeanDirichletHeatKernelBounds.Internal.Variational
