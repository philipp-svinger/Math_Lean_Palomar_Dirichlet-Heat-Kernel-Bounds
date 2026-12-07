/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1BoundedEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Transfer of full-space L¹(H) pairing convergence to continuous images, with
the zero-exterior restriction as the concrete interior L² adapter. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped InnerProductSpace Topology

/-- An integrable Hilbert-valued source may be paired after any continuous
linear observation of the compatible pivot component. The adjoint transfers
the source back to the full-space pivot, so only strong convergence of the
first energy component is needed. -/
theorem energyIntersection_l1Pairing_restrictCLM_tendsto
    {V H K : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {Q : V →L[ℝ] H} {R : H →L[ℝ] K} {a b : ℝ}
    (k : ℝ → K) (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (U₀ : EnergyIntersection Q (Ioo a b)) (M : ℝ) (hM : 0 ≤ M)
    (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    (∀ n, Integrable
      (fun t => inner ℝ (k t) (R ((Uₙ n).val.2 t)))
      (volume.restrict (Ioo a b))) ∧
    Integrable (fun t => inner ℝ (k t) (R (U₀.val.2 t)))
      (volume.restrict (Ioo a b)) ∧
    Tendsto
      (fun n => ∫ t in Ioo a b, inner ℝ (k t) (R ((Uₙ n).val.2 t)))
      atTop
      (𝓝 (∫ t in Ioo a b, inner ℝ (k t) (R (U₀.val.2 t)))) := by
  let kH : ℝ → H := fun t => ContinuousLinearMap.adjoint R (k t)
  have hkH : Integrable kH (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.adjoint R).integrable_comp hk
  have hpair := energyIntersection_l1H_pairing_tendsto
    (Q := Q) kH hkH Uₙ U₀ M hM hUₙ hfirst
  have hpairAE (U : EnergyIntersection Q (Ioo a b)) :
      (fun t => inner ℝ (k t) (R (U.val.2 t))) =ᵐ[volume.restrict (Ioo a b)]
        (fun t => inner ℝ (kH t) (U.val.2 t)) := by
    filter_upwards [] with t
    exact (ContinuousLinearMap.adjoint_inner_left R (U.val.2 t) (k t)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hpair.1 n).congr (hpairAE (Uₙ n)).symm
  · exact hpair.2.1.congr (hpairAE U₀).symm
  · have hseq :
        (fun n => ∫ t in Ioo a b, inner ℝ (k t) (R ((Uₙ n).val.2 t))) =
          fun n => ∫ t in Ioo a b, inner ℝ (kH t) ((Uₙ n).val.2 t) := by
      funext n
      exact integral_congr_ae (hpairAE (Uₙ n))
    have hlim :
        (∫ t in Ioo a b, inner ℝ (k t) (R (U₀.val.2 t))) =
          ∫ t in Ioo a b, inner ℝ (kH t) (U₀.val.2 t) :=
      integral_congr_ae (hpairAE U₀)
    rw [hseq, hlim]
    exact hpair.2.2

/-- Restricting the full-space parabolic-energy inclusion to `D` is exactly
the zero-exterior domain L² inclusion. -/
theorem parabolicEnergy_domainRestrictionCLM_comp
    (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D).comp
        (parabolicEnergyInclusion d s D) =
      HsZero.toL2DomainCLM s D := by
  rfl

/-- The compatible full-space pivot component, after restriction to the
domain, agrees almost everywhere in time with the domain trace of the first
energy component. -/
theorem parabolicEnergy_domain_ae_eq_restrictedSecond
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {a b : ℝ}
    (U : ParabolicEnergy d s D (Ioo a b)) :
    (fun t => HsZero.toL2Domain s D ((U.val.1) t)) =ᵐ[volume.restrict (Ioo a b)]
      (fun t =>
        LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
          ((U.val.2) t)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let R : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
    LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  filter_upwards [U.property] with t hcompat
  have hcomp (u : HsZero d s D) :
      R (parabolicEnergyInclusion d s D u) = HsZero.toL2Domain s D u := by
    have happly := congrArg (fun F : HsZero d s D →L[ℝ]
        Lp ℝ 2 ((volume : Measure (Space d)).restrict D) => F u)
      (parabolicEnergy_domainRestrictionCLM_comp d s D)
    simpa only [ContinuousLinearMap.comp_apply, HsZero.toL2DomainCLM_apply] using happly
  calc
    HsZero.toL2Domain s D ((U.val.1) t) =
        R (parabolicEnergyInclusion d s D ((U.val.1) t)) := (hcomp _).symm
    _ = R ((U.val.2) t) := congrArg R hcompat

/-- L¹ source convergence for the interior L²(D) trace of zero-exterior
parabolic-energy paths, obtained by restricting the full-space pivot source. -/
theorem parabolicEnergy_l1Pairing_toL2Domain_tendsto
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {a b : ℝ}
    (k : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b))
    (U₀ : ParabolicEnergy d s D (Ioo a b)) (M : ℝ) (hM : 0 ≤ M)
    (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    (∀ n, Integrable
      (fun t => inner ℝ (k t) (HsZero.toL2Domain s D ((Uₙ n).val.1 t)))
      (volume.restrict (Ioo a b))) ∧
    Integrable
      (fun t => inner ℝ (k t) (HsZero.toL2Domain s D (U₀.val.1 t)))
      (volume.restrict (Ioo a b)) ∧
    Tendsto
      (fun n => ∫ t in Ioo a b,
        inner ℝ (k t) (HsZero.toL2Domain s D ((Uₙ n).val.1 t)))
      atTop
      (𝓝 (∫ t in Ioo a b,
        inner ℝ (k t) (HsZero.toL2Domain s D (U₀.val.1 t)))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let R : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
    LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  have hgeneric := energyIntersection_l1Pairing_restrictCLM_tendsto
    (Q := parabolicEnergyInclusion d s D) (R := R) k hk Uₙ U₀ M hM hUₙ hfirst
  have hpairAE (U : ParabolicEnergy d s D (Ioo a b)) :
      (fun t => inner ℝ (k t) (HsZero.toL2Domain s D ((U.val.1) t))) =ᵐ[
        volume.restrict (Ioo a b)]
      (fun t => inner ℝ (k t) (R ((U.val.2) t))) := by
    filter_upwards [parabolicEnergy_domain_ae_eq_restrictedSecond U] with t ht
    exact congrArg (inner ℝ (k t)) ht
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hgeneric.1 n).congr (hpairAE (Uₙ n)).symm
  · exact hgeneric.2.1.congr (hpairAE U₀).symm
  · have hseq :
        (fun n => ∫ t in Ioo a b,
          inner ℝ (k t) (HsZero.toL2Domain s D ((Uₙ n).val.1 t))) =
          fun n => ∫ t in Ioo a b, inner ℝ (k t) (R ((Uₙ n).val.2 t)) := by
      funext n
      exact integral_congr_ae (hpairAE (Uₙ n))
    have hlim :
        (∫ t in Ioo a b,
          inner ℝ (k t) (HsZero.toL2Domain s D (U₀.val.1 t))) =
          ∫ t in Ioo a b, inner ℝ (k t) (R (U₀.val.2 t)) :=
      integral_congr_ae (hpairAE U₀)
    have hres := hgeneric.2.2.congr'
      (Filter.Eventually.of_forall (fun n => (congrFun hseq n).symm))
    simpa only [← hlim] using hres

end MathLeanDirichletHeatKernelBounds.Internal.Variational
