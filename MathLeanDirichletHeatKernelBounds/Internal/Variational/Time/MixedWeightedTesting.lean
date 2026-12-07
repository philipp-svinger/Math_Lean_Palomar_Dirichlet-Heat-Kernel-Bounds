/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedEnergyTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted quadratic testing for arbitrary strict mixed-source tensor paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem mixedWeighted_primitive_rearrange
    (Ec Et iA iF iK iSlice iProduct iρ : ℝ)
    (hbalance : Et - Ec + iA = iF + iK + iProduct)
    (hsource : iSlice = iProduct) (hρ : iρ = iF - iA + iK + iSlice) :
    Et = Ec + iρ := by
  linarith only [hbalance, hsource, hρ]

private theorem mixedWeighted_final_rearrange
    (boundary derivative weightedDensity weightedF weightedA weightedK
      weightedSlice spacetimeSource : ℝ)
    (hbalance : boundary = derivative + weightedDensity)
    (hdecomp : weightedDensity = weightedF - weightedA + weightedK + weightedSlice)
    (hsource : weightedSlice = spacetimeSource) :
    boundary + weightedA = derivative + weightedF + weightedK + spacetimeSource := by
  linarith only [hbalance, hdecomp, hsource]

private theorem mixedWeighted_integral_split {c e : ℝ} (F A K S : ℝ → ℝ)
    (hF : IntervalIntegrable F volume c e) (hA : IntervalIntegrable A volume c e)
    (hK : IntervalIntegrable K volume c e) (hS : IntervalIntegrable S volume c e) :
    (∫ t in c..e, (F t - A t) + (K t + S t)) =
      (∫ t in c..e, F t) - (∫ t in c..e, A t) +
        (∫ t in c..e, K t) + ∫ t in c..e, S t := by
  rw [intervalIntegral.integral_add (hF.sub hA) (hK.add hS),
    intervalIntegral.integral_add hK hS, intervalIntegral.integral_sub hF hA]
  ring

private theorem mixedWeighted_weighted_integral_split {c e : ℝ}
    (η F A K S : ℝ → ℝ)
    (hF : IntervalIntegrable (fun t => η t * F t) volume c e)
    (hA : IntervalIntegrable (fun t => η t * A t) volume c e)
    (hK : IntervalIntegrable (fun t => η t * K t) volume c e)
    (hS : IntervalIntegrable (fun t => η t * S t) volume c e) :
    (∫ t in c..e, η t * ((F t - A t) + (K t + S t))) =
      (∫ t in c..e, η t * F t) - (∫ t in c..e, η t * A t) +
        (∫ t in c..e, η t * K t) + ∫ t in c..e, η t * S t := by
  have heq : (∫ t in c..e, η t * ((F t - A t) + (K t + S t))) =
      ∫ t in c..e, (η t * F t - η t * A t) + (η t * K t + η t * S t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  exact heq.trans (mixedWeighted_integral_split _ _ _ _ hF hA hK hS)

private theorem mixedWeighted_sourceSlice_integrable
    {d : ℕ} {D : Set (Space d)} {c e : ℝ} {f φ : SpaceTime d → ℝ}
    (hprod : Integrable (fun z => f z * φ z)
      (volume.restrict (Ioo c e ×ˢ D))) :
    IntegrableOn (fun t => ∫ x in D, f (t, x) * φ (t, x)) (Ioo c e) volume := by
  have hprod' : Integrable (fun z : SpaceTime d => f z * φ z)
      ((volume.restrict (Ioo c e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo c e) D]
    exact hprod
  exact hprod'.integral_prod_left

private theorem mixedWeighted_sourceSlice_interval_eq
    {d : ℕ} {D : Set (Space d)} {c e : ℝ} {f φ : SpaceTime d → ℝ}
    (hce : c ≤ e)
    (hprod : Integrable (fun z => f z * φ z)
      (volume.restrict (Ioo c e ×ˢ D))) :
    (∫ t in c..e, ∫ x in D, f (t, x) * φ (t, x)) =
      ∫ z in Ioo c e ×ˢ D, f z * φ z := by
  have hprod' : Integrable (fun z : SpaceTime d => f z * φ z)
      ((volume.restrict (Ioo c e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo c e) D]
    exact hprod
  rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ z : SpaceTime d, f z * φ z
        ∂((volume.restrict (Ioo c e)).prod (volume.restrict D)) :=
      (integral_prod _ hprod').symm
    _ = ∫ z in Ioo c e ×ˢ D, f z * φ z := by
      rw [spacetime_restrict_eq_prod (Ioo c e) D]

private theorem mixedWeighted_weightedSource
    {d : ℕ} {D : Set (Space d)} {c e : ℝ} {f φ : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hce : c ≤ e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (C : ℝ)
    (hC : ∀ t ∈ Icc c e, ‖η t‖ ≤ C)
    (hprod : Integrable (fun z => f z * φ z)
      (volume.restrict (Ioo c e ×ˢ D))) :
    Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z))
        (volume.restrict (Ioo c e ×ˢ D)) ∧
      (∫ t in c..e, η t * ∫ x in D, f (t, x) * φ (t, x)) =
        ∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z) := by
  let μ : Measure (SpaceTime d) := volume.restrict (Ioo c e ×ˢ D)
  have hηmeas : AEStronglyMeasurable (fun z : SpaceTime d => η z.1) μ :=
    (hη.continuous.comp continuous_fst).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hηbound : ∀ᵐ z ∂μ, ‖η z.1‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD)] with z hz
    exact hC z.1 ⟨hz.1.1.le, hz.1.2.le⟩
  have hweighted : Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z)) μ :=
    hprod.bdd_mul hηmeas hηbound
  have hweighted' : Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z))
      ((volume.restrict (Ioo c e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo c e) D]
    exact hweighted
  have hfactor :
      (∫ t in Ioo c e, η t * ∫ x in D, f (t, x) * φ (t, x)) =
        ∫ t in Ioo c e, ∫ x in D, η t * (f (t, x) * φ (t, x)) := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [integral_const_mul]
  refine ⟨hweighted, ?_⟩
  rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo c e, ∫ x in D, η t * (f (t, x) * φ (t, x)) := hfactor
    _ = ∫ z : SpaceTime d, η z.1 * (f z * φ z)
        ∂((volume.restrict (Ioo c e)).prod (volume.restrict D)) :=
      (integral_prod _ hweighted').symm
    _ = ∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z) := by
      rw [spacetime_restrict_eq_prod (Ioo c e) D]

/-- Test the quadratic energy of an arbitrary path satisfying the original
strict mixed-source tensor equation by an arbitrary continuously
differentiable time weight. The represented spacetime source is the actual
input `f` paired with the representative selected by the endpoint consumer.
No derivative or energy identity is assumed for the input path. -/
theorem mixed_energy_weighted_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
    (∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          ζ t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, ζ t * F₀ t v) +
          (∫ t in Ioo a b, ζ t * T.pivot (k t) v) +
          (∫ t in Ioo a b, ζ t * ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
        IntervalIntegrable
          (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * A.formOperator t ((u : ℝ → HsZero d s D) t)
            ((u : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * F₀ t ((u : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, η t * A.formOperator t
              ((u : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            (∫ t in c..e, η t * F₀ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * ⟪k t, h t⟫_ℝ) +
            ∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  obtain ⟨h, U, φ, hUfst, hrep, hcont, hae, hsourceGlobal, hendpoint⟩ :=
    mixed_energy_test_on_subinterval hs hd q r hq hr hgap a b hab D hD hbD
      T A hT f hf hN F₀ k hk u hEq
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2
  let sourceSlice : ℝ → ℝ := fun t => ∫ x in D, f (t, x) * φ (t, x)
  let ρ : ℝ → ℝ := fun t =>
    (F₀ t ((u : ℝ → HsZero d s D) t) -
      A.formOperator t ((u : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) +
        (⟪k t, h t⟫_ℝ + sourceSlice t)
  have hprimitive (c e : ℝ) (hc : c ∈ Icc a b) (he : e ∈ Icc a b)
      (hce : c ≤ e) : IntervalIntegrable ρ volume c e ∧
      (∀ t ∈ uIcc c e, E t = E c + ∫ x in c..t, ρ x) := by
    have hceData := hendpoint c e hc he hce
    have hF := hceData.1
    have hA := hceData.2.1
    have hK := hceData.2.2.1
    have hprod := hceData.2.2.2.1
    have hsourceSlice := mixedWeighted_sourceSlice_integrable hprod
    have hρOn : IntegrableOn ρ (Ioo c e) volume := by
      dsimp [ρ]
      exact (hF.sub hA).add (hK.add hsourceSlice)
    have hρ : IntervalIntegrable ρ volume c e :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hρOn
    have hE : ∀ t ∈ uIcc c e, E t = E c + ∫ x in c..t, ρ x := by
      intro t ht
      rw [uIcc_of_le hce] at ht
      rcases ht with ⟨hct, hte⟩
      have htb : t ∈ Icc a b :=
        ⟨hc.1.trans hct, hte.trans he.2⟩
      have hctData := hendpoint c t hc htb hct
      have hFct := hctData.1
      have hAct := hctData.2.1
      have hKct := hctData.2.2.1
      have hprodct := hctData.2.2.2.1
      have hbalct := hctData.2.2.2.2
      have hsourceSliceT := mixedWeighted_sourceSlice_integrable hprodct
      have hsourceEq := mixedWeighted_sourceSlice_interval_eq hct hprodct
      have hFctI : IntervalIntegrable
          (fun x => F₀ x ((u : ℝ → HsZero d s D) x)) volume c t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).2 hFct
      have hActI : IntervalIntegrable
          (fun x => A.formOperator x ((u : ℝ → HsZero d s D) x)
            ((u : ℝ → HsZero d s D) x)) volume c t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).2 hAct
      have hKctI : IntervalIntegrable
          (fun x => ⟪k x, h x⟫_ℝ) volume c t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).2 hKct
      have hsourceSliceTI : IntervalIntegrable sourceSlice volume c t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).2 hsourceSliceT
      have hρintegral :
          (∫ x in c..t, ρ x) =
            (∫ x in c..t, F₀ x ((u : ℝ → HsZero d s D) x)) -
              (∫ x in c..t, A.formOperator x ((u : ℝ → HsZero d s D) x)
                ((u : ℝ → HsZero d s D) x)) +
              (∫ x in c..t, ⟪k x, h x⟫_ℝ) +
              (∫ x in c..t, sourceSlice x) := by
        exact mixedWeighted_integral_split
          (fun x => F₀ x ((u : ℝ → HsZero d s D) x))
          (fun x => A.formOperator x ((u : ℝ → HsZero d s D) x)
            ((u : ℝ → HsZero d s D) x))
          (fun x => ⟪k x, h x⟫_ℝ) sourceSlice hFctI hActI hKctI hsourceSliceTI
      have hprim := mixedWeighted_primitive_rearrange (E c) (E t)
        (∫ x in c..t, A.formOperator x ((u : ℝ → HsZero d s D) x)
          ((u : ℝ → HsZero d s D) x))
        (∫ x in c..t, F₀ x ((u : ℝ → HsZero d s D) x))
        (∫ x in c..t, ⟪k x, h x⟫_ℝ)
        (∫ x in c..t, sourceSlice x)
        (∫ z in Ioo c t ×ˢ D, f z * φ z) (∫ x in c..t, ρ x)
        hbalct hsourceEq hρintegral
      exact hprim
    exact ⟨hρ, hE⟩
  have hbase := hprimitive a b (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab.le
  have hAC := energyBalance_absolutelyContinuous E ρ hbase.1 hbase.2
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae, hsourceGlobal, hAC, ?_⟩
  intro c e hc he hce η hη
  have hceData := hendpoint c e hc he hce
  have hF := hceData.1
  have hA := hceData.2.1
  have hK := hceData.2.2.1
  have hprod := hceData.2.2.2.1
  have hsourceSlice := mixedWeighted_sourceSlice_integrable hprod
  have hρ := (hprimitive c e hc he hce).1
  have hE := (hprimitive c e hc he hce).2
  have hweighted := energyBalance_weighted_identity E ρ hρ hE η hη
  have hderivE := hweighted.1
  have hweightedBalance := hweighted.2.2
  have hηCont : ContinuousOn η (Icc c e) := hη.continuous.continuousOn
  have hweightedIntegrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo c e) volume) :
      IntervalIntegrable (fun t => η t * g t) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
      (IntegrableOn.continuousOn_mul_of_subset hηCont hg isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self)
  have hηF := hweightedIntegrable hF
  have hηA := hweightedIntegrable hA
  have hηK := hweightedIntegrable hK
  have hηSlice := hweightedIntegrable hsourceSlice
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hηCont
  have hweightedSource := mixedWeighted_weightedSource hD hce η hη C hC hprod
  have hdecomp :
      (∫ t in c..e, η t * ρ t) =
        (∫ t in c..e, η t * F₀ t ((u : ℝ → HsZero d s D) t)) -
          (∫ t in c..e, η t * A.formOperator t ((u : ℝ → HsZero d s D) t)
            ((u : ℝ → HsZero d s D) t)) +
          (∫ t in c..e, η t * ⟪k t, h t⟫_ℝ) +
          (∫ t in c..e, η t * sourceSlice t) := by
    exact mixedWeighted_weighted_integral_split η
      (fun t => F₀ t ((u : ℝ → HsZero d s D) t))
      (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
        ((u : ℝ → HsZero d s D) t))
      (fun t => ⟪k t, h t⟫_ℝ) sourceSlice hηF hηA hηK hηSlice
  have hfinal := mixedWeighted_final_rearrange
    (η e * E e - η c * E c)
    (∫ t in c..e, deriv η t * E t)
    (∫ t in c..e, η t * ρ t)
    (∫ t in c..e, η t * F₀ t ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * A.formOperator t ((u : ℝ → HsZero d s D) t)
      ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * ⟪k t, h t⟫_ℝ)
    (∫ t in c..e, η t * sourceSlice t)
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z))
    hweightedBalance hdecomp hweightedSource.2
  refine ⟨hderivE, hηA, hηF, hηK, hweightedSource.1, ?_⟩
  simpa only [E] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
