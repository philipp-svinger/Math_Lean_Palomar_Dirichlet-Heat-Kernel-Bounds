/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedCrossTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted two-path testing for arbitrary strict mixed-source tensor paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem mixedWeightedCross_intervalIntegrable {c e : ℝ} {f : ℝ → ℝ}
    (hce : c ≤ e) (hf : IntegrableOn f (Ioo c e) volume) :
    IntervalIntegrable f volume c e :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hce eNorm_ne_top eNorm_ne_top).2 hf

/-- The endpoint cross balance, two source Fubini identities, and the scalar
primitive density give the primitive formula for the cross pairing. -/
private theorem mixedWeightedCross_primitive_rearrange
    (Ec Et iA iB iF₁ iF₂ iK₁ iK₂ iS₁ iS₂ iP₁ iP₂ iρ : ℝ)
    (hbalance : Et - Ec + iA + iB = iF₁ + iF₂ + iK₁ + iK₂ + iP₁ + iP₂)
    (hsource₁ : iS₁ = iP₁) (hsource₂ : iS₂ = iP₂)
    (hρ : iρ = iF₁ + iF₂ - iA - iB + iK₁ + iK₂ + iS₁ + iS₂) :
    Et = Ec + iρ := by
  linarith only [hbalance, hsource₁, hsource₂, hρ]

/-- Purely scalar final rearrangement for weighted cross testing. -/
private theorem mixedWeightedCross_final_rearrange
    (boundary derivative weightedDensity weightedF₁ weightedF₂ weightedA weightedB
      weightedK₁ weightedK₂ weightedS₁ weightedS₂ source₁ source₂ : ℝ)
    (hbalance : boundary = derivative + weightedDensity)
    (hdecomp : weightedDensity = weightedF₁ + weightedF₂ - weightedA - weightedB +
      weightedK₁ + weightedK₂ + weightedS₁ + weightedS₂)
    (hsource₁ : weightedS₁ = source₁) (hsource₂ : weightedS₂ = source₂) :
    boundary + weightedA + weightedB = derivative + weightedF₁ + weightedF₂ +
      weightedK₁ + weightedK₂ + source₁ + source₂ := by
  linarith only [hbalance, hdecomp, hsource₁, hsource₂]

/-- Split a scalar interval integral into its eight terms.  Keeping this lemma
at the real-function level avoids elaborating concrete Hilbert-space pairings
inside the arithmetic normalization. -/
private theorem mixedWeightedCross_integral_split {c e : ℝ}
    (F₁ F₂ A B K₁ K₂ S₁ S₂ : ℝ → ℝ)
    (hF₁ : IntervalIntegrable F₁ volume c e)
    (hF₂ : IntervalIntegrable F₂ volume c e)
    (hA : IntervalIntegrable A volume c e)
    (hB : IntervalIntegrable B volume c e)
    (hK₁ : IntervalIntegrable K₁ volume c e)
    (hK₂ : IntervalIntegrable K₂ volume c e)
    (hS₁ : IntervalIntegrable S₁ volume c e)
    (hS₂ : IntervalIntegrable S₂ volume c e) :
    (∫ t in c..e, F₁ t + F₂ t - A t - B t + K₁ t + K₂ t + S₁ t + S₂ t) =
      (∫ t in c..e, F₁ t) + (∫ t in c..e, F₂ t) -
        (∫ t in c..e, A t) - (∫ t in c..e, B t) +
        (∫ t in c..e, K₁ t) + (∫ t in c..e, K₂ t) +
        (∫ t in c..e, S₁ t) + (∫ t in c..e, S₂ t) := by
  rw [intervalIntegral.integral_add
    ((((((hF₁.add hF₂).sub hA).sub hB).add hK₁).add hK₂).add hS₁) hS₂]
  rw [intervalIntegral.integral_add (((((hF₁.add hF₂).sub hA).sub hB).add hK₁).add hK₂) hS₁]
  rw [intervalIntegral.integral_add ((((hF₁.add hF₂).sub hA).sub hB).add hK₁) hK₂]
  rw [intervalIntegral.integral_add (((hF₁.add hF₂).sub hA).sub hB) hK₁]
  rw [intervalIntegral.integral_sub ((hF₁.add hF₂).sub hA) hB]
  rw [intervalIntegral.integral_sub (hF₁.add hF₂) hA]
  rw [intervalIntegral.integral_add hF₁ hF₂]

/-- Weighted form of the generic scalar integral split. -/
private theorem mixedWeightedCross_weighted_integral_split {c e : ℝ}
    (η F₁ F₂ A B K₁ K₂ S₁ S₂ : ℝ → ℝ)
    (hF₁ : IntervalIntegrable (fun t => η t * F₁ t) volume c e)
    (hF₂ : IntervalIntegrable (fun t => η t * F₂ t) volume c e)
    (hA : IntervalIntegrable (fun t => η t * A t) volume c e)
    (hB : IntervalIntegrable (fun t => η t * B t) volume c e)
    (hK₁ : IntervalIntegrable (fun t => η t * K₁ t) volume c e)
    (hK₂ : IntervalIntegrable (fun t => η t * K₂ t) volume c e)
    (hS₁ : IntervalIntegrable (fun t => η t * S₁ t) volume c e)
    (hS₂ : IntervalIntegrable (fun t => η t * S₂ t) volume c e) :
    (∫ t in c..e, η t *
      (F₁ t + F₂ t - A t - B t + K₁ t + K₂ t + S₁ t + S₂ t)) =
      (∫ t in c..e, η t * F₁ t) + (∫ t in c..e, η t * F₂ t) -
        (∫ t in c..e, η t * A t) - (∫ t in c..e, η t * B t) +
        (∫ t in c..e, η t * K₁ t) + (∫ t in c..e, η t * K₂ t) +
        (∫ t in c..e, η t * S₁ t) + (∫ t in c..e, η t * S₂ t) := by
  have hpoint : (fun t => η t *
      (F₁ t + F₂ t - A t - B t + K₁ t + K₂ t + S₁ t + S₂ t)) =
      (fun t => η t * F₁ t + η t * F₂ t - η t * A t - η t * B t +
        η t * K₁ t + η t * K₂ t + η t * S₁ t + η t * S₂ t) := by
    funext t
    ring
  rw [hpoint]
  exact mixedWeightedCross_integral_split _ _ _ _ _ _ _ _
    hF₁ hF₂ hA hB hK₁ hK₂ hS₁ hS₂

private theorem mixedWeightedCross_sourceSlice_integrable
    {d : ℕ} {D : Set (Space d)} {c e : ℝ} {f φ : SpaceTime d → ℝ}
    (hprod : Integrable (fun z => f z * φ z)
      (volume.restrict (Ioo c e ×ˢ D))) :
    IntegrableOn (fun t => ∫ x in D, f (t, x) * φ (t, x)) (Ioo c e) volume := by
  have hprod' : Integrable (fun z : SpaceTime d => f z * φ z)
      ((volume.restrict (Ioo c e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo c e) D]
    exact hprod
  exact hprod'.integral_prod_left

private theorem mixedWeightedCross_sourceSlice_interval_eq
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

private theorem mixedWeightedCross_primitive_at
    {d : ℕ} {D : Set (Space d)} {c e : ℝ} (hce : c ≤ e)
    (E F₁ F₂ A B K₁ K₂ : ℝ → ℝ) {f₁ f₂ ψ φ : SpaceTime d → ℝ}
    (hF₁ : IntegrableOn F₁ (Ioo c e) volume) (hF₂ : IntegrableOn F₂ (Ioo c e) volume)
    (hA : IntegrableOn A (Ioo c e) volume) (hB : IntegrableOn B (Ioo c e) volume)
    (hK₁ : IntegrableOn K₁ (Ioo c e) volume) (hK₂ : IntegrableOn K₂ (Ioo c e) volume)
    (hprod₁ : Integrable (fun z => f₁ z * ψ z) (volume.restrict (Ioo c e ×ˢ D)))
    (hprod₂ : Integrable (fun z => f₂ z * φ z) (volume.restrict (Ioo c e ×ˢ D)))
    (hbal : E e - E c + (∫ t in c..e, A t) + (∫ t in c..e, B t) =
      (∫ t in c..e, F₁ t) + (∫ t in c..e, F₂ t) + (∫ t in c..e, K₁ t) + (∫ t in c..e, K₂ t) +
        (∫ z in Ioo c e ×ˢ D, f₁ z * ψ z) + (∫ z in Ioo c e ×ˢ D, f₂ z * φ z)) :
    let S₁ : ℝ → ℝ := fun t => ∫ x in D, f₁ (t, x) * ψ (t, x)
    let S₂ : ℝ → ℝ := fun t => ∫ x in D, f₂ (t, x) * φ (t, x)
    let ρ : ℝ → ℝ := fun t => F₁ t + F₂ t - A t - B t + K₁ t + K₂ t + S₁ t + S₂ t
    IntervalIntegrable ρ volume c e ∧ E e = E c + ∫ t in c..e, ρ t := by
  intro S₁ S₂ ρ
  have hS₁ := mixedWeightedCross_sourceSlice_integrable hprod₁
  have hS₂ := mixedWeightedCross_sourceSlice_integrable hprod₂
  have hi {g : ℝ → ℝ} := fun h : IntegrableOn g (Ioo c e) volume =>
    mixedWeightedCross_intervalIntegrable hce h
  have hρ : IntegrableOn ρ (Ioo c e) volume :=
    ((((((hF₁.add hF₂).sub hA).sub hB).add hK₁).add hK₂).add hS₁).add hS₂
  refine ⟨hi hρ, ?_⟩
  have hsplit := mixedWeightedCross_integral_split F₁ F₂ A B K₁ K₂ S₁ S₂
    (hi hF₁) (hi hF₂) (hi hA) (hi hB) (hi hK₁) (hi hK₂) (hi hS₁) (hi hS₂)
  exact mixedWeightedCross_primitive_rearrange _ _ _ _ _ _ _ _ _ _ _ _ _
    hbal (mixedWeightedCross_sourceSlice_interval_eq hce hprod₁)
    (mixedWeightedCross_sourceSlice_interval_eq hce hprod₂) hsplit

private theorem mixedWeightedCross_weightedSource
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

/-- Weighted two-path cross testing for arbitrary original strict mixed-source
 tensor paths. Both traces, the endpoint cross consumer, the source slices and
 the scalar primitive are constructed from the original tensor equations. -/
theorem mixed_energy_weighted_integration_by_parts_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A B : MeasurableEnergyForm T)
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (F₀₁ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₁ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₁ : Integrable k₁ (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₁ : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b → ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) +
          (∫ t in Ioo a b,
            ζ t * A.formOperator t ((u : ℝ → HsZero d s D) t) w) =
          (∫ t in Ioo a b, ζ t * F₀₁ t w) +
            (∫ t in Ioo a b, ζ t * T.pivot (k₁ t) w) +
            (∫ t in Ioo a b,
              ζ t * ∫ x in D, f₁ (t, x) * energyTestRep w x))
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
      (F₀₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₂ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₂ : Integrable k₂ (volume.restrict (Ioo a b)))
      (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₂ : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b → ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv ζ t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) +
          (∫ t in Ioo a b,
            ζ t * B.formOperator t ((v : ℝ → HsZero d s D) t) w) =
          (∫ t in Ioo a b, ζ t * F₀₂ t w) +
            (∫ t in Ioo a b, ζ t * T.pivot (k₂ t) w) +
            (∫ t in Ioo a b,
              ζ t * ∫ x in D, f₂ (t, x) * energyTestRep w x)),
    ∃ (h q : ℝ → Lp ℝ 2 (volume.restrict D))
      (U V : ParabolicEnergy d s D (Ioo a b))
      (φ ψ : SpaceTime d → ℝ),
      U.val.1 = u ∧ V.val.1 = v ∧
      ParabolicEnergy.Represents U φ ∧ ParabolicEnergy.Represents V ψ ∧
      ContinuousOn h (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      q =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((v : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f₁ z * ψ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      AbsolutelyContinuousOnInterval (fun t => ⟪h t, q t⟫_ℝ) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
        IntervalIntegrable (fun t => deriv η t * ⟪h t, q t⟫_ℝ) volume c e ∧
        IntervalIntegrable
          (fun t => η t * A.formOperator t
            ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * B.formOperator t
            ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * F₀₁ t ((v : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * F₀₂ t ((u : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪k₁ t, q t⟫_ℝ) volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪k₂ t, h t⟫_ℝ) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f₁ z * ψ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f₂ z * φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        η e * ⟪h e, q e⟫_ℝ - η c * ⟪h c, q c⟫_ℝ +
            (∫ t in c..e, η t * A.formOperator t
              ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * B.formOperator t
              ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, deriv η t * ⟪h t, q t⟫_ℝ) +
            (∫ t in c..e, η t * F₀₁ t ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * F₀₂ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * ⟪k₁ t, q t⟫_ℝ) +
            (∫ t in c..e, η t * ⟪k₂ t, h t⟫_ℝ) +
            (∫ z in Ioo c e ×ˢ D, η z.1 * (f₁ z * ψ z)) +
            (∫ z in Ioo c e ×ˢ D, η z.1 * (f₂ z * φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A B hT f₁ f₂ hf₁ hN₁ F₀₁ k₁ hk₁ u hEq₁ hf₂ hN₂ F₀₂ k₂ hk₂ v hEq₂
  obtain ⟨h, q, U, V, φ, ψ, hUfst, hVfst, hUrep, hVrep, hUcont, hVcont,
    hUae, hVae, hsourceGlobal₁, hsourceGlobal₂, hendpoint⟩ :=
    mixed_energy_integration_by_parts_on_subinterval
      hs hd q₁ r₁ q₂ r₂ hq₁ hr₁ hgap₁ hq₂ hr₂ hgap₂ a b hab D hD hbD
      T A B hT f₁ f₂ hf₁ hN₁ F₀₁ k₁ hk₁ u hEq₁ hf₂ hN₂ F₀₂ k₂ hk₂ v hEq₂
  let E : ℝ → ℝ := fun t => ⟪h t, q t⟫_ℝ
  let sourceSlice₁ : ℝ → ℝ := fun t => ∫ x in D, f₁ (t, x) * ψ (t, x)
  let sourceSlice₂ : ℝ → ℝ := fun t => ∫ x in D, f₂ (t, x) * φ (t, x)
  let F₁ : ℝ → ℝ := fun t => F₀₁ t ((v : ℝ → HsZero d s D) t)
  let F₂ : ℝ → ℝ := fun t => F₀₂ t ((u : ℝ → HsZero d s D) t)
  let Auv : ℝ → ℝ := fun t => A.formOperator t
    ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t)
  let Bvu : ℝ → ℝ := fun t => B.formOperator t
    ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)
  let K₁ : ℝ → ℝ := fun t => ⟪k₁ t, q t⟫_ℝ
  let K₂ : ℝ → ℝ := fun t => ⟪k₂ t, h t⟫_ℝ
  let ρ : ℝ → ℝ := fun t =>
    F₁ t + F₂ t - Auv t - Bvu t + K₁ t + K₂ t + sourceSlice₁ t + sourceSlice₂ t
  have hAt (c e : ℝ) (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e) :
      IntervalIntegrable ρ volume c e ∧ E e = E c + ∫ t in c..e, ρ t := by
    obtain ⟨hF₁, hF₂, hA, hB, hK₁, hK₂, hprod₁, hprod₂, hbal⟩ := hendpoint c e hc he hce
    exact mixedWeightedCross_primitive_at hce E F₁ F₂ Auv Bvu K₁ K₂
      hF₁ hF₂ hA hB hK₁ hK₂ hprod₁ hprod₂ hbal
  have hprimitive (c e : ℝ) (hc : c ∈ Icc a b) (he : e ∈ Icc a b)
      (hce : c ≤ e) : IntervalIntegrable ρ volume c e ∧
      (∀ t ∈ uIcc c e, E t = E c + ∫ x in c..t, ρ x) := by
    refine ⟨(hAt c e hc he hce).1, ?_⟩
    intro t ht
    rw [uIcc_of_le hce] at ht
    exact (hAt c t hc ⟨hc.1.trans ht.1, ht.2.trans he.2⟩ ht.1).2
  have hbase := hprimitive a b (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab.le
  have hAC := energyBalance_absolutelyContinuous E ρ hbase.1 hbase.2
  refine ⟨h, q, U, V, φ, ψ, hUfst, hVfst, hUrep, hVrep, hUcont, hVcont,
    hUae, hVae, hsourceGlobal₁, hsourceGlobal₂, hAC, ?_⟩
  intro c e hc he hce η hη
  obtain ⟨hF₁, hF₂, hA, hB, hK₁, hK₂, hprod₁, hprod₂, _⟩ := hendpoint c e hc he hce
  have hslice₁ := mixedWeightedCross_sourceSlice_integrable hprod₁
  have hslice₂ := mixedWeightedCross_sourceSlice_integrable hprod₂
  have hρ := (hprimitive c e hc he hce).1
  have hE := (hprimitive c e hc he hce).2
  have hweighted := energyBalance_weighted_identity E ρ hρ hE η hη
  have hderivE := hweighted.1
  have hweightedBalance := hweighted.2.2
  have hηCont : ContinuousOn η (Icc c e) := hη.continuous.continuousOn
  have hWeighted {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo c e) volume) :
      IntervalIntegrable (fun t => η t * g t) volume c e :=
    mixedWeightedCross_intervalIntegrable hce
      (IntegrableOn.continuousOn_mul_of_subset hηCont hg isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hηCont
  have hweightedSource₁ := mixedWeightedCross_weightedSource hD hce η hη C hC hprod₁
  have hweightedSource₂ := mixedWeightedCross_weightedSource hD hce η hη C hC hprod₂
  have hdecomp :
      (∫ t in c..e, η t * ρ t) =
        (∫ t in c..e, η t * F₁ t) + (∫ t in c..e, η t * F₂ t) -
          (∫ t in c..e, η t * Auv t) - (∫ t in c..e, η t * Bvu t) +
          (∫ t in c..e, η t * K₁ t) + (∫ t in c..e, η t * K₂ t) +
          (∫ t in c..e, η t * sourceSlice₁ t) +
          (∫ t in c..e, η t * sourceSlice₂ t) := by
    dsimp [ρ]
    exact mixedWeightedCross_weighted_integral_split η F₁ F₂ Auv Bvu K₁ K₂
      sourceSlice₁ sourceSlice₂ (hWeighted hF₁) (hWeighted hF₂) (hWeighted hA) (hWeighted hB)
      (hWeighted hK₁) (hWeighted hK₂) (hWeighted hslice₁) (hWeighted hslice₂)
  have hfinal := mixedWeightedCross_final_rearrange
    (η e * E e - η c * E c)
    (∫ t in c..e, deriv η t * E t)
    (∫ t in c..e, η t * ρ t)
    (∫ t in c..e, η t * F₁ t) (∫ t in c..e, η t * F₂ t)
    (∫ t in c..e, η t * Auv t) (∫ t in c..e, η t * Bvu t)
    (∫ t in c..e, η t * K₁ t) (∫ t in c..e, η t * K₂ t)
    (∫ t in c..e, η t * sourceSlice₁ t)
    (∫ t in c..e, η t * sourceSlice₂ t)
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f₁ z * ψ z))
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f₂ z * φ z))
    hweightedBalance hdecomp hweightedSource₁.2 hweightedSource₂.2
  refine ⟨hderivE, hWeighted hA, hWeighted hB, hWeighted hF₁, hWeighted hF₂,
    hWeighted hK₁, hWeighted hK₂, hweightedSource₁.1, hweightedSource₂.1, ?_⟩
  simpa only [E, Auv, Bvu, F₁, F₂, K₁, K₂] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
