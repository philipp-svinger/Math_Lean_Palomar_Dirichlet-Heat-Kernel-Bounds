/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelFullError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Conditional conversion of a jointly integrable signed frozen-kernel pair
into a time-integrable difference of the actual energy forms. This generic
measure lemma supplies neither the kernel-pair estimate nor any regularity of
the original function. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory MeasureTheory.Measure Set
open scoped Interval
open MathLeanDirichletHeatKernelBounds.Internal

/-- Joint integrability of the signed kernel-pair difference gives a time-integrable difference of
the energy forms. Its absolute integral controls every endpoint restriction. -/
theorem frozenKernel_energyForm_difference_pair_integrable_endpoint_bound
    {d : ℕ} {a b : ℝ} (_hab : a ≤ b) (K₀ K : Kernel d)
    (u w : SpaceTime d → ℝ)
    (hK₀ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x)))
        (volume : Measure (Space d × Space d)))
    (hK : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x)))
        (volume : Measure (Space d × Space d)))
    (hpair : Integrable
      (fun z : ℝ × (Space d × Space d) =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (w (z.1, z.2.1) - w (z.1, z.2.2)) *
          ((K₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal))
      ((volume : Measure (ℝ × (Space d × Space d))).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d × Space d))))) :
    Integrable
        (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) =ᵐ[
          (volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          (u (t, z.1) - u (t, z.2)) * (w (t, z.1) - w (t, z.2)) *
            ((K₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)
          ∂(volume : Measure (Space d × Space d))) ∧
      (∫ t in Ioo a b,
        |energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x))|) ≤
        (1 / 2 : ℝ) * ∫ z in Ioo a b ×ˢ (Set.univ : Set (Space d × Space d)),
          |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
            (w (z.1, z.2.1) - w (z.1, z.2.2)) *
            ((K₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal)| ∧
      (∀ e ∈ Icc a b,
        |∫ t in a..e,
          energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
            energyForm K t (fun x => u (t, x)) (fun x => w (t, x))| ≤
          (1 / 2 : ℝ) * ∫ z in Ioo a b ×ˢ (Set.univ : Set (Space d × Space d)),
            |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
              (w (z.1, z.2.1) - w (z.1, z.2.2)) *
              ((K₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal)|) := by
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let μpair : Measure (Space d × Space d) := volume
  let F : ℝ → ℝ := fun t =>
    energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
      energyForm K t (fun x => u (t, x)) (fun x => w (t, x))
  let G : ℝ × (Space d × Space d) → ℝ := fun z =>
    (u (z.1, z.2.1) - u (z.1, z.2.2)) *
      (w (z.1, z.2.1) - w (z.1, z.2.2)) *
      ((K₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal)
  have hmeasure :
      (volume : Measure (ℝ × (Space d × Space d))).restrict
          (Ioo a b ×ˢ (Set.univ : Set (Space d × Space d))) =
        μt.prod μpair := by
    simpa only [Set.univ_prod_univ, Measure.restrict_univ,
      ← space_pair_volume_eq_prod] using
        (spacetime_pair_restrict_eq_prod (d := d) (Ioo a b)
          (Set.univ : Set (Space d)) Set.univ)
  have hpairProd : Integrable G (μt.prod μpair) := by
    rw [← hmeasure]
    simpa only [G] using hpair
  have hform (L : Kernel d) (t : ℝ)
      (hL : Integrable (energyIntegrand L t (fun x => u (t, x))
        (fun x => w (t, x))) μpair) :
      energyForm L t (fun x => u (t, x)) (fun x => w (t, x)) =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand L t (fun x => u (t, x)) (fun x => w (t, x)) z ∂μpair := by
    change (1 / 2 : ℝ) * (∫ x, ∫ y,
      energyIntegrand L t (fun x => u (t, x)) (fun x => w (t, x)) (x, y)) = _
    exact congrArg (fun v : ℝ => (1 / 2 : ℝ) * v)
      (integral_space_pair_eq_iterated _ hL).symm
  have hAE : F =ᵐ[μt] (fun t => (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, G (t, z) ∂μpair) := by
    filter_upwards [hK₀, hK] with t hK₀t hKt
    have hpoint : (fun z : Space d × Space d => G (t, z)) =
        (fun z => energyIntegrand K₀ t (fun x => u (t, x))
          (fun x => w (t, x)) z - energyIntegrand K t (fun x => u (t, x))
          (fun x => w (t, x)) z) := by
      funext z
      simp only [G, energyIntegrand]
      ring
    have hsubEq :
        (∫ z, energyIntegrand K₀ t (fun x => u (t, x))
          (fun x => w (t, x)) z ∂μpair) -
        ∫ z, energyIntegrand K t (fun x => u (t, x))
          (fun x => w (t, x)) z ∂μpair =
        ∫ z, G (t, z) ∂μpair := by
      rw [← integral_sub hK₀t hKt]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun z => (congrFun hpoint z).symm)
    calc
      F t = (1 / 2 : ℝ) *
          ∫ z, energyIntegrand K₀ t (fun x => u (t, x))
            (fun x => w (t, x)) z ∂μpair -
          (1 / 2 : ℝ) *
          ∫ z, energyIntegrand K t (fun x => u (t, x))
            (fun x => w (t, x)) z ∂μpair := by
        dsimp [F]
        rw [hform K₀ t hK₀t, hform K t hKt]
      _ = (1 / 2 : ℝ) *
          ((∫ z, energyIntegrand K₀ t (fun x => u (t, x))
              (fun x => w (t, x)) z ∂μpair) -
            ∫ z, energyIntegrand K t (fun x => u (t, x))
              (fun x => w (t, x)) z ∂μpair) := by ring
      _ = (1 / 2 : ℝ) * ∫ z, G (t, z) ∂μpair := by rw [hsubEq]
  have htimeInt : Integrable F μt :=
    (hpairProd.integral_prod_left.const_mul (1 / 2 : ℝ)).congr hAE.symm
  have htimeAbsInt : Integrable (fun t => |F t|) μt := by
    simpa only [Real.norm_eq_abs] using htimeInt.abs
  have hGabs : Integrable (fun z => |G z|) (μt.prod μpair) := by
    simpa only [Real.norm_eq_abs] using hpairProd.abs
  have hrightInt : Integrable
      (fun t => (1 / 2 : ℝ) * ∫ z, |G (t, z)| ∂μpair) μt :=
    hGabs.integral_prod_left.const_mul (1 / 2 : ℝ)
  have hpointAbs : ∀ᵐ t ∂μt,
      |F t| ≤ (1 / 2 : ℝ) * ∫ z, |G (t, z)| ∂μpair := by
    filter_upwards [hAE] with t ht
    rw [ht]
    calc
      |(1 / 2 : ℝ) * ∫ z, G (t, z) ∂μpair| =
          (1 / 2 : ℝ) * |∫ z, G (t, z) ∂μpair| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ∫ z, |G (t, z)| ∂μpair :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
  have htimeFubiniAbs :
      (∫ t, (1 / 2 : ℝ) * ∫ z, |G (t, z)| ∂μpair ∂μt) =
        (1 / 2 : ℝ) * ∫ z, |G z| ∂(volume.restrict
          (Ioo a b ×ˢ (Set.univ : Set (Space d × Space d)))) := by
    rw [integral_const_mul, ← integral_prod _ hGabs, ← hmeasure]
  have hglobal :
      (∫ t in Ioo a b, |F t|) ≤
        (1 / 2 : ℝ) * ∫ z in Ioo a b ×ˢ
          (Set.univ : Set (Space d × Space d)), |G z| := by
    calc
      _ = ∫ t, |F t| ∂μt := rfl
      _ ≤ ∫ t, (1 / 2 : ℝ) * ∫ z, |G (t, z)| ∂μpair ∂μt :=
        integral_mono_ae htimeAbsInt hrightInt hpointAbs
      _ = (1 / 2 : ℝ) * ∫ z, |G z| ∂(volume.restrict
          (Ioo a b ×ˢ (Set.univ : Set (Space d × Space d)))) := htimeFubiniAbs
  refine ⟨htimeInt, hAE, hglobal, ?_⟩
  intro e he
  have hintervalAbs : |∫ t in a..e, F t| ≤ ∫ t in a..e, |F t| :=
    intervalIntegral.abs_integral_le_integral_abs he.1
  have hintervalAbs' :
      |∫ t in Ioc a e, F t| ≤ ∫ t in Ioc a e, |F t| := by
    simpa only [intervalIntegral.integral_of_le he.1] using hintervalAbs
  have hsubset : Ioc a e ⊆ Ioc a b := fun t ht => ⟨ht.1, ht.2.trans he.2⟩
  have htimeIoc : Integrable (fun t => |F t|)
      ((volume : Measure ℝ).restrict (Ioc a b)) := by
    rw [← volume_restrict_Ioo_eq_Ioc a b]
    exact htimeAbsInt
  have hrestricted := integral_mono_measure
    (Measure.restrict_mono hsubset le_rfl)
    (Filter.Eventually.of_forall fun t => abs_nonneg (F t)) htimeIoc
  have hwholeEq : (∫ t in Ioc a b, |F t|) = ∫ t in Ioo a b, |F t| := by
    rw [← volume_restrict_Ioo_eq_Ioc a b]
  calc
    |∫ t in a..e, F t| = |∫ t in Ioc a e, F t| := by
      rw [intervalIntegral.integral_of_le he.1]
    _ ≤ ∫ t in Ioc a e, |F t| := hintervalAbs'
    _ ≤ ∫ t in Ioc a b, |F t| := hrestricted
    _ = ∫ t in Ioo a b, |F t| := hwholeEq
    _ ≤ (1 / 2 : ℝ) * ∫ z in Ioo a b ×ˢ
        (Set.univ : Set (Space d × Space d)), |G z| := hglobal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
