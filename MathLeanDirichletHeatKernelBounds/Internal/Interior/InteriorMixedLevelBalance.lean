/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedPDEBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.Tactic.Ring

/-! Interior original-public weighted mixed balance at arbitrary real levels.
The given cutoff is chosen before the solution and level. At each level the
actual shifted weak solution supplies a continuous trace; no common original
unshifted trace or pointwise initial value of the public representative is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem interiorMixed_pair_shift {d : ℕ} (K : Kernel d) (t k : ℝ)
    (u w : Space d → ℝ) :
    energyIntegrand K t (fun x => u x - k) w = energyIntegrand K t u w := by
  funext z
  dsimp only [energyIntegrand]
  ring

private theorem interiorMixed_form_shift {d : ℕ} (K : Kernel d) (t k : ℝ)
    (u w : Space d → ℝ) :
    energyForm K t (fun x => u x - k) w = energyForm K t u w := by
  unfold energyForm
  apply congrArg (fun q : ℝ => (1 / 2 : ℝ) * q)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  ring

/-- The original public weighted-tail class and finite constant tail supply
both finiteness and real L² time control of the literal shifted tail. -/
private theorem interiorMixed_shift_tail_memLp {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (x0 : Space d) (r0 : ℝ) (hr0 : 0 < r0)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hTail2 : MemLp (fun t => (tail s r0 x0 u t).toReal) 2
      (volume.restrict (Ioo a b))) (k : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ioo a b), tail s r0 x0 (fun z => u z - k) t < ∞) ∧
    MemLp (fun t => (tail s r0 x0 (fun z => u z - k) t).toReal) 2
      (volume.restrict (Ioo a b)) := by
  let I := Ioo a b
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have hweightedMeas : AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
    apply (measurable_weightedTailNorm_time s hU).aemeasurable.restrict.congr
    filter_upwards [hslices] with t ht
    exact (weightedTailNorm_congr_ae s ht).symm
  have hweightedFin : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => u (t, x)) < ∞ := ae_lt_top' hweightedMeas hweighted.ne
  have hconstantWeighted : weightedTailNorm s (fun _ : Space d => -k) < ∞ := by
    calc
      weightedTailNorm s (fun _ : Space d => -k) =
          ENNReal.ofReal |-k| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        simpa only [mul_one] using weightedTailNorm_smul s (-k) (fun _ : Space d => (1 : ℝ))
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedTailNorm_one_lt_top hd hs0)
  have hconstantTail : tail s r0 x0 (fun _ : SpaceTime d => -k) 0 < ∞ := by
    simpa only [tail] using
      tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hconstantWeighted x0 r0 hr0
  have hbounds : ∀ᵐ t ∂volume.restrict I,
      tail s r0 x0 u t < ∞ ∧ tail s r0 x0 (fun z => u z - k) t < ∞ ∧
      tail s r0 x0 (fun z => u z - k) t ≤
        tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 := by
    filter_upwards [hslices, hweightedFin] with t ht hfin
    have hsliceMeas : AEMeasurable (fun x => u (t, x)) volume :=
      ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
    have hOriginal : tail s r0 x0 u t < ∞ := by
      simpa only [tail] using tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hfin x0 r0 hr0
    have hsum : tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 < ∞ :=
      ENNReal.add_lt_top.mpr ⟨hOriginal, hconstantTail⟩
    have htriangle : tail s r0 x0 (fun z => u z - k) t ≤
        tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 := by
      simpa only [sub_eq_add_neg, tail] using
        tail_add_le_ae s r0 x0 (u := u) (v := fun _ => -k) t hsliceMeas aemeasurable_const
    exact ⟨hOriginal, htriangle.trans_lt hsum, htriangle⟩
  have hshiftMeas : AEStronglyMeasurable
      (fun t => (tail s r0 x0 (fun z => u z - k) t).toReal) (volume.restrict I) := by
    have hV : Measurable (fun z : SpaceTime d => U z - k) := hU.sub measurable_const
    apply ((measurable_tail_time s r0 x0 hV).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hslices] with t ht
    have heq : (fun x => u (t, x) - k) =ᵐ[volume] (fun x => U (t, x) - k) := by
      filter_upwards [ht] with x hx
      rw [hx]
    exact congrArg ENNReal.toReal (tail_congr_ae s r0 x0 t heq).symm
  let C : ℝ := (tail s r0 x0 (fun _ : SpaceTime d => -k) 0).toReal
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmajor : MemLp (fun t => (tail s r0 x0 u t).toReal + C) 2 (volume.restrict I) :=
    hTail2.add (memLp_const C)
  refine ⟨hbounds.mono (fun _ ht => ht.2.1), ?_⟩
  apply hmajor.mono' hshiftMeas
  filter_upwards [hbounds] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ht.1, hconstantTail⟩).ne ht.2.2
  rw [ENNReal.toReal_add ht.1.ne hconstantTail.ne] at hreal
  exact hreal

private def interiorMixed_level_response
    {d : ℕ} (s a b R rho sigma k lambda Lambda Cnear : ℝ) (x₀ : Space d)
    (I : Set ℝ) (u f : SpaceTime d → ℝ) (K : Kernel d) (eta : Space d → ℝ)
    (D : Set (Space d)) : Prop :=
  letI : NormedAddCommGroup (HsZero d s D) := inferInstance
  letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict D))
    (P : ParabolicEnergy d s D I),
      MemLp (fun t => (tail s (R / 2) x₀ (fun z => u z - k) t).toReal) 2
        (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I,
        tail s (R / 2) x₀ (fun z => u z - k) t < ∞) ∧
      ContinuousOn hlevel (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => eta x * (u (t, x) - k))) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
      ParabolicEnergy.Represents P
        (fun z => eta z.2 * levelPositivePart k (u z)) ∧
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s D (P.val.1 t) = positivePartL2 (hlevel t)) ∧
      (∀ᵐ t ∂volume.restrict I,
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
        (volume.restrict I) ∧
      Integrable (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
        (volume.restrict (I ×ˢ D)) ∧
      (∀ᵐ t ∂volume.restrict I,
        fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (u (t, x))) < ∞) ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
        (volume.restrict I) ∧
      Integrable (fun t => ∫ x in Metric.ball x₀ sigma,
        levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) ∧
      Integrable (fun t => (∫ x in Metric.ball x₀ sigma,
        |levelPositivePart k (u (t, x))|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k) t).toReal))
        (volume.restrict I) ∧
      (∀ t : ℝ, 0 ≤
        (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
          (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
          (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))) ∧
      Integrable (fun t =>
        (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
          (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
          (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))
        (volume.restrict I) ∧
      AbsolutelyContinuousOnInterval
        (fun t => positivePartPotential (hlevel t)) a b ∧
      (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        IntervalIntegrable (fun t => chi t * energyForm K t
          (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume c e ∧
        IntervalIntegrable
          (fun t => deriv chi t * positivePartPotential (hlevel t)) volume c e ∧
        Integrable (fun z : SpaceTime d =>
          chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        chi e * positivePartPotential (hlevel e) -
            chi c * positivePartPotential (hlevel c) +
            (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
              (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
          (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
            ∫ z in Ioo c e ×ˢ D,
              chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        (∀ t ∈ Icc c e, 0 ≤ chi t) →
        IntervalIntegrable (fun t => chi t *
          (fractionalEnergy s univ univ
            (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
          volume c e ∧
        IntervalIntegrable (fun t => chi t *
          ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
            (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
            (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))))
          volume c e ∧
        IntervalIntegrable (fun t => chi t *
          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2))
          volume c e ∧
        IntervalIntegrable (fun t => chi t *
          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k) t).toReal)))
          volume c e ∧
        chi e * positivePartPotential (hlevel e) -
            chi c * positivePartPotential (hlevel c) +
            (lambda / 2) * (∫ t in c..e, chi t *
              (fractionalEnergy s univ univ
                (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) +
            (∫ t in c..e, chi t *
              ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))) ≤
          (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
            Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
              (∫ t in c..e, chi t *
                (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
            Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              (∫ t in c..e, chi t *
                ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k) t).toReal))) +
            ∫ z in Ioo c e ×ˢ D,
              chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))

/-- Actual interior arbitrary-level weighted mixed balance. The supplied
ordinary tail is that of the original solution; its shifted L² class is
proved internally. For each real level a genuine shifted trace and energy
path are constructed from the public weak equation. The cutoff precedes
all solution and level data, while this trace is explicitly per-level. -/
theorem publicWeak_interiorCutoff_arbitraryLevel_mixed_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u f →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Metric.ball x₀ R) f < ∞ →
            ∀ k : ℝ,
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
              (P : ParabolicEnergy d s E I),
                MemLp (fun t => (tail s (R / 2) x₀ (fun z => u z - k) t).toReal) 2
                  (volume.restrict I) ∧
                (∀ᵐ t ∂volume.restrict I,
                  tail s (R / 2) x₀ (fun z => u z - k) t < ∞) ∧
                ContinuousOn hlevel (Icc a b) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * (u (t, x) - k))) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
                ParabolicEnergy.Represents P
                  (fun z => eta z.2 * levelPositivePart k (u z)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
                Integrable (fun t => energyForm K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
                  (volume.restrict I) ∧
                Integrable (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
                  (volume.restrict (I ×ˢ E)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  fractionalEnergy s univ univ
                    (fun x => eta x * levelPositivePart k (u (t, x))) < ∞) ∧
                Integrable (fun t => (fractionalEnergy s univ univ
                  (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                  (volume.restrict I) ∧
                Integrable (fun t => ∫ x in Metric.ball x₀ sigma,
                  levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) ∧
                Integrable (fun t => (∫ x in Metric.ball x₀ sigma,
                  |levelPositivePart k (u (t, x))|) *
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k) t).toReal))
                  (volume.restrict I) ∧
                (∀ t : ℝ, 0 ≤
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))) ∧
                Integrable (fun t =>
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))
                  (volume.restrict I) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  IntervalIntegrable (fun t => chi t * energyForm K t
                    (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume c e ∧
                  IntervalIntegrable
                    (fun t => deriv chi t * positivePartPotential (hlevel t)) volume c e ∧
                  Integrable (fun z : SpaceTime d =>
                    chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))))
                    (volume.restrict (Ioo c e ×ˢ E)) ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
                        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))) ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  (∀ t ∈ Icc c e, 0 ≤ chi t) →
                  IntervalIntegrable (fun t => chi t *
                    (fractionalEnergy s univ univ
                      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                      (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                      (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k) t).toReal)))
                    volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (lambda / 2) * (∫ t in c..e, chi t *
                        (fractionalEnergy s univ univ
                          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) +
                      (∫ t in c..e, chi t *
                        ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                          (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                          (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))) ≤
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                        (∫ t in c..e, chi t *
                          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        (∫ t in c..e, chi t *
                          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => u z - k)
                              t).toReal))) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))) := by
  have base := publicWeak_nestedCutoff_positiveLevel_mixed_weighted_balance_exists
    hd hs0 hs1 hds q r hq hr hgap
  refine base.elim ?_
  intro Cchi afterChi
  refine afterChi.2.elim ?_
  intro Cnear nearData
  refine ⟨Cchi, afterChi.1, Cnear, nearData.1, nearData.2.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := nearData.2.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u f hu hTail2 hN k I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let v : SpaceTime d → ℝ := fun z => u z - k
  have hvBall : IsWeakSolution s K I (Metric.ball x₀ R) v f :=
    publicWeak_sub_const hd hs0 hs1 hab hu k
  have hv : IsWeakSolution s K I (univ ∩ Metric.ball x₀ R) v f := by
    simpa only [univ_inter] using hvBall
  have hzero : v =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R \ univ))] 0 := by
    simp only [Set.sdiff_univ, Set.prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hShiftTail := interiorMixed_shift_tail_memLp hd hs0 x₀ (R / 2) (half_pos hR) hu hTail2 k
  have hNwhole : mixedLpNorm q r I (univ ∩ Metric.ball x₀ R) f < ∞ := by
    simpa only [univ_inter] using hN
  have paths := hpaths a b hab univ isOpen_univ lambda Lambda K hK hlambda hLambda
    v f hv hzero hShiftTail.2 hNwhole
  -- Select only level zero on the producer's original carrier.
  -- The required conclusion is transported after these choices.
  refine paths.elim ?_
  intro h hdata
  have zeroLevel := hdata.2.2 0 (le_refl 0)
  refine zeroLevel.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  simp only [levelPositivePart, v, sub_zero,
    interiorMixed_pair_shift, interiorMixed_form_shift] at pdata
  rcases pdata with ⟨_, _, hcont, hshift, hpositive, hPrep, hPdomain,
    hpair, hform, hsource, hEfinite, henergy, hmass, hfar, hMixed0, hMixed,
    hAC, hbalance, hcoercive⟩
  let response := interiorMixed_level_response s a b R rho sigma k lambda Lambda Cnear
    x₀ I u f K eta
  have oldResponse : response (univ ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)) :=
    ⟨hlevel, P, hShiftTail.2, hShiftTail.1, hcont, hshift, hpositive, hPrep,
      hPdomain, hpair, hform, hsource, hEfinite, henergy, hmass, hfar,
      hMixed0, hMixed, hAC, hbalance, hcoercive⟩
  have hcarrier : (univ ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)) = E := Set.univ_inter _
  exact Eq.mp (congrArg response hcarrier) oldResponse

end MathLeanDirichletHeatKernelBounds.Internal.Interior
