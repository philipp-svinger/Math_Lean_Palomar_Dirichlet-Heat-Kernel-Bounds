/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveWeightedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-level weighted coercivity with the original
unsquared tail and physical source. All scalar time densities are integrable. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem nestedPositive_energy_measurable {d : ℕ} (s : ℝ) (I : Set ℝ)
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ))) :
    AEMeasurable (fun t => fractionalEnergy s univ univ (fun x => w (t, x)))
      (volume.restrict I) := by
  let V := hw.mk w
  have hV : Measurable V := hw.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have henergy : Measurable (fun t => fractionalEnergy s univ univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
    exact hm.lintegral_prod_right
  apply henergy.aemeasurable.congr
  filter_upwards [hsections] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht.symm

private theorem nestedPositive_majorant (α E F N T : ℝ) (hα : 0 < α)
    (hE : 0 ≤ E) (h : α * E - N - T ≤ F) :
    ‖E‖ ≤ (|F| + |N| + |T|) / α := by
  rw [Real.norm_eq_abs, abs_of_nonneg hE]
  apply (le_div_iff₀ hα).2
  have hF := le_abs_self F
  have hN := le_abs_self N
  have hT := le_abs_self T
  nlinarith only [h, hF, hN, hT]

private theorem nestedPositive_weighted_scalar (α E F A M B T χ : ℝ)
    (h : α * E - A * M - B * T ≤ F) (hχ : 0 ≤ χ) :
    α * (χ * E) ≤ χ * F + A * (χ * M) + B * (χ * T) := by
  have hm := mul_le_mul_of_nonneg_left h hχ
  nlinarith only [hm]

private theorem nestedPositive_weighted_integrable {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (χ v : ℝ → ℝ) (hχ : Continuous χ)
    (hv : Integrable v (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun t => χ t * v t) volume c e := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hvOn : IntegrableOn v (Ioo a b) volume := hv
  exact IntegrableOn.continuousOn_mul_of_subset hχ.continuousOn (hvOn.mono_set hsub)
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

private theorem nestedPositive_integrate {c e : ℝ} (hce : c ≤ e)
    (α A B boundary derivative source : ℝ) (E F M T : ℝ → ℝ)
    (hE : IntervalIntegrable E volume c e) (hF : IntervalIntegrable F volume c e)
    (hM : IntervalIntegrable M volume c e) (hT : IntervalIntegrable T volume c e)
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      α * E t ≤ F t + A * M t + B * T t)
    (hbalance : boundary + (∫ t in c..e, F t) = derivative + source) :
    boundary + α * (∫ t in c..e, E t) ≤ derivative +
      A * (∫ t in c..e, M t) + B * (∫ t in c..e, T t) + source := by
  have hEI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hE
  have hFI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hF
  have hMI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hM
  have hTI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hT
  have hi := integral_mono_ae (hEI.const_mul α)
    ((hFI.add (hMI.const_mul A)).add (hTI.const_mul B)) hpoint
  have houter := integral_add (hFI.add (hMI.const_mul A)) (hTI.const_mul B)
  have hinner := integral_add hFI (hMI.const_mul A)
  simp only [Pi.add_apply] at houter hinner
  have hi' : α * (∫ t in c..e, E t) ≤ (∫ t in c..e, F t) +
      A * (∫ t in c..e, M t) + B * (∫ t in c..e, T t) := by
    simp only [Pi.add_apply, integral_const_mul] at hi
    rw [houter, hinner, integral_const_mul, integral_const_mul] at hi
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  linarith only [hi', hbalance]

/-- The cutoff energy and its two error densities are integrable with the
same spatial coercivity estimate for forced and homogeneous equations. -/
theorem nestedLevel_cutoff_coercive_densities {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {Cchi : ℝ} (hCchi : 0 ≤ Cchi)
    {x₀ : Space d} {R rho sigma : ℝ} (hR : 0 < R) (hhalf : R / 2 ≤ rho)
    (hrs : rho < sigma) (hsigmaR : sigma ≤ R) {eta : Space d → ℝ}
    (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (hsupport' : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d} (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K) {I : Set ℝ} {u : SpaceTime d → ℝ}
    {k : ℝ} (hk : 0 ≤ k) :
    let N := Metric.ball x₀ sigma
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    MemLp u 2 (volume.restrict (I ×ˢ N)) →
    (∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x))) < ∞ →
    (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ →
    (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s N N (fun x => u (t, x))) →
    MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2 (volume.restrict I) →
    let Cnear : ℝ := (Cchi ^ 2 + 1) * ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
    let cut : SpaceTime d → ℝ := fun z => eta z.2 * v z
    let energy : ℝ → ℝ := fun t => (fractionalEnergy s univ univ (fun x => cut (t, x))).toReal
    let form : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x)) (fun x => eta x ^ 2 * v (t, x))
    let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
    let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal)
    let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    Integrable form (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I, fractionalEnergy s univ univ (fun x => cut (t, x)) < ∞ ∧
      (lambda / 2) * energy t - A * mass t - B * far t ≤ form t) ∧
    Integrable energy (volume.restrict I) ∧ Integrable mass (volume.restrict I) ∧
      Integrable far (volume.restrict I) := by
  intro N hum hL2 hRegional hweighted hlocal hTail2 Cnear v cut energy form mass far A B hform
  have sections := localEnergy_tail_ae s I N N u hum hL2 hRegional hweighted
  have spatial : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => cut (t, x)) < ∞ ∧
      (lambda / 2) * energy t - A * mass t - B * far t ≤ form t := by
    filter_upwards [sections, hlocal] with t ht hlocal
    have hordinary : tail s (R / 2) x₀ u t < ∞ := by
      have hwrapped := tail_lt_top_of_weightedTailNorm_lt_top hd s hs0
        (v := fun x => u (t, x)) ht.2.2.2 x₀ (R / 2) (half_pos hR)
      simpa only [tail] using hwrapped
    have lower := givenCutoff_level_energy_lower_bound hd hs0 hs1 Cchi hCchi
      x₀ R rho sigma hR hhalf hrs hsigmaR eta hsmooth hrange hone hsupport' hlip
      hlambda hLambda hK t u k hk hlocal ht.1.aemeasurable.restrict
      ht.2.2.2 hordinary
    refine ⟨lower.1.2, ?_⟩
    simpa only [energy, form, mass, far, A, B, Cnear, cut, v, N, mul_assoc]
      using lower.2.2.2.2
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hum
  have hvLp : MemLp v 2 (volume.restrict (I ×ˢ N)) := by
    apply MemLp.of_le_mul (c := 1) hL2
      (hvMeas.mono_measure (Measure.restrict_mono
        (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl))
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs k (u z) hk
  have hmassProd : Integrable (fun z : SpaceTime d => v z ^ 2)
      ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod I N]
    simpa only [Real.norm_eq_abs, sq_abs] using hvLp.integrable_sq
  have hmass : Integrable mass (volume.restrict I) := hmassProd.integral_prod_left
  have : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvLpProd : MemLp v 2 ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hvLp
  have htailProd := hTail2.comp_fst (volume.restrict N)
  have hfarProd : Integrable (fun z : SpaceTime d =>
      |v z| * (tail s (R / 2) x₀ u z.1).toReal)
      ((volume.restrict I).prod (volume.restrict N)) := by
    apply (hvLpProd.norm.integrable_mul htailProd).congr
    filter_upwards [] with z
    simp only [Pi.mul_apply, Real.norm_eq_abs]
  have hfarBase : Integrable (fun t =>
      (∫ x in N, |v (t, x)|) * (tail s (R / 2) x₀ u t).toReal)
      (volume.restrict I) := by
    simpa only [integral_mul_const] using hfarProd.integral_prod_left
  have hfar : Integrable far (volume.restrict I) := by
    have hf := hfarBase.const_mul ((R / 2) ^ (-2 * s))
    convert hf using 1
    funext t
    dsimp [far]
    ring
  have hcutMeas : AEStronglyMeasurable cut (volume.restrict (I ×ˢ univ)) :=
    ((hsmooth.continuous.measurable.comp measurable_snd).aestronglyMeasurable).mul hvMeas
  have henergyMeas : AEStronglyMeasurable energy (volume.restrict I) :=
    (nestedPositive_energy_measurable s I cut hcutMeas).ennreal_toReal.aestronglyMeasurable
  have henergy : Integrable energy (volume.restrict I) := by
    have hmajor := ((hform.abs.add (hmass.const_mul A).abs).add
      (hfar.const_mul B).abs).div_const (lambda / 2)
    apply hmajor.mono' henergyMeas
    filter_upwards [spatial] with t ht
    exact nestedPositive_majorant (lambda / 2) (energy t) (form t)
      (A * mass t) (B * far t) (by linarith only [hlambda])
      ENNReal.toReal_nonneg ht.2
  exact ⟨spatial, henergy, hmass, hfar⟩

/-- Integrate the cutoff coercivity on a closed subinterval and insert the
actual endpoint balance. -/
theorem nestedLevel_weighted_coercivity {a b c e α A B boundary derivative source : ℝ}
    {χ energy form mass far : ℝ → ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (hχ : Continuous χ) (hχ0 : ∀ t ∈ Icc c e, 0 ≤ χ t)
    (hE : Integrable energy (volume.restrict (Ioo a b)))
    (hM : Integrable mass (volume.restrict (Ioo a b)))
    (hT : Integrable far (volume.restrict (Ioo a b)))
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioo a b), α * energy t - A * mass t - B * far t ≤ form t)
    (hF : IntervalIntegrable (fun t => χ t * form t) volume c e)
    (hbalance : boundary + (∫ t in c..e, χ t * form t) = derivative + source) :
    IntervalIntegrable (fun t => χ t * energy t) volume c e ∧
    IntervalIntegrable (fun t => χ t * mass t) volume c e ∧
    IntervalIntegrable (fun t => χ t * far t) volume c e ∧
    boundary + α * (∫ t in c..e, χ t * energy t) ≤
      derivative + A * (∫ t in c..e, χ t * mass t) + B * (∫ t in c..e, χ t * far t) + source := by
  have hEI := nestedPositive_weighted_integrable hc he hce χ energy hχ hE
  have hMI := nestedPositive_weighted_integrable hc he hce χ mass hχ hM
  have hTI := nestedPositive_weighted_integrable hc he hce χ far hχ hT
  refine ⟨hEI, hMI, hTI, ?_⟩
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hpoint' : ∀ᵐ t ∂volume.restrict (Ioo c e),
      α * (χ t * energy t) ≤ χ t * form t + A * (χ t * mass t) + B * (χ t * far t) := by
    filter_upwards [hpoint.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact nestedPositive_weighted_scalar α (energy t) (form t) A (mass t) B (far t) (χ t)
      ht (hχ0 t ⟨htm.1.le, htm.2.le⟩)
  exact nestedPositive_integrate hce α A B boundary derivative source
    (fun t => χ t * energy t) (fun t => χ t * form t) (fun t => χ t * mass t) (fun t => χ t * far t)
    hEI hF hMI hTI hpoint' hbalance

/-- Actual public positive-level coercivity, retaining the unsquared original
ordinary tail times level L¹ mass and the actual weighted physical source. -/
theorem publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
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
        ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞ →
            let I := Ioo a b
            let E := Ω ∩ Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
              ContinuousOn h (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (h t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * u (t, x))) ∧
              ∀ k : ℝ, 0 ≤ k →
              ∃ (cE : Lp ℝ 2 (volume.restrict E))
                (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
                (P : ParabolicEnergy d s E I),
                (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
                hlevel = (fun t => h t - cE) ∧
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
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal))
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
                    (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal)))
                    volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (lambda / 2) * (∫ t in c..e, chi t *
                        (fractionalEnergy s univ univ
                          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) ≤
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                        (∫ t in c..e, chi t *
                          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        (∫ t in c..e, chi t *
                          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal))) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))) := by
  have base := publicWeak_nestedCutoff_positiveLevel_weighted_balance_exists
    hd hs0 hs1 hds q r hq hr hgap
  refine base.elim ?_
  intro Cchi hCchi
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hA : 0 < (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith only [hs1]))
        (inv_pos.mpr (by linarith only [hs0])))
  have hCnear : 0 < Cnear := mul_pos (by positivity) hA
  refine ⟨Cchi, hCchi.1, Cnear, hCnear, rfl, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := hCchi.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hN I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let N := Metric.ball x₀ sigma
  let D := Ω ∩ Metric.ball x₀ R
  have hNR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsigmaR
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) ?_) hzero
    intro x hx
    exact ⟨hNR hx.1, fun hxΩ => hx.2 ⟨hxΩ, hNR hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 a b K D N u f hu
    Metric.isOpen_ball.measurableSet hzeroN
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have paths := hpaths a b hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u f hu hzero hTail2 hN
  refine paths.elim ?_
  intro h hdata
  refine ⟨h, hdata.1, hdata.2.1, ?_⟩
  intro k hk
  have levels := hdata.2.2 k hk
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hAC, hbalance⟩
  obtain ⟨spatial, henergy, hmass, hfar⟩ :=
    nestedLevel_cutoff_coercive_densities hd hs0 hs1 hCchi.1.le hR hhalf hrs hsigmaR
      hsmooth hrange hone hsupport' hlip hlambda hLambda hK hk
      hum regional.1 regional.2.1 hweighted regional.2.2 hTail2 hform
  refine ⟨cE, hlevel, P, hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, spatial.mono (fun _ ht => ht.1),
    henergy, hmass, hfar, hAC, hbalance, ?_⟩
  intro c e hc he hce chi hchi hchi0
  have hb := hbalance c e hc he hce chi hchi
  exact nestedLevel_weighted_coercivity hc he hce hchi.continuous hchi0 henergy hmass hfar
    (spatial.mono fun _ ht => ht.2) hb.1 hb.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
