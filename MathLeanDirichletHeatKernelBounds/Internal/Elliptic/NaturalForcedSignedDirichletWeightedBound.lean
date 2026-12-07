module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelTensor
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperDualL1Form
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffTestingPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffDomainPivotBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.NormNum
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PhysicalWeightedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.Positivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousDeGiorgiStep
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import Mathlib.Tactic.FieldSimp
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousPositiveRhs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AllDimensionDiagonalEnergySquared
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveMassHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ModifiedLevelHeightIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLevelMass
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryPublicTestPair
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryPublicTimeCancellation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.StationarySpacetimeNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryRadiusIteration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Sqrt

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! All-order given-cutoff positive-level testing with an actual L² source.
The source is represented in the genuine dual path before nonlinear testing.
No local bound or source absorption is asserted by this balance. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem gcfpb_zero_form {d : ℕ} (t : ℝ) (v w : Space d → ℝ) :
    energyForm (fun _ _ _ => 0) t v w = 0 := by
  simp only [energyForm, ENNReal.toReal_zero, mul_zero, integral_zero]

private theorem gcfpb_pair_congr {d : ℕ} (K : Kernel d) (t : ℝ)
    (u v w : Space d → ℝ) (hv : v =ᵐ[volume] w) :
    energyIntegrand K t u v =ᵐ[volume] energyIntegrand K t u w := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae hv hv] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

private theorem gcfpb_compact_eval_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Set ℝ) (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * G t v) (volume.restrict I) := by
  have hζ₂ : MemLp ζ 2 (volume.restrict I) :=
    (hζ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp
    (hζ₂.mul ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (Lp.memLp G)))

private theorem gcfpb_inclusion_rep {d : ℕ} (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (E : Set (Space d)) (hE : IsOpen E)
    (v : HsZero d s E) :
    ((energyTriple hd s hs0 hs1 E hE).inclusion v : Space d → ℝ)
      =ᵐ[volume.restrict E] energyTestRep v := by
  change (HsZero.toL2Domain s E v : Space d → ℝ) =ᵐ[volume.restrict E] energyTestRep v
  exact (LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (v : Hs d s))).trans
    (energyTestRep_spec hE.measurableSet v).1.restrict.symm

private theorem gcfpb_interval_split
    {a b c e : ℝ} (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (G E S : ℝ → ℝ)
    (hE : Integrable E (volume.restrict (Ioo a b)))
    (hS : Integrable S (volume.restrict (Ioo a b)))
    (h : G =ᵐ[volume.restrict (Ioo a b)] (fun t => -E t + S t)) :
    (∫ t in c..e, G t) = -(∫ t in c..e, E t) + (∫ t in c..e, S t) := by
  have hsub : Ioo c e ⊆ Ioo a b := fun _ ht =>
    ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 heb⟩
  have hμ : (volume : Measure ℝ).restrict (Ioo c e) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono hsub le_rfl
  have hE' := hE.mono_measure hμ
  have hS' := hS.mono_measure hμ
  simp only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  calc
    (∫ t in Ioo c e, G t) = ∫ t in Ioo c e, -E t + S t :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h)
    _ = -(∫ t in Ioo c e, E t) + (∫ t in Ioo c e, S t) := by
      exact (integral_add hE'.neg hS').trans
        (congrArg (fun z : ℝ => z + ∫ t in Ioo c e, S t)
          (integral_neg (μ := volume.restrict (Ioo c e)) E))

private theorem gcfpb_cutoff_mul_memLp {d : ℕ} {μ : Measure (SpaceTime d)}
    {eta : Space d → ℝ} {f : SpaceTime d → ℝ}
    (hm : Measurable eta) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1) (hf : MemLp f 2 μ) :
    MemLp (fun z => eta z.2 * f z) 2 μ := by
  apply hf.mono ((hm.comp measurable_snd).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with z
  have hn : ‖eta z.2‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange z.2).1] using (hrange z.2).2
  change ‖eta z.2 * f z‖ ≤ ‖f z‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _)

private theorem gcfpb_integral_dual_add {d : ℕ} {s : ℝ} {E : Set (Space d)}
    (I : Set ℝ) (G F : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hc : HasCompactSupport ζ)
    (v : HsZero d s E) :
    (∫ t in I, ζ t * (G + F) t v) =
      (∫ t in I, ζ t * G t v) + ∫ t in I, ζ t * F t v := by
  rw [← integral_add (gcfpb_compact_eval_integrable I G ζ hζ hc v)
    (gcfpb_compact_eval_integrable I F ζ hζ hc v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add G F] with t ht
  exact (congrArg (fun L : HsZero d s E →L[ℝ] ℝ => ζ t * L v) ht).trans (mul_add _ _ _)

private theorem gcfpb_spacetime_integral {d : ℕ} {I : Set ℝ} {c e : ℝ}
    (E : Set (Space d)) (f : SpaceTime d → ℝ) (hce : c ≤ e) (hsub : Ioo c e ⊆ I)
    (hf : Integrable f (volume.restrict (I ×ˢ E))) :
    (∫ t in c..e, ∫ x in E, f (t, x)) = ∫ z in Ioo c e ×ˢ E, f z := by
  have h := hf.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hsub))
  rw [spacetime_restrict_eq_prod] at h
  rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo, spacetime_restrict_eq_prod]
  exact (integral_prod f h).symm

private theorem gcfpb_raw_scalar {g e f : ℝ} (h : g = -e + f) : f - g = e := by
  linarith only [h]

private theorem gcfpb_balance_scalar {p g e f : ℝ}
    (hp : p = g) (hg : g = -e + f) : p + e = f := by
  linarith only [hp, hg]

/-- The actual original-kernel positive-level balance for one supplied cutoff,
its multiplier and continuous unshifted trace. All nonlinear response data,
physical pair integrability, source products and endpoint identities are derived internally. -/
theorem publicWeak_givenCutoff_forced_positiveLevel_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R r₀ r₁ sigma : ℝ) (hR : 0 < R)
    (hhalf : R / 2 ≤ sigma) (hsigmaR : sigma ≤ R)
    (hr₀ : 0 < r₀) (hr₀r₁ : r₀ < r₁) (hr₁sigma : r₁ < sigma)
    (eta : Space d → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hηsupport : tsupport eta ⊆ Metric.ball x₀ r₀)
    (L : ℝ≥0) (hηlip : LipschitzWith L eta)
    {lambda Lambda : ℝ} (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ R)))) :
    let E := Ω ∩ Metric.ball x₀ r₁
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
      (_hM : ∀ v : HsZero d s E,
        (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
      (h : ℝ → Lp ℝ 2 (volume.restrict E)) (_hcont : ContinuousOn h (Icc a b))
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)))
      (k : ℝ) (_hk : 0 ≤ k),
      ∃ (cE : Lp ℝ 2 (volume.restrict E)) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P : ParabolicEnergy d s E (Ioo a b)),
        (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
        hlevel = (fun t => h t - cE) ∧ ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
        ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
          (volume.restrict (Ioo a b)) ∧
        Integrable (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
          (volume.restrict (Ioo a b ×ˢ E)) ∧
        ∀ c e : ℝ, a ≤ c → c ≤ e → e ≤ b →
          positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
            (∫ t in c..e, energyForm K t (fun x => u (t, x))
              (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
            ∫ z in Ioo c e ×ˢ E, f z * (eta z.2 ^ 2 * levelPositivePart k (u z)) := by
  intro E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  intro M_E hM h hcont htrace k hk
  let I := Ioo a b
  let D := Ω ∩ Metric.ball x₀ R
  let N := Metric.ball x₀ sigma
  let w : SpaceTime d → ℝ := fun z => eta z.2 * (u z - k)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ D := fun x hx =>
    ⟨hx.1, Metric.ball_subset_ball (hr₁sigma.le.trans hsigmaR) hx.2⟩
  have hNR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsigmaR
  have hzND : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (prod_mono_right ?_) hzero
    intro x hx
    exact ⟨hNR hx.1, fun hxΩ => hx.2 ⟨hxΩ, hNR hx.1⟩⟩
  have hregional := publicWeak_localZero_regionalData hd hs0 a b K D N u f hu
    Metric.isOpen_ball.measurableSet hzND
  have hzN : u =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I)
        (show N \ Ω ⊆ Metric.ball x₀ R \ Ω from fun x hx => ⟨hNR hx.1, hx.2⟩)) hzero
  obtain ⟨_, pdata⟩ := nestedCutoff_level_physicalData hd hs0 hs1 a b Ω hΩ.measurableSet
    x₀ r₀ r₁ sigma hr₀ hr₀r₁ hr₁sigma eta hη hηrange hηsupport L hηlip
    u hu.2.2.2.1 hregional.1 hregional.2.1 hzN k hk
  have hwMeas := pdata.2.1
  have hwL2 := pdata.2.2.1.mono_measure
    (Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl)
  have hwEnergy : (∫⁻ t in I, fractionalEnergy s E univ (fun x => w (t, x))) < ∞ :=
    (lintegral_mono fun t => fractionalEnergy_mono s (fun x => w (t, x))
      (subset_univ E) Subset.rfl).trans_lt pdata.2.2.2.1
  have hwTail := pdata.2.2.2.2.1
  have hwExterior := pdata.2.2.2.2.2.1
  have hpositivePoint := pdata.2.2.2.2.2.2
  obtain ⟨cE, hlevel, g, tdata⟩ := publicWeak_givenCutoff_level_tensor hd hs0 hs1 a b hab Ω hΩ
    x₀ R sigma r₁ hR hhalf (hr₀.le.trans hr₀r₁.le) hr₁sigma hsigmaR K hK hlambda hLambda
    u f hu hzero hTail2 eta hη.continuous.measurable hηrange M_E hM h hcont htrace k
  let fcut : SpaceTime d → ℝ := fun z => eta z.2 * f z
  have hfE : MemLp f 2 (volume.restrict (I ×ˢ E)) :=
    hf.mono_measure (Measure.restrict_mono (prod_mono_right hED) le_rfl)
  have hfc₂ := gcfpb_cutoff_mul_memLp hη.continuous.measurable hηrange hfE
  obtain ⟨GF, hGF⟩ := spacetimeL2_pivotForcing
    (energyTriple hd s hs0 hs1 E hE) hE.measurableSet hfc₂
  have hGFtest : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      GF t v = ∫ x in E, fcut (t, x) * energyTestRep v x := by
    filter_upwards [hGF] with t ht v
    exact (ht v).trans (integral_congr_ae
      ((gcfpb_inclusion_rep hd s hs0 hs1 E hE v).mono fun x hx =>
        congrArg (fun z : ℝ => fcut (t, x) * z) hx))
  let gtotal : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := g + GF
  have hAdd : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      gtotal t v = g t v + GF t v := by
    filter_upwards [Lp.coeFn_add g GF] with t ht v
    exact congrArg (fun F : HsZero d s E →L[ℝ] ℝ => F v) ht
  let kfar : ℝ → Lp ℝ 2 (volume.restrict E) := fun _ => 0
  have hweak : ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ I → ∀ v : HsZero d s E,
      -(∫ t in I, deriv ζ t * (energyTriple hd s hs0 hs1 E hE).pivot (hlevel t) v) +
        (∫ t in I, ζ t * energyForm (fun _ _ _ => 0) t (fun x => w (t, x)) (energyTestRep v)) =
      (∫ t in I, ζ t * gtotal t v) +
        (∫ t in I, ζ t * inner ℝ (kfar t) (HsZero.toL2Domain s E v)) := by
    intro ζ hζ hc hζI v
    have hsum := gcfpb_integral_dual_add I g GF ζ hζ hc v
    have hsrc : (∫ t in I, ζ t * GF t v) =
        ∫ t in I, ζ t * ∫ x in E, fcut (t, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [hGFtest] with t ht
      exact congrArg (fun z : ℝ => ζ t * z) (ht v)
    simp only [gcfpb_zero_form, kfar, inner_zero_left, mul_zero,
      integral_zero, add_zero]
    have hright := hsum.trans
      (congrArg (fun z : ℝ => (∫ t in I, ζ t * g t v) + z) hsrc)
    exact (tdata.2.2.2.2.2.2 ζ hζ hc hζI v).trans hright.symm
  obtain ⟨P, chain⟩ := orderedTimeMollify_positivePart_dualL1_upper_form_balance_all_endpoints
    hd s a b hs0 hs1 hab E hE w hwMeas hwL2 hwEnergy hwTail hwExterior
    hlevel tdata.2.2.1 tdata.2.2.2.1
    (K := fun _ _ _ => 0) (Lambda := 0) le_rfl measurable_const (fun _ _ _ _ => bot_le)
    gtotal kfar (integrable_zero _ _ _) hweak
  have hPrep := chain.1
  have hPRep : ParabolicEnergy.Represents P
      (fun z => eta z.2 * levelPositivePart k (u z)) := by
    refine ⟨hPrep.1.congr (Eventually.of_forall hpositivePoint), ?_⟩
    filter_upwards [hPrep.2] with t ht
    exact ht.trans (Eventually.of_forall fun x => hpositivePoint (t, x))
  have hPtest : ∀ᵐ t ∂volume.restrict I, energyTestRep (P.val.1 t) =ᵐ[volume]
      (fun x => eta x * levelPositivePart k (u (t, x))) := by
    filter_upwards [hPRep.2] with t ht
    exact (energyTestRep_spec hE.measurableSet (P.val.1 t)).1.trans ht
  let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))
  have hpath : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
      g t (P.val.1 t) = -rawForm t := by
    filter_upwards [hPtest, tdata.2.2.2.2.2.1] with t ht hgt
    have htest : (fun x => eta x * energyTestRep (P.val.1 t) x) =ᵐ[volume]
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) := by
      filter_upwards [ht] with x hx
      exact (congrArg (fun y : ℝ => eta x * y) hx).trans (by ring)
    refine ⟨((hgt (P.val.1 t)).1).congr
      (gcfpb_pair_congr K t _ _ _ htest), ?_⟩
    exact ((hgt (P.val.1 t)).2).trans
      (congrArg Neg.neg (energyForm_congr_ae K t EventuallyEq.rfl htest))
  let source : SpaceTime d → ℝ := fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z))
  have hsourcePoint (z : SpaceTime d) : fcut z * positivePart (w z) = source z := by
    rw [hpositivePoint z]
    dsimp only [fcut, source]
    ring
  have hpos₂ : MemLp (fun z => positivePart (w z)) 2 (volume.restrict (I ×ˢ E)) :=
    positivePart_lipschitz.comp_memLp (by simp only [positivePart, max_self]) hwL2
  have hsourceInt : Integrable source (volume.restrict (I ×ˢ E)) :=
    (memLp_one_iff_integrable.mp (hfc₂.mul hpos₂)).congr (Eventually.of_forall hsourcePoint)
  have hsourceProd := spacetime_restrict_eq_prod I E ▸ hsourceInt
  let sourceSpatial : ℝ → ℝ := fun t => ∫ x in E, source (t, x)
  have hsourceTime := hsourceProd.integral_prod_left
  have htotal : ∀ᵐ t ∂volume.restrict I,
      gtotal t (P.val.1 t) = -rawForm t + sourceSpatial t := by
    filter_upwards [hAdd, hGFtest, hpath, hPtest] with t ht hft hpt hpr
    have hsourceAt : (∫ x in E, fcut (t, x) * energyTestRep (P.val.1 t) x) =
        sourceSpatial t := by
      apply integral_congr_ae
      filter_upwards [hpr.restrict] with x hx
      rw [hx]
      dsimp only [fcut, source]
      ring
    calc
      gtotal t (P.val.1 t) = g t (P.val.1 t) + GF t (P.val.1 t) := ht (P.val.1 t)
      _ = -rawForm t + sourceSpatial t :=
        congrArg₂ (fun a b : ℝ => a + b) hpt.2 ((hft (P.val.1 t)).trans hsourceAt)
  have hrawInt : Integrable rawForm (volume.restrict I) :=
    (hsourceTime.sub chain.2.2.1).congr
      (htotal.mono fun _ ht => gcfpb_raw_scalar ht)
  refine ⟨cE, hlevel, P, tdata.1, tdata.2.1, tdata.2.2.1,
    tdata.2.2.2.1, tdata.2.2.2.2.1, hPRep, chain.2.1,
    hpath.mono (fun _ ht => ht.1), hrawInt, hsourceInt, ?_⟩
  intro c e hac hce heb
  have hb := chain.2.2.2.2.2 c e hac hce heb
  simp only [gcfpb_zero_form, kfar, inner_zero_left,
    intervalIntegral.integral_zero, add_zero] at hb
  have hsplit := gcfpb_interval_split hac hce heb
    (fun t => gtotal t (P.val.1 t)) rawForm sourceSpatial hrawInt hsourceTime htotal
  exact (gcfpb_balance_scalar hb hsplit).trans
    (gcfpb_spacetime_integral E source hce (Ioo_subset_Ioo hac heb) hsourceInt)

end MathLeanDirichletHeatKernelBounds.Internal.Interior



/-! An actual all-order continuous nested-cutoff trace with a parent-cylinder L²
source. The cutoff precedes the time interval, domain, kernel and solution data. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal NNReal InnerProductSpace

private instance fnct_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance fnct_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance fnct_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance fnct_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

-- Transport equality of L² vectors before taking their representatives. This
-- keeps the restricted norm and the inherited energy-space instances opaque.
private theorem fnct_inclusion_rep {d : ℕ} {s : ℝ}
    {E : Set (Space d)}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v : HsZero d s E) (u : Space d → ℝ)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] u := by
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

private theorem fnct_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v w : HsZero d s E) (u : Space d → ℝ)
    (hw : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    T.pivot (T.inclusion w) v = ∫ x in E, u x * energyTestRep v x := by
  have hv := fnct_inclusion_rep T hT v (energyTestRep v)
    (energyTestRep_spec hE v).1.symm
  have hw' := fnct_inclusion_rep T hT w u hw
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw', hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private theorem fnct_multiplier_rep {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (eta : Space d → ℝ) (M : HsZero d s E →L[ℝ] HsZero d s E)
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (v : HsZero d s E) :
    energyTestRep (M v) =ᵐ[volume] (fun x => eta x * energyTestRep v x) := by
  exact (energyTestRep_spec hE (M v)).1.trans
    ((hM v).trans ((energyTestRep_spec hE v).1.symm.mono
      fun x hx => congrArg (fun z : ℝ => eta x * z) hx))

private theorem fnct_integral_mul_neg (μ : Measure ℝ)
    (ζ g f : ℝ → ℝ) (h : g =ᵐ[μ] (fun t => -f t)) :
    (∫ t, ζ t * g t ∂μ) = -(∫ t, ζ t * f t ∂μ) := by
  calc
    _ = ∫ t, -(ζ t * f t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with t ht
      rw [ht, mul_neg]
    _ = _ := integral_neg _

private theorem fnct_compact_eval_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Set ℝ) (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * G t v) (volume.restrict I) := by
  have hζ₂ : MemLp ζ 2 (volume.restrict I) :=
    (hζ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp
    (hζ₂.mul ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (Lp.memLp G)))

private theorem fnct_tensor_algebra {p t e g f z : ℝ}
    (hp : p = t) (hg : g = -e) (hz : z = g + f) (heq : -t + e = f) :
    -p = z := by
  linarith only [hp, hg, hz, heq]

/-- Forced nested-cutoff continuous unshifted trace. The original signed solution
supplies the energy path, source dual and pivot bound; none is a hypothesis. -/
theorem publicWeak_forced_nestedBallCutoff_trace_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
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
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            MemLp f 2 (volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ R))) →
            let I := Ioo a b
            let E := Ω ∩ Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
              (W : Lp (HsZero d s E) 2 (volume.restrict I))
              (h : ℝ → Lp ℝ 2 (volume.restrict E)),
              (∀ v : HsZero d s E,
                (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
              (∀ᵐ t ∂volume.restrict I,
                (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * u (t, x))) ∧
              ContinuousOn h (Icc a b) ∧
              (h =ᵐ[volume.restrict I] (fun t => HsZero.toL2Domain s E (W t))) ∧
              (∀ᵐ t ∂volume.restrict I,
                (h t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * u (t, x))) := by
  obtain ⟨C, hC, _, _, hfactory⟩ := publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  refine ⟨(4 / 3 : ℝ) * C, mul_pos (by norm_num) hC, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsR theta
  have hrho : 0 ≤ rho := le_trans (half_pos hR).le hhalf
  have hrtheta : rho < theta := by dsimp [theta]; linarith only [hrs]
  have hthetas : theta < sigma := by dsimp [theta]; linarith only [hrs]
  have hthetaR : theta ≤ R := hthetas.le.trans hsR
  have hcut := hfactory x₀ rho theta R hrho hrtheta hthetaR hR
  let eta : Space d → ℝ := Classical.choose hcut
  have heta := Classical.choose_spec hcut
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta := heta.1
  have hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1 := heta.2.1
  have hsupport : tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) := heta.2.2.2.2.1
  have hsupport' : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) := by
    intro x hx
    have hx' : dist x x₀ < (rho + theta) / 2 := hsupport hx
    change dist x x₀ < (rho + sigma) / 2
    linarith only [hx', hthetas]
  have hgapEq : C / (theta - rho) = ((4 / 3 : ℝ) * C) / (sigma - rho) := by
    apply (div_eq_div_iff (sub_pos.mpr hrtheta).ne' (sub_pos.mpr hrs).ne').2
    dsimp [theta]
    ring
  have hlip : LipschitzWith
      (Real.toNNReal (((4 / 3 : ℝ) * C) / (sigma - rho))) eta := by
    rw [← hgapEq]
    exact heta.2.2.2.2.2.1
  let M : Hs d s →L[ℝ] Hs d s := Classical.choose heta.2.2.2.2.2.2
  have hM := Classical.choose_spec heta.2.2.2.2.2.2
  refine ⟨eta, hsmooth, hrange, heta.2.2.1, heta.2.2.2.1,
    hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hf
  let I := Ioo a b
  let E := Ω ∩ Metric.ball x₀ theta
  let D := Ω ∩ Metric.ball x₀ R
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have multiplierData := hM.2.2 a b hab Ω hΩ K u f hu hzero
  let M_E : HsZero d s E →L[ℝ] HsZero d s E := Classical.choose multiplierData
  have hME := Classical.choose_spec multiplierData
  let W : Lp (HsZero d s E) 2 (volume.restrict I) := Classical.choose hME.2.2.2.2
  have hWspec := Classical.choose_spec hME.2.2.2.2
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * u (t, x)) := hWspec.1
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ D := fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hthetaR⟩
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  clear_value T
  have rawDualData := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R sigma theta hR (hhalf.trans hrs.le)
    (hrho.trans hrtheta.le) hthetas hsR E hE (Subset.refl E)
    K u f hu hzero hTail2 K hK hlambda hLambda
  let G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose rawDualData
  have hG := Classical.choose_spec rawDualData
  let Pull : (HsZero d s E →L[ℝ] ℝ) →L[ℝ] (HsZero d s E →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ M_E
  let GP : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := Pull.compLp G
  let g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := -GP
  have hg : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E, g t v = -G t (M_E v) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := HsZero d s E →L[ℝ] ℝ) (F := HsZero d s E →L[ℝ] ℝ) Pull G,
      Lp.coeFn_neg GP] with t hp hn v
    have hgp : GP t v = G t (M_E v) :=
      congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v) hp
    exact (congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v) hn).trans
      (congrArg Neg.neg hgp)
  let fcut : SpaceTime d → ℝ := fun z => eta z.2 * f z
  have hfE : MemLp f 2 (volume.restrict (I ×ˢ E)) :=
    hf.mono_measure (Measure.restrict_mono (prod_mono_right hED) le_rfl)
  have hfc₂ := Interior.gcfpb_cutoff_mul_memLp hsmooth.continuous.measurable hrange hfE
  obtain ⟨GF, hGF⟩ := spacetimeL2_pivotForcing T hE.measurableSet hfc₂
  let gtotal : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := g + GF
  have hGFtest : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      GF t v = ∫ x in E, fcut (t, x) * energyTestRep v x := by
    filter_upwards [hGF] with t ht v
    have hrep := fnct_inclusion_rep T hT v (energyTestRep v)
      (energyTestRep_spec hE.measurableSet v).1.symm
    exact (ht v).trans (integral_congr_ae (hrep.mono fun x hx =>
      congrArg (fun z : ℝ => fcut (t, x) * z) hx))
  let kzero : ℝ → Lp ℝ 2 (volume.restrict E) := fun _ => 0
  have hDerivative : HasMixedEnergyTimeDerivative T a b W gtotal kzero := by
    intro ζ hζ hc hζI v
    have heq := publicWeak_spatialMultiplier_tensor_identity hu hE.measurableSet
      hED eta M_E hME.1 v ζ hζ hc hζI
    have htime : (∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) =
        ∫ t in I, deriv ζ t * ∫ x in E, (eta x * u (t, x)) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [hWrep] with t ht
      exact congrArg (fun z : ℝ => deriv ζ t * z)
        (fnct_pivot_pair hE.measurableSet T hT v (W t) _ ht)
    have hform : (fun t => g t v) =ᵐ[volume.restrict I]
        (fun t => -energyForm K t (fun x => u (t, x))
          (fun x => eta x * energyTestRep v x)) := by
      filter_upwards [hg, hG] with t hgt hGt
      exact (hgt v).trans (congrArg Neg.neg
        (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl
          (fnct_multiplier_rep hE.measurableSet eta M_E hME.1 v))))
    have hnegative := fnct_integral_mul_neg (volume.restrict I) ζ
      (fun t => g t v)
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) hform
    have hcombined : (∫ t in I, ζ t * (gtotal t + T.pivot (kzero t)) v) =
        (∫ t in I, ζ t * g t v) + (∫ t in I, ζ t * GF t v) := by
      have hz : T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v = 0 :=
        congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v) T.pivotCLM.map_zero
      simp only [kzero, add_apply, hz, add_zero]
      exact Interior.gcfpb_integral_dual_add I g GF ζ hζ hc v
    have hsource : (∫ t in I, ζ t * GF t v) =
        ∫ t in I, ζ t * ∫ x in E, (eta x * f (t, x)) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [hGFtest] with t ht
      exact congrArg (fun z : ℝ => ζ t * z) (ht v)
    have htotalSource := hcombined.trans
      (congrArg (fun z : ℝ => (∫ t in I, ζ t * g t v) + z) hsource)
    exact fnct_tensor_algebra htime hnegative htotalSource heq
  have humD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have humE := humD.mono_measure (Measure.restrict_mono (prod_mono_right hED) le_rfl)
  have hrestrict := mixedLpNorm_spatial_mul_restrict_le ∞ 2 I hE.measurableSet hED
    (fun _ => (1 : ℝ)) measurable_const (fun _ _ => by norm_num) u humD
  have hNinner : mixedLpNorm ∞ 2 I E u < ∞ := by
    have hNparent : mixedLpNorm ∞ 2 I D u < ∞ := hu.2.2.2.2.2.1
    simpa only [one_mul] using hrestrict.2.trans_lt hNparent
  have hetaBound : ∀ x, ‖eta x‖ ≤ 1 := fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2
  have hPivot := cutoffDomainPivotBound_actualAE T hT W u humE eta
    hsmooth.continuous.measurable hetaBound hWrep hNinner
  have traceExists := energy_timeTrace_l1H T a b hab W gtotal kzero
    (integrable_zero _ _ _) hDerivative (mixedLpNorm ∞ 2 I E u).toReal hPivot
  refine traceExists.elim ?_
  intro h afterH
  refine afterH.elim ?_
  intro F traceSpec
  have hcompat : h =ᵐ[volume.restrict I] (fun t => HsZero.toL2Domain s E (W t)) := by
    refine traceSpec.2.1.trans (Eventually.of_forall fun t => ?_)
    exact (congrArg (fun L : HsZero d s E →L[ℝ] Lp ℝ 2 (volume.restrict E) => L (W t)) hT).trans
      (HsZero.toL2DomainCLM_apply s E (W t))
  have hspace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)) := by
    filter_upwards [traceSpec.2.1, hWrep] with t ht hw
    have hh : (h t : Space d → ℝ) =ᵐ[volume.restrict E] (T.inclusion (W t) : Space d → ℝ) :=
      Eventually.of_forall fun x => congrArg (fun z : Lp ℝ 2 (volume.restrict E) => z x) ht
    exact hh.trans (fnct_inclusion_rep T hT (W t) _ hw)
  exact ⟨M_E, W, h, hME.1, hWrep, traceSpec.1, hcompat, hspace⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! The actual forced weak solution supplies one nested cutoff and continuous
unshifted trace for every nonnegative level. The weighted identity retains
both the original kernel action and its actual physical forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- One actual nested cutoff and continuous unshifted trace give forced
positive-level weighted balances at every level, for all positive dimensions
and every order between zero and one. -/
theorem publicWeak_nestedCutoff_forced_positiveLevel_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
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
            MemLp f 2 (volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ R))) →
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
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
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
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))) := by
  have base := publicWeak_forced_nestedBallCutoff_trace_exists
    hd hs0 hs1
  refine base.elim ?_
  intro Cchi hCchi
  refine ⟨Cchi, hCchi.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hrtheta : rho < theta := by dsimp [theta]; linarith only [hrs]
  have hthetas : theta < sigma := by dsimp [theta]; linarith only [hrs]
  have hr₀ : 0 < (rho + theta) / 2 := by linarith only [hrho, hrtheta]
  have hr₀theta : (rho + theta) / 2 < theta := by linarith only [hrtheta]
  have hhalfSigma : R / 2 ≤ sigma := hhalf.trans hrs.le
  have geometry := hCchi.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  have hsmooth := heta.1
  have hrange := heta.2.1
  have hone := heta.2.2.1
  have hcompact := heta.2.2.2.1
  have hsupport := heta.2.2.2.2.1
  have hsupport' := heta.2.2.2.2.2.1
  have hlip := heta.2.2.2.2.2.2.1
  have actualPaths := heta.2.2.2.2.2.2.2
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hf I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have paths := actualPaths a b hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u f hu hzero hTail2 hf
  refine paths.elim ?_
  intro M_E afterM
  refine afterM.elim ?_
  intro W afterW
  refine afterW.elim ?_
  intro h data
  have hME := data.1
  have hcont := data.2.2.1
  have htrace := data.2.2.2.2
  refine ⟨h, hcont, htrace, ?_⟩
  intro k hk
  have levels := publicWeak_givenCutoff_forced_positiveLevel_balance_all_endpoints
    hd hs0 hs1 a b hab Ω hΩ x₀ R
    ((rho + theta) / 2) theta sigma hR hhalfSigma hsigmaR
    hr₀ hr₀theta hthetas eta hsmooth hrange hsupport
    (Real.toNNReal (Cchi / (sigma - rho))) hlip
    K hK hlambda hLambda u f hu hzero hTail2 hf M_E hME h hcont htrace k hk
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterLevel
  refine afterLevel.elim ?_
  intro P pdata
  rcases pdata with ⟨hcE, hlevelEq, hlevelCont, hshift, hpositive,
    hPrep, hPdomain, hpair, hform, hsource, hbalance⟩
  have weighted := physicalEnergyBalance_weighted_identity hab.le E
    (hΩ.inter Metric.isOpen_ball).measurableSet
    (fun t => positivePartPotential (hlevel t))
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
    (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
    hform hsource hbalance
  exact ⟨cE, hlevel, P, hcE, hlevelEq, hlevelCont, hshift, hpositive,
    hPrep, hPdomain, hpair, hform, hsource, weighted.1, weighted.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Positive-level weighted coercivity with the original
unsquared tail and physical source. All scalar time densities are integrable. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- Actual public positive-level coercivity, retaining the unsquared original
ordinary tail times level L¹ mass and the actual weighted physical source. -/
theorem publicWeak_nestedCutoff_forced_positiveLevel_coercive_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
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
            MemLp f 2 (volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ R))) →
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
  have base := publicWeak_nestedCutoff_forced_positiveLevel_weighted_balance_exists
    hd hs0 hs1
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
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hf I E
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
    u f hu hzero hTail2 hf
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

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! All-order actual forced unit positive-level energy with unestimated
physical mass, original unsquared tail and signed physical source.
Source-L2 data replace the dimension-restricted mixed-source embedding.
No source absorption or iteration is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unitForcedRaw_potential {d : ℕ} {D : Set (Space d)}
    (h : Lp ℝ 2 (volume.restrict D)) :
    ‖positivePartL2 h‖ ^ 2 / 2 = positivePartPotential h := by
  rw [positivePartPotential]
  ring

private theorem unitForcedRaw_weighted_potential {d : ℕ} {D : Set (Space d)}
    (c : ℝ) (h : Lp ℝ 2 (volume.restrict D)) :
    c * ‖positivePartL2 h‖ ^ 2 / 2 = c * positivePartPotential h := by
  rw [mul_div_assoc, unitForcedRaw_potential]

private theorem unitForcedRaw_source_integral {d : ℕ} {a e : ℝ}
    (hae : a ≤ e) (D : Set (Space d)) (g : SpaceTime d → ℝ) (chi : ℝ → ℝ)
    (hg : Integrable (fun z => chi z.1 * g z)
      (volume.restrict (Ioo a e ×ˢ D))) :
    (∫ z in Ioo a e ×ˢ D, chi z.1 * g z) =
      ∫ t in a..e, chi t * (∫ x in D, g (t, x)) := by
  have hgprod : Integrable (fun z : SpaceTime d => chi z.1 * g z)
      ((volume.restrict (Ioo a e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hg
  rw [intervalIntegral.integral_of_le hae, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo a e, ∫ x in D, chi t * g (t, x) := by
      rw [spacetime_restrict_eq_prod]
      exact integral_prod _ hgprod
    _ = ∫ t in Ioo a e, chi t * (∫ x in D, g (t, x)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact integral_const_mul (chi t) (fun x => g (t, x))

private theorem unitForcedRaw_scalar (lambda D X Y : ℝ) (hlambda : 0 < lambda)
    (hX : X ≤ D) (hY : (lambda / 2) * Y ≤ D) :
    2 * X + Y ≤ (2 + 2 / lambda) * D := by
  have hhalf : 0 < lambda / 2 := by positivity
  have hy : Y ≤ D / (lambda / 2) :=
    (le_div_iff₀ hhalf).2 (by linarith only [hY])
  have hquot : D / (lambda / 2) = (2 / lambda) * D := by
    field_simp [hlambda.ne']
  rw [hquot] at hy
  calc
    2 * X + Y ≤ 2 * D + (2 / lambda) * D :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num)) hy
    _ = (2 + 2 / lambda) * D := by ring

/-- Actual unit-cylinder positive-level testing, with the physical RHS left
unestimated. The cutoffs precede all PDE data and the level. The represented
paths, finite energy class, and bound are produced from the original PDE. -/
theorem publicWeak_unit_forced_positiveLevel_raw_energy_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cnear : ℝ, 0 < Cnear ∧
      Cnear = (Cchi ^ 2 + 1) *
        ((d : ℝ) * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (lambda Lambda : ℝ) (K : Kernel d),
        IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      MemLp f 2 (volume.restrict
        (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) →
      ∀ k : ℝ, 0 < k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc a 0) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        ParabolicEnergy.Represents W
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
        let D :=
          (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) +
          Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              (∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2)) +
          Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              ((∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
                ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal))) +
          ∫ t in a..0, |zeta t ^ 2 *
            (∫ x in E, f (t, x) * (eta x ^ 2 * levelPositivePart k (u (t, x))))|
        0 ≤ D ∧
          (mixedLpNorm ∞ 2 I univ
            (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
            (∫⁻ t in I, fractionalEnergy s univ univ
              (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
            ENNReal.ofReal ((2 + 2 / lambda) * D) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hspatial⟩ :=
    publicWeak_nestedCutoff_forced_positiveLevel_coercive_weighted_balance_exists hd hs0 hs1
  obtain ⟨Ctime, hCtime, htime⟩ := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, Ctime, hCtime, ?_⟩
  intro rho sigma hhalf hrs hsigma
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, _, hsupport', hlip, hpaths⟩ :=
    hspatial (0 : Space d) 1 rho sigma (by norm_num) hhalf hrs hsigma
  obtain ⟨zeta, hzeta, hzrange, hzzero, hzone, hzderiv⟩ :=
    htime 1 (by norm_num) rho sigma hhalf hrs hsigma 0
  have hzderiv' : ∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2 := by
    intro t
    simpa only [Real.one_rpow, mul_one] using hzderiv t
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport', hlip,
    hzeta, hzrange, ?_, ?_, hzderiv', ?_⟩
  · intro t ht
    exact hzzero t (by simpa only [zero_sub] using ht)
  · intro t ht
    exact hzone t (by simpa only [zero_sub] using ht)
  intro Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hf k hk htailheight a I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by dsimp [a]; linarith only [hsigmapow]
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have huI := IsWeakSolution.restrict_time s K (Ioo (-1) 0) I
    (Ω ∩ Metric.ball (0 : Space d) 1) u f hu isOpen_Ioo hI
  have hzeroI : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI Subset.rfl) hzero
  have hfN : MemLp f 2 (volume.restrict
      (I ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) :=
    hf.mono_measure (Measure.restrict_mono (Set.prod_mono hI Subset.rfl) le_rfl)
  have htail1 := ordinaryTail_height_memLp s (1 / 2) (0 : Space d) (-1) 0 u
    hu.2.2.2.1 k hk.le htailheight 2
  have htailI := htail1.mono_measure (Measure.restrict_mono hI le_rfl)
  obtain ⟨_, _, _, hdata⟩ := hpaths a 0 hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u f huI hzeroI htailI hfN
  obtain ⟨_, hlevel, P, pdata⟩ := hdata k hk.le
  rcases pdata with ⟨_hcE, _hlevelEq, hcont, hshift, _hpositive, hPrep, hPdomain,
    _hpair, _hform, hsource, henergyFinite, henergyInt, hmassInt, hfarInt,
    _hAC, hweighted, hcoercive⟩
  let v : SpaceTime d → ℝ := fun z => eta z.2 * levelPositivePart k (u z)
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => v (t, x))).toReal
  let mass : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2
  let far : ℝ → ℝ := fun t =>
    (∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
      ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal)
  let source : SpaceTime d → ℝ :=
    fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z))
  let F : ℝ → ℝ := fun t => ∫ x in E, source (t, x)
  let Ac : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let hplus := fun t => positivePartL2 (hlevel t)
  let X := traceWeightedSup a 0 zeta hplus
  let Y : ℝ := ∫ t in a..0, chi t * energy t
  let D : ℝ := (∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)) +
    Ac * (∫ t in a..0, chi t * mass t) + Bc * (∫ t in a..0, chi t * far t) +
    ∫ t in a..0, |chi t * F t|
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hAc : 0 ≤ Ac := mul_nonneg (mul_nonneg hCnear.le hLambda0)
    (Real.rpow_nonneg (sub_pos.mpr hrs).le _)
  have hBc : 0 ≤ Bc := mul_nonneg hLambda0 (Real.rpow_nonneg (by positivity) _)
  have hchi : ContDiff ℝ 1 chi := (hzeta.of_le (by simp)).pow 2
  have hza : zeta a = 0 := hzzero a (by dsimp [a]; simp only [zero_sub, le_refl])
  have hFint : IntegrableOn F I volume := by
    rw [spacetime_restrict_eq_prod] at hsource
    exact hsource.integral_prod_left
  have hbalance : ∀ e ∈ Icc a 0,
      zeta e ^ 2 * ‖hplus e‖ ^ 2 / 2 - zeta a ^ 2 * ‖hplus a‖ ^ 2 / 2 +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * (‖hplus t‖ ^ 2 / 2)) +
          Ac * (∫ t in a..e, chi t * mass t) + Bc * (∫ t in a..e, chi t * far t) +
          ∫ t in a..e, chi t * F t := by
    intro e he
    have hc := hcoercive a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
      (fun t _ => sq_nonneg (zeta t))
    have hw := hweighted a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
    have hfub := unitForcedRaw_source_integral he.1 E source chi hw.2.2.1
    have hc' := hc.2.2.2
    rw [hfub] at hc'
    simpa only [hplus, unitForcedRaw_weighted_potential, unitForcedRaw_potential] using hc'
  have hplusCont : ContinuousOn hplus (Icc a 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have endpoint := positiveWeightedEndpoint_sup_energy_le a 0 hab.le hplus hplusCont
    zeta (hzeta.of_le (by simp)) hzrange hza (lambda / 2) Ac Bc
    (by positivity) hAc hBc energy mass far F henergyInt hmassInt hfarInt hFint
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun t _ => integral_nonneg (fun x => sq_nonneg _))
    (fun t _ => mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg)) hbalance
  have hEndpoint : 0 ≤ D ∧ X ≤ D ∧ (lambda / 2) * Y ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
    simpa only [D, X, Y, hplus, unitForcedRaw_potential] using endpoint
  have hzabs : ∀ t, |zeta t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hzrange t).1]
    exact (hzrange t).2
  let W : ParabolicEnergy d s E I :=
    EnergyIntersection.timeScalar P zeta hzeta.continuous.measurable hzabs
  have hWrep : ParabolicEnergy.Represents W (fun z => zeta z.1 * v z) :=
    parabolicEnergy_represents_timeScalar P v hPrep zeta hzeta.continuous.measurable hzabs
  have hAfin : mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z) < ∞ := by
    rw [EnergyIntersection.mixedNorm_eq (parabolicEnergyInclusion d s E) W hWrep]
    exact eNorm_lt_top
  have hEfin := parabolicEnergy_fractionalEnergy_lintegral_lt_top W
    (fun z => zeta z.1 * v z) hWrep
  have hsingle := positiveTrace_timecut_mixedNorm_sq_le
    (hΩ.inter Metric.isOpen_ball).measurableSet hab.le P v hPrep hlevel hcont hPdomain
    zeta hzeta.continuous hzrange
  have hEnergyEq := fractionalEnergy_timeCutoff_lintegral_eq_ofReal s a 0 hab.le
    v zeta henergyFinite hEndpoint.2.2.2
  have hX0 : 0 ≤ X := (traceWeightedSup_spec hab.le zeta hzeta.continuous hplus hplusCont).1
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hab.le
    (fun t _ => mul_nonneg (sq_nonneg (zeta t)) ENNReal.toReal_nonneg)
  have hreal := unitForcedRaw_scalar lambda D X Y hlambda hEndpoint.2.1 hEndpoint.2.2.1
  have hbound : (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z)) ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => zeta t * v (t, x))) ≤
        ENNReal.ofReal ((2 + 2 / lambda) * D) := by
    calc
      _ ≤ ENNReal.ofReal (2 * X) + ENNReal.ofReal Y := by
        rw [hEnergyEq]
        exact add_le_add hsingle le_rfl
      _ = ENNReal.ofReal (2 * X + Y) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hX0) hY0).symm
      _ ≤ ENNReal.ofReal ((2 + 2 / lambda) * D) := ENNReal.ofReal_le_ofReal hreal
  exact ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep, hAfin, hEfin,
    hEndpoint.1, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior



/-! A bounded source contributes at most the level height times the positive-level
L¹ mass. Every integrability assertion is derived on its actual finite cylinder. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem bslm_product_abs_bound (f eta v k : ℝ)
    (hk : 0 ≤ k) (hf : |f| ≤ k) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) :
    |f * (eta ^ 2 * v)| ≤ k * |v| := by
  have hsquare : eta ^ 2 ≤ 1 := (sq_le_one_iff₀ heta0).2 heta1
  calc
    |f * (eta ^ 2 * v)| = (|f| * eta ^ 2) * |v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg eta), mul_assoc]
    _ ≤ (k * 1) * |v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hf hsquare (sq_nonneg eta) hk) (abs_nonneg v)
    _ = k * |v| := by rw [mul_one]

/-- Actual bounded-source positive-level mass control. Only parent-cylinder L²
and restricted source L-infinity are assumed; both signs of the raw functions
are allowed, and the spatial dimension may be zero. -/
theorem bounded_source_positiveLevel_mass_bound
    {d : ℕ} (I : Set ℝ) (E N : Set (Space d))
    (_hI : MeasurableSet I) (_hE : MeasurableSet E) (_hN : MeasurableSet N)
    (hEN : E ⊆ N)
    (hIfinite : (volume : Measure ℝ) I < ⊤)
    (hNfinite : (volume : Measure (Space d)) N < ⊤)
    (u f : SpaceTime d → ℝ)
    (hu : MemLp u 2 (volume.restrict (I ×ˢ N)))
    (hf : MemLp f ⊤ (volume.restrict (I ×ˢ E)))
    (k : ℝ) (hk : 0 ≤ k)
    (hfk : (eLpNorm f ⊤ (volume.restrict (I ×ˢ E))).toReal ≤ k)
    (eta : Space d → ℝ) (heta : Measurable eta)
    (hetaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (chi : ℝ → ℝ) (hchi : Measurable chi) (hchiBound : ∀ t, |chi t| ≤ 1) :
    let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
    let source : SpaceTime d → ℝ := fun z => f z * (eta z.2 ^ 2 * v z)
    Integrable v (volume.restrict (I ×ˢ N)) ∧
      Integrable source (volume.restrict (I ×ˢ E)) ∧
      Integrable (fun t => chi t * ∫ x in E, source (t, x)) (volume.restrict I) ∧
      (∫ t in I, |chi t * (∫ x in E, source (t, x))|) ≤
        k * (∫ z in I ×ˢ N, |v z|) := by
  intro v source
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict N) :=
    isFiniteMeasure_restrict.mpr hNfinite.ne
  have hEfinite : (volume : Measure (Space d)) E < ⊤ :=
    (measure_mono hEN).trans_lt hNfinite
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict E) :=
    isFiniteMeasure_restrict.mpr hEfinite.ne
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hzero : levelPositivePart k 0 = 0 := by
    change max ((0 : ℝ) - k) 0 = 0
    exact max_eq_right (sub_nonpos.mpr hk)
  have hv₂ : MemLp v 2 (volume.restrict (I ×ˢ N)) :=
    (levelPositivePart_lipschitz k).comp_memLp hzero hu
  have hv₁ : Integrable v (volume.restrict (I ×ˢ N)) :=
    memLp_one_iff_integrable.mp (hv₂.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hmeasure : (volume : Measure (SpaceTime d)).restrict (I ×ˢ E) ≤
      volume.restrict (I ×ˢ N) :=
    Measure.restrict_mono (prod_mono_right hEN) le_rfl
  have hvE : Integrable v (volume.restrict (I ×ˢ E)) := hv₁.mono_measure hmeasure
  have hfNorm : ∀ᵐ z ∂volume.restrict (I ×ˢ E),
      |f z| ≤ (eLpNorm f ⊤ (volume.restrict (I ×ˢ E))).toReal := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with z hz
    simpa only [Real.norm_eq_abs, toReal_eLpNorm] using hz
  have hfBound : ∀ᵐ z ∂volume.restrict (I ×ˢ E), |f z| ≤ k :=
    hfNorm.mono fun _ hz => hz.trans hfk
  have hsourceBound : ∀ᵐ z ∂volume.restrict (I ×ˢ E), |source z| ≤ k * |v z| := by
    filter_upwards [hfBound] with z hz
    exact bslm_product_abs_bound (f z) (eta z.2) (v z) k hk hz
      (hetaRange z.2).1 (hetaRange z.2).2
  have hetaSq : Measurable (fun z : SpaceTime d => eta z.2 ^ 2) :=
    (heta.comp measurable_snd).pow_const 2
  have hsourceMeas : AEStronglyMeasurable source (volume.restrict (I ×ˢ E)) :=
    hf.aestronglyMeasurable.mul (hetaSq.aestronglyMeasurable.mul hvE.aestronglyMeasurable)
  have hsourceInt : Integrable source (volume.restrict (I ×ˢ E)) := by
    apply (hvE.abs.const_mul k).mono' hsourceMeas
    simpa only [Real.norm_eq_abs] using hsourceBound
  have hsourceProd : Integrable source
      ((volume.restrict I).prod (volume.restrict E)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hsourceInt
  have hinnerInt : Integrable (fun t => ∫ x in E, source (t, x)) (volume.restrict I) :=
    hsourceProd.integral_prod_left
  have htimeInt : Integrable (fun t => chi t * ∫ x in E, source (t, x))
      (volume.restrict I) :=
    hinnerInt.bdd_mul hchi.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hchiBound t)
  have habsInnerInt : Integrable (fun t => ∫ x in E, |source (t, x)|)
      (volume.restrict I) := hsourceProd.abs.integral_prod_left
  have htimeBound (t : ℝ) : |chi t * (∫ x in E, source (t, x))| ≤
      ∫ x in E, |source (t, x)| := by
    calc
      |chi t * (∫ x in E, source (t, x))| = |chi t| * |∫ x in E, source (t, x)| := abs_mul _ _
      _ ≤ 1 * |∫ x in E, source (t, x)| :=
        mul_le_mul_of_nonneg_right (hchiBound t) (abs_nonneg _)
      _ = |∫ x in E, source (t, x)| := one_mul _
      _ ≤ ∫ x in E, |source (t, x)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict E) (fun x => source (t, x)))
  have hmass : (∫ z in I ×ˢ E, |v z|) ≤ ∫ z in I ×ˢ N, |v z| :=
    integral_mono_measure hmeasure (Eventually.of_forall fun z => abs_nonneg (v z)) hv₁.abs
  refine ⟨hv₁, hsourceInt, htimeInt, ?_⟩
  calc
    (∫ t in I, |chi t * (∫ x in E, source (t, x))|) ≤
        ∫ t in I, ∫ x in E, |source (t, x)| :=
      integral_mono_ae htimeInt.abs habsInnerInt (Eventually.of_forall htimeBound)
    _ = ∫ z in I ×ˢ E, |source z| := by
      rw [spacetime_restrict_eq_prod]
      exact (integral_prod (fun z => |source z|) hsourceProd.abs).symm
    _ ≤ ∫ z in I ×ˢ E, k * |v z| :=
      integral_mono_ae hsourceInt.abs (hvE.abs.const_mul k) hsourceBound
    _ = k * (∫ z in I ×ˢ E, |v z|) := integral_const_mul k _
    _ ≤ k * (∫ z in I ×ˢ N, |v z|) := mul_le_mul_of_nonneg_left hmass hk

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Actual all-order forced positive-level Caccioppoli estimate on
the unit cylinder. The original PDE constructs the continuous shifted trace
and both represented paths; the literal energy response is then bounded by
the actual level mass and tail-times-mass integrals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unitForcedCacc_combine_budget {c a D S M : ℝ} (hM : 0 ≤ M)
    (ha : 1 ≤ a) (hD : D ≤ c * a * M) (hS : S ≤ M) :
    D + S ≤ (c + 1) * a * M := by
  calc
    _ ≤ c * a * M + a * M :=
      add_le_add hD (hS.trans (le_mul_of_one_le_left hM ha))
    _ = _ := by ring

/-- Actual bounded-source unit-cylinder positive-level Caccioppoli estimate.
The spatial and temporal cutoffs, and their geometric constants, precede the
original PDE and level. The common shifted trace, the two represented paths,
and the finite mixed-infinity/energy response are constructed from that PDE.
The dimension-free bound uses the actual squared level mass plus `k` times
the actual unsquared level mass on the outer cylinder. -/
theorem publicWeak_unit_forced_positiveLevel_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
        u =ᵐ[volume.restrict
          (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      MemLp f ⊤ (volume.restrict
        (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) →
      ∀ k : ℝ, 0 < k →
        (eLpNorm f ⊤ (volume.restrict
          (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let N := Metric.ball (0 : Space d) sigma
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc a 0) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        ParabolicEnergy.Represents P
          (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        ParabolicEnergy.Represents W
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
        (mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ
            (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
        ENNReal.ofReal (C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) *
          ((∫ z in I ×ˢ N, levelPositivePart k (u z) ^ 2) +
            k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|))) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, _, Ctime, hCtime, hgeometry⟩ :=
    publicWeak_unit_forced_positiveLevel_raw_energy_exists hd hs0 hs1
  have hLambda0 : 0 ≤ Lambda := le_trans hlambda.le hLambda
  obtain ⟨C0, hC0, hrhs⟩ := unit_homogeneous_positiveLevel_raw_rhs_bound
    hd s hs0 hs1 Lambda Cnear Ctime hLambda0 hCnear.le hCtime.le
  let acoef : ℝ := 2 + 2 / lambda
  have hacoef : 0 < acoef := by
    dsimp [acoef]
    positivity
  let C : ℝ := acoef * (C0 + 1)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hacoef (add_pos hC0 zero_lt_one)
  refine ⟨C, hC, Cchi, hCchi, Ctime, hCtime, ?_⟩
  intro rho sigma hhalf hrs hsigma
  obtain ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩ := hgeometry rho sigma hhalf hrs hsigma
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, ?_⟩
  intro Ω hΩ K hK u f hu hzero hf k hk hfk htailheight a I N E
  let B1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let D1 : Set (Space d) := Ω ∩ B1
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have htheta : (rho + 3 * sigma) / 4 < sigma := by
    linarith only [hrs]
  have hmid : (rho + sigma) / 2 < sigma := by
    linarith only [hrs]
  have hEN : E ⊆ N := by
    intro x hx
    exact Metric.ball_subset_ball htheta.le hx.2
  have hE : MeasurableSet E := by
    exact (hΩ.inter Metric.isOpen_ball).measurableSet
  have hetaSupport : Function.support eta ⊆ N :=
    (subset_tsupport eta).trans
      (hsupport.trans (Metric.ball_subset_ball hmid.le))
  have hzeroB1 :
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (B1 \ D1))] 0 := by
    simpa only [D1, Set.sdiff_inter_self_eq_sdiff] using hzero
  have localData := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    D1 B1 u f hu Metric.isOpen_ball.measurableSet hzeroB1
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) := hu.2.2.2.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-1) 0)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hD1finite : (volume : Measure (Space d)) D1 < ⊤ :=
    (measure_mono (show D1 ⊆ B1 from inter_subset_right)).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D1) :=
    isFiniteMeasure_restrict.mpr hD1finite.ne
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Ioo (-1) 0 ×ˢ D1)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hf₂ : MemLp f 2 (volume.restrict (Ioo (-1) 0 ×ˢ D1)) :=
    hf.mono_exponent le_top
  obtain ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep, hNormFinite, hEnergyFinite, hraw⟩ :=
    hactual Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hf₂ k hk htailheight
  refine ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep,
    hNormFinite, hEnergyFinite, ?_⟩
  have rhsData := hrhs rho sigma hhalf hrs hsigma E hE hEN
    eta hsmooth.continuous.measurable hrange hetaSupport
    zeta (hzeta.of_le (by norm_num)) hzrange hzderiv
    u huMeas localData.1 k hk htailheight hlevel hcont hshift
  let D : ℝ :=
    (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| *
      positivePartPotential (hlevel t)) +
    Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
      (∫ t in a..0, zeta t ^ 2 *
        (∫ x in N, levelPositivePart k (u (t, x)) ^ 2)) +
    Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
      (∫ t in a..0, zeta t ^ 2 *
        ((∫ x in N, |levelPositivePart k (u (t, x))|) *
          ((1 / 2 : ℝ) ^ (-2 * s) *
            (tail s (1 / 2) (0 : Space d) u t).toReal)))
  let S : ℝ := ∫ t in a..0, |zeta t ^ 2 *
    (∫ x in E, f (t, x) * (eta x ^ 2 * levelPositivePart k (u (t, x))))|
  let M : ℝ :=
    (∫ z in I ×ˢ N, levelPositivePart k (u z) ^ 2) +
      k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|)
  have hDmass : D ≤ C0 * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M := by
    exact rhsData.2.2.2
  have hsigma0 : 0 < sigma := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by dsimp [a]; linarith only [hsigmapow]
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have hNB : N ⊆ B1 := Metric.ball_subset_ball hsigma
  have hparent : (volume : Measure (SpaceTime d)).restrict (I ×ˢ N) ≤
      volume.restrict (Ioo (-1) 0 ×ˢ B1) :=
    Measure.restrict_mono (Set.prod_mono hI hNB) le_rfl
  have huIN : MemLp u 2 (volume.restrict (I ×ˢ N)) := localData.1.mono_measure hparent
  have hED1 : E ⊆ D1 := fun x hx => ⟨hx.1, hNB (hEN hx)⟩
  have hsourceMeasure : (volume : Measure (SpaceTime d)).restrict (I ×ˢ E) ≤
      volume.restrict (Ioo (-1) 0 ×ˢ D1) :=
    Measure.restrict_mono (Set.prod_mono hI hED1) le_rfl
  have hfIE : MemLp f ⊤ (volume.restrict (I ×ˢ E)) := hf.mono_measure hsourceMeasure
  have hfkIE : (eLpNorm f ⊤ (volume.restrict (I ×ˢ E))).toReal ≤ k :=
    (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hsourceMeasure)).trans hfk
  have hchiBound (t : ℝ) : |zeta t ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff₀ (hzrange t).1).2 (hzrange t).2
  have sourceMass := bounded_source_positiveLevel_mass_bound I E N measurableSet_Ioo
    hE Metric.isOpen_ball.measurableSet hEN measure_Ioo_lt_top measure_ball_lt_top
    u f huIN hfIE k hk.le hfkIE eta hsmooth.continuous.measurable hrange
    (fun t => zeta t ^ 2) (hzeta.continuous.measurable.pow_const 2) hchiBound
  have hSmass : S ≤ k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|) := by
    dsimp only [S]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact sourceMass.2.2.2
  have hM0 : 0 ≤ M := add_nonneg
    (integral_nonneg fun z => sq_nonneg _) (mul_nonneg hk.le (integral_nonneg fun z =>
      abs_nonneg _))
  have hgap1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hpower : 1 ≤ (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hrs) hgap1
      (by linarith only [hs0, (show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d)])
  have hTotal := unitForcedCacc_combine_budget hM0 hpower hDmass
    (hSmass.trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)))
  have hscaled := (mul_le_mul_of_nonneg_left hTotal hacoef.le).trans_eq
    (show acoef * ((C0 + 1) * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M) =
      C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M by dsimp only [C]; ring)
  exact hraw.2.trans (ENNReal.ofReal_le_ofReal hscaled)

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Homogeneous two-level De Giorgi estimate in every positive dimension. See the Caccioppoli and
local boundedness estimates in `DirichletHeatKernelBounds.tex`, lines 579–647. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Actual homogeneous original-PDE two-level mass step. The constants depend
only on d,s,lambda,Lambda, and precede the kernel, solution, geometry and levels.
There is no restriction relating 2s and d. -/
theorem publicWeak_unit_forced_deGiorgi_mass_step_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cstep : ℝ, 0 < Cstep ∧
    ∃ delta : ℝ, delta = 2 * s / ((d : ℝ) + 2 * s) ∧ 0 < delta ∧ delta < 1 ∧
    ∃ m : ℝ, m = (d : ℝ) + 2 * s + 2 ∧ 0 ≤ m ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (u f : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      MemLp f ⊤ (volume.restrict
        (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) →
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
    ∀ k l : ℝ, 0 < k → k < l →
      (eLpNorm f ⊤ (volume.restrict
        (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ k →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
    let Qsigma := Ioo (-sigma ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) sigma
    let Qrho := Ioo (-rho ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) rho
    let Yk := ∫ z in Qsigma, levelPositivePart k (u z) ^ 2
    let Yl := ∫ z in Qrho, levelPositivePart l (u z) ^ 2
    Integrable (fun z => levelPositivePart k (u z) ^ 2) (volume.restrict Qsigma) ∧
    Integrable (fun z => levelPositivePart l (u z) ^ 2) (volume.restrict Qrho) ∧
    0 ≤ Yk ∧ 0 ≤ Yl ∧
    Yl ≤ Cstep * (sigma - rho) ^ (-m) * (l / (l - k)) *
      (Yk / (l - k) ^ 2) ^ delta * Yk := by
  classical
  obtain ⟨Ce, hCe, Cchi, hCchi, Ctime, hCtime, hfactory⟩ :=
    publicWeak_unit_forced_positiveLevel_caccioppoli_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨Cs, hCs, delta, hdeltaEq, hdelta, hdelta1, hMassStep⟩ :=
    positiveLevel_mass_step_of_diagonal_energy_exists hd hs0 hs1
  let Cstep : ℝ := 2 * Cs * Ce
  let m : ℝ := (d : ℝ) + 2 * s + 2
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  refine ⟨Cstep, mul_pos (mul_pos zero_lt_two hCs) hCe,
    delta, hdeltaEq, hdelta, hdelta1, m, rfl, hm0, ?_⟩
  intro K hK Ω hΩ u f hu hzero hf rho sigma hrho hrs hsigma k l hk hkl hfk htail
    Qsigma Qrho Yk Yl
  let I : Set ℝ := Ioo (-sigma ^ (2 * s)) 0
  let J : Set ℝ := Ioo (-rho ^ (2 * s)) 0
  let N : Set (Space d) := Metric.ball 0 sigma
  let B : Set (Space d) := Metric.ball 0 rho
  let j : ℝ := (k + l) / 2
  have hkj : k ≤ j := by dsimp only [j]; linarith only [hkl]
  have hj : 0 < j := hk.trans_le hkj
  have hl : 0 < l := hk.trans hkl
  have hgap : 0 < l - k := sub_pos.mpr hkl
  have hradgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hrho0 : 0 < rho := lt_of_lt_of_le (by norm_num) hrho
  have hsigma0 : 0 < sigma := hrho0.trans hrs
  have hpows := Real.rpow_le_one hsigma0.le hsigma (mul_nonneg zero_le_two hs0.le)
  have hIparent : I ⊆ Ioo (-1 : ℝ) 0 := Ioo_subset_Ioo (neg_le_neg hpows) le_rfl
  have hrpow : rho ^ (2 * s) ≤ sigma ^ (2 * s) :=
    Real.rpow_le_rpow hrho0.le hrs.le (mul_nonneg zero_le_two hs0.le)
  have hJI : J ⊆ I := Ioo_subset_Ioo (neg_le_neg hrpow) le_rfl
  have hBN : B ⊆ N := Metric.ball_subset_ball hrs.le
  have hNunit : N ⊆ Metric.ball (0 : Space d) 1 := Metric.ball_subset_ball hsigma
  have huUnit : AEStronglyMeasurable u (volume.restrict (Ioo (-1) 0 ×ˢ univ)) :=
    hu.2.2.2.1
  have hzeroUnit : u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ
      (Metric.ball (0 : Space d) 1 \ (Ω ∩ Metric.ball (0 : Space d) 1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have hL2Unit : MemLp u 2 (volume.restrict
      (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) :=
    (publicWeak_localZero_regionalData hd hs0 (-1) 0 K
      (Ω ∩ Metric.ball (0 : Space d) 1) (Metric.ball 0 1) u
      f hu Metric.isOpen_ball.measurableSet hzeroUnit).1
  have huI : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    huUnit.mono_measure (Measure.restrict_mono (Set.prod_mono hIparent Subset.rfl) le_rfl)
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    hL2Unit.mono_measure (Measure.restrict_mono (Set.prod_mono hIparent hNunit) le_rfl)
  have levelLp : ∀ b : ℝ, 0 ≤ b →
      MemLp (fun z => levelPositivePart b (u z)) 2 (volume.restrict (I ×ˢ N)) := by
    intro b hb
    apply MemLp.of_le_mul (c := 1) hL2
      ((levelPositivePart_lipschitz b).continuous.comp_aestronglyMeasurable
        hL2.aestronglyMeasurable)
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs b (u z) hb
  have hksq := (levelLp k hk.le).integrable_sq
  have hjsq := (levelLp j hj.le).integrable_sq
  have hlsq : Integrable (fun z => levelPositivePart l (u z) ^ 2)
      (volume.restrict (J ×ˢ B)) :=
    ((levelLp l hl.le).mono_measure
      (Measure.restrict_mono (Set.prod_mono hJI hBN) le_rfl)).integrable_sq
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hj1 : Integrable (fun z => levelPositivePart j (u z))
      (volume.restrict (I ×ˢ N)) := by
    have hprod : MemLp (fun z => levelPositivePart j (u z)) 2
        ((volume.restrict I).prod (volume.restrict N)) := by
      rw [← spacetime_restrict_eq_prod]
      exact levelLp j hj.le
    have hint := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hprod
    rwa [← spacetime_restrict_eq_prod] at hint
  have hYk : 0 ≤ Yk := integral_nonneg fun z => sq_nonneg _
  have hYl : 0 ≤ Yl := integral_nonneg fun z => sq_nonneg _
  let Yj : ℝ := ∫ z in I ×ˢ N, levelPositivePart j (u z) ^ 2
  let Lj : ℝ := ∫ z in I ×ˢ N, |levelPositivePart j (u z)|
  have hYj : Yj ≤ Yk := by
    apply integral_mono hjsq hksq
    intro z
    exact pow_le_pow_left₀ (le_max_right _ _) (positiveLevel_mono _ _ _ hkj) 2
  have hLj : Lj ≤ (2 / (l - k)) * Yk := by
    have hnonneg : ∀ z : SpaceTime d, 0 ≤ levelPositivePart j (u z) :=
      fun z => le_max_right _ _
    calc
      Lj = ∫ z in I ×ˢ N, levelPositivePart j (u z) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => abs_of_nonneg (hnonneg z)
      _ ≤ ∫ z in I ×ˢ N, (2 / (l - k)) * levelPositivePart k (u z) ^ 2 :=
        integral_mono hj1 (hksq.const_mul _) (fun z => positiveLevel_midpoint_l1 (u z) k l hkl)
      _ = _ := integral_const_mul _ _
  have hbudget : Yj + j * Lj ≤ (2 * l / (l - k)) * Yk := by
    have hmul := mul_le_mul_of_nonneg_left hLj hj.le
    have hcoeffEq : 1 + j * (2 / (l - k)) = 2 * l / (l - k) := by
      dsimp only [j]
      field_simp [hgap.ne']; ring
    have hcoeff : 1 + j * (2 / (l - k)) ≤ 2 * l / (l - k) := hcoeffEq.le
    calc
      _ ≤ Yk + j * ((2 / (l - k)) * Yk) := add_le_add hYj hmul
      _ = (1 + j * (2 / (l - k))) * Yk := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hYk
  obtain ⟨eta, zeta, heta, herange, heone, hecompact, hesupp, helip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩ :=
    hfactory rho sigma hrho hrs hsigma
  let aTime : ℝ := -sigma ^ (2 * s)
  let E : Set (Space d) := Ω ∩ Metric.ball 0 ((rho + 3 * sigma) / 4)
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have htailj := htail.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hkj)
  -- Fold the complete dependent response before eliminating any witness.
  have actual :
    ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
      (P W : ParabolicEnergy d s E I),
      ContinuousOn hlevel (Icc aTime 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * (u (t, x) - j))) ∧
      ParabolicEnergy.Represents P
        (fun z => eta z.2 * levelPositivePart j (u z)) ∧
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
      ParabolicEnergy.Represents W
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z))) ∧
      mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z))) < ∞ ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => zeta t * (eta x * levelPositivePart j (u (t, x))))) < ∞ ∧
      (mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart j (u z)))) ^ 2 +
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart j (u (t, x))))) ≤
      ENNReal.ofReal (Ce * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) *
        ((∫ z in I ×ˢ N, levelPositivePart j (u z) ^ 2) +
          j * (∫ z in I ×ˢ N, |levelPositivePart j (u z)|))) :=
    hactual Ω hΩ K hK u f hu hzero hf j hj (hfk.trans hkj) htailj
  obtain ⟨hlevel, P, W, hcont, htrace, hP, hPdomain, hW, hA, hEnergyFinite,
    hEnergy⟩ := actual
  let V : SpaceTime d → ℝ := fun z =>
    zeta z.1 * (eta z.2 * levelPositivePart j (u z))
  have hV : AEStronglyMeasurable V (volume.restrict (I ×ˢ univ)) :=
    (hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
        ((levelPositivePart_lipschitz j).continuous.comp_aestronglyMeasurable huI))
  have hVbudget : mixedLpNorm ∞ 2 I univ V ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))) ≤
      ENNReal.ofReal (Ce * (sigma - rho) ^ (-m) * (Yj + j * Lj)) := hEnergy
  let F : ℝ := Ce * (sigma - rho) ^ (-m) * ((2 * l / (l - k)) * Yk)
  have hc0 : 0 ≤ Ce * (sigma - rho) ^ (-m) :=
    mul_nonneg hCe.le (Real.rpow_nonneg hradgap.le _)
  have hF : 0 ≤ F := mul_nonneg hc0
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hl.le) hgap.le) hYk)
  have hVF : mixedLpNorm ∞ 2 I univ V ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))) ≤ ENNReal.ofReal F :=
    hVbudget.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbudget hc0))
  have hinner : ∀ z ∈ J ×ˢ B, V z = levelPositivePart j (u z) := by
    intro z hz
    have hx := Metric.ball_subset_closedBall hz.2
    have ht : -rho ^ (2 * s) ≤ z.1 := hz.1.1.le
    simp only [V, heone _ hx, hzone _ ht, one_mul]
  have hholder : Yl ≤ Cs * F * (Yk / (l - k) ^ 2) ^ delta :=
    hMassStep I I J N B measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
      measure_Ioo_lt_top measure_Ioo_lt_top measure_ball_lt_top hJI Subset.rfl hBN
      u V hL2 hV k l hk.le hkl hinner F hF hVF
  refine ⟨hksq, hlsq, hYk, hYl, ?_⟩
  calc
    Yl ≤ Cs * F * (Yk / (l - k) ^ 2) ^ delta := hholder
    _ = Cstep * (sigma - rho) ^ (-m) * (l / (l - k)) *
        (Yk / (l - k) ^ 2) ^ delta * Yk := by
      dsimp only [F, Cstep]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! All-order unit local boundedness with an actual bounded source.
The actual forced two-level mass step supplies the recurrence. One common height
controls both the source infinity norm and ordinary tail before iteration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Actual positive unit local boundedness for the original forced weak solution.
The constant precedes the domain, kernel, signed solution/source and common
source-and-tail height; no dimension-order restriction is imposed. -/
theorem publicWeak_unit_forced_positive_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1) 0)
            (Ω ∩ Metric.ball (0 : Space d) 1) u f →
          u =ᵐ[volume.restrict
            (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
          MemLp f ⊤ (volume.restrict
            (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) →
          ∀ H : ℝ, 0 ≤ H →
            (eLpNorm f ⊤ (volume.restrict
              (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ H →
            (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
              tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
            u ≤ᵐ[volume.restrict
              (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2))] fun _ =>
                  C * ((eLpNorm u 2 (volume.restrict
                    (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  obtain ⟨Cstep, hCstep, delta, hdeltaEq, hdelta, hdelta1,
    m, hmEq, hm0, hmassStep⟩ :=
      publicWeak_unit_forced_deGiorgi_mass_step_exists
        hd hs0 hs1 hlambda hLambda
  let Citer : ℝ := 2 * Cstep * 2 ^ (4 * m + 2 * delta + 1)
  let b : ℝ := 2 ^ (m + 2 * delta + 1)
  have hCiter : 0 < Citer := by
    dsimp only [Citer]
    exact mul_pos (mul_pos (by norm_num) hCstep)
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hbExponent : 0 < m + 2 * delta + 1 := by
    linarith only [hm0, hdelta]
  have hb : 1 < b := by
    dsimp only [b]
    exact Real.one_lt_rpow (by norm_num) hbExponent
  obtain ⟨Kheight, hKheight, hheight⟩ :=
    modifiedLevel_height_iteration_exists Citer b delta hCiter hb hdelta
  let C : ℝ := max 2 (2 * Kheight)
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u f hu hzero hf H hH hforcingH htail
  let I1 : Set ℝ := Ioo (-1) 0
  let D1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Q1 : Set (SpaceTime d) := I1 ×ˢ D1
  let μQ1 : Measure (SpaceTime d) := volume.restrict Q1
  let Qhalf : Set (SpaceTime d) :=
    Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  have hzeroUnit : u =ᵐ[volume.restrict (I1 ×ˢ
      (D1 \ (Ω ∩ D1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ D1) D1 u f hu Metric.isOpen_ball.measurableSet hzeroUnit
  have hL2 : MemLp u 2 μQ1 := by
    simpa only [I1, D1, Q1, μQ1] using regional.1
  have hAint : Integrable (fun z => u z ^ 2) μQ1 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.integrable_sq
  let A : ℝ := ∫ z in Q1, u z ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg (u z)
  have hhalfPow : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hhalfTime : Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆ I1 := by
    exact Ioo_subset_Ioo (neg_le_neg hhalfPow) le_rfl
  have hhalfUnit : Qhalf ⊆ Q1 :=
    Set.prod_mono hhalfTime (Metric.ball_subset_ball (by norm_num))
  have huHalfMeas : AEStronglyMeasurable u (volume.restrict Qhalf) :=
    hL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hhalfUnit le_rfl)
  have hnormSq : (eLpNorm u 2 μQ1).toReal ^ 2 = A := by
    change (eLpNorm u 2 μQ1).toReal ^ 2 = ∫ z, u z ^ 2 ∂μQ1
    have hIu : 0 ≤ ∫ z, u z ^ 2 ∂μQ1 := integral_nonneg fun z => sq_nonneg (u z)
    have hformula := hL2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    norm_num at hformula
    rw [hformula, ENNReal.toReal_ofReal]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hIu]
      norm_num
    · exact Real.rpow_nonneg hIu _
  have hnormReal : (eLpNorm u 2 μQ1).toReal = Real.sqrt A := by
    nlinarith only [hnormSq, Real.sq_sqrt hA0,
      (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm u 2 μQ1).toReal), Real.sqrt_nonneg A]
  change u ≤ᵐ[volume.restrict Qhalf] fun _ =>
    C * ((eLpNorm u 2 μQ1).toReal + H)
  by_cases hAzero : A = 0
  · have hsqZero : (fun z => u z ^ 2) =ᵐ[μQ1] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (u z)) hAint).mp hAzero
    have huZero : u =ᵐ[μQ1] 0 := by
      filter_upwards [hsqZero] with z hz
      exact (sq_eq_zero_iff.mp hz)
    have huHalfZero : u =ᵐ[volume.restrict Qhalf] 0 :=
      ae_restrict_of_ae_restrict_of_subset hhalfUnit huZero
    have hboundNonneg : 0 ≤ C * ((eLpNorm u 2 μQ1).toReal + H) :=
      mul_nonneg (le_trans (by norm_num) hC)
        (add_nonneg ENNReal.toReal_nonneg hH)
    filter_upwards [huHalfZero] with z hz
    rw [hz]
    exact hboundNonneg
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
    let M : ℝ := (1 : ℝ) * H +
      Kheight * (1 : ℝ) ^ (-1 / (2 * delta)) * Real.sqrt A
    have hMformula : M = H + Kheight * Real.sqrt A := by
      dsimp only [M]
      simp only [one_mul, Real.one_rpow, mul_one]
    have hM : 0 < M := by
      rw [hMformula]
      exact add_pos_of_nonneg_of_pos hH
        (mul_pos hKheight (Real.sqrt_pos.mpr hApos))
    have hHM : H ≤ M := by
      rw [hMformula]
      exact le_add_of_nonneg_right
        (mul_nonneg hKheight.le (Real.sqrt_nonneg A))
    let radius : ℕ → ℝ := fun n =>
      1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    let level : ℕ → ℝ := fun n => M + M * (1 - (1 / 2 : ℝ) ^ n)
    let Q : ℕ → Set (SpaceTime d) := fun n =>
      Ioo (-(radius n) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (radius n)
    let Y : ℕ → ℝ := fun n => ∫ z in Q n, levelPositivePart (level n) (u z) ^ 2
    obtain ⟨hGeometry, hQ0sub⟩ := unitHalfCylinder_iteration_geometry (d := d) hs0 hM
    have hleaf (n : ℕ) : Qhalf ⊆ Q n ∧ level n ≤ 2 * M ∧
        Integrable (fun z => levelPositivePart (level n) (u z) ^ 2)
          (volume.restrict (Q n)) ∧ 0 ≤ Y n ∧
        Y (n + 1) ≤ Citer * M ^ (-2 * delta) * (1 + H / M) * b ^ n * Y n ^ (1 + delta) := by
      obtain ⟨hnr, hdec, hupper, hlevel, hnext, htop, hgap, hrgap, hhalf⟩ := hGeometry n
      have htailLevel : ∀ᵐ t ∂volume.restrict I1,
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal (level n) := by
        filter_upwards [htail] with t ht
        exact ht.trans (ENNReal.ofReal_le_ofReal (hHM.trans hlevel))
      obtain ⟨hInt, _, hNonneg, _, hStep⟩ :=
        hmassStep K hK Ω hΩ u f hu hzero hf (radius (n + 1)) (radius n) hnr.le hdec
          (hupper.le.trans (by norm_num))
          (level n) (level (n + 1)) (hM.trans_le hlevel) hnext
          (hforcingH.trans (hHM.trans hlevel)) htailLevel
      refine ⟨hhalf, hnext.le.trans htop.le, hInt, hNonneg, ?_⟩
      change Y (n + 1) ≤ Cstep * (radius n - radius (n + 1)) ^ (-m) *
        (level (n + 1) / (level (n + 1) - level n)) *
        (Y n / (level (n + 1) - level n) ^ 2) ^ delta * Y n at hStep
      rw [hrgap, hgap] at hStep
      exact unitHalfCylinder_dyadic_mass_step hCstep.le hM hH hNonneg hdelta.le n htop.le hStep
    have hY0Int := (hleaf 0).2.2.1
    have hY0Nonneg := (hleaf 0).2.2.2.1
    have hU2Q0 : Integrable (fun z => u z ^ 2) (volume.restrict (Q 0)) :=
      hAint.mono_measure (Measure.restrict_mono hQ0sub le_rfl)
    have hpoint : ∀ᵐ z ∂volume.restrict (Q 0), levelPositivePart (level 0) (u z) ^ 2 ≤ u z ^ 2 := by
      filter_upwards [] with z
      have hlevel0 : level 0 = M := by simp [level]
      rw [hlevel0, ← sq_abs (u z), ← sq_abs (levelPositivePart M (u z))]
      exact pow_le_pow_left₀ (abs_nonneg _) (levelPositivePart_abs_le_abs M (u z) hM.le) 2
    have hY0A : Y 0 ≤ A := by
      calc
        Y 0 ≤ ∫ z in Q 0, u z ^ 2 := integral_mono_ae hY0Int hU2Q0 hpoint
        _ ≤ A := setIntegral_mono_set hAint
          (Eventually.of_forall fun z => sq_nonneg (u z))
          (Eventually.of_forall fun z hz => hQ0sub hz)
    have hheightResult := hheight H A 1 hH hA0 zero_lt_one
      (by norm_num : (1 : ℝ) ≤ 1) hM Y
      (fun n => (hleaf n).2.2.2.1) hY0A
      (fun n => (hleaf n).2.2.2.2)
    have hlimit : Tendsto Y atTop (nhds 0) := hheightResult.2
    let mass : ℕ → ℝ≥0∞ := fun n =>
      ∫⁻ z in Q n, ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
    have hmassEq (n : ℕ) : mass n = ENNReal.ofReal (Y n) :=
      (ofReal_integral_eq_lintegral_ofReal ((hleaf n).2.2.1)
        (Eventually.of_forall fun z => sq_nonneg (levelPositivePart (level n) (u z)))).symm
    have hmassFinite (n : ℕ) : mass n < ∞ := by
      rw [hmassEq n]
      exact ENNReal.ofReal_lt_top
    have hmassReal (n : ℕ) : (mass n).toReal = Y n := by
      rw [hmassEq n, ENNReal.toReal_ofReal ((hleaf n).2.2.2.1)]
    have hmassLimit : Tendsto (fun n => (mass n).toReal) atTop (nhds 0) := by
      simpa only [hmassReal] using hlimit
    have hupper : u ≤ᵐ[volume.restrict Qhalf] fun _ => 2 * M :=
      ae_le_of_level_mass_tendsto_zero volume Qhalf Q
        (fun n => (hleaf n).1) u huHalfMeas level (2 * M)
        (fun n => (hleaf n).2.1) hmassFinite hmassLimit
    have hC2 : 2 ≤ C := le_max_left _ _
    have hCheight : 2 * Kheight ≤ C := le_max_right _ _
    have hMbound : 2 * M ≤ C * ((eLpNorm u 2 μQ1).toReal + H) := by
      rw [hnormReal]
      calc
        2 * M = 2 * H + 2 * Kheight * Real.sqrt A := by
          rw [hMformula]
          ring
        _ ≤ C * H + C * Real.sqrt A :=
          add_le_add (mul_le_mul_of_nonneg_right hC2 hH)
            (mul_le_mul_of_nonneg_right hCheight (Real.sqrt_nonneg A))
        _ = C * (Real.sqrt A + H) := by ring
    filter_upwards [hupper] with z hz
    exact hz.trans hMbound

/-- The signed forced local bound applies the positive theorem to the actual
solutions (u,f) and (-u,-f). The same height controls both source norms and tails;
no equation for the absolute value or positive part is assumed. -/
theorem publicWeak_unit_forced_signed_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1) 0)
            (Ω ∩ Metric.ball (0 : Space d) 1) u f →
          u =ᵐ[volume.restrict
            (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
          MemLp f ⊤ (volume.restrict
            (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) →
          ∀ H : ℝ, 0 ≤ H →
            (eLpNorm f ⊤ (volume.restrict
              (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ H →
            (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
              tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
            ∀ᵐ z ∂volume.restrict
              (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2)),
              |u z| ≤ C * ((eLpNorm u 2 (volume.restrict
                (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  obtain ⟨C, hC, hpositive⟩ :=
    publicWeak_unit_forced_positive_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u f hweak hzero hf H hH hforcingH htail
  let I : Set ℝ := Ioo (-1) 0
  let D : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) 1
  let Qhalf : Set (SpaceTime d) :=
    Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  let μQ1 : Measure (SpaceTime d) := volume.restrict
    (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)
  have hupper := hpositive Ω hΩ K hK u f hweak hzero hf H hH hforcingH htail
  have hweakNeg : IsWeakSolution s K I D (fun z => -u z) (fun z => -f z) :=
    publicWeak_neg s K I D u f hweak
  have hfNeg : MemLp (fun z => -f z) ⊤ (volume.restrict
      (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1))) := hf.neg
  have hforcingNeg : (eLpNorm (fun z => -f z) ⊤ (volume.restrict
      (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ H := by
    change (eLpNorm (-f) ⊤ (volume.restrict
      (Ioo (-1) 0 ×ˢ (Ω ∩ Metric.ball (0 : Space d) 1)))).toReal ≤ H
    rw [eLpNorm_neg]
    exact hforcingH
  have hzeroNeg : (fun z => -u z) =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 := by
    filter_upwards [hzero] with z hz
    change -u z = 0
    rw [hz]
    norm_num
  have htailNeg : ∀ᵐ t ∂volume.restrict I,
      tail s (1 / 2) (0 : Space d) (fun z => -u z) t ≤ ENNReal.ofReal H := by
    simpa only [tail_neg] using htail
  have hnegative := hpositive Ω hΩ K hK (fun z => -u z) (fun z => -f z)
    hweakNeg hzeroNeg hfNeg H hH hforcingNeg htailNeg
  have hnormNeg : (eLpNorm (fun z => -u z) 2 μQ1).toReal =
      (eLpNorm u 2 μQ1).toReal := by
    change (eLpNorm (-u) 2 μQ1).toReal = (eLpNorm u 2 μQ1).toReal
    rw [eLpNorm_neg]
  have hnegative' : (fun z => -u z) ≤ᵐ[volume.restrict Qhalf] fun _ =>
      C * ((eLpNorm u 2 μQ1).toReal + H) := by
    change (fun z => -u z) ≤ᵐ[volume.restrict Qhalf] fun _ =>
      C * ((eLpNorm (fun z => -u z) 2 μQ1).toReal + H) at hnegative
    rw [hnormNeg] at hnegative
    exact hnegative
  change u ≤ᵐ[volume.restrict Qhalf] fun _ =>
    C * ((eLpNorm u 2 μQ1).toReal + H) at hupper
  filter_upwards [hupper, hnegative'] with z huBound hnegBound
  apply abs_le.mpr
  constructor
  · change -(C * ((eLpNorm u 2 μQ1).toReal + H)) ≤ u z
    linarith only [hnegBound]
  · exact huBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-! Physical transport of the all-order forced signed unit bound. The actual
source remains restricted to the parent domain and scales by R^(2s). -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem physicalForcedLocalBound_source_budget
    {d : ℕ} (s t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d))
    (f : SpaceTime d → ℝ) (hf : MemLp f ⊤ (volume.restrict A))
    (H : ℝ) (hH : 0 ≤ H)
    (hscale : R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict A)).toReal ≤ H) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    let F : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / 1) * f (P z)
    MemLp F ⊤ (volume.restrict (P ⁻¹' A)) ∧
      (eLpNorm F ⊤ (volume.restrict (P ⁻¹' A))).toReal ≤ H := by
  intro P F
  have hmeas : AEStronglyMeasurable F (volume.restrict (P ⁻¹' A)) :=
    aestronglyMeasurable_affine_mul s (R ^ (2 * s) / 1) A f
      hf.aestronglyMeasurable t₀ x₀ R hR O
  have hfBound : ∀ᵐ z ∂volume.restrict A,
      ‖f z‖ ≤ (eLpNorm f ⊤ (volume.restrict A)).toReal := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with z hz
    simpa only [toReal_eLpNorm] using hz
  have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O A hfBound
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hbound : ∀ᵐ z ∂volume.restrict (P ⁻¹' A), ‖F z‖ ≤ H := by
    filter_upwards [hpull] with z hz
    change ‖(R ^ (2 * s) / 1) * f (P z)‖ ≤ H
    calc
      _ = R ^ (2 * s) * ‖f (P z)‖ := by
        rw [div_one, norm_mul, Real.norm_eq_abs, abs_of_pos hRpow]
      _ ≤ R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict A)).toReal :=
        mul_le_mul_of_nonneg_left hz hRpow.le
      _ ≤ H := hscale
  have hfinite : MemLp F ⊤ (volume.restrict (P ⁻¹' A)) :=
    memLp_top_of_bound hmeas H hbound
  have hENN : eLpNorm F ⊤ (volume.restrict (P ⁻¹' A)) ≤ ENNReal.ofReal H := by
    have h := eLpNorm_le_of_ae_bound (p := ⊤) hmeas hbound
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  exact ⟨hfinite, hreal.trans_eq (ENNReal.toReal_ofReal hH)⟩

/-- Actual forced signed local boundedness at any physical radius. The common
height controls R^(2s) times the parent source norm and the ordinary physical tail.
The structural constant precedes every domain, kernel and profile parameter. -/
theorem publicWeak_physical_forced_signed_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (backwardInterval s t₀ R)
              (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (backwardInterval s t₀ R ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp f ⊤ (volume.restrict
              (backwardInterval s t₀ R ×ˢ (Ω ∩ Metric.ball x₀ R))) →
            ∀ H : ℝ, 0 ≤ H →
              R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict
                (backwardInterval s t₀ R ×ˢ (Ω ∩ Metric.ball x₀ R)))).toReal ≤ H →
              (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
                tail s (R / 2) x₀ u t ≤ ENNReal.ofReal H) →
              ∀ᵐ z ∂volume.restrict
                (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2)),
                |u z| ≤ C *
                  (R ^ (-(d : ℝ) / 2 - s) *
                    (eLpNorm u 2 (volume.restrict
                      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal + H) := by
  obtain ⟨C, hC, hunit⟩ :=
    publicWeak_unit_forced_signed_local_bound_exists hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK t₀ x₀ R hR u f hweak hzero hf H hH hforcingH htail
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ B
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Ihalf : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  let Bhalf : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let Ωunit : Set (Space d) := Smap ⁻¹' Ω
  let Dunit : Set (Space d) := Ωunit ∩ Bunit
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let funit : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / 1) * f (P z)
  let A : ℝ := (eLpNorm u 2
    (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hIpre : Tmap ⁻¹' I = Iunit := by
    simpa [Tmap, I, Iunit] using timeAffine_preimage_backwardInterval t₀ R s hR
  have hBpre : Smap ⁻¹' B = Bunit := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
    simpa [Smap, B, Bunit, O, spatialAffine_apply] using h
  have hDpre : Smap ⁻¹' D = Dunit := by
    simp only [D, Ωunit, Dunit, preimage_inter, hBpre]
  have hΩunit : IsOpen Ωunit := hΩ.preimage Smap.continuous
  have hpreRect : P ⁻¹' (I ×ˢ B) = Iunit ×ˢ Bunit := by
    rw [hpreProd, hIpre, hBpre]
  have hpreZero : P ⁻¹' (I ×ˢ (B \ Ω)) =
      Iunit ×ˢ (Bunit \ Ωunit) := by
    rw [hpreProd, hIpre, preimage_sdiff, hBpre]
  /- Recover the actual full-ball L2 class using local zero exterior data. -/
  have hBD : B \ D = B \ Ω := by
    ext x
    simp [D]
  have hzeroRegion : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    simpa [hBD] using hzero
  have hregion := publicWeak_localZero_regionalData hd hs0
    (t₀ - R ^ (2 * s)) t₀ K D B u f hweak
      Metric.isOpen_ball.measurableSet hzeroRegion
  have hphysicalL2 : MemLp u 2
      (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R)) := by
    simpa [centeredCylinder, I, B, Set.univ_inter, backwardInterval] using hregion.1
  have humeasData := hweak.2.2.2.1
  let um : SpaceTime d → ℝ := humeasData.mk u
  have hum : Measurable um := humeasData.measurable_mk
  have huAe : u =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] um :=
    humeasData.ae_eq_mk
  /- Transport the original weak solution and elliptic kernel to the unit cylinder. -/
  have hunitWeakRescaled := IsWeakSolution.rescale hd s hs0 K I D u f hweak
    t₀ x₀ R 1 hR (by norm_num) O
  have hunitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Dunit uunit funit := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (Tmap ⁻¹' I) (Smap ⁻¹' D) uunit funit at hunitWeakRescaled
    rw [hIpre, hDpre] at hunitWeakRescaled
    exact hunitWeakRescaled
  have hpreParent : P ⁻¹' (I ×ˢ D) = Iunit ×ˢ Dunit := by
    rw [hpreProd, hIpre, hDpre]
  have hsourceData := physicalForcedLocalBound_source_budget s t₀ x₀ R hR O
    (I ×ˢ D) f hf H hH hforcingH
  change MemLp funit ⊤ (volume.restrict (P ⁻¹' (I ×ˢ D))) ∧
    (eLpNorm funit ⊤ (volume.restrict (P ⁻¹' (I ×ˢ D)))).toReal ≤ H at hsourceData
  rw [hpreParent] at hsourceData
  have hfUnit : MemLp funit ⊤ (volume.restrict (Iunit ×ˢ Dunit)) := hsourceData.1
  have hforcingUnit : (eLpNorm funit ⊤ (volume.restrict (Iunit ×ˢ Dunit))).toReal ≤ H :=
    hsourceData.2
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) := IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hzeroUnit : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Bunit \ Ωunit))] 0 := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ (B \ Ω)) hzero
    rw [hpreZero] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  have htailAffine := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable hd hs0 1 I
    measurableSet_Ioo u um huAe hum t₀ x₀ R hR O (0 : Space d) (1 / 2) (by norm_num)).1
  have htailPulled := timeAffine_ae_pull t₀ R s hR I htail
  change (∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I),
    tail s (1 / 2) (0 : Space d) (fun z => u (P z)) t =
      tail s (R * (1 / 2 : ℝ)) (Smap 0) u (Tmap t)) at htailAffine
  change (∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I),
    tail s (R / 2) x₀ u (Tmap t) ≤ ENNReal.ofReal H) at htailPulled
  rw [hIpre] at htailAffine htailPulled
  have htailUnit : ∀ᵐ t ∂volume.restrict Iunit,
      tail s (1 / 2) (0 : Space d) uunit t ≤ ENNReal.ofReal H := by
    filter_upwards [htailAffine, htailPulled] with t hEq hAt
    have hcenter : Smap 0 = x₀ := by
      simp only [Smap, spatialAffine_apply, map_zero, smul_zero, add_zero]
    rw [hcenter, mul_one_div] at hEq
    simpa only [uunit, inv_one, one_mul] using hEq.trans_le hAt
  /- Identify the exact physical half-cylinder under the same affine map. -/
  have hhalfTime : Tmap ⁻¹' backwardInterval s t₀ (R / 2) = Ihalf := by
    change timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - (R / 2) ^ (2 * s)) t₀ = Ihalf
    rw [timeAffine_preimage_Ioo]
    have hpow : (R / 2) ^ (2 * s) = R ^ (2 * s) * (1 / 2 : ℝ) ^ (2 * s) := by
      rw [show R / 2 = R * (1 / 2 : ℝ) by ring,
        Real.mul_rpow hR.le (by norm_num)]
    have hRpow : R ^ (2 * s) ≠ 0 :=
      (Real.rpow_pos_of_pos hR _).ne'
    have hleft : (Tmap).symm (t₀ - (R / 2) ^ (2 * s)) =
        -((1 / 2 : ℝ) ^ (2 * s)) := by
      rw [timeAffine_symm_apply, hpow]
      field_simp [hRpow]
      ring
    have hright : (Tmap).symm t₀ = 0 := by
      simp [Tmap, timeAffine_symm_apply]
    change Ioo (Tmap.symm (t₀ - (R / 2) ^ (2 * s))) (Tmap.symm t₀) = Ihalf
    rw [hleft, hright]
  have hballHalf : Smap ⁻¹' Metric.ball x₀ (R / 2) = Bhalf := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 2 : ℝ)
    have hrad : R * (1 / 2 : ℝ) = R / 2 := by ring
    have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
      simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
    rw [hcenter, hrad] at h
    exact h
  have hpreHalf : P ⁻¹'
      centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2) =
        Ihalf ×ˢ Bhalf := by
    rw [centeredCylinder, hpreProd, hhalfTime]
    simp [hballHalf]
  let Q := centeredCylinder s (univ : Set (Space d)) t₀ x₀ R
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod (isOpen_univ.inter isOpen_ball).measurableSet
  have hpreQ : P ⁻¹' Q = Iunit ×ˢ Bunit := by
    simpa only [Q, centeredCylinder, univ_inter, I, B] using hpreRect
  have hMap : Measure.map P (volume.restrict (P ⁻¹' Q)) =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) • volume.restrict Q :=
    spacetimeAffine_map_restrict t₀ x₀ R s hR O Q hQ
  have hLpMap : MemLp u 2 (Measure.map P (volume.restrict (P ⁻¹' Q))) := by
    rw [hMap]
    exact hphysicalL2.smul_measure ENNReal.ofReal_ne_top
  have hLpPull : MemLp (fun z => u (P z)) 2 (volume.restrict (P ⁻¹' Q)) :=
    hLpMap.comp_of_map P.continuous.measurable.aemeasurable
  have hL2unit : eLpNorm uunit 2 (volume.restrict (Iunit ×ˢ Bunit)) =
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) * eLpNorm u 2 (volume.restrict Q) := by
    have hNorm := (spacetime_eLpNorm_affine_of_memLp t₀ x₀ R s hR O Q hQ u 2 hLpPull).2
    change eLpNorm (fun z => u (P z)) 2 (volume.restrict (P ⁻¹' Q)) = _ at hNorm
    rw [hpreQ, invExponent_two, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le] at hNorm
    simpa only [uunit, inv_one, one_mul,
      show -((d : ℝ) + 2 * s) * (1 / 2) = -(d : ℝ) / 2 - s by ring] using hNorm
  have hAunit : (eLpNorm uunit 2
      (volume.restrict (Iunit ×ˢ Bunit))).toReal =
        R ^ (-(d : ℝ) / 2 - s) * A := by
    dsimp [A]
    rw [hL2unit, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Real.rpow_pos_of_pos hR _).le]
  /- Apply the actual all-order signed unit theorem with its derived source budget. -/
  have hunitBound := hunit Ωunit hΩunit (rescaleKernel K s t₀ x₀ R hR O) hKunit
    uunit funit hunitWeak hzeroUnit hfUnit H hH hforcingUnit htailUnit
  have hphysicalBound : ∀ᵐ z ∂volume.restrict (Ihalf ×ˢ Bhalf),
      |u (P z)| ≤ C * (R ^ (-(d : ℝ) / 2 - s) * A + H) := by
    filter_upwards [hunitBound] with z hz
    change |uunit z| ≤ C *
      ((eLpNorm uunit 2 (volume.restrict (Iunit ×ˢ Bunit))).toReal + H) at hz
    rw [hAunit] at hz
    simpa only [uunit, inv_one, one_mul] using hz
  have hphysicalBound' : ∀ᵐ z ∂volume.restrict (P ⁻¹'
      centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2)),
      |u (P z)| ≤ C * (R ^ (-(d : ℝ) / 2 - s) * A + H) := by
    rw [hpreHalf]
    exact hphysicalBound
  have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O
    (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2)) hphysicalBound'
  filter_upwards [hpush] with z hz
  change |u (P (P.symm z))| ≤ C * (R ^ (-(d : ℝ) / 2 - s) * A + H) at hz
  rw [P.apply_symm_apply] at hz
  exact hz

end MathLeanDirichletHeatKernelBounds.Internal.Interior



/-! A stationary natural-carrier profile with an actual bounded-domain source
is a public weak solution. The source is only required to be essentially
bounded on the spatial domain; no global profile energy is assumed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem naturalForcing_test_domain_mono
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D E : Set (Space d)}
    {φ φt : SpaceTime d → ℝ} (hDE : D ⊆ E)
    (hφ : IsWeakTestFunction s I D φ φt) :
    IsWeakTestFunction s I E φ φt := by
  refine ⟨hφ.1, ?_, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2⟩
  exact ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Subset.rfl) (compl_subset_compl.mpr hDE)) hφ.2.1

/-- A continuous stationary profile with buffered regional energy and a finite
linear weighted tail satisfies the public weak equation with any source that
is essentially bounded on its bounded open domain. The equation is assumed
only against actual signed zero-exterior energy tests. -/
theorem natural_stationary_isWeakSolution_of_energyForm_eq_source
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (f : Space d → ℝ)
    (hf : MemLp f ⊤ ((volume : Measure (Space d)).restrict D))
    (hform : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
        (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2) := by
  obtain ⟨L, hL, hDL⟩ := hbD.subset_ball_lt 1 (0 : Space d)
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hL1pos : 0 < L + 1 := by linarith only [hLpos]
  let U : Set (Space d) := ball 0 (L + 1)
  have hLU : ball (0 : Space d) L ⊆ U := ball_subset_ball (by linarith)
  have hDU : D ⊆ U := hDL.trans hLU
  have huBig := huLocal (L + 1) hL1pos
  have huDU : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume hDU),
      (fractionalEnergy_mono s u hDU (Subset.rfl)).trans_lt huBig.2.2⟩
  have hclosure : closure D ⊆ U := by
    intro x hx
    have hxL := closure_mono hDL hx
    have hxnorm := mem_closedBall.mp (closure_ball_subset_closedBall hxL)
    exact mem_ball.mpr (lt_of_le_of_lt hxnorm (by linarith))
  intro a b hab
  let I : Set ℝ := Ioo a b
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have htimevol : ((volume : Measure ℝ).restrict I) univ < ⊤ := measure_lt_top _ _
  have hfProd : MemLp (fun z : SpaceTime d => f z.2) ⊤ (μI.prod μD) :=
    hf.comp_snd μI
  have hfMeas : AEStronglyMeasurable (fun z : SpaceTime d => f z.2)
      (volume.restrict (I ×ˢ D)) := by
    simpa only [spacetime_restrict_eq_prod I D] using hfProd.aestronglyMeasurable
  have hnorms := energyRepresentative_mixedNorms D (a := a) (b := b)
    (fun z : SpaceTime d => u z.2)
    (fun _ : ℝ => huDU.2.1.toLp u)
    continuousOn_const (fun _ _ => ⟨huDU.2.1, rfl⟩)
  have henergy : (∫⁻ t in I, fractionalEnergy s D U u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top huDU.2.2 htimevol
  have htail : (∫⁻ t in I, weightedTailNorm s u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hutail htimevol
  refine ⟨isOpen_Ioo, hD, hbD,
    (hucont.measurable.comp measurable_snd).aestronglyMeasurable.restrict,
    hfMeas, hnorms.1, hnorms.2, ⟨U, isOpen_ball, hclosure, henergy⟩, htail, ?_⟩
  intro φ φt hφ
  have htime := stationary_publicTest_time_pairing_eq_zero hd hs0 hs1 hab
    D hD hbD u huDU.2.1 φ φt hφ
  have hφL : IsWeakTestFunction s I (ball (0 : Space d) L) φ φt :=
    naturalForcing_test_domain_mono hDL hφ
  have hpair := natural_stationary_publicTest_pair_integrable hd hs0 hlower hupper
    K0 hK u hucont huLocal hutail L hLpos a b hab hφL
  have hφRestrict : MemLp φ 2 (volume.restrict (I ×ˢ D)) :=
    hφ.1.1.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hφProd : MemLp (fun z : SpaceTime d => φ z) 2 (μI.prod μD) := by
    simpa only [spacetime_restrict_eq_prod I D] using hφRestrict
  have hφOne : MemLp (fun z : SpaceTime d => φ z) 1 (μI.prod μD) :=
    hφProd.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsourceProd : Integrable (fun z : SpaceTime d => f z.2 * φ z) (μI.prod μD) :=
    hfProd.integrable_mul hφOne
  have hsource : Integrable (fun z : SpaceTime d => f z.2 * φ z)
      (volume.restrict (I ×ˢ D)) := by
    simpa only [spacetime_restrict_eq_prod I D] using hsourceProd
  have hsourceIter : (∫ t in I, ∫ x in D, f x * φ (t, x)) =
      ∫ z, f z.2 * φ z ∂volume.restrict (I ×ˢ D) := by
    calc
      _ = ∫ z, f z.2 * φ z ∂(μI.prod μD) := (integral_prod _ hsourceProd).symm
      _ = ∫ z, f z.2 * φ z ∂volume.restrict (I ×ˢ D) := by
        rw [spacetime_restrict_eq_prod I D]
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hEsource : (fun t => energyForm (fun _ : ℝ => K0) t u
      (fun x => φ (t, x))) =ᵐ[volume.restrict I]
      (fun t => ∫ x in D, f x * φ (t, x)) := by
    filter_upwards [hv] with t ht
    have hrep := energyForm_congr_ae (fun _ : ℝ => K0) t
      (Filter.EventuallyEq.rfl : u =ᵐ[volume] u) ht.symm
    have htestD : (fun x => φ (t, x)) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) :=
      ht.symm.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (Space d)))
          (s := D)))
    have hsourceRep : (∫ x in D, f x * φ (t, x)) =
        ∫ x in D, f x * (Hs.toL2 s (v t : Hs d s)) x := by
      apply integral_congr_ae
      filter_upwards [htestD] with x hx
      exact congrArg (fun y : ℝ => f x * y) hx
    exact hrep.trans ((hform (v t)).trans hsourceRep.symm)
  have henergySource :
      (∫ t in I, energyForm (fun _ : ℝ => K0) t u (fun x => φ (t, x))) =
        ∫ z, f z.2 * φ z ∂volume.restrict (I ×ˢ D) := by
    calc
      _ = ∫ t in I, ∫ x in D, f x * φ (t, x) := integral_congr_ae hEsource
      _ = ∫ z, f z.2 * φ z ∂volume.restrict (I ×ˢ D) := hsourceIter
  refine ⟨htime.1, hsource, hpair, ?_⟩
  rw [htime.2, henergySource]
  simpa only [neg_zero, zero_add] using hsourceIter.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational



/-! All-order forced signed Dirichlet pointwise bounds for stationary natural
profiles. Source measurability and norms remain restricted to the actual domain. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem naturalForcedLocalBound_stationary_source
    {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hIfinite : (volume : Measure ℝ) I < ⊤)
    (_hDfinite : (volume : Measure (Space d)) D < ⊤)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D)) :
    MemLp (fun z : SpaceTime d => f z.2) ⊤ (volume.restrict (I ×ˢ D)) ∧
      (eLpNorm (fun z : SpaceTime d => f z.2) ⊤
        (volume.restrict (I ×ˢ D))).toReal ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  have hfProd := hf.comp_snd ((volume : Measure ℝ).restrict I)
  have hfTime : MemLp (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hfProd
  have hfBound : ∀ᵐ x ∂volume.restrict D,
      ‖f x‖ ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
    simpa only [toReal_eLpNorm] using hx
  have hbound : ∀ᵐ z ∂volume.restrict (I ×ˢ D),
      ‖f z.2‖ ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)).restrict D)).ae hfBound
  have hENN : eLpNorm (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (I ×ˢ D)) ≤
        ENNReal.ofReal (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    have h := eLpNorm_le_of_ae_bound (p := ⊤) hfTime.aestronglyMeasurable hbound
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  exact ⟨hfTime, hreal.trans_eq (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)⟩

/-- Actual forced signed natural-carrier Dirichlet local pointwise bound.
The structural constant precedes the domain, kernel, geometry and both raw data. -/
theorem elliptic_natural_stationary_forced_dirichlet_local_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      ∀ f : Space d → ℝ,
      MemLp f ⊤ (volume.restrict (Ω ∩ ball x₀ R)) →
      (∀ p : HsZero d s (Ω ∩ ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in Ω ∩ ball x₀ R, f y * (Hs.toL2 s (p : Hs d s)) y) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R \ Ω)] 0 →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ x ∈ ball x₀ (R / 2),
        |u x| ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal +
            (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal +
            R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball x₀ R))).toReal) := by
  obtain ⟨C, hC, hphysical⟩ :=
    publicWeak_physical_forced_signed_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK x₀ R hR u hucont huLocal hutail f hf hform hzeroSpace
  have hhalf : 0 < R / 2 := div_pos hR (by norm_num)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hfullTime : (0 : ℝ) - R ^ (2 * s) < 0 := sub_neg.mpr hRpow
  have hDopen : IsOpen (Ω ∩ ball x₀ R) := hΩ.inter isOpen_ball
  have hDbounded : Bornology.IsBounded (Ω ∩ ball x₀ R) :=
    isBounded_ball.subset inter_subset_right
  have hweak : IsWeakSolution s (fun _ => K0) (backwardInterval s 0 R)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2) := by
    change IsWeakSolution s (fun _ => K0) (Ioo (0 - R ^ (2 * s)) 0)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)
    exact natural_stationary_isWeakSolution_of_energyForm_eq_source
      hd hs0 hs1 hlambda hLambda K0 hK u hucont huLocal hutail
      (Ω ∩ ball x₀ R) hDopen hDbounded f hf hform (0 - R ^ (2 * s)) 0 hfullTime
  have hzero : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict
      (backwardInterval s 0 R ×ˢ (ball x₀ R \ Ω))] 0 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict (backwardInterval s 0 R))
      (ν := (volume : Measure (Space d)).restrict (ball x₀ R \ Ω))).ae hzeroSpace
  have htail : tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hutail x₀ (R / 2) hhalf
  have hsourceData := naturalForcedLocalBound_stationary_source
    (backwardInterval s 0 R) (Ω ∩ ball x₀ R)
    (by simpa only [backwardInterval] using (measure_Ioo_lt_top :
      (volume : Measure ℝ) (Ioo (0 - R ^ (2 * s)) 0) < ⊤))
    hDbounded.measure_lt_top f hf
  have hfTime : MemLp (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (backwardInterval s 0 R ×ˢ (Ω ∩ ball x₀ R))) := hsourceData.1
  let H : ℝ := (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal +
    R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball x₀ R))).toReal
  have hH : 0 ≤ H := add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg hRpow.le ENNReal.toReal_nonneg)
  have hforcingHeight : R ^ (2 * s) *
      (eLpNorm (fun z : SpaceTime d => f z.2) ⊤
        (volume.restrict (backwardInterval s 0 R ×ˢ (Ω ∩ ball x₀ R)))).toReal ≤ H :=
    (mul_le_mul_of_nonneg_left hsourceData.2 hRpow.le).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have htailRealHeight : (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤ H :=
    le_add_of_nonneg_right (mul_nonneg hRpow.le ENNReal.toReal_nonneg)
  have htailHeight : ∀ᵐ t ∂volume.restrict (backwardInterval s 0 R),
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) t ≤ ENNReal.ofReal H := by
    apply Filter.Eventually.of_forall
    intro t
    change tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 ≤ ENNReal.ofReal H
    exact (le_of_eq (ENNReal.ofReal_toReal htail.ne).symm).trans
      (ENNReal.ofReal_le_ofReal htailRealHeight)
  have hbound := hphysical Ω hΩ (fun _ => K0) hK 0 x₀ R hR
    (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)
    hweak hzero hfTime H hH hforcingHeight htailHeight
  change ∀ᵐ z ∂volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 x₀ (R / 2)),
      |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
        (eLpNorm (fun z : SpaceTime d => u z.2) 2
          (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H)
    at hbound
  obtain ⟨L, hL, hballL⟩ :=
    (isBounded_ball : Bornology.IsBounded (ball x₀ R)).subset_ball_lt
      (0 : ℝ) (0 : Space d)
  have huL2 : MemLp u 2 (volume.restrict (ball x₀ R)) :=
    (huLocal L hL).2.1.mono_measure (Measure.restrict_mono_set volume hballL)
  have hnorm : (eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal =
        R ^ s * (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal := by
    simpa only [centeredCylinder, univ_inter] using
      eLpNorm_stationary_two_backwardInterval_toReal s 0 R hR (ball x₀ R)
        u huL2.aestronglyMeasurable
  have hfactor : R ^ (-(d : ℝ) / 2 - s) * R ^ s =
      R ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hboundProd : ∀ᵐ z ∂volume.restrict
      (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
      |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal + H) := by
    have hb : ∀ᵐ z ∂volume.restrict
        (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
        |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
          (eLpNorm (fun z : SpaceTime d => u z.2) 2
            (volume.restrict
              (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H) := by
      simpa only [centeredCylinder, univ_inter] using hbound
    filter_upwards [hb] with z hz
    rw [hnorm, ← mul_assoc, hfactor] at hz
    exact hz
  have htimeNe : (volume : Measure ℝ).restrict (backwardInterval s 0 (R / 2)) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, backwardInterval, Real.volume_Ioo]
    rw [show (0 : ℝ) - (0 - (R / 2) ^ (2 * s)) = (R / 2) ^ (2 * s) by ring]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hhalf _)).ne'
  let : NeZero ((volume : Measure ℝ).restrict (backwardInterval s 0 (R / 2))) :=
    ⟨htimeNe⟩
  obtain ⟨_, hslice⟩ :=
    Filter.Eventually.exists (ae_slices_of_ae_spacetime_restrict hboundProd)
  let A : ℝ := C * (R ^ (-(d : ℝ) / 2) *
    (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal + H)
  have heq : (fun x => max |u x| A) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x₀ (R / 2))] (fun _ => A) := by
    filter_upwards [hslice] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (hucont.abs.continuousOn.sup continuousOn_const) continuousOn_const
  refine ⟨htail, ?_⟩
  intro x hx
  simpa only [A, H, add_assoc] using (max_eq_right_iff.mp (hevery hx))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic



/-! All-order signed forced Dirichlet weighted boundedness. The local PDE
estimate is applied to the original signed profile; only the numeric iteration
function is its absolute value. Sources remain restricted to the actual domain. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem nfsdwb_form_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (u f : Space d → ℝ)
    {E D : Set (Space d)} (hED : E ⊆ D) (hD : MeasurableSet D)
    (hform : ∀ p : HsZero d s D,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    ∀ p : HsZero d s E,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in E, f x * (Hs.toL2 s (p : Hs d s)) x := by
  intro p
  have hcoe : (HsZero.mono s hED p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have h : energyForm K 0 u (Hs.toL2 s (p : Hs d s)) =
      ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x := by
    simpa only [hcoe] using hform (HsZero.mono s hED p)
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ D \ E →
      f x * (Hs.toL2 s (p : Hs d s)) x = 0 := by
    filter_upwards [ae_imp_of_ae_restrict (HsZero.exterior_ae_zero s E p)] with x hx hxd
    have hpzero : (Hs.toL2 s (p : Hs d s)) x = 0 := hx hxd.2
    rw [hpzero, mul_zero]
  exact h.trans (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hD.nullMeasurableSet hED hz)

private theorem nfsdwb_norm_two_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have he : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem nfsdwb_local_l2_bound
    {d : ℕ} {s : ℝ} (u : Space d → ℝ)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (Q L A : ℝ) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hunit : Integrable u (volume.restrict (ball (0 : Space d) 1)))
    (hmass : (∫ x in ball (0 : Space d) 1, |u x|) ≤ Q * L)
    (z : Space d) (r : ℝ)
    (hball : ball z r ⊆ ball (0 : Space d) 1)
    (hheight : ∀ x ∈ ball z r, |u x| ≤ A) :
    (eLpNorm u 2 (volume.restrict (ball z r))).toReal ≤
      Real.sqrt Q * Real.sqrt (A * L) := by
  have h2 : MemLp u 2 (volume.restrict (ball z r)) :=
    (hlocal 1 zero_lt_one).2.1.mono_measure (Measure.restrict_mono_set volume hball)
  have h1 : Integrable (fun x => |u x|) (volume.restrict (ball z r)) :=
    hunit.abs.mono_measure (Measure.restrict_mono_set volume hball)
  have hmassLocal : (∫ x in ball z r, |u x|) ≤ Q * L := by
    apply le_trans _ hmass
    exact setIntegral_mono_set hunit.abs (Eventually.of_forall fun x => abs_nonneg (u x))
      (Eventually.of_forall fun x hx => hball hx)
  have hsquare : (∫ x in ball z r, (u x) ^ 2) ≤
      A * (∫ x in ball z r, |u x|) := by
    have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball z r),
        (u x) ^ 2 ≤ A * |u x| := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hh := mul_le_mul_of_nonneg_right (hheight x hx) (abs_nonneg (u x))
      simpa only [← pow_two, sq_abs] using hh
    have hi := integral_mono_ae h2.integrable_sq (h1.const_mul A) hpoint
    rw [integral_const_mul] at hi
    exact hi
  have hsq : (eLpNorm u 2 (volume.restrict (ball z r))).toReal ^ 2 ≤ Q * (A * L) := by
    rw [nfsdwb_norm_two_sq u h2]
    calc
      _ ≤ A * (∫ x in ball z r, |u x|) := hsquare
      _ ≤ A * (Q * L) := mul_le_mul_of_nonneg_left hmassLocal hA
      _ = Q * (A * L) := by ring
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hQ] at hroot
  exact hroot

/-- A signed natural-carrier forced Dirichlet solution is bounded on B(0,3/4)
by its linear weighted norm plus the actual restricted source infinity norm.
The positive constant precedes the domain, kernel, raw profile and source. -/
theorem elliptic_natural_stationary_forced_signed_dirichlet_weighted_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      ∀ f : Space d → ℝ,
      MemLp f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1)) →
      (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in Ω ∩ ball (0 : Space d) 1, f y * (Hs.toL2 s (p : Hs d s)) y) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball (0 : Space d) 1 \ Ω)] 0 →
      ∀ x ∈ ball (0 : Space d) (3 / 4),
        |u x| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1))).toReal) := by
  obtain ⟨Q, hQ, hCompare⟩ :=
    weighted_tail_local_mass_and_tail_comparisons_exists hd hs0
  obtain ⟨Cu, hCu, hUpper⟩ :=
    elliptic_natural_stationary_forced_dirichlet_local_pointwise_bound_exists
      hd hs0 hs1 hlambda hLambda
  let S : ℝ := Real.sqrt Q + Q * (2 : ℝ) ^ (d : ℝ) + 1
  have hQP : 0 ≤ Q * (2 : ℝ) ^ (d : ℝ) :=
    mul_nonneg hQ.le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hS : 0 < S := by
    dsimp only [S]
    linarith only [Real.sqrt_nonneg Q, hQP]
  have hCuPos : 0 < Cu := lt_of_lt_of_le zero_lt_one hCu
  let C0 : ℝ := Cu * S
  have hC0 : 0 < C0 := mul_pos hCuPos hS
  obtain ⟨C, hC, hIterate⟩ := continuous_ball_sup_radius_iteration_exists d hd C0 hC0
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK u hucont huLocal hutail f hf hform hzero x₀ hx₀
  let N : ℝ := (weightedTailNorm s u).toReal
  let F : ℝ := (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball (0 : Space d) 1))).toReal
  let L : ℝ := N + F
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := add_nonneg hN hF
  have hNL : N ≤ L := le_add_of_nonneg_right hF
  have hFL : F ≤ L := le_add_of_nonneg_left hN
  obtain ⟨hunit, hmassN, hTail⟩ := hCompare u hucont.measurable.aemeasurable hutail
  have hmass : (∫ x in ball (0 : Space d) 1, |u x|) ≤ Q * L :=
    hmassN.trans (mul_le_mul_of_nonneg_left hNL hQ.le)
  let v : Space d → ℝ := fun y => |u (x₀ + y)|
  have hvcont : Continuous v := (hucont.comp (continuous_const.add continuous_id)).abs
  have hx₀norm : ‖x₀‖ < (3 / 4 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hx₀
  have hchild : ∀ rho sigma A : ℝ,
      (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 → 0 ≤ A →
      (∀ y ∈ ball (0 : Space d) (sigma / 4), v y ≤ A) →
      ∀ y ∈ closedBall (0 : Space d) (rho / 4),
        v y ≤ C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (A * L) +
          ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + 0) := by
    intro rho sigma A hrho hrs hsigma hA hheight y hy
    let r : ℝ := (sigma - rho) / 8
    let z : Space d := x₀ + y
    have hr : 0 < r := div_pos (sub_pos.mpr hrs) (by norm_num)
    have hrhalf : 0 < r / 2 := div_pos hr (by norm_num)
    have hrLe : r ≤ 1 := by dsimp only [r]; linarith only [hrho, hsigma]
    have hrhalfLe : r / 2 ≤ 1 := by dsimp only [r]; linarith only [hrho, hsigma]
    have hynorm : ‖y‖ ≤ rho / 4 := by
      simpa only [mem_closedBall, dist_zero_right] using hy
    have hzy : dist z x₀ ≤ rho / 4 := by
      simpa only [z, dist_eq_norm, add_sub_cancel_left] using hynorm
    have hzunit : ‖z‖ ≤ 1 := by
      have ht := norm_add_le x₀ y
      change ‖x₀ + y‖ ≤ 1
      linarith only [ht, hx₀norm, hynorm, hrs, hsigma]
    have hballShift : ball z r ⊆ ball x₀ (sigma / 4) := by
      intro w hw
      have hwz := mem_ball.mp hw
      have ht := dist_triangle w z x₀
      apply mem_ball.mpr
      dsimp only [r] at hwz
      linarith only [ht, hwz, hzy, hrs]
    have hballUnit : ball z r ⊆ ball (0 : Space d) 1 := by
      intro w hw
      have hwx := mem_ball.mp (hballShift hw)
      have ht := dist_triangle w x₀ (0 : Space d)
      have hx := hx₀norm
      rw [← dist_zero_right x₀] at hx
      apply mem_ball.mpr
      linarith only [ht, hwx, hx, hsigma]
    have hheightLocal : ∀ w ∈ ball z r, |u w| ≤ A := by
      intro w hw
      have hwx := mem_ball.mp (hballShift hw)
      have hshift : w - x₀ ∈ ball (0 : Space d) (sigma / 4) := by
        simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hwx
      have ha := hheight (w - x₀) hshift
      simpa [v, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ha
    have hDE : Ω ∩ ball z r ⊆ Ω ∩ ball (0 : Space d) 1 := by
      intro w hw
      exact ⟨hw.1, hballUnit hw.2⟩
    have hformLocal := nfsdwb_form_restrict (fun _ : ℝ => K0) u f hDE
      (hΩ.measurableSet.inter measurableSet_ball) hform
    have hzeroLocal : u =ᵐ[(volume : Measure (Space d)).restrict (ball z r \ Ω)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (by intro w hw; exact ⟨hballUnit hw.1, hw.2⟩) hzero
    have hsourceMeasure : (volume : Measure (Space d)).restrict (Ω ∩ ball z r) ≤
        volume.restrict (Ω ∩ ball (0 : Space d) 1) :=
      Measure.restrict_mono_set volume hDE
    have hfLocal : MemLp f ⊤ (volume.restrict (Ω ∩ ball z r)) :=
      hf.mono_measure hsourceMeasure
    have hsourceNormLocal : (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal ≤ F :=
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hsourceMeasure)
    have upperData := hUpper Ω hΩ K0 hK z r hr u hucont huLocal hutail
      f hfLocal hformLocal hzeroLocal
    have hpde := upperData.2 z (mem_ball_self hrhalf)
    have hnorm := nfsdwb_local_l2_bound u huLocal Q L A hQ.le hA
      hunit hmass z r hballUnit hheightLocal
    have htN := (hTail z hzunit (r / 2) hrhalf hrhalfLe).2.1
    have ht : (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal ≤
        Q * (r / 2) ^ (-(d : ℝ)) * L :=
      htN.trans (mul_le_mul_of_nonneg_left hNL
        (mul_nonneg hQ.le (Real.rpow_pos_of_pos hrhalf _).le))
    have htailScale : (r / 2) ^ (-(d : ℝ)) =
        (2 : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    rw [htailScale] at ht
    let X : ℝ := r ^ (-(d : ℝ) / 2) * Real.sqrt (A * L)
    let Y : ℝ := r ^ (-(d : ℝ)) * L
    have hX : 0 ≤ X := mul_nonneg (Real.rpow_pos_of_pos hr _).le (Real.sqrt_nonneg _)
    have hY : 0 ≤ Y := mul_nonneg (Real.rpow_pos_of_pos hr _).le hL
    have hfirst : r ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball z r))).toReal ≤ Real.sqrt Q * X := by
      have hh := mul_le_mul_of_nonneg_left hnorm (Real.rpow_pos_of_pos hr (-(d : ℝ) / 2)).le
      convert hh using 1; dsimp only [X]; ring
    have hsecond : (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal ≤
        (Q * (2 : ℝ) ^ (d : ℝ)) * Y := by
      convert ht using 1; dsimp only [Y, L]; ring
    have hsourcePower : r ^ (2 * s) ≤ 1 :=
      Real.rpow_le_one hr.le hrLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0.le)
    have hunitPower : 1 ≤ r ^ (-(d : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hrLe (neg_nonpos.mpr (Nat.cast_nonneg d))
    have hLY : L ≤ Y := by
      simpa only [Y, one_mul] using mul_le_mul_of_nonneg_right hunitPower hL
    have hthird : r ^ (2 * s) *
        (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal ≤ Y := by
      have hscaled : r ^ (2 * s) *
          (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal ≤
          (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsourcePower ENNReal.toReal_nonneg
      exact hscaled.trans (hsourceNormLocal.trans (hFL.trans hLY))
    have hcoeff1 : Real.sqrt Q ≤ S := by dsimp only [S]; linarith only [hQP]
    have hcoeff2 : Q * (2 : ℝ) ^ (d : ℝ) + 1 ≤ S := by
      dsimp only [S]
      linarith only [Real.sqrt_nonneg Q]
    change |u z| ≤ C0 * (X + Y + 0)
    calc
      |u z| ≤ Cu * (r ^ (-(d : ℝ) / 2) *
          (eLpNorm u 2 (volume.restrict (ball z r))).toReal +
          (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal +
          r ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball z r))).toReal) := hpde
      _ ≤ Cu * (Real.sqrt Q * X + (Q * (2 : ℝ) ^ (d : ℝ)) * Y + Y) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hfirst hsecond) hthird) hCuPos.le
      _ = Cu * (Real.sqrt Q * X + (Q * (2 : ℝ) ^ (d : ℝ) + 1) * Y) := by ring
      _ ≤ Cu * (S * X + S * Y) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hX)
          (mul_le_mul_of_nonneg_right hcoeff2 hY)) hCuPos.le
      _ = C0 * (X + Y + 0) := by dsimp only [C0]; ring
  have hvbound := hIterate v L 0 hvcont.continuousOn
    (fun y _ => abs_nonneg (u (x₀ + y))) hL le_rfl hchild (0 : Space d)
      (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
  simpa only [v, add_zero, L, N, F] using hvbound

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
