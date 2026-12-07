/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.HomogeneousPathWeightedTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffMixedInfinityPath
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffDomainPivotBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.Holder

/-! Weighted testing of a spatially localized homogeneous weak solution in every positive
dimension. The original mixed norm bounds the localized energy path in `L∞_t L²_x`. See
`DirichletHeatKernelBounds.tex`, lines 579–606. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private instance homogeneousNestedBalance_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance homogeneousNestedBalance_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance homogeneousNestedBalance_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance homogeneousNestedBalance_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

-- Transport equality of L² vectors before taking their representatives. This
-- keeps the restricted norm and the inherited energy-space instances opaque.
private theorem homogeneousNestedBalance_inclusion_rep {d : ℕ} {s : ℝ}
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

private theorem homogeneousNestedBalance_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v w : HsZero d s E) (u : Space d → ℝ)
    (hw : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    T.pivot (T.inclusion w) v = ∫ x in E, u x * energyTestRep v x := by
  have hv := homogeneousNestedBalance_inclusion_rep T hT v (energyTestRep v)
    (energyTestRep_spec hE v).1.symm
  have hw' := homogeneousNestedBalance_inclusion_rep T hT w u hw
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw', hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private theorem homogeneousNestedBalance_multiplier_rep {d : ℕ} {s : ℝ}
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

private theorem homogeneousNestedBalance_mul_square {a b c : ℝ} (h : b = a * c) :
    a * b = a ^ 2 * c := by
  rw [h]
  ring

private theorem homogeneousNestedBalance_integral_mul_neg (μ : Measure ℝ)
    (ζ g f : ℝ → ℝ) (h : g =ᵐ[μ] (fun t => -f t)) :
    (∫ t, ζ t * g t ∂μ) = -(∫ t, ζ t * f t ∂μ) := by
  calc
    _ = ∫ t, -(ζ t * f t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with t ht
      rw [ht, mul_neg]
    _ = _ := integral_neg _

private theorem homogeneousNestedBalance_interval_mul_neg {c e : ℝ} (hce : c ≤ e)
    (χ g f : ℝ → ℝ)
    (h : g =ᵐ[volume.restrict (Ioo c e)] (fun t => -f t)) :
    (∫ t in c..e, χ t * g t) = -(∫ t in c..e, χ t * f t) := by
  rw [intervalIntegral.integral_of_le hce, intervalIntegral.integral_of_le hce]
  exact homogeneousNestedBalance_integral_mul_neg (volume.restrict (Ioc c e)) χ g f
    (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc h)

private theorem homogeneousNestedBalance_pivot_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (v : V) : T.pivot (0 : H) v = 0 := by
  rw [HilbertTriple.pivot_apply, inner_zero_left]

private theorem homogeneousNestedBalance_tensor_scalar {t t' g e z f : ℝ}
    (ht : t = t') (hg : g = -e) (hz : z = 0)
    (heq : -t' + e = f) : -t = g + z + f := by
  rw [ht, hg, hz]
  linarith only [heq]

private theorem homogeneousNestedBalance_tensor_identity {d : ℕ} {s : ℝ}
    {a b : ℝ} {E D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hE : MeasurableSet E) (hED : E ⊆ D)
    (eta : Space d → ℝ)
    (M_E : HsZero d s E →L[ℝ] HsZero d s E)
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    (G g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hWrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v)) :
    ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
      ∀ v : HsZero d s E,
      -(∫ t in Ioo a b, deriv ζ t *
        T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =
        (∫ t in Ioo a b, ζ t * g t v) +
          (∫ t in Ioo a b, ζ t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) +
          (∫ t in Ioo a b, ζ t *
            ∫ x in E, (eta x * f (t, x)) * energyTestRep v x) := by
  intro ζ hζ hc hζI v
  have heq := publicWeak_spatialMultiplier_tensor_identity hu hE
    hED eta M_E hM v ζ hζ hc hζI
  have htime : (∫ t in Ioo a b, deriv ζ t *
      T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =
      ∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hWrep] with t ht
    exact congrArg (fun z : ℝ => deriv ζ t * z)
      (homogeneousNestedBalance_pivot_pair hE T hT v ((W : ℝ → HsZero d s E) t) _ ht)
  have hform : (fun t => g t v) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    filter_upwards [hg, hG] with t hgt hGt
    exact (hgt v).trans (congrArg Neg.neg
      (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl
        (homogeneousNestedBalance_multiplier_rep hE eta M_E hM v))))
  have hgintegral : (∫ t in Ioo a b, ζ t * g t v) =
      -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    exact homogeneousNestedBalance_integral_mul_neg (volume.restrict (Ioo a b)) ζ
      (fun t => g t v)
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) hform
  have hzero : (∫ t in Ioo a b,
      ζ t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) = 0 := by
    simp only [homogeneousNestedBalance_pivot_zero, mul_zero, integral_zero]
  exact homogeneousNestedBalance_tensor_scalar htime hgintegral hzero heq

-- Restrict the ORIGINAL domain norm before constructing the full cutoff U.
private theorem homogeneousNestedBalance_cutoff_energyPath
    {d : ℕ} {s a b : ℝ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    (x₀ : Space d) (R rho theta : ℝ) (hrtheta : rho < theta)
    (hthetaR : theta ≤ R) {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u 0)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (eta : Space d → ℝ) (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2)) :
    let E := Ω ∩ Metric.ball x₀ theta
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∃ U : ParabolicEnergy d s E (Ioo a b),
      U.val.1 = W ∧ ParabolicEnergy.Represents U (fun z => eta z.2 * u z) := by
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ theta
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∃ U : ParabolicEnergy d s E (Ioo a b),
      U.val.1 = W ∧ ParabolicEnergy.Represents U (fun z => eta z.2 * u z)
  intro W hWrep
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ D := by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hthetaR⟩
  -- The original public weak class already contains this finite domain norm.
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have humD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hum.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)
  have hrestrict := mixedLpNorm_spatial_mul_restrict_le ∞ 2 I
    hE.measurableSet hED (fun _ => (1 : ℝ)) measurable_const
    (fun _ _ => by norm_num) u humD
  have hNinner : mixedLpNorm ∞ 2 I E u < ∞ := by
    have hNoriginal : mixedLpNorm ∞ 2 I D u < ∞ := hu.2.2.2.2.2.1
    simpa only [one_mul] using hrestrict.2.trans_lt hNoriginal
  have hzeroInner : u =ᵐ[volume.restrict
      (I ×ˢ (Metric.ball x₀ theta \ Ω))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (prod_mono_right ?_) hzero
    intro x hx
    exact ⟨lt_of_lt_of_le hx.1 hthetaR, hx.2⟩
  have hetaBound : ∀ x, ‖eta x‖ ≤ 1 := by
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2
  have hetaZero : ∀ x, x ∉ Metric.ball x₀ theta → eta x = 0 := by
    intro x hx
    by_contra hne
    have hxs : x ∈ tsupport eta := subset_tsupport eta (Function.mem_support.mpr hne)
    have hxb : dist x x₀ < (rho + theta) / 2 := hsupport hxs
    apply hx
    change dist x x₀ < theta
    linarith only [hxb, hrtheta]
  exact parabolicEnergy_ballCutoff_of_representative
    (s := s) I Ω hΩ.measurableSet x₀ theta u hum hzeroInner
    eta hsmooth.continuous.measurable hetaBound hetaZero W hWrep hNinner

-- The physical equation is consumed here, with an actual raw dual and path.
-- Neither of these is a public premise: the PDE assembly below constructs both.
-- Pullback and sign are purely Hilbert-space operations, independent of HsZero.
private theorem homogeneousNestedBalance_transport
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ}
    (W : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (h : ℝ → H) (p : ℝ → ℝ)
    (hp : (fun t => g t (W t)) =ᵐ[volume.restrict (Ioo a b)] (fun t => -p t))
    (hbal : ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
      IntervalIntegrable (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
      chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
          chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
        (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
          ∫ t in c..e, chi t * g t (W t)) :
    Integrable p (volume.restrict (Ioo a b)) ∧
    ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
      IntervalIntegrable (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
      IntervalIntegrable (fun t => chi t * p t) volume c e ∧
      chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
          chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
          (∫ t in c..e, chi t * p t) =
        ∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2) := by
  have hn : (fun t => -(g t (W t))) =ᵐ[volume.restrict (Ioo a b)] p := by
    filter_upwards [hp] with t ht
    rw [ht, neg_neg]
  have hpInt : Integrable p (volume.restrict (Ioo a b)) :=
    (dualPair_integrable g W).neg.congr hn
  refine ⟨hpInt, ?_⟩
  intro c e hc he hce chi hchi
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hchiInt : IntegrableOn (fun t => chi t * p t) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hchi.continuous.continuousOn
      (IntegrableOn.mono_set
        (show IntegrableOn p (Ioo a b) volume from hpInt) hsub)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hneg := homogeneousNestedBalance_interval_mul_neg hce chi
    (fun t => g t (W t)) p
    (ae_restrict_of_ae_restrict_of_subset hsub hp)
  obtain ⟨hderiv, hend⟩ := hbal c e hc he hce chi hchi
  refine ⟨hderiv, (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hchiInt, ?_⟩
  rw [hneg] at hend
  linarith only [hend]

private theorem homogeneousNestedBalance_tensor_weighted
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (W : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (M : ℝ) (hM : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion (W t)‖ ≤ M)
      (hTensor : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
        ∀ v : V,
        -(∫ t in Ioo a b,
          deriv ζ t * T.pivot
            (T.inclusion (W t)) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v) :
      ∃ h : ℝ → H,
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => T.inclusion (W t)) ∧
        AbsolutelyContinuousOnInterval
          (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
        ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
            IntervalIntegrable
              (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * g t (W t))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e ∧
            η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
              (∫ t in c..e,
                deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                (∫ t in c..e,
                  η t * g t (W t)) +
                ∫ t in c..e, η t * ⟪k t, h t⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hw : HasMixedEnergyTimeDerivative T a b W g k := by
    intro ζ hζ hc hζI v
    let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hζ₂ : MemLp ζ 2 μ :=
      (hζ.continuous.memLp_of_hasCompactSupport hc).mono_measure
        Measure.restrict_le_self
    have hζTop : MemLp ζ ⊤ μ :=
      hζ.continuous.memLp_top_of_hasCompactSupport hc μ
    have hgI : Integrable (fun t => ζ t * g t v) μ := by
      change Integrable (ζ * fun t => E (g t)) μ
      exact memLp_one_iff_integrable.mp
        (hζ₂.mul (E.comp_memLp' (Lp.memLp g)))
    have hkI : Integrable (fun t => ζ t * T.pivot (k t) v) μ := by
      have hp : Integrable (fun t => (E.comp T.pivotCLM) (k t)) μ :=
        (E.comp T.pivotCLM).integrable_comp hk
      change Integrable (ζ * fun t => (E.comp T.pivotCLM) (k t)) μ
      exact memLp_one_iff_integrable.mp
        (hζTop.mul (memLp_one_iff_integrable.mpr hp))
    have hsum :
        (∫ t in Ioo a b, ζ t * (g t + T.pivot (k t)) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v := by
      calc
        _ = ∫ t in Ioo a b,
            (ζ t * g t v + ζ t * T.pivot (k t) v) := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp only [_root_.add_apply]
          ring
        _ = _ := integral_add hgI hkI
    exact (hTensor ζ hζ hc hζI v).trans hsum.symm
  obtain ⟨h, _, hh, hhae, _, _, _, _⟩ :=
    energy_timeTrace_l1H T a b hab W g k hk hw M hM
  have hbound : ∀ᵐ t ∂μ, ‖h t‖ ≤ M := by
    filter_upwards [hhae, hM] with t ht hb
    rw [ht]
    exact hb
  have hmeas : AEStronglyMeasurable h μ :=
    hh.aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hkPair : Integrable (fun t => ⟪k t, h t⟫_ℝ) μ :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_right M hk hmeas hbound
  have hgPair : Integrable
      (fun t => g t (W t)) μ :=
    dualPair_integrable g W
  let ρ : ℝ → ℝ := fun t =>
    g t (W t) + ⟪k t, h t⟫_ℝ
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2
  have hρ : Integrable ρ μ := by
    exact hgPair.add hkPair
  have hρOn : IntegrableOn ρ (Ioo a b) volume := hρ
  have hρI : IntervalIntegrable ρ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hρOn
  have hprimitive : ∀ t ∈ uIcc a b,
      E t = E a + ∫ x in a..t, ρ x := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have hbal := energy_identity_l1H T a b hab W g k hk hw M hM
      h hh hhae a t ⟨le_rfl, hab.le⟩ ht ht.1
    dsimp only [E, ρ] at hbal ⊢
    linarith only [hbal]
  have hAC : AbsolutelyContinuousOnInterval E a b :=
    energyBalance_absolutelyContinuous E ρ hρI hprimitive
  refine ⟨h, hh, hhae, hAC, ?_⟩
  intro c e hc he hce η hη
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hρCE : IntervalIntegrable ρ volume c e := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
    exact IntegrableOn.mono_set (s := Ioo c e) hρOn hsub
  have hprimitiveCE : ∀ t ∈ uIcc c e,
      E t = E c + ∫ x in c..t, ρ x := by
    intro t ht
    rw [uIcc_of_le hce] at ht
    have htAB : t ∈ Icc a b :=
      ⟨hc.1.trans ht.1, ht.2.trans he.2⟩
    have hbal := energy_identity_l1H T a b hab W g k hk hw M hM
      h hh hhae c t hc htAB ht.1
    dsimp only [E, ρ] at hbal ⊢
    linarith only [hbal]
  have hweighted := energyBalance_weighted_identity E ρ hρCE hprimitiveCE η hη
  have hgOn : IntegrableOn
      (fun t => g t (W t)) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) hgPair hsub
  have hkOn : IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) hkPair hsub
  have hηGOn : IntegrableOn
      (fun t => η t * g t (W t))
      (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn
      hgOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hηKOn : IntegrableOn
      (fun t => η t * ⟪k t, h t⟫_ℝ) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn
      hkOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hηG : IntervalIntegrable
      (fun t => η t * g t (W t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηGOn
  have hηK : IntervalIntegrable
      (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηKOn
  have hsplit :
      (∫ t in c..e, η t * ρ t) =
        (∫ t in c..e,
          η t * g t (W t)) +
          ∫ t in c..e, η t * ⟪k t, h t⟫_ℝ := by
    calc
      _ = ∫ t in c..e,
          (η t * g t (W t) +
            η t * ⟪k t, h t⟫_ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp only [ρ]
        ring
      _ = _ := intervalIntegral.integral_add hηG hηK
  refine ⟨hweighted.1, hηG, hηK, ?_⟩
  rw [hsplit] at hweighted
  simpa only [E, add_assoc] using hweighted.2.2

private theorem homogeneousNestedBalance_trace
    {d : ℕ} {s : ℝ}
    {a b : ℝ} (hab : a < b) {D E : Set (Space d)} (hE : IsOpen E)
    (hED : E ⊆ D) {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u 0) (eta : Space d → ℝ) :
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E))),
    T.inclusion = HsZero.toL2DomainCLM s E →
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∀ (M : ℝ),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion ((W : ℝ → HsZero d s E) t)‖ ≤ M) →
    ∀ (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v)) →
    ∀ (g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v))) →
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        IntervalIntegrable (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ t in c..e, chi t * g t ((W : ℝ → HsZero d s E) t) := by
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∀ (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E))),
    T.inclusion = HsZero.toL2DomainCLM s E →
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∀ (M : ℝ),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion ((W : ℝ → HsZero d s E) t)‖ ≤ M) →
    ∀ (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v)) →
    ∀ (g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v))) →
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        IntervalIntegrable (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ t in c..e, chi t * g t ((W : ℝ → HsZero d s E) t)
  intro T hT M_E hM W hWrep M hbound G hG g hg
  have hTensorRaw := homogeneousNestedBalance_tensor_identity hu hE.measurableSet
    hED eta M_E hM T hT W G g hWrep hg hG
  have hTensor : ∀ (ζ : ℝ → ℝ)
      (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hc : HasCompactSupport ζ),
      tsupport ζ ⊆ Ioo a b → ∀ v : HsZero d s E,
      -(∫ t in Ioo a b, deriv ζ t *
        T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =
        (∫ t in Ioo a b, ζ t * g t v) +
          ∫ t in Ioo a b, ζ t *
            T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v := by
    intro ζ hζ hc hζI v
    simpa only [Pi.zero_apply, mul_zero, zero_mul, integral_zero, add_zero] using
      hTensorRaw ζ hζ hc hζI v
  have hk : Integrable
      (fun _ : ℝ => (0 : Lp ℝ 2 (volume.restrict E)))
      (volume.restrict (Ioo a b)) := integrable_zero _ _ _
  have traceData :=
    homogeneousNestedBalance_tensor_weighted
      (V := HsZero d s E) (H := Lp ℝ 2 (volume.restrict E))
      T a b hab W g
      (fun _ : ℝ => (0 : Lp ℝ 2 (volume.restrict E)))
      hk M hbound hTensor
  let h : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose traceData
  have traceSpec := Classical.choose_spec traceData
  have hcont := traceSpec.1
  have hrepT := traceSpec.2.1
  have hAC := traceSpec.2.2.1
  have hbal := traceSpec.2.2.2
  have hrepW : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t)) := by
    filter_upwards [hrepT] with t ht
    have hTapply :
        T.inclusion ((W : ℝ → HsZero d s E) t) =
          HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) := by
      exact (congrArg
        (fun L : HsZero d s E →L[ℝ] Lp ℝ 2 (volume.restrict E) =>
          L ((W : ℝ → HsZero d s E) t)) hT).trans
        (HsZero.toL2DomainCLM_apply s E ((W : ℝ → HsZero d s E) t))
    exact ht.trans hTapply
  refine ⟨h, hcont, hrepW, hAC, ?_⟩
  intro c e hc he hce chi hchi
  have hend := hbal c e hc he hce chi hchi
  refine ⟨hend.1, ?_⟩
  simpa only [inner_zero_left, mul_zero, intervalIntegral.integral_zero, add_zero] using
    hend.2.2.2

-- Evaluate the common all-v raw-dual event at the actual moving multiplier.
private theorem homogeneousNestedBalance_physical_pair
    {d : ℕ} {s a b : ℝ} {E : Set (Space d)} (hE : MeasurableSet E)
    (K : Kernel d) (u : SpaceTime d → ℝ) (eta : Space d → ℝ)
    (M : HsZero d s E →L[ℝ] HsZero d s E)
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    (hWrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (((W : ℝ → HsZero d s E) t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * u (t, x)))
    (G g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      ((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v = energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      ((g : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v = -(((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) (M v))) :
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) volume) ∧
    (fun t => ((g : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) (((W : ℝ → HsZero d s E) t)))
      =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) := by
  have htestRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      energyTestRep (M (((W : ℝ → HsZero d s E) t))) =ᵐ[volume] (fun x => eta x ^ 2 * u (t, x)) :=
        by
    filter_upwards [hWrep] with t ht
    have hv := (energyTestRep_spec hE (((W : ℝ → HsZero d s E) t))).1.trans ht
    exact (homogeneousNestedBalance_multiplier_rep hE eta M hM (((W : ℝ → HsZero d s E) t))).trans
      (hv.mono fun x hx => homogeneousNestedBalance_mul_square hx)
  constructor
  · filter_upwards [hG, htestRep] with t ht hr
    apply ((ht (M (((W : ℝ → HsZero d s E) t)))).1).congr
    have he := ae_pair_difference_product
      (v := fun x => u (t, x)) EventuallyEq.rfl hr
    filter_upwards [he] with z hz
    exact congrArg (fun c : ℝ => c * (K t z.1 z.2).toReal) hz
  · filter_upwards [hg, hG, htestRep] with t hgt hGt hr
    exact (hgt (((W : ℝ → HsZero d s E) t))).trans (congrArg Neg.neg
      (((hGt (M (((W : ℝ → HsZero d s E) t)))).2).trans (energyForm_congr_ae K t EventuallyEq.rfl
        hr)))

private theorem homogeneousNestedBalance_pullback_Hs
    {d : ℕ} {s a b : ℝ} {E : Set (Space d)} :
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
      (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    ∃ g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
        ((g : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v =
          -((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) (M_E v) := by
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
      (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    ∃ g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
        ((g : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v =
          -((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) (M_E v)
  intro M_E G
  let I : Set ℝ := Ioo a b
  let V : Type := HsZero d s E
  let P : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ M_E
  let F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P G
  let g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := -F
  have hF : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      F t v = G t (M_E v) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P G] with t ht v
    calc
      F t v = P (G t) v := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
      _ = G t (M_E v) := rfl
  have hg : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      g t v = -(G t (M_E v)) := by
    filter_upwards [Lp.coeFn_neg F, hF] with t ht hFt v
    exact (congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v) ht).trans
      (congrArg Neg.neg (hFt v))
  exact ⟨g, hg⟩

private theorem homogeneousNestedBalance_given_path_rawDual
    {d : ℕ} {s : ℝ}
    {a b : ℝ} (hab : a < b) {D E : Set (Space d)} (hE : IsOpen E)
    (hED : E ⊆ D) {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u 0) (eta : Space d → ℝ) :
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E))),
    T.inclusion = HsZero.toL2DomainCLM s E →
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∀ (M : ℝ),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion ((W : ℝ → HsZero d s E) t)‖ ≤ M) →
    ∀ (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      ((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v = energyForm K t (fun x => u (t, x)) (energyTestRep
        v)) →
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
        (volume.restrict (Ioo a b ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * u (t, x))) volume) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) (volume.restrict (Ioo a b)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
        IntervalIntegrable
          (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => chi t * energyForm K t
          (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
        Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, chi t * energyForm K t
              (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z := by
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∀ (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E))),
    T.inclusion = HsZero.toL2DomainCLM s E →
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∀ (M : ℝ),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion ((W : ℝ → HsZero d s E) t)‖ ≤ M) →
    ∀ (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (energyTestRep v)) volume ∧
      ((G : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) v = energyForm K t (fun x => u (t, x)) (energyTestRep
        v)) →
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
        (volume.restrict (Ioo a b ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * u (t, x))) volume) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) (volume.restrict (Ioo a b)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
        IntervalIntegrable
          (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => chi t * energyForm K t
          (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
        Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, chi t * energyForm K t
              (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z
  intro T hT M_E hM W hWrep M hbound G hG
  have pullbackData := homogeneousNestedBalance_pullback_Hs
    (d := d) (s := s) (a := a) (b := b) (E := E) M_E G
  let g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose pullbackData
  have hg := Classical.choose_spec pullbackData
  have traceData := homogeneousNestedBalance_trace
    (d := d) (s := s) (a := a) (b := b) (D := D) (E := E) hab hE hED hu eta T hT M_E hM W hWrep M
      hbound G hG g hg
  let h : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose traceData
  have traceSpec := Classical.choose_spec traceData
  have hcont := traceSpec.1
  have hcompat := traceSpec.2.1
  have hAC := traceSpec.2.2.1
  have hbalance := traceSpec.2.2.2
  have pairData := homogeneousNestedBalance_physical_pair
    (d := d) (s := s) (a := a) (b := b) (E := E) hE.measurableSet K u eta M_E hM W hWrep G g hG hg
  have hraw := pairData.1
  have hgpair := pairData.2
  let p : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * u (t, x))
  have hp : (fun t => ((g : ℝ → (HsZero d s E →L[ℝ] ℝ)) t) (((W : ℝ → HsZero d s E) t)))
    =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -p t) := hgpair
  have transportData :=
    homogeneousNestedBalance_transport (V := HsZero d s E)
      (H := Lp ℝ 2 (volume.restrict E)) W g h p hp hbalance
  have hpInt := transportData.1
  have hendpoints := transportData.2
  have hsource : Integrable (fun z : SpaceTime d => (0 : ℝ) * eta z.2 ^ 2 * u z)
      (volume.restrict (Ioo a b ×ˢ E)) := by
    simp only [zero_mul]
    exact integrable_zero _ _ _
  refine ⟨h, hcont, hcompat, hsource, hAC, hraw, hpInt, ?_⟩
  intro c e hc he hce chi hchi
  have endpointData := hendpoints c e hc he hce chi hchi
  have hderiv := endpointData.1
  have hphysical := endpointData.2.1
  have heq := endpointData.2.2
  have hsPhysical : Integrable
      (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
      (volume.restrict (Ioo c e ×ˢ E)) := by
    simp only [mul_zero, zero_mul]
    exact integrable_zero _ _ _
  refine ⟨hderiv, hphysical, hsPhysical, ?_⟩
  simpa only [mul_zero, zero_mul, integral_zero, add_zero] using heq


private theorem homogeneousNestedBalance_actualPDE
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R rho sigma theta : ℝ) (hR : 0 < R)
    (hhalf : R / 2 ≤ rho) (hrs : rho < sigma) (hsR : sigma ≤ R)
    (hrtheta : rho < theta) (hthetas : theta < sigma)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (lambda Lambda : ℝ) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u 0)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (eta : Space d → ℝ) (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2)) :
    let E := Ω ∩ Metric.ball x₀ theta
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∃ (U : ParabolicEnergy d s E (Ioo a b))
      (h : ℝ → Lp ℝ 2 (volume.restrict E)),
      U.val.1 = W ∧
      ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
        (volume.restrict (Ioo a b ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * u (t, x))) volume) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) (volume.restrict (Ioo a b)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
        IntervalIntegrable
          (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => chi t * energyForm K t
          (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
        Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, chi t * energyForm K t
              (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z := by
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ theta
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∀ (M_E : HsZero d s E →L[ℝ] HsZero d s E),
    (∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) →
    ∀ (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b))),
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x))) →
    ∃ (U : ParabolicEnergy d s E (Ioo a b))
      (h : ℝ → Lp ℝ 2 (volume.restrict E)),
      U.val.1 = W ∧
      ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
      ContinuousOn h (Icc a b) ∧
      (h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
      Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
        (volume.restrict (Ioo a b ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * u (t, x))) volume) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) (volume.restrict (Ioo a b)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
        IntervalIntegrable
          (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => chi t * energyForm K t
          (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
        Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, chi t * energyForm K t
              (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
          (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z
  intro M_E hM W hWrep
  have hthetaR : theta ≤ R := hthetas.le.trans hsR
  have hrho : 0 ≤ rho := le_trans (half_pos hR).le hhalf
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hED : E ⊆ Ω ∩ Metric.ball x₀ R := by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hthetaR⟩
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  clear_value T
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have humD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hum.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)
  have humE : AEStronglyMeasurable u (volume.restrict (I ×ˢ E)) :=
    humD.mono_measure (Measure.restrict_mono
      (prod_mono_right hED) le_rfl)
  have hrestrict := mixedLpNorm_spatial_mul_restrict_le ∞ 2 I
    hE.measurableSet hED (fun _ => (1 : ℝ)) measurable_const
    (fun _ _ => by norm_num) u humD
  have hNinner : mixedLpNorm ∞ 2 I E u < ∞ := by
    have hNoriginal : mixedLpNorm ∞ 2 I D u < ∞ := hu.2.2.2.2.2.1
    simpa only [one_mul] using hrestrict.2.trans_lt hNoriginal
  have hetaBound : ∀ x, ‖eta x‖ ≤ 1 := by
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2
  have hPivot := cutoffDomainPivotBound_actualAE T hT W u humE eta
    hsmooth.continuous.measurable hetaBound hWrep hNinner
  have energyData := homogeneousNestedBalance_cutoff_energyPath
    hΩ x₀ R rho theta hrtheta hthetaR hu hzero eta hsmooth hrange hsupport W hWrep
  let U : ParabolicEnergy d s E I := Classical.choose energyData
  have energySpec := Classical.choose_spec energyData
  have hfirst := energySpec.1
  have hUrep := energySpec.2
  have rawDualData := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R sigma theta hR (hhalf.trans hrs.le)
    (hrho.trans hrtheta.le) hthetas hsR E hE (Subset.refl E)
    K u 0 hu hzero hTail2 K hK hlambda hLambda
  let G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose rawDualData
  have hG := Classical.choose_spec rawDualData
  have givenData := homogeneousNestedBalance_given_path_rawDual hab hE hED
    hu eta T hT M_E hM W hWrep
    (mixedLpNorm ∞ 2 I E u).toReal hPivot G hG
  let h : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose givenData
  have hh := Classical.choose_spec givenData
  exact ⟨U, h, hfirst, hUrep, hh⟩

/-- Homogeneous specialization with constants and the same cutoff/multiplier
chosen before PDE data. One actual cutoff path and one continuous trace give
all weighted closed-subinterval balances. The original R/2 real tail-L²
hypothesis remains explicit. There is no restriction relating d and 2s. -/
theorem publicWeak_homogeneous_nestedBallCutoff_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    :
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
        ∃ M : Hs d s →L[ℝ] Hs d s,
          (∀ v : Hs d s,
            (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
              (fun x => eta x * Hs.toL2 s v x)) ∧
        ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u 0 →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            let I := Ioo a b
            let E := Ω ∩ Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
              (W : Lp (HsZero d s E) 2 (volume.restrict I))
              (U : ParabolicEnergy d s E I)
              (h : ℝ → Lp ℝ 2 (volume.restrict E)),
              (∀ v : HsZero d s E, (M_E v : Hs d s) = M (v : Hs d s)) ∧
              (∀ v : HsZero d s E,
                (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
              (∀ᵐ t ∂volume.restrict I,
                (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
                  =ᵐ[volume] (fun x => eta x * u (t, x))) ∧
              U.val.1 = W ∧
              ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
              ContinuousOn h (Icc a b) ∧
              (h =ᵐ[volume.restrict I]
                (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
              Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
                (volume.restrict (I ×ˢ E)) ∧
              AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
              (∀ᵐ t ∂volume.restrict I,
                Integrable (energyIntegrand K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * u (t, x))) volume) ∧
              Integrable (fun t => energyForm K t (fun x => u (t, x))
                (fun x => eta x ^ 2 * u (t, x))) (volume.restrict I) ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
                IntervalIntegrable
                  (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
                IntervalIntegrable (fun t => chi t * energyForm K t
                  (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
                Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
                  (volume.restrict (Ioo c e ×ˢ E)) ∧
                chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                    chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                    (∫ t in c..e, chi t * energyForm K t
                      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
                  (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                    ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z := by
  have factoryData := publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  let C : ℝ := Classical.choose factoryData
  have Cdata := Classical.choose_spec factoryData
  have hC := Cdata.1
  let CE : ℝ := Classical.choose Cdata.2
  have CEdata := Classical.choose_spec Cdata.2
  have hCE := CEdata.1
  have hfactory := CEdata.2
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
  have hsupport : tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) :=
    heta.2.2.2.2.1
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
    hsupport, hsupport', hlip, M, hM.1, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u hu hzero hTail2
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ theta
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  change ∃ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
              (W : Lp (HsZero d s E) 2 (volume.restrict I))
              (U : ParabolicEnergy d s E I)
              (h : ℝ → Lp ℝ 2 (volume.restrict E)),
              (∀ v : HsZero d s E, (M_E v : Hs d s) = M (v : Hs d s)) ∧
              (∀ v : HsZero d s E,
                (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
              (∀ᵐ t ∂volume.restrict I,
                (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
                  =ᵐ[volume] (fun x => eta x * u (t, x))) ∧
              U.val.1 = W ∧
              ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
              ContinuousOn h (Icc a b) ∧
              (h =ᵐ[volume.restrict I]
                (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
              Integrable (fun z => (0 : ℝ) * eta z.2 ^ 2 * u z)
                (volume.restrict (I ×ˢ E)) ∧
              AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
              (∀ᵐ t ∂volume.restrict I,
                Integrable (energyIntegrand K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * u (t, x))) volume) ∧
              Integrable (fun t => energyForm K t (fun x => u (t, x))
                (fun x => eta x ^ 2 * u (t, x))) (volume.restrict I) ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
                IntervalIntegrable
                  (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
                IntervalIntegrable (fun t => chi t * energyForm K t
                  (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
                Integrable (fun z : SpaceTime d => chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z)
                  (volume.restrict (Ioo c e ×ˢ E)) ∧
                chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                    chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                    (∫ t in c..e, chi t * energyForm K t
                      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
                  (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                    ∫ z in Ioo c e ×ˢ E, chi z.1 * (0 : ℝ) * eta z.2 ^ 2 * u z
  have multiplierData := hM.2.2 a b hab Ω hΩ K u 0 hu hzero
  let M_E : HsZero d s E →L[ℝ] HsZero d s E := Classical.choose multiplierData
  have hME := Classical.choose_spec multiplierData
  let W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hME.2.2.2.2
  have hWspec := Classical.choose_spec hME.2.2.2.2
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)) := hWspec.1
  have pdeData := homogeneousNestedBalance_actualPDE
    hd hs0 hs1 x₀ R rho sigma theta hR hhalf hrs hsR hrtheta hthetas
    a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u hu hzero hTail2
    eta hsmooth hrange hsupport M_E hME.1 W hWrep
  let U : ParabolicEnergy d s E (Ioo a b) := Classical.choose pdeData
  have afterU := Classical.choose_spec pdeData
  let h : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose afterU
  have endData := Classical.choose_spec afterU
  have hfirst := endData.1
  have hUrep := endData.2.1
  have hh := endData.2.2
  exact ⟨M_E, W, U, h, hME.2.2.1, hME.1, hWrep, hfirst, hUrep, hh⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
