/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedDerivativeWeightedTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative

/-! Weighted testing with a nested spatial cutoff. The same multiplier localizes both the energy
path and the dual action, and time mollification avoids requiring an L² time derivative. See
`DirichletHeatKernelBounds.tex`, lines 579–606. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private instance nestedBalance_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance nestedBalance_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance nestedBalance_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance nestedBalance_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

-- Transport equality of L² vectors before taking their representatives. This
-- keeps the restricted norm and the inherited energy-space instances opaque.
private theorem nestedBalance_inclusion_rep {d : ℕ} {s : ℝ}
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

private theorem nestedBalance_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v w : HsZero d s E) (u : Space d → ℝ)
    (hw : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    T.pivot (T.inclusion w) v = ∫ x in E, u x * energyTestRep v x := by
  have hv := nestedBalance_inclusion_rep T hT v (energyTestRep v)
    (energyTestRep_spec hE v).1.symm
  have hw' := nestedBalance_inclusion_rep T hT w u hw
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw', hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private theorem nestedBalance_multiplier_rep {d : ℕ} {s : ℝ}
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

private theorem nestedBalance_mul_square {a b c : ℝ} (h : b = a * c) :
    a * b = a ^ 2 * c := by
  rw [h]
  ring

private theorem nestedBalance_integral_mul_neg (μ : Measure ℝ)
    (ζ g f : ℝ → ℝ) (h : g =ᵐ[μ] (fun t => -f t)) :
    (∫ t, ζ t * g t ∂μ) = -(∫ t, ζ t * f t ∂μ) := by
  calc
    _ = ∫ t, -(ζ t * f t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with t ht
      rw [ht, mul_neg]
    _ = _ := integral_neg _

private theorem nestedBalance_interval_mul_neg {c e : ℝ} (hce : c ≤ e)
    (χ g f : ℝ → ℝ)
    (h : g =ᵐ[volume.restrict (Ioo c e)] (fun t => -f t)) :
    (∫ t in c..e, χ t * g t) = -(∫ t in c..e, χ t * f t) := by
  rw [intervalIntegral.integral_of_le hce, intervalIntegral.integral_of_le hce]
  exact nestedBalance_integral_mul_neg (volume.restrict (Ioc c e)) χ g f
    (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc h)

private theorem nestedBalance_endpoint_scalar {δ derivative g form k source physical : ℝ}
    (heq : δ = derivative + g + k + source)
    (hg : g = -form) (hk : k = 0) (hs : source = physical) :
    δ + form = derivative + physical := by
  rw [hg, hk, hs] at heq
  linarith only [heq]

private theorem nestedBalance_pivot_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (v : V) : T.pivot (0 : H) v = 0 := by
  rw [HilbertTriple.pivot_apply, inner_zero_left]

private theorem nestedBalance_tensor_scalar {t t' g e z f : ℝ}
    (ht : t = t') (hg : g = -e) (hz : z = 0)
    (heq : -t' + e = f) : -t = g + z + f := by
  rw [ht, hg, hz]
  linarith only [heq]

private theorem nestedBalance_tensor_identity {d : ℕ} {s : ℝ}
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
      (nestedBalance_pivot_pair hE T hT v ((W : ℝ → HsZero d s E) t) _ ht)
  have hform : (fun t => g t v) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    filter_upwards [hg, hG] with t hgt hGt
    exact (hgt v).trans (congrArg Neg.neg
      (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl
        (nestedBalance_multiplier_rep hE eta M_E hM v))))
  have hgintegral : (∫ t in Ioo a b, ζ t * g t v) =
      -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    exact nestedBalance_integral_mul_neg (volume.restrict (Ioo a b)) ζ
      (fun t => g t v)
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) hform
  have hzero : (∫ t in Ioo a b,
      ζ t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) = 0 := by
    simp only [nestedBalance_pivot_zero, mul_zero, integral_zero]
  exact nestedBalance_tensor_scalar htime hgintegral hzero heq

private theorem nestedBalance_actual_cutoff_pairing {d : ℕ} {s a b : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E) {K : Kernel d} {u : SpaceTime d → ℝ}
    {eta : Space d → ℝ} {M_E : HsZero d s E →L[ℝ] HsZero d s E}
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    {G F : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    (hWrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E, F t v = G t (M_E v)) :
    let I := Ioo a b
    let g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := -F
    let form : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * u (t, x))
    ((fun t => g t ((W : ℝ → HsZero d s E) t)) =ᵐ[volume.restrict I] fun t => -form t) ∧
    (∀ᵐ t ∂volume.restrict I, Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * u (t, x))) volume) ∧ Integrable form (volume.restrict I) := by
  intro I g form
  -- The common raw-dual event can be evaluated at the moving vector M_E(W(t)).
  have htestRep : ∀ᵐ t ∂volume.restrict I,
      energyTestRep (M_E ((W : ℝ → HsZero d s E) t)) =ᵐ[volume]
        (fun x => eta x ^ 2 * u (t, x)) := by
    filter_upwards [hWrep] with t ht
    have hv := (energyTestRep_spec hE ((W : ℝ → HsZero d s E) t)).1.trans ht
    exact (nestedBalance_multiplier_rep hE eta M_E hM ((W : ℝ → HsZero d s E)
      t)).trans
      (hv.mono fun x hx => nestedBalance_mul_square hx)
  have hpair : (fun t => F t ((W : ℝ → HsZero d s E) t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) := by
    filter_upwards [hF, hG, htestRep] with t hFt hGt ht
    exact (hFt ((W : ℝ → HsZero d s E) t)).trans (((hGt (M_E ((W : ℝ → HsZero d s E) t))).2).trans
      (energyForm_congr_ae K t EventuallyEq.rfl ht))
  have hgpair : (fun t => g t ((W : ℝ → HsZero d s E) t)) =ᵐ[volume.restrict I]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) := by
    filter_upwards [Lp.coeFn_neg F, hpair] with t ht hpFt
    exact (congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L ((W : ℝ → HsZero d s E) t)) ht).trans
      (congrArg Neg.neg hpFt)
  have hrawPairs : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) volume := by
    filter_upwards [hG, htestRep] with t ht hr
    apply ((ht (M_E ((W : ℝ → HsZero d s E) t))).1).congr
    have he := ae_pair_difference_product
      (v := fun x => u (t, x)) EventuallyEq.rfl hr
    filter_upwards [he] with z hz
    exact congrArg (fun c : ℝ => c * (K t z.1 z.2).toReal) hz
  have hformInt := (dualPair_integrable F W).congr hpair
  exact ⟨hgpair, hrawPairs, hformInt⟩

/-- The cutoff and its ambient multiplier are selected before time, domain,
kernel and solution data. The continuous trace belongs to the produced eta*u
path; no all-time trace or initial value of the original representative is
asserted. The original R/2 tail is used to construct the actual raw dual.

All ordered closed subintervals and all C¹ time weights share this same path
and this same trace. Both physical form integrabilities and the absolute
physical source pairing are conclusions. -/
theorem publicWeak_nestedBallCutoff_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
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
              Integrable (fun z => f z * eta z.2 ^ 2 * u z)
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
                Integrable (fun z : SpaceTime d => chi z.1 * f z * eta z.2 ^ 2 * u z)
                  (volume.restrict (Ioo c e ×ˢ E)) ∧
                chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                    chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                    (∫ t in c..e, chi t * energyForm K t
                      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
                  (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                    ∫ z in Ioo c e ×ˢ E, chi z.1 * f z * eta z.2 ^ 2 * u z := by
  obtain ⟨C, hC, CE, _hCE, hCutoff⟩ := publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  refine ⟨(4 / 3 : ℝ) * C, mul_pos (by norm_num) hC, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsR theta
  have hrho : 0 ≤ rho := le_trans (half_pos hR).le hhalf
  have hrtheta : rho < theta := by dsimp [theta]; linarith only [hrs]
  have hthetas : theta < sigma := by dsimp [theta]; linarith only [hrs]
  have hthetaR : theta ≤ R := hthetas.le.trans hsR
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hLipschitz, M, hM⟩ :=
    hCutoff x₀ rho theta R hrho hrtheta hthetaR hR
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
    exact hLipschitz
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, M, hM.1, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hN
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ theta
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hthetaR⟩
  obtain ⟨M_E, hME⟩ := hM.2.2 a b hab Ω hΩ K u f hu hzero
  obtain ⟨W, hWrep, hQm, _hW⟩ := hME.2.2.2.2
  obtain ⟨G, hG⟩ := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R sigma theta hR (hhalf.trans hrs.le)
    (hrho.trans hrtheta.le) hthetas hsR E hE (Subset.refl E)
    K u f hu hzero hTail2 K hK hlambda hLambda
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
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have htensor := nestedBalance_tensor_identity hu hE.measurableSet hED
    eta M_E hME.1 T hT W G g hWrep hg hG
  have hfcut := mixedLpNorm_spatial_mul_restrict_le q r I hE.measurableSet hED
    eta hsmooth.continuous.measurable (fun x _ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2)
    f hu.2.2.2.2.1
  have hNcut : mixedLpNorm q r I E (fun z => eta z.2 * f z) < ∞ :=
    hfcut.2.trans_lt hN
  obtain ⟨h, U, φ, hfirst, hφrep, hcont, hcompat, hsource, hAC, hbalance⟩ :=
    mixed_derivative_weighted_energy_test_on_subinterval
      ⟨hs0, hs1⟩ hds q r hq hr hgap a b hab E hE.measurableSet hbE T hT
      (fun z => eta z.2 * f z) hfcut.1 hNcut g (fun _ => 0) (integrable_zero _ _ _) W htensor
  have hUrep : ParabolicEnergy.Represents U (fun z => eta z.2 * u z) :=
    ParabolicEnergy.represents_of_fst_eq U W hfirst _ hQm hWrep
  have hφQ : φ =ᵐ[volume.restrict (I ×ˢ univ)] (fun z => eta z.2 * u z) :=
    EnergyIntersection.representatives_ae_eq (parabolicEnergyInclusion d s E) hφrep hUrep
  have hφE : φ =ᵐ[volume.restrict (I ×ˢ E)] (fun z => eta z.2 * u z) :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ E)) hφQ
  have hsourceAE : (fun z : SpaceTime d => (eta z.2 * f z) * φ z) =ᵐ[
      volume.restrict (I ×ˢ E)] (fun z => f z * eta z.2 ^ 2 * u z) := by
    filter_upwards [hφE] with z hz
    rw [hz]
    ring
  have hsourcePhysical := hsource.congr hsourceAE
  obtain ⟨hgpair, hrawPairs, hformInt⟩ :=
    nestedBalance_actual_cutoff_pairing hE.measurableSet hME.1 W hWrep hG hF
  refine ⟨M_E, W, U, h, hME.2.2.1, hME.1, hWrep, hfirst, hUrep,
    hcont, hcompat, hsourcePhysical, hAC, hrawPairs, hformInt, ?_⟩
  intro c e hc he hce chi hchi
  have hsub : Ioo c e ⊆ I := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hend := hbalance c e hc he hce chi hchi
  have hderiv := hend.1
  have hsourceWeighted := hend.2.2.2.1
  have hendpoint := hend.2.2.2.2
  have hphysicalInt : IntervalIntegrable (fun t => chi t * energyForm K t
      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 <|
      IntegrableOn.continuousOn_mul_of_subset hchi.continuous.continuousOn
        (hformInt.mono_measure (Measure.restrict_mono hsub le_rfl))
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hgIntegral : (∫ t in c..e, chi t * g t ((W : ℝ → HsZero d s E) t)) =
      -(∫ t in c..e, chi t * energyForm K t
        (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) :=
    nestedBalance_interval_mul_neg hce chi
      (fun t => g t ((W : ℝ → HsZero d s E) t))
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x)))
      (ae_restrict_of_ae_restrict_of_subset hsub hgpair)
  have hsAE : (fun z : SpaceTime d => chi z.1 * ((eta z.2 * f z) * φ z)) =ᵐ[
      volume.restrict (Ioo c e ×ˢ E)]
      (fun z => chi z.1 * f z * eta z.2 ^ 2 * u z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono hsub Subset.rfl) hsourceAE] with z hz
    exact (congrArg (fun w : ℝ => chi z.1 * w) hz).trans (by ring)
  have hsPhysical := hsourceWeighted.congr hsAE
  have hsIntegral := integral_congr_ae hsAE
  have hkIntegral : (∫ t in c..e, chi t * ⟪(0 : Lp ℝ 2 (volume.restrict E)), h t⟫_ℝ) = 0 := by
    simp only [inner_zero_left, mul_zero, intervalIntegral.integral_zero]
  exact ⟨hderiv, hphysicalInt, hsPhysical,
    nestedBalance_endpoint_scalar hendpoint hgIntegral hkIntegral hsIntegral⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
