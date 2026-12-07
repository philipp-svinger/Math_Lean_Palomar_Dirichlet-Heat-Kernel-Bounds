/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting

/-! The shifted tensor equation for one supplied
cutoff and its actual multiplier and continuous trace. The dual term retains
the original kernel acting on the original solution, not a shifted PDE. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal InnerProductSpace

private instance givenLevelTensor_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance givenLevelTensor_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance givenLevelTensor_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance givenLevelTensor_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

private theorem givenLevel_energyIntegrand_congr_right
    {d : ℕ} (K : Kernel d) (t : ℝ) (u v w : Space d → ℝ)
    (hvw : v =ᵐ[volume] w) :
    energyIntegrand K t u v =ᵐ[volume] energyIntegrand K t u w := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae hvw hvw] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

private theorem givenLevel_multiplier_rep {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (eta : Space d → ℝ) (M : HsZero d s E →L[ℝ] HsZero d s E)
    (hM : ∀ v : HsZero d s E,
      (Hs.toL2 s (M v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
    (v : HsZero d s E) :
    energyTestRep (M v) =ᵐ[volume] (fun x => eta x * energyTestRep v x) := by
  exact (energyTestRep_spec hE (M v)).1.trans
    ((hM v).trans ((energyTestRep_spec hE v).1.symm.mono
      fun x hx => congrArg (fun y : ℝ => eta x * y) hx))

private theorem givenLevel_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (z : Lp ℝ 2 (volume.restrict E)) (u : Space d → ℝ)
    (hz : (z : Space d → ℝ) =ᵐ[volume.restrict E] u) (v : HsZero d s E) :
    T.pivot z v = ∫ x in E, u x * energyTestRep v x := by
  have he : T.inclusion v = HsZero.toL2Domain s E v :=
    (congrArg (fun L : HsZero d s E →L[ℝ] Lp ℝ 2 (volume.restrict E) => L v) hT).trans
      (HsZero.toL2DomainCLM_apply s E v)
  have hv : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] energyTestRep v := by
    rw [he]
    exact (LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (v : Hs d s))).trans
      (ae_restrict_of_ae (energyTestRep_spec hE v).1.symm)
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz, hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

/-- Construct the negative pullback of the original raw kernel action and
its shifted tensor equation for the given cutoff. The supplied multiplier
and continuous unshifted trace are actual objects; no shifted equation,
initial trace, or global energy assumption on the original solution is used. -/
theorem publicWeak_givenCutoff_level_tensor
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R sigma theta : ℝ) (hR : 0 < R)
    (hhalf : R / 2 ≤ sigma) (htheta : 0 ≤ theta)
    (hts : theta < sigma) (hsigmaR : sigma ≤ R)
    {lambda Lambda : ℝ} (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b))) :
    let E := Ω ∩ Metric.ball x₀ theta
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∀ (eta : Space d → ℝ) (_hη : Measurable eta)
      (_hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
      (M_E : HsZero d s E →L[ℝ] HsZero d s E)
      (_hM : ∀ v : HsZero d s E,
        (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * Hs.toL2 s (v : Hs d s) x))
      (h : ℝ → Lp ℝ 2 (volume.restrict E))
      (_hcont : ContinuousOn h (Icc a b))
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x)))
      (k : ℝ),
      ∃ (cE : Lp ℝ 2 (volume.restrict E))
        (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
        (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
        hlevel = (fun t => h t - cE) ∧
        ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (fun x => eta x * energyTestRep v x)) volume ∧
          g t v = -energyForm K t (fun x => u (t, x))
            (fun x => eta x * energyTestRep v x)) ∧
        ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
          (_hζc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b → ∀ v : HsZero d s E,
          -(∫ t in Ioo a b, deriv ζ t *
            (energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)).pivot (hlevel t) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            (∫ t in Ioo a b, ζ t * ∫ x in E, (eta x * f (t, x)) * energyTestRep v x) := by
  intro E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  intro eta hη hηrange M_E hM h hcont htrace k
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ Ω ∩ Metric.ball x₀ R := fun x hx =>
    ⟨hx.1, Metric.ball_subset_ball (hts.le.trans hsigmaR) hx.2⟩
  have rawExists := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R sigma theta hR hhalf htheta hts hsigmaR E hE Subset.rfl
    K u f hu hzero hTail2 K hK hlambda hLambda
  refine rawExists.elim ?_
  intro G hG
  let V : Type := HsZero d s E
  let P : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ M_E
  let F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P G
  let g : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := -F
  have hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      F t v = G t (M_E v) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := V →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P G] with t ht v
    exact congrArg (fun L : V →L[ℝ] ℝ => L v) ht
  have hg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      g t v = -(G t (M_E v)) := by
    filter_upwards [Lp.coeFn_neg F, hF] with t ht hFt v
    exact (congrArg (fun L : V →L[ℝ] ℝ => L v) ht).trans (congrArg Neg.neg (hFt v))
  have hphysical : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) volume ∧
      g t v = -energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x) := by
    filter_upwards [hg, hG] with t hgt hGt
    intro v
    have hrep := givenLevel_multiplier_rep hE.measurableSet eta M_E hM v
    have hpair := givenLevel_energyIntegrand_congr_right K t
      (fun x => u (t, x)) (energyTestRep (M_E v))
      (fun x => eta x * energyTestRep v x) hrep
    refine ⟨((hGt (M_E v)).1).congr hpair, ?_⟩
    exact (hgt v).trans (congrArg Neg.neg
      (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl hrep)))
  have shiftedExists := givenCutoff_level_trace hd hs0 hs1 a b hab E hE hbE
    eta hη hηrange k u h hcont htrace
  refine shiftedExists.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel shifted
  refine ⟨cE, hlevel, g, shifted.1, shifted.2.1, shifted.2.2.1,
    shifted.2.2.2.1, shifted.2.2.2.2.1, hphysical, ?_⟩
  intro ζ hζ hζc hζI v
  let T := energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have heq := publicWeak_spatialMultiplier_tensor_identity hu hE.measurableSet
    hED eta M_E hM v ζ hζ hζc hζI
  have htime : (∫ t in Ioo a b, deriv ζ t * T.pivot (h t) v) =
      ∫ t in Ioo a b, deriv ζ t * ∫ x in E, (eta x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [htrace] with t ht
    exact congrArg (fun r : ℝ => deriv ζ t * r)
      (givenLevel_pivot_pair hE.measurableSet T hT (h t) _ ht v)
  have hgintegral : (∫ t in Ioo a b, ζ t * g t v) =
      -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    calc
      _ = ∫ t in Ioo a b, -(ζ t * energyForm K t (fun x => u (t, x))
          (fun x => eta x * energyTestRep v x)) := by
        apply integral_congr_ae
        filter_upwards [hphysical] with t ht
        rw [(ht v).2, mul_neg]
      _ = _ := integral_neg _
  have hshift := shifted.2.2.2.2.2 ζ hζ hζI v
  have hleft := hshift.trans (congrArg Neg.neg htime)
  calc
    _ = -(∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x) := hleft
    _ = -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) +
          (∫ t in Ioo a b, ζ t * ∫ x in E, (eta x * f (t, x)) * energyTestRep v x) := by
      linarith only [heq]
    _ = _ := congrArg (fun r : ℝ => r +
      (∫ t in Ioo a b, ζ t * ∫ x in E, (eta x * f (t, x)) * energyTestRep v x)) hgintegral.symm

end MathLeanDirichletHeatKernelBounds.Internal.Interior
