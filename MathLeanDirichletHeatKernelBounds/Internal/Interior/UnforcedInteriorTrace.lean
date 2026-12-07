/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Topology.ContinuousOn
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NestedRegionalKernelDual
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMultiplierTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith

/-! Continuous original interior traces for the actual unforced public equation.
A natural nested cutoff path has an actual square-integrable dual derivative:
the original raw energy dual is pulled back by the same cutoff multiplier.
Hilbert-triple trace existence then applies without any Sobolev dimension
restriction. Spatial restriction recovers the original unshifted trace.
No mixed-source testing theorem or supplied trace is used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal InnerProductSpace

private theorem unforcedTrace_inclusion_rep {d : ℕ} {s : ℝ}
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

private theorem unforcedTrace_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v w : HsZero d s E) (u : Space d → ℝ)
    (hw : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u) :
    T.pivot (T.inclusion w) v = ∫ x in E, u x * energyTestRep v x := by
  have hv := unforcedTrace_inclusion_rep T hT v (energyTestRep v)
    (energyTestRep_spec hE v).1.symm
  have hw' := unforcedTrace_inclusion_rep T hT w u hw
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw', hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

/-- The zero-source tensor equation is already an L²-dual distributional
identity for the actual cutoff path. All three represented objects here are
constructed from the original weak solution by the public theorem below. -/
private theorem unforcedTrace_timeDerivative {d : ℕ} {s : ℝ}
    {a b : ℝ} {E D : Set (Space d)} {K : Kernel d}
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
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
    HasEnergyTimeDerivative T (Ioo a b) W g := by
  intro ζ hζ hc hζI v
  have heq := publicWeak_spatialMultiplier_tensor_identity hu hE hED
    eta M_E hM v ζ hζ hc hζI
  simp only [mul_zero, zero_mul, integral_zero] at heq
  have htime : (∫ t in Ioo a b, deriv ζ t *
      T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =
      ∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hWrep] with t ht
    exact congrArg (fun z : ℝ => deriv ζ t * z)
      (unforcedTrace_pivot_pair hE T hT v ((W : ℝ → HsZero d s E) t) _ ht)
  have hmult : energyTestRep (M_E v) =ᵐ[volume]
      (fun x => eta x * energyTestRep v x) :=
    (energyTestRep_spec hE (M_E v)).1.trans
      ((hM v).trans ((energyTestRep_spec hE v).1.symm.mono
        fun x hx => congrArg (fun z : ℝ => eta x * z) hx))
  have hform : (fun t => g t v) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => -energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    filter_upwards [hg, hG] with t hgt hGt
    exact (hgt v).trans (congrArg Neg.neg
      (((hGt (M_E v)).2).trans (energyForm_congr_ae K t EventuallyEq.rfl hmult)))
  have hgintegral : (∫ t in Ioo a b, ζ t * g t v) =
      -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := by
    calc
      _ = ∫ t in Ioo a b, -(ζ t * energyForm K t (fun x => u (t, x))
          (fun x => eta x * energyTestRep v x)) := by
        apply integral_congr_ae
        filter_upwards [hform] with t ht
        rw [ht, mul_neg]
      _ = _ := integral_neg _
  have hscalar (A B : ℝ) (h : -A + B = 0) : -A = -B := by
    linarith only [h]
  calc
    _ = -(∫ t in Ioo a b, deriv ζ t *
        ∫ x in E, (eta x * u (t, x)) * energyTestRep v x) := congrArg Neg.neg htime
    _ = -(∫ t in Ioo a b, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => eta x * energyTestRep v x)) := hscalar _ _ heq
    _ = _ := hgintegral.symm

/-- Construct the actual negative pullback in an abstract inner-product carrier.
The normed-space structure is inherited from this same inner-product structure,
matching the Hilbert-triple and zero-exterior consumers. Lipschitz composition
then supplies the actual representative without a concrete dual-module bridge. -/
private theorem unforcedTrace_negative_pullback_exists
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure ℝ) (M : V →L[ℝ] V)
    (G : Lp (V →L[ℝ] ℝ) 2 μ) :
    ∃ g : Lp (V →L[ℝ] ℝ) 2 μ,
      ∀ᵐ t ∂μ, ∀ v : V, g t v = -(G t (M v)) := by
  let pullback : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ M
  let F : Lp (V →L[ℝ] ℝ) 2 μ :=
    pullback.lipschitzWith.compLp (map_zero pullback) G
  have hFraw : (F : ℝ → (V →L[ℝ] ℝ)) =ᵐ[μ]
      (fun t => pullback ((G : ℝ → (V →L[ℝ] ℝ)) t)) :=
    LipschitzWith.coeFn_compLp pullback.lipschitzWith (map_zero pullback) G
  refine ⟨-F, ?_⟩
  filter_upwards [Lp.coeFn_neg F, hFraw] with t hneg hFt v
  have hFv : F t v = G t (M v) := by
    calc
      F t v = pullback (G t) v :=
        congrArg (fun L : V →L[ℝ] ℝ => L v) hFt
      _ = G t (M v) := rfl
  exact (congrArg (fun L : V →L[ℝ] ℝ => L v) hneg).trans
    (congrArg Neg.neg hFv)

/-- An unforced actual public weak solution has a unique continuous original
spatial `L²` trace on every separated interior ball, for every `0 < s < 1`.
No dimension restriction, forcing-duality hypothesis, or supplied trace is
needed. Equality to the original representative is asserted only at almost
every interior time; uniqueness holds at every closed trace time. -/
theorem publicWeak_unforced_interior_continuous_trace_exists_unique
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R rho : ℝ) (hR : 0 < R)
    (hRrho : R / 2 ≤ rho) (hrhoR : rho < R)
    (a b : ℝ) (hab : a < b)
    (lambda Lambda : ℝ) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0))
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b))) :
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ rho)),
      ContinuousOn H (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ rho)]
          (fun x => u (t, x))) ∧
      ∀ H' : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ rho)),
        ContinuousOn H' (Icc a b) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (H' t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ rho)]
            (fun x => u (t, x))) →
        ∀ t ∈ Icc a b, H' t = H t := by
  let I : Set ℝ := Ioo a b
  let sigma : ℝ := (rho + R) / 2
  let theta : ℝ := (rho + 3 * sigma) / 4
  have hrho0 : 0 < rho := (half_pos hR).trans_le hRrho
  have hrs : rho < sigma := by dsimp only [sigma]; linarith only [hrhoR]
  have hsR : sigma ≤ R := by dsimp only [sigma]; linarith only [hrhoR]
  have hrtheta : rho < theta := by dsimp only [theta]; linarith only [hrs]
  have hthetaSigma : theta < sigma := by dsimp only [theta]; linarith only [hrs]
  have hthetaR : theta ≤ R := hthetaSigma.le.trans hsR
  let E : Set (Space d) := univ ∩ Metric.ball x₀ theta
  have hE : IsOpen E := isOpen_univ.inter Metric.isOpen_ball
  have hED : E ⊆ Metric.ball x₀ R := by
    intro x hx
    exact Metric.ball_subset_ball hthetaR hx.2
  have hBE : Metric.ball x₀ rho ⊆ E := by
    intro x hx
    exact ⟨mem_univ x, Metric.ball_subset_ball hrtheta.le hx⟩
  have hu0 : IsWeakSolution s K I (univ ∩ Metric.ball x₀ R) u (fun _ => 0) := by
    simpa only [univ_inter] using hweak
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R \ univ))] 0 := by
    simp only [Set.sdiff_univ, Set.prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hconstructor := publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  refine hconstructor.elim ?_
  intro Cchi afterChi
  refine afterChi.2.elim ?_
  intro Cenergy energyData
  have geometry := energyData.2 x₀ rho theta R hrho0.le hrtheta hthetaR hR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨_, _, hone, _, _, _, _M, _, _, hproduce⟩
  have response := hproduce a b hab univ isOpen_univ K u (fun _ => 0) hu0 hzero
  refine response.elim ?_
  intro M_E hME
  have Wexists := hME.2.2.2.2
  refine Wexists.elim ?_
  intro W hWspec
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)) := hWspec.1
  have rawDual := Applications.publicWeak_nestedBall_rawEnergy_dual hd hs0 hs1
    a b hab univ isOpen_univ x₀ R sigma theta hR (hRrho.trans hrs.le)
    (hrho0.trans hrtheta).le hthetaSigma hsR E hE (Subset.refl E)
    K u (fun _ => 0) hu0 hzero hTail2 K hK hlambda hLambda
  refine rawDual.elim ?_
  intro G hG
  have pulled := unforcedTrace_negative_pullback_exists
    (V := HsZero d s E) (volume.restrict I) M_E G
  refine pulled.elim ?_
  intro g hg
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have hderivative := unforcedTrace_timeDerivative hweak hE.measurableSet hED
    eta M_E hME.1 T hT W G g hWrep hg hG
  have traces := energy_timeTrace_ae T a b hab W g hderivative
  refine traces.elim ?_
  intro h htrace
  rcases htrace with ⟨hcont, hcompat⟩
  have hcutRep : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x)) := by
    filter_upwards [hcompat, hWrep] with t ht hWt
    have hcoe : (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (T.inclusion ((W : ℝ → HsZero d s E) t) : Space d → ℝ) :=
      Filter.Eventually.of_forall fun x =>
        congrArg (fun z : Lp ℝ 2 (volume.restrict E) => z x) ht
    exact hcoe.trans (unforcedTrace_inclusion_rep T hT ((W : ℝ → HsZero d s E) t) _ hWt)
  have hOne : ∀ x ∈ Metric.ball x₀ rho, eta x = 1 := by
    intro x hx
    exact hone x (Metric.ball_subset_closedBall hx)
  have hrestricted := continuousTrace_restrict_of_multiplier_one
    Metric.isOpen_ball.measurableSet hBE I (Icc a b) eta hOne u h hcont hcutRep
  let H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ rho)) := fun t =>
    domainL2RestrictCLM hBE (h t)
  refine ⟨H, hrestricted.1, hrestricted.2, ?_⟩
  intro H' hH'cont hH'rep
  have hAE : H' =ᵐ[volume.restrict (Ioo a b)] H := by
    filter_upwards [hH'rep, hrestricted.2] with t hrep' hrep
    exact Lp.ext (hrep'.trans hrep.symm)
  have hEqOn : EqOn H' H (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hAE
    · exact hH'cont
    · exact hrestricted.1
  intro t ht
  exact hEqOn ht

end MathLeanDirichletHeatKernelBounds.Internal.Interior
