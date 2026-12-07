/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AllDimensionMixedApproximationData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.HomogeneousApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyConvergence

/-! Actual energy approximations for an arbitrary strict mixed-source tensor path.
The comparison family retains its original forcing and energy functionals;
one homogeneous difference corrects its paths, derivatives and traces. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem allDimensionMixedPath_canonical_trace
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
    h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) →
    h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((u : ℝ → HsZero d s D) t)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT u h hae
  filter_upwards [hae] with t ht
  have heval : T.inclusion ((u : ℝ → HsZero d s D) t) =
      (HsZero.toL2DomainCLM s D) ((u : ℝ → HsZero d s D) t) :=
    congrArg
      (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) =>
        L ((u : ℝ → HsZero d s D) t)) hT
  exact ht.trans (heval.trans (HsZero.toL2DomainCLM_apply s D _))

private theorem allDimensionMixedPath_lift_convergent_family
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hab : a < b) (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
    (∀ n, ContinuousOn (hₙ n) (Icc a b)) →
    ContinuousOn h (Icc a b) →
    (∀ n, hₙ n =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((uₙ n : ℝ → HsZero d s D) t))) →
    h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((u : ℝ → HsZero d s D) t)) →
    Tendsto uₙ atTop (𝓝 u) →
    TendstoUniformlyOn hₙ h atTop (Icc a b) →
    ∃ (Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      (∀ n, (Uₙ n).val.1 = uₙ n) ∧ U.val.1 = u ∧
      Tendsto Uₙ atTop (𝓝 U) ∧ ParabolicEnergy.Represents U φ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro uₙ u hₙ h hcₙ hc haeₙ hae hstrong htrace
  have hLift (n : ℕ) :
      ∃ (W : ParabolicEnergy d s D (Ioo a b)) (ψ : SpaceTime d → ℝ),
        W.val.1 = uₙ n ∧ ParabolicEnergy.Represents W ψ :=
    ParabolicEnergy.exists_represented_of_continuous_trace hab hD
      (uₙ n) (hₙ n) (hcₙ n) (haeₙ n)
  let Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b) :=
    fun n => Classical.choose (hLift n)
  have hUₙ_fst (n : ℕ) : (Uₙ n).val.1 = uₙ n :=
    (Classical.choose_spec (Classical.choose_spec (hLift n))).1
  have hLiftLimit :
      ∃ (W : ParabolicEnergy d s D (Ioo a b)) (ψ : SpaceTime d → ℝ),
        W.val.1 = u ∧ ParabolicEnergy.Represents W ψ :=
    ParabolicEnergy.exists_represented_of_continuous_trace hab hD u h hc hae
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hLiftLimit
  have hAfterU := Classical.choose_spec hLiftLimit
  let φ : SpaceTime d → ℝ := Classical.choose hAfterU
  have hU := Classical.choose_spec hAfterU
  have hUₙ_ae (n : ℕ) : hₙ n =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (((Uₙ n).val.1 : ℝ → HsZero d s D) t)) := by
    have heq := congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
        (v : ℝ → HsZero d s D)) (hUₙ_fst n)
    filter_upwards [haeₙ n] with t ht
    exact ht.trans (congrArg
      (fun v : ℝ → HsZero d s D => HsZero.toL2Domain s D (v t)) heq).symm
  have hU_ae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)) := by
    have heq := congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
        (v : ℝ → HsZero d s D)) hU.1
    filter_upwards [hae] with t ht
    exact ht.trans (congrArg
      (fun v : ℝ → HsZero d s D => HsZero.toL2Domain s D (v t)) heq).symm
  have hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U.val.1) := by
    have hconv : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 u) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hUₙ_fst n).symm)
        hstrong
    exact Eq.mpr (congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
        Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 v)) hU.1) hconv
  have henergy : Tendsto Uₙ atTop (𝓝 U) :=
    parabolicEnergy_tendsto_of_trace hD measurableSet_Ioo Uₙ U hₙ h
      hUₙ_ae hU_ae hfirst (htrace.mono Ioo_subset_Icc_self)
  exact ⟨Uₙ, U, φ, hUₙ_fst, hU.1, henergy, hU.2⟩

/-- Construct actual solved energy approximations of an arbitrary supplied
strict mixed-source tensor-equation path. Only the homogeneous difference
with the zero-initial comparison solution receives an L² dual derivative.
The source family and its norm-convergent energy functionals are retained
from that same comparison construction. No energy identity is an input or
an output of this witness construction. -/
theorem all_dimension_mixed_tensorPath_exists_energy_approximation
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 0 < d)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
    (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ (h₀ : Lp ℝ 2 (volume.restrict D))
      (Gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b))
      (U : ParabolicEnergy d s D (Ioo a b))
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
      U.val.1 = u ∧
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + Gₙ n) k h₀
        (Uₙ n).val.1 (gₙ n) (hₙ n)) ∧
      TendstoUniformlyOn hₙ h atTop (Icc a b) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      h a = h₀ ∧
      Tendsto Uₙ atTop (𝓝 U) ∧
      Tendsto Fₙ atTop (𝓝 F) ∧
      (∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b, Gₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W) ∧
      (∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f z * φ z) ∧
      (∃ φ : SpaceTime d → ℝ, ParabolicEnergy.Represents U φ) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        Gₙ n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) *
            (HsZero.toL2Domain s D v) x) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  have hcomparison := all_dimension_mixedSource_exists_approximating_tensor_solution_interval
    hs hd q r hq hr hgap hab D hD hbD T A hT f hf hN F₀ k hk
    (0 : Lp ℝ 2 (volume.restrict D))
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hcomparison
  have hAfterG := Classical.choose_spec hcomparison
  let wₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterG
  have hAfterWn := Classical.choose_spec hAfterG
  let gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterWn
  have hAfterGn := Classical.choose_spec hAfterWn
  let hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterGn
  have hAfterHn := Classical.choose_spec hAfterGn
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterHn
  have hAfterW := Classical.choose_spec hAfterHn
  let hstar : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterW
  have hAfterH := Classical.choose_spec hAfterW
  let Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hAfterH
  have hAfterFn := Classical.choose_spec hAfterH
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hAfterFn
  have hp := Classical.choose_spec hAfterFn
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k 0
      (wₙ n) (gₙ n) (hₙ n) := hp.1
  have hG := hp.2.1
  have hw : Tendsto wₙ atTop (𝓝 w) := hp.2.2.1
  have hh : TendstoUniformlyOn hₙ hstar atTop (Icc a b) := hp.2.2.2.1
  have hc : ContinuousOn hstar (Icc a b) := hp.2.2.2.2.1
  have hae : hstar =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)) := hp.2.2.2.2.2.1
  have hi : hstar a = 0 := hp.2.2.2.2.2.2.1
  have hFn : Tendsto Fₙ atTop (𝓝 F) := hp.2.2.2.2.2.2.2.1
  have hpair := hp.2.2.2.2.2.2.2.2.1
  have hsource := hp.2.2.2.2.2.2.2.2.2.1
  have hweq := hp.2.2.2.2.2.2.2.2.2.2
  have hEqSame : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((w : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((w : ℝ → HsZero d s D) t) v) := by
    intro η hη hcη hηI v
    have hsourceTensor := parabolicEnergy_smoothTensor_source_eq hD F f hsource
      v η hη.continuous hcη
    have hstarRaw := (hweq η hη hcη hηI v).trans (congrArg
      (fun c : ℝ => (∫ t in Ioo a b, η t * F₀ t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) + c) hsourceTensor)
    exact (hEq η hη hcη hηI v).trans hstarRaw.symm
  let z : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := u - w
  have hz : HasEnergyTimeDerivative T (Ioo a b) z
      (-A.timeAction (volume.restrict (Ioo a b)) z) :=
    tensor_difference_hasEnergyTimeDerivative T A a b u w hEqSame
  have hcorrection := exists_homogeneous_correction_approximating_family hab F₀ k
    (0 : Lp ℝ 2 (volume.restrict D)) G wₙ gₙ hₙ hsol w hw hstar hh hc hae hi z hz
  let zH : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hcorrection
  have hcorrect := Classical.choose_spec hcorrection
  let h₀ : Lp ℝ 2 (volume.restrict D) := 0 + zH a
  let vc : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    fun n => wₙ n + z
  let gc : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    fun n => gₙ n - A.timeAction (volume.restrict (Ioo a b)) z
  let hcₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := fun n t => hₙ n t + zH t
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => hstar t + zH t
  have hsolc : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
      (vc n) (gc n) (hcₙ n) := hcorrect.2.2.1
  have hstrong : Tendsto vc atTop (𝓝 (w + z)) := hcorrect.2.2.2.1
  have htrace : TendstoUniformlyOn hcₙ h atTop (Icc a b) := hcorrect.2.2.2.2.1
  have hcont : ContinuousOn h (Icc a b) := hcorrect.2.2.2.2.2.1
  have hlimitAE : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (((w + z : Lp (HsZero d s D) 2
        (volume.restrict (Ioo a b))) : ℝ → HsZero d s D) t)) :=
    hcorrect.2.2.2.2.2.2.1
  have hinit : h a = h₀ := hcorrect.2.2.2.2.2.2.2
  have hc_cont (n : ℕ) : ContinuousOn (hcₙ n) (Icc a b) := (hsolc n).2.2.2.1
  have hc_ae (n : ℕ) : hcₙ n =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((vc n : ℝ → HsZero d s D) t)) :=
    allDimensionMixedPath_canonical_trace T hT (vc n) (hcₙ n) (hsolc n).2.2.2.2.1
  have hcanonical : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D
        (((w + z : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))) :
          ℝ → HsZero d s D) t)) :=
    allDimensionMixedPath_canonical_trace T hT (w + z) h hlimitAE
  have hLift := allDimensionMixedPath_lift_convergent_family hab hD vc (w + z) hcₙ h
    hc_cont hcont hc_ae hcanonical hstrong htrace
  let Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b) := Classical.choose hLift
  have hAfterUn := Classical.choose_spec hLift
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterUn
  have hAfterU := Classical.choose_spec hAfterUn
  let φ : SpaceTime d → ℝ := Classical.choose hAfterU
  have hL := Classical.choose_spec hAfterU
  have hUn_fst : ∀ n, (Uₙ n).val.1 = vc n := hL.1
  have hU_fst : U.val.1 = w + z := hL.2.1
  have henergy : Tendsto Uₙ atTop (𝓝 U) := hL.2.2.1
  have hrep : ParabolicEnergy.Represents U φ := hL.2.2.2
  have hsum : w + z = u := by
    dsimp only [z]
    abel
  have htrace_u : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := by
    have heq := congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
        (v : ℝ → HsZero d s D)) hsum
    filter_upwards [hlimitAE] with t ht
    exact ht.trans (congrArg
      (fun v : ℝ → HsZero d s D => T.inclusion (v t)) heq)
  refine ⟨h₀, G, gc, hcₙ, Uₙ, U, h, Fₙ, F, hU_fst.trans hsum, ?_,
    htrace, hcont, htrace_u, hinit, henergy, hFn, hpair, hsource, ⟨φ, hrep⟩, hG⟩
  intro n
  exact Eq.mpr (congrArg
    (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ v (gc n) (hcₙ n))
    (hUn_fst n)) (hsolc n)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
