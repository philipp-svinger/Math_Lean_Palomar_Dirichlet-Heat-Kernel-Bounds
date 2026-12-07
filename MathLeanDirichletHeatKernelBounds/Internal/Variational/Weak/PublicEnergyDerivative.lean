/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace

/-! Scalar tensor testing and the L²-dual distributional derivative of public solutions. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

set_option maxHeartbeats 1600000 in
-- Identifying the two concrete domain-L² realizations reduces the graph-space instances.
private theorem publicEnergy_pivot_pair {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))),
    T.inclusion = HsZero.toL2DomainCLM s D →
    ∀ (w v : HsZero d s D) (u : Space d → ℝ),
    (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u →
    T.pivot (T.inclusion w) v = ∫ x in D, u x * energyTestRep v x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT w v u hu
  have hw : (T.inclusion w : Space d → ℝ) =ᵐ[volume.restrict D] u := by
    rw [hT]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (w : Hs d s))).trans
      (hu.filter_mono (ae_mono Measure.restrict_le_self))
  have hv : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D] energyTestRep v := by
    rw [hT]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))).trans
      ((energyTestRep_spec hD v).1.symm.filter_mono (ae_mono Measure.restrict_le_self))
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw, hv] with x hx hy
  change inner ℝ ((T.inclusion w) x) ((T.inclusion v) x) = _
  simp only [RCLike.inner_apply, conj_trivial, hx, hy]
  ring

open scoped ContDiff in
private theorem compactScalar_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) (v : V) :
    Integrable (fun t => η t * G t v) (volume.restrict I) := by
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG : MemLp (fun t => G t v) 2 (volume.restrict I) :=
    E.comp_memLp' (Lp.memLp G)
  exact memLp_one_iff_integrable.mp (hηLp.mul hG)

open scoped ContDiff in
private theorem scalarEquation_energyTimeDerivative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (w : Lp V 2 (volume.restrict I))
    (F B : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (heq : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ v : V, -(∫ t in I, deriv η t * T.pivot (T.inclusion (w t)) v) +
        (∫ t in I, η t * B t v) = ∫ t in I, η t * F t v) :
    HasEnergyTimeDerivative T I w (F - B) := by
  intro η hη hc hI v
  have hFi : Integrable (fun t => η t * F t v) (volume.restrict I) :=
    compactScalar_dual_integrable (V := V) (I := I) (η := η) hη hc F v
  have hBi : Integrable (fun t => η t * B t v) (volume.restrict I) :=
    compactScalar_dual_integrable (V := V) (I := I) (η := η) hη hc B v
  calc
    _ = (∫ t in I, η t * F t v) - ∫ t in I, η t * B t v := by
      have h := heq η hη hc hI v
      linarith only [h]
    _ = ∫ t in I, η t * F t v - η t * B t v := (integral_sub hFi hBi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub F B] with t ht
      simp only [ht, Pi.sub_apply, _root_.sub_apply, mul_sub]


open scoped ContDiff in
private theorem scalarEquation_energyTimeDerivative_exists
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (w : Lp V 2 (volume.restrict I))
    (F B : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (heq : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ v : V, -(∫ t in I, deriv η t * T.pivot (T.inclusion (w t)) v) +
        (∫ t in I, η t * B t v) = ∫ t in I, η t * F t v) :
    ∃ g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I),
      HasEnergyTimeDerivative T I w g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : V, g t v + B t v = F t v) := by
  refine ⟨F - B, scalarEquation_energyTimeDerivative T I w F B heq, ?_⟩
  filter_upwards [Lp.coeFn_sub F B] with t ht
  intro v
  simp only [ht, Pi.sub_apply, _root_.sub_apply, sub_add_cancel]

set_option maxHeartbeats 400000 in
-- The concrete continuous dual requires reducing the nested fractional graph-space instances.
set_option synthInstance.maxHeartbeats 200000 in
open scoped ContDiff in
/-- Tensor testing recovers the distributional derivative of any represented
public solution. The forcing and form action are represented L²-dual data. -/
theorem publicWeak_energyTimeDerivative {d : ℕ} {s : ℝ} {I : Set ℝ}
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (w : Lp (HsZero d s D) 2 (volume.restrict I))
      (_hw : ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)))
      (F B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (_hF : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * energyTestRep v x)
      (_hB : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        B t v = energyForm K t (fun x => u (t, x)) (energyTestRep v)),
      ∃ g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
        HasEnergyTimeDerivative T I w g ∧
        (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D, g t v + B t v = F t v) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT w hw F B hF hB
  apply scalarEquation_energyTimeDerivative_exists T I w F B
  intro η hη hc hI v
  have hp : (fun t => deriv η t * T.pivot (T.inclusion (w t)) v)
      =ᵐ[volume.restrict I]
      (fun t => deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) := by
    filter_upwards [hw] with t ht
    exact congrArg (fun r : ℝ => deriv η t * r)
      (publicEnergy_pivot_pair hu.2.1.measurableSet T hT (w t) v _ ht)
  have hb : (fun t => η t * B t v) =ᵐ[volume.restrict I]
      (fun t => η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) := by
    filter_upwards [hB] with t ht
    exact congrArg (fun r : ℝ => η t * r) (ht v)
  have hf : (fun t => η t * F t v) =ᵐ[volume.restrict I]
      (fun t => η t * ∫ x in D, f (t, x) * energyTestRep v x) := by
    filter_upwards [hF] with t ht
    exact congrArg (fun r : ℝ => η t * r) (ht v)
  calc
    _ = -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) +
        (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) :=
      congrArg₂ (fun r z : ℝ => -r + z) (integral_congr_ae hp) (integral_congr_ae hb)
    _ = ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x :=
      publicWeak_tensor_identity hu v η hη hc hI
    _ = _ := (integral_congr_ae hf).symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
