/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDifferenceData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDualL1Testing

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L2DualPairing

/-! The ordered positive-part balance for a difference of two actual tensor
equations, each with its own L²-dual and L¹-in-time L² source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedDifferenceTesting_traceDerivative_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (h : ℝ → H)
    (hcont : ContinuousOn h (Icc a b)) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (v : V) :
    Integrable (fun τ => deriv η τ * (T.pivot (h τ)) v)
      (volume.restrict (Ioo a b)) := by
  have hηderiv : Continuous (deriv η) :=
    (contDiff_infty_iff_deriv.mp hη).2.continuous
  have hpair : ContinuousOn (fun τ => (T.pivot (h τ)) v) (Icc a b) := by
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (T.pivotCLM.continuous.comp_continuousOn hcont)
  exact (hηderiv.continuousOn.mul hpair).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private theorem orderedDifferenceTesting_dualSource_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (v : V) :
    Integrable (fun τ => η τ * G τ v) (volume.restrict I) := by
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure
      Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG₂ : MemLp (fun τ => G τ v) 2 (volume.restrict I) :=
    E.comp_memLp' (Lp.memLp G)
  change Integrable (η * fun τ => E (G τ)) (volume.restrict I)
  exact memLp_one_iff_integrable.mp (hη₂.mul hG₂)

private theorem orderedDifferenceTesting_pivotSource_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (w : H) :
    Integrable (fun τ => η τ * inner ℝ (k τ) w) (volume.restrict I) := by
  have hηtop : MemLp η ⊤ (volume.restrict I) :=
    hη.continuous.memLp_top_of_hasCompactSupport hc (volume.restrict I)
  let E : H →L[ℝ] ℝ := innerSL ℝ w
  have hkPair : Integrable (fun τ => E (k τ)) (volume.restrict I) :=
    E.integrable_comp hk
  have hkPair' : Integrable (fun τ => inner ℝ (k τ) w) (volume.restrict I) :=
    hkPair.congr (Filter.Eventually.of_forall fun τ => (real_inner_comm w (k τ)).symm)
  exact memLp_one_iff_integrable.mp
    (hηtop.mul (memLp_one_iff_integrable.mpr hkPair'))

private theorem orderedDifferenceTesting_sub_weak
    (lu lv gu gv ku kv l g k : ℝ)
    (hu : -lu = gu + ku) (hv : -lv = gv + kv)
    (hl : l = lu - lv) (hg : g = gu - gv) (hk : k = ku - kv) :
    -l = g + k := by
  linarith only [hu, hv, hl, hg, hk]

/-- Subtract two actual tensor weak laws with ordered exterior data and apply
the physical positive-part balance to their difference. The positive part is
represented in parabolic energy; the source pairings and the balance use the
literal differences `Gᵤ - Gᵥ` and `kᵤ - kᵥ`. -/
theorem orderedDifference_positivePart_dualL1_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hvL2 : MemLp v 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (huTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] v)
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hᵤcont : ContinuousOn hᵤ (Icc a b))
    (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (hᵤtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵤ τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hᵥtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵥ τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (τ, x)))
    (Gᵤ Gᵥ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (kᵤ kᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hkᵤ : Integrable kᵤ (volume.restrict (Ioo a b)))
    (hkᵥ : Integrable kᵥ (volume.restrict (Ioo a b)))
    (hweakᵤ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ) w) =
        (∫ τ in Ioo a b, η τ * Gᵤ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵤ τ)
            (HsZero.toL2Domain s D w)))
    (hweakᵥ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵥ τ) w) =
        (∫ τ in Ioo a b, η τ * Gᵥ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵥ τ)
            (HsZero.toL2Domain s D w))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => positivePart (u z - v z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) =
          positivePartL2 (hᵤ τ - hᵥ τ)) ∧
      Integrable (fun τ => (Gᵤ - Gᵥ) τ (P.val.1 τ))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (kᵤ τ - kᵥ τ)
        (positivePartL2 (hᵤ τ - hᵥ τ))) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => Gᵤ τ (P.val.1 τ))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => Gᵥ τ (P.val.1 τ))
        (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        positivePartPotential (hᵤ t - hᵥ t) -
          positivePartPotential (hᵤ r - hᵥ r) =
          (∫ τ in r..t, (Gᵤ - Gᵥ) τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (kᵤ τ - kᵥ τ)
            (positivePartL2 (hᵤ τ - hᵥ τ))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let T := energyTriple hd s hs0 hs1 D hD
  let hDiff : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => hᵤ τ - hᵥ τ
  let GDiff : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Gᵤ - Gᵥ
  let kDiff : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => kᵤ τ - kᵥ τ
  have hPhysical := orderedDifference_physicalData s I D u v hu hv
    huL2 hvL2 huEnergy hvEnergy huTail hvTail hExterior
  have hTrace := orderedDifference_trace D u v hᵤ hᵥ hᵤcont hᵥcont
    hᵤtrace hᵥtrace
  have hLeftᵤ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => deriv η τ * (T.pivot (hᵤ τ)) w)
        (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_traceDerivative_integrable T a b hᵤ
      hᵤcont η hη w
  have hLeftᵥ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => deriv η τ * (T.pivot (hᵥ τ)) w)
        (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_traceDerivative_integrable T a b hᵥ
      hᵥcont η hη w
  have hDualᵤ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => η τ * Gᵤ τ w) (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_dualSource_integrable Gᵤ η hη hc w
  have hDualᵥ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => η τ * Gᵥ τ w) (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_dualSource_integrable Gᵥ η hη hc w
  have hPivotᵤ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => η τ * inner ℝ (kᵤ τ)
        (HsZero.toL2Domain s D w)) (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_pivotSource_integrable kᵤ hkᵤ η hη hc
      (HsZero.toL2Domain s D w)
  have hPivotᵥ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (w : HsZero d s D),
      Integrable (fun τ => η τ * inner ℝ (kᵥ τ)
        (HsZero.toL2Domain s D w)) (volume.restrict I) := by
    intro η hη hc w
    exact orderedDifferenceTesting_pivotSource_integrable kᵥ hkᵥ η hη hc
      (HsZero.toL2Domain s D w)
  have hweakDiff : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      ∀ w : HsZero d s D,
        -(∫ τ in I, deriv η τ * (T.pivot (hDiff τ)) w) =
        (∫ τ in I, η τ * GDiff τ w) +
          (∫ τ in I, η τ * inner ℝ (kDiff τ)
            (HsZero.toL2Domain s D w)) := by
    intro η hη hc hηI w
    have hLeftU := hLeftᵤ η hη hc w
    have hLeftV := hLeftᵥ η hη hc w
    have hDualU := hDualᵤ η hη hc w
    have hDualV := hDualᵥ η hη hc w
    have hPivotU := hPivotᵤ η hη hc w
    have hPivotV := hPivotᵥ η hη hc w
    have hLeftSub :
        (∫ τ in I, deriv η τ * (T.pivot (hDiff τ)) w) =
          (∫ τ in I, deriv η τ * (T.pivot (hᵤ τ)) w) -
            ∫ τ in I, deriv η τ * (T.pivot (hᵥ τ)) w := by
      calc
        _ = ∫ τ in I,
            (deriv η τ * (T.pivot (hᵤ τ)) w) -
              (deriv η τ * (T.pivot (hᵥ τ)) w) := by
          apply integral_congr_ae
          filter_upwards [] with τ
          have hmap := T.pivotCLM.map_sub (hᵤ τ) (hᵥ τ)
          change T.pivot (hᵤ τ - hᵥ τ) =
            T.pivot (hᵤ τ) - T.pivot (hᵥ τ) at hmap
          have hEval := congrArg (fun q : HsZero d s D →L[ℝ] ℝ => q w) hmap
          simpa only [_root_.sub_apply, mul_sub] using
            congrArg (fun q : ℝ => deriv η τ * q) hEval
        _ = _ := integral_sub hLeftU hLeftV
    have hDualSub :
        (∫ τ in I, η τ * GDiff τ w) =
          (∫ τ in I, η τ * Gᵤ τ w) - ∫ τ in I, η τ * Gᵥ τ w := by
      calc
        _ = ∫ τ in I, (η τ * Gᵤ τ w) - (η τ * Gᵥ τ w) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub Gᵤ Gᵥ] with τ hτ
          have hτ' : GDiff τ = Gᵤ τ - Gᵥ τ := hτ
          have hEval := congrArg (fun q : HsZero d s D →L[ℝ] ℝ => q w) hτ'
          simpa only [_root_.sub_apply, mul_sub] using
            congrArg (fun q : ℝ => η τ * q) hEval
        _ = _ := integral_sub hDualU hDualV
    have hPivotSub :
        (∫ τ in I, η τ * inner ℝ (kDiff τ)
          (HsZero.toL2Domain s D w)) =
          (∫ τ in I, η τ * inner ℝ (kᵤ τ)
            (HsZero.toL2Domain s D w)) -
            ∫ τ in I, η τ * inner ℝ (kᵥ τ)
              (HsZero.toL2Domain s D w) := by
      calc
        _ = ∫ τ in I,
            (η τ * inner ℝ (kᵤ τ) (HsZero.toL2Domain s D w)) -
              (η τ * inner ℝ (kᵥ τ) (HsZero.toL2Domain s D w)) := by
          apply integral_congr_ae
          filter_upwards [] with τ
          simp only [kDiff, inner_sub_left, mul_sub]
        _ = _ := integral_sub hPivotU hPivotV
    exact orderedDifferenceTesting_sub_weak _ _ _ _ _ _ _ _ _
      (hweakᵤ η hη hc hηI w) (hweakᵥ η hη hc hηI w)
      hLeftSub hDualSub hPivotSub
  have hCore := orderedTimeMollify_positivePart_dualL1_balance_all_endpoints
    hd s a b hs0 hs1 hab D hD (fun z => u z - v z) hPhysical.1 hPhysical.2.1
    hPhysical.2.2.1 hPhysical.2.2.2.1 hPhysical.2.2.2.2 hDiff
    hTrace.1 hTrace.2 GDiff kDiff
    (hkᵤ.sub hkᵥ) hweakDiff
  obtain ⟨P, hRep, hPdomain, hGDiff, hPivotDiff, hBalance⟩ := hCore
  have hGᵤ : Integrable (fun τ => Gᵤ τ (P.val.1 τ))
      (volume.restrict I) := dualPairFunctional_integrable Gᵤ P.val.1
  have hGᵥ : Integrable (fun τ => Gᵥ τ (P.val.1 τ))
      (volume.restrict I) := dualPairFunctional_integrable Gᵥ P.val.1
  refine ⟨P, hRep, hPdomain, hGDiff, hPivotDiff, hGᵤ, hGᵥ, ?_⟩
  exact hBalance

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
