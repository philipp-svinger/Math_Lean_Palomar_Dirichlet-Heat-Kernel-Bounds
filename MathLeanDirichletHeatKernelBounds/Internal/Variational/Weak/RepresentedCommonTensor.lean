/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional

/-! Source-characterization bridge from a represented common L²V* + L¹H
source and a strict mixed function source to the raw public tensor equation.
This does not identify the unrestricted public forcing predicates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

private theorem representedCommon_integral_add
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c f φ : X → ℝ)
    (hc : Integrable (fun z => c z * φ z) μ)
    (hf : Integrable (fun z => f z * φ z) μ) :
    Integrable (fun z => (c z + f z) * φ z) μ ∧
      (∫ z, (c z + f z) * φ z ∂μ) =
        (∫ z, c z * φ z ∂μ) + (∫ z, f z * φ z ∂μ) := by
  have he : (fun z => (c z + f z) * φ z) =
      (fun z => c z * φ z + f z * φ z) :=
    funext (fun z => add_mul (c z) (f z) (φ z))
  rw [he]
  exact ⟨hc.add hf, integral_add hc hf⟩

private theorem representedCommon_tensor_fubini
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (v : HsZero d s D) (η : ℝ → ℝ) (g : SpaceTime d → ℝ)
    (hprod : Integrable
      (fun z : SpaceTime d => g z * (η z.1 * energyTestRep v z.2))
      (volume.restrict (I ×ˢ D))) :
    (∫ z in I ×ˢ D, g z * (η z.1 * energyTestRep v z.2)) =
      ∫ t in I, η t * ∫ x in D, g (t, x) * energyTestRep v x := by
  have hprod' : Integrable
      (fun z : SpaceTime d => g z * (η z.1 * energyTestRep v z.2))
      ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hprod
  calc
    _ = ∫ z : SpaceTime d,
        g z * (η z.1 * energyTestRep v z.2)
          ∂((volume.restrict I).prod (volume.restrict D)) := by
      rw [spacetime_restrict_eq_prod I D]
    _ = ∫ t in I, ∫ x in D,
        g (t, x) * (η t * energyTestRep v x) := integral_prod _ hprod'
    _ = ∫ t in I, η t * ∫ x in D,
        g (t, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [] with t
      calc
        (∫ x in D, g (t, x) * (η t * energyTestRep v x)) =
            ∫ x in D, η t * (g (t, x) * energyTestRep v x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = η t * ∫ x in D, g (t, x) * energyTestRep v x := by
          rw [integral_const_mul]

private theorem representedCommon_final_equation
    (L S C M C' M' : ℝ)
    (hL : L = S) (hS : S = C + M)
    (hC : C' = C) (hM : M' = M) :
    L = C' + M' := by
  calc
    L = S := hL
    _ = C + M := hS
    _ = C' + M' := by rw [← hC, ← hM]

/-- Retain only the actual source functional and its represented pairings from
the interval approximation theorem. The enclosing cylinder and approximation
witnesses are internal to this construction. -/
private theorem representedCommon_source_functional
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (hbD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < (⊤ : ℝ≥0∞)) :
    ∃ F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ,
      ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
          F W = ∫ z in Ioo a b ×ˢ D, f z * φ z := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < 2 * s := mul_pos (by norm_num : (0 : ℝ) < 2) hs.1
  let ρ : ℝ := (b - a) ^ ((2 * s)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlen _
  obtain ⟨R, hρR, hDB⟩ := hbD.subset_ball_lt ρ (0 : Space d)
  have hR : 0 < R := lt_trans hρ hρR
  have hρpower : ρ ^ (2 * s) = b - a := by
    dsimp only [ρ]
    exact Real.rpow_inv_rpow hlen.le hp.ne'
  have htime : b - a < R ^ (2 * s) := by
    rw [← hρpower]
    exact Real.rpow_lt_rpow hρ.le hρR hp
  have hleft : b - R ^ (2 * s) < a := by
    linarith only [htime]
  have hsubset : Ioo a b ⊆ Ioo (b - R ^ (2 * s)) b := by
    intro t ht
    exact ⟨hleft.trans ht.1, ht.2⟩
  have hfunctionalAll :=
    mixedSource_interval_energyFunctional_approximation hs hd q r hq hr hgap
  have hfunctionalData := (Classical.choose_spec hfunctionalAll).2
  have hfunctionalExists := hfunctionalData R hR b (0 : Space d) D hDB
    (Ioo a b) measurableSet_Ioo hsubset f hf hN
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hfunctionalExists
  have hpair : ∀ (W : ParabolicEnergy d s D (Ioo a b))
      (φ : SpaceTime d → ℝ), ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f z * φ z :=
    (Classical.choose_spec (Classical.choose_spec hfunctionalExists)).2.2.1
  exact ⟨F, hpair⟩

/-- The represented common source pairing on a compact time tensor is exactly
the sum of its actual L²V* and L¹H pairings. Its spacetime representative is
the one supplied by `smoothTensor` and `energyTestRep`. -/
theorem representedCommon_smoothTensor_pairing
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict I))
      (c : SpaceTime d → ℝ)
      (_hc : AEStronglyMeasurable c (volume.restrict (I ×ˢ D)))
      (_hcommon : ∀ (W : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => c z * φ z) (volume.restrict (I ×ˢ D)) ∧
          (∫ t in I, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
              (∫ t in I, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
            ∫ z in I ×ˢ D, c z * φ z)
      (η : ℝ → ℝ) (_hη : Continuous η) (_hηc : HasCompactSupport η)
      (v : HsZero d s D),
      (∫ t in I, η t * F₀ t v) +
          (∫ t in I, η t * T.pivot (k t) v) =
        ∫ t in I, η t * ∫ x in D, c (t, x) * energyTestRep v x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T F₀ k hk c hc hcommon η hη hηc v
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let W : ParabolicEnergy d s D I :=
    EnergyIntersection.smoothTensor Q I η hη hηc v
  let φ : SpaceTime d → ℝ := fun z => η z.1 * energyTestRep v z.2
  have hrep := parabolicEnergy_smoothTensor_represents hD I v η hη hηc
  have hsource := hcommon W φ hrep
  have hfst := EnergyIntersection.smoothTensor_fst_ae Q I η hη hηc v
  have hF₀ : (fun t => F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) =ᵐ[
      volume.restrict I] (fun t => η t * F₀ t v) := by
    filter_upwards [hfst] with t ht
    exact (congrArg (fun z : HsZero d s D => F₀ t z) ht).trans
      ((F₀ t).map_smul (η t) v)
  have hkPair : (fun t => T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =ᵐ[
      volume.restrict I] (fun t => η t * T.pivot (k t) v) := by
    filter_upwards [hfst] with t ht
    exact (congrArg (fun z : HsZero d s D => T.pivot (k t) z) ht).trans
      ((T.pivot (k t)).map_smul (η t) v)
  have hsourceProd : Integrable (fun z : SpaceTime d => c z * φ z)
      ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hsource.1
  calc
    _ = (∫ t in I, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
          (∫ t in I, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) := by
      exact congrArg₂ (fun x y : ℝ => x + y)
        (integral_congr_ae hF₀).symm (integral_congr_ae hkPair).symm
    _ = ∫ z in I ×ˢ D, c z * φ z := hsource.2
    _ = ∫ z : SpaceTime d, c z * φ z
          ∂((volume.restrict I).prod (volume.restrict D)) := by
      rw [spacetime_restrict_eq_prod I D]
    _ = ∫ t in I, ∫ x in D, c (t, x) * φ (t, x) :=
      integral_prod _ hsourceProd
    _ = ∫ t in I, η t * ∫ x in D, c (t, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [] with t
      calc
        (∫ x in D, c (t, x) * φ (t, x)) =
            ∫ x in D, η t * (c (t, x) * energyTestRep v x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          dsimp [φ]
          ring
        _ = η t * ∫ x in D, c (t, x) * energyTestRep v x := by
          rw [integral_const_mul]

/-- An arbitrary public weak solution with a represented common source and a
strict mixed function source satisfies the raw smooth-tensor equation used by
the mixed energy, cross, and weighted testing consumers. The public solution
need not be one produced by the mixed-source construction theorem. -/
theorem publicWeak_representedCommon_energyTensor_identity
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} {K : Kernel d}
    {u c f : SpaceTime d → ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun z => c z + f z)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s ((w : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => u (t, x)))
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (_hc : AEStronglyMeasurable c (volume.restrict (Ioo a b ×ˢ D)))
      (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t w z, A.formOperator t w z =
        energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b))
          (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => c z * φ z)
          (volume.restrict (Ioo a b ×ˢ D)) ∧
          (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
              (∫ t in Ioo a b,
                T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
            ∫ z in Ioo a b ×ˢ D, c z * φ z)
      (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hηc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b)
      (v : HsZero d s D),
      -(∫ t in Ioo a b, deriv η t *
          T.pivot (T.inclusion ((w : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t *
          A.formOperator t ((w : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t *
            ∫ x in D, f (t, x) * energyTestRep v x) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro w hsections hf hN hc
  have hD : MeasurableSet D := hu.2.1.measurableSet
  have hbD : Bornology.IsBounded D := hu.2.2.1
  have hsourceData :=
    representedCommon_source_functional hs hd q r hq hr hgap hab hbD f hf hN
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hsourceData
  have hFpair : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f z * φ z := Classical.choose_spec hsourceData
  intro T hT A hA F₀ k hk hcommon η hη hηc hI v
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let W : ParabolicEnergy d s D (Ioo a b) :=
    EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hηc v
  let φ : SpaceTime d → ℝ := fun z => η z.1 * energyTestRep v z.2
  have hrep := parabolicEnergy_smoothTensor_represents hD (Ioo a b)
    v η hη.continuous hηc
  have hcommonSource := hcommon W φ hrep
  have hfSource := hFpair W φ hrep
  have htotalSplit := representedCommon_integral_add
    (volume.restrict (Ioo a b ×ˢ D)) c f φ hcommonSource.1 hfSource.1
  have hcFubini := representedCommon_tensor_fubini v η c hcommonSource.1
  have htotalFubini := representedCommon_tensor_fubini v η
    (fun z => c z + f z) htotalSplit.1
  have htotalNested :
      (∫ t in Ioo a b, η t *
        ∫ x in D, (c (t, x) + f (t, x)) * energyTestRep v x) =
        (∫ t in Ioo a b, η t *
          ∫ x in D, c (t, x) * energyTestRep v x) + F W := by
    calc
      _ = ∫ z in Ioo a b ×ˢ D,
          (c z + f z) * φ z := htotalFubini.symm
      _ = (∫ z in Ioo a b ×ˢ D, c z * φ z) +
          (∫ z in Ioo a b ×ˢ D, f z * φ z) := htotalSplit.2
      _ = (∫ t in Ioo a b, η t *
            ∫ x in D, c (t, x) * energyTestRep v x) + F W := by
        exact congrArg₂ (fun x y : ℝ => x + y) hcFubini hfSource.2.symm
  have hraw := publicWeak_energyTensor_identity hu T hT A hA w hsections
    η hη hηc hI v
  have hcommonTensor := representedCommon_smoothTensor_pairing hD T F₀ k hk
    c hc hcommon η hη.continuous hηc v
  have hfTensor := parabolicEnergy_smoothTensor_source_eq hD F f hFpair
    v η hη.continuous hηc
  exact representedCommon_final_equation _ _ _ _ _ _ hraw htotalNested
    hcommonTensor hfTensor.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
