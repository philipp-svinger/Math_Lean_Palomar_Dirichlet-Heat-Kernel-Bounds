/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AllDimensionMixedIntervalSolver

/-! A retained all-dimension strict mixed-source approximation family on an
arbitrary finite interval, with its energy and tensor limits. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem allDimensionMixedApproximation_energyPairing
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hG : ∀ n, ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x)
    (Fₙ : ℕ → ParabolicEnergy d s D I →L[ℝ] ℝ)
    (hFₙ : ∀ n (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable (fun z => boundedSourceApprox (hf.mk f) n z * w z)
        (volume.restrict (I ×ˢ D)) ∧
      Fₙ n U = ∫ z in I ×ˢ D,
        boundedSourceApprox (hf.mk f) n z * w z) :
    ∀ n (W : ParabolicEnergy d s D I),
      (∫ t in I, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro n W
  have hrep : ∃ w : SpaceTime d → ℝ, ParabolicEnergy.Represents W w :=
    EnergyIntersection.exists_representative (V := HsZero d s D) (d := d) (I := I)
      (parabolicEnergyInclusion d s D) W
  let w : SpaceTime d → ℝ := Classical.choose hrep
  have hw : ParabolicEnergy.Represents W w := Classical.choose_spec hrep
  have hi := (hFₙ n W w hw).1
  have hval := (hFₙ n W w hw).2
  have hbridge : (∫ t in I, G n t ((W.val.1 : ℝ → HsZero d s D) t)) =
      ∫ z in I ×ˢ D, boundedSourceApprox (hf.mk f) n z * w z :=
    parabolicEnergy_dualPair_eq_spacetime (d := d) (s := s) (D := D) (I := I)
      (G n) (boundedSourceApprox (hf.mk f) n) (hG n) W w hw hi
  exact hbridge.trans hval.symm

private theorem allDimensionMixedApproximation_select_solved_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hab : a < b)
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
        (u n) (g n) (h n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) := by
  have hData := all_dimension_mixedSource_approximating_solutions T A hab hD hbD hs hdNat q r hq hr
    hgap f hf hN F₀ k hk h₀
  let Q : ℝ≥0∞ := Classical.choose hData
  have hAfterQ := Classical.choose_spec hData
  let P : ℝ≥0∞ := Classical.choose hAfterQ
  have hAfterP := Classical.choose_spec hAfterQ
  let G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterP
  have hAfterG := Classical.choose_spec hAfterP
  let u : ℕ → Lp V 2 (volume.restrict (Ioo a b)) := Classical.choose hAfterG
  have hAfterU := Classical.choose_spec hAfterG
  let g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterU
  have hAfterg := Classical.choose_spec hAfterU
  let h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterg
  have hFamilyData := Classical.choose_spec hAfterg
  have hFamily : ∀ n,
      IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
          G n t v = ∫ x in D,
            boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f :=
    hFamilyData.2.2.2.2.2.2.2.1
  refine ⟨G, u, g, h, ?_, ?_⟩
  · intro n
    exact (hFamily n).1
  · intro n
    exact (hFamily n).2.1

/-- In every positive dimension, retain the actual bounded-source solutions
and their compatible limits for an arbitrary finite interval. The source
functionals and all pairings use the same representatives
`boundedSourceApprox (hf.mk f) n` that define the solved forcing terms. -/
theorem all_dimension_mixedSource_exists_approximating_tensor_solution_interval
    {d : ℕ} {s a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T)
    (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (_hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)),
    ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
        (uₙ n) (gₙ n) (hₙ n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) *
            (HsZero.toL2Domain s D v) x) ∧
      Tendsto uₙ atTop (𝓝 u) ∧
      TendstoUniformlyOn hₙ h atTop (Icc a b) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      h a = h₀ ∧
      Tendsto Fₙ atTop (𝓝 F) ∧
      (∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W) ∧
      (∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z * φ z)
          (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f z * φ z) ∧
      (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η)
        (_hηI : tsupport η ⊆ Ioo a b),
        ∀ v : HsZero d s D,
          -(∫ t in Ioo a b,
              deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
            (∫ t in Ioo a b,
              η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
            (∫ t in Ioo a b, η t * F₀ t v) +
              (∫ t in Ioo a b, η t * T.pivot (k t) v) +
              F (EnergyIntersection.smoothTensor (V := HsZero d s D)
                (parabolicEnergyInclusion d s D) (Ioo a b) η
                hη.continuous hc v)) := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk h₀
  let : CompleteSpace (HsZero d s D) := T.completeV
  let : CompleteSpace (Lp ℝ 2 (volume.restrict D)) := T.completeH
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < 2 * s := mul_pos (by norm_num) hs.1
  let ρ : ℝ := (b - a) ^ ((2 * s)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlen _
  have hRData : ∃ R : ℝ, ρ < R ∧ D ⊆ Metric.ball (0 : Space d) R :=
    hbD.subset_ball_lt ρ (0 : Space d)
  let R : ℝ := Classical.choose hRData
  have hRDataSpec : ρ < R ∧ D ⊆ Metric.ball (0 : Space d) R :=
    Classical.choose_spec hRData
  have hρR : ρ < R := hRDataSpec.1
  have hDB : D ⊆ Metric.ball (0 : Space d) R := hRDataSpec.2
  have hR : 0 < R := lt_trans hρ hρR
  have hρpower : ρ ^ (2 * s) = b - a := by
    dsimp only [ρ]
    exact Real.rpow_inv_rpow hlen.le hp.ne'
  have htime : b - a < R ^ (2 * s) := by
    rw [← hρpower]
    exact Real.rpow_lt_rpow hρ.le hρR hp
  have hleft : b - R ^ (2 * s) < a := by linarith
  have hI : Ioo a b ⊆ Ioo (b - R ^ (2 * s)) b := by
    intro t ht
    exact ⟨hleft.trans ht.1, ht.2⟩
  have hCData := all_dimension_mixedSource_interval_energyFunctional_approximation
    hs hdNat q r hq hr hgap
  let C : ℝ := Classical.choose hCData
  have hCDataSpec := Classical.choose_spec hCData
  have hCyl := hCDataSpec.2
  have hfunctionals := hCyl R hR b (0 : Space d) D hDB (Ioo a b)
    measurableSet_Ioo hI f hf hN
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hfunctionals
  have hfunctionalsF := Classical.choose_spec hfunctionals
  let Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hfunctionalsF
  have hprops := Classical.choose_spec hfunctionalsF
  have hFpair := hprops.2.2.1
  have hFₙpair := hprops.2.2.2.1
  have hFₙtendsto : Tendsto Fₙ atTop (𝓝 F) := hprops.2.2.2.2
  have hfamilyData :
      ∃ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
        (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
          (uₙ n) (gₙ n) (hₙ n)) ∧
        (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
          G n t v = ∫ x in D,
            boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) :=
    allDimensionMixedApproximation_select_solved_family T A hab hD hbD hs.1 hdNat q r hq hr hgap
      f hf hN F₀ k hk h₀
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamilyData
  have hAfterG := Classical.choose_spec hfamilyData
  let uₙ : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterG
  have hAfterU := Classical.choose_spec hAfterG
  let gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hAfterU
  have hAfterg := Classical.choose_spec hAfterU
  let hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterg
  have hfamily := Classical.choose_spec hAfterg
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (uₙ n) (gₙ n) (hₙ n) := hfamily.1
  have hGraw := hfamily.2
  have hG : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x := by
    intro n
    filter_upwards [hGraw n] with t ht
    intro v
    simpa only [hT, HsZero.toL2DomainCLM_apply] using ht v
  have hlimit := all_dimension_mixedSource_approximating_energy_limit_interval hs hdNat q r hq hr
    hgap
    hab D hD hbD T A hT f hf hN F₀ k h₀ G uₙ gₙ hₙ hsol hG
  let u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hlimit
  have hlimitU := Classical.choose_spec hlimit
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hlimitU
  have hlimitH := Classical.choose_spec hlimitU
  have hu : Tendsto uₙ atTop (𝓝 u) := hlimitH.1
  have hh : TendstoUniformlyOn hₙ h atTop (Icc a b) := hlimitH.2.1
  have hcont : ContinuousOn h (Icc a b) := hlimitH.2.2.1
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (u t)) := hlimitH.2.2.2.1
  have hinit : h a = h₀ := hlimitH.2.2.2.2
  have hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W :=
    allDimensionMixedApproximation_energyPairing f hf G hG Fₙ hFₙpair
  refine ⟨G, uₙ, gₙ, hₙ, u, h, Fₙ, F, hsol, hG, hu, hh, hcont, hae,
    hinit, hFₙtendsto, hpair, hFpair, ?_⟩
  intro η hη hc hηI v
  exact parabolic_energyDual_tensor_equation_limit
    (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
    (K := Lp ℝ 2 (volume : Measure (Space d))) T A
    (parabolicEnergyInclusion d s D) a b F₀ k h₀ G uₙ gₙ hₙ hsol u hu
    Fₙ F hFₙtendsto hpair η hη hc hηI v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
