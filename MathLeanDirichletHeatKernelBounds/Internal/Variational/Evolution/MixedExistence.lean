/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedSolver

/-! Cylinder-scope existence for the strict mixed-source class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Topology ENNReal

private theorem mixedSource_select_approximation_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T) (hab : a < b)
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (G : ℕ → Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        G n t v = ∫ x in D,
          boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) := by
  obtain ⟨_, _, G, u, g, h, _, _, _, _, _, _, _, hfamily, _, _, _⟩ :=
    mixedSource_approximating_solutions T A hab hD hbD hs hd q r hq hr hgap
      f hf hN F₀ k hk h₀
  refine ⟨G, u, g, h, ?_, ?_⟩
  · intro n
    exact (hfamily n).1
  · intro n
    exact (hfamily n).2.1

private theorem mixedSource_approximation_pairing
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
        Integrable
            (fun z => boundedSourceApprox (hf.mk f) n z * w z)
            (volume.restrict (I ×ˢ D)) ∧
          Fₙ n U = ∫ z in I ×ˢ D,
            boundedSourceApprox (hf.mk f) n z * w z) :
    ∀ n (W : ParabolicEnergy d s D I),
      (∫ t in I, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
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

/-- Assemble the existing cylinder approximations into a continuous-trace
mixed-source solution and its energy-dual tensor equation. The functional
bound retains the original mixed norm; this is not the final solution-energy
estimate. -/
theorem mixedSource_exists_tensor_solution
    {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    : ∃ (C : ℝ), 0 < C ∧
      ∀ (R : ℝ) (_hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
        (D : Set (Space d)) (_hD : MeasurableSet D)
        (_hDB : D ⊆ Metric.ball x₀ R),
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
        (f : SpaceTime d → ℝ)
        (_hf : AEStronglyMeasurable f
          (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
        (_hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
        (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2
          (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
        (k : ℝ → Lp ℝ 2 (volume.restrict D))
        (_hk : Integrable k (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
        (h₀ : Lp ℝ 2 (volume.restrict D)),
      ∃ (u : Lp (HsZero d s D) 2
          (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D))
        (F : ParabolicEnergy d s D (Ioo (t₀ - R ^ (2 * s)) t₀) →L[ℝ] ℝ),
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f).toReal ∧
        ContinuousOn h (Icc (t₀ - R ^ (2 * s)) t₀) ∧
        h =ᵐ[volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)]
          (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
        h (t₀ - R ^ (2 * s)) = h₀ ∧
        (∀ (U : ParabolicEnergy d s D (Ioo (t₀ - R ^ (2 * s)) t₀))
            (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
            Integrable (fun z => f z * w z)
                (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)) ∧
              F U = ∫ z in Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D, f z * w z) ∧
        (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
          (hc : HasCompactSupport η)
          (_hI : tsupport η ⊆ Ioo (t₀ - R ^ (2 * s)) t₀),
          ∀ v : HsZero d s D,
            -(∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
              (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
                (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                  η t * F₀ t v) +
                  (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                    η t * T.pivot (k t) v) +
                  F (EnergyIntersection.smoothTensor (V := HsZero d s D)
                    (parabolicEnergyInclusion d s D)
                    (Ioo (t₀ - R ^ (2 * s)) t₀) η hη.continuous hc v)) := by
  have hconstants :=
    mixedSource_energyFunctional_approximation hs hd q r hq hr hgap
  let C : ℝ := Classical.choose hconstants
  have hC : 0 < C := (Classical.choose_spec hconstants).1
  have hCdata := (Classical.choose_spec hconstants).2
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk h₀
  let a := t₀ - R ^ (2 * s)
  let b := t₀
  have hab : a < b := by
    dsimp only [a, b]
    exact sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hfamily :=
    mixedSource_select_approximation_family (V := HsZero d s D)
      (d := d) (s := s) (a := a) (b := b) (D := D) T A hab hD
      (Metric.isBounded_ball.subset hDB) hs.1 hd q r hq hr hgap f hf hN
      F₀ k hk h₀
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamily
  have hfamilyG := Classical.choose_spec hfamily
  let U : ℕ → Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamilyG
  have hfamilyU := Classical.choose_spec hfamilyG
  let g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hfamilyU
  have hfamilyg := Classical.choose_spec hfamilyU
  let hFam : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hfamilyg
  have hfamilyH := Classical.choose_spec hfamilyg
  have hsol : ∀ n, IsParabolicSolutionL1H T A a b
      (F₀ + G n) k h₀ (U n) (g n) (hFam n) := hfamilyH.1
  have hG := hfamilyH.2
  have hG' : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G n t v = ∫ x in D,
        boundedSourceApprox (hf.mk f) n (t, x) *
          (HsZero.toL2Domain s D v) x := by
    intro n
    filter_upwards [hG n] with t ht
    intro v
    simpa only [hT, HsZero.toL2DomainCLM_apply] using ht v
  have hlimit :=
    mixedSource_approximating_energy_limit (d := d) (s := s)
      hs hd q r hq hr hgap R hR t₀ x₀
      D hD hDB T A hT f hf hN F₀ k h₀ G U g hFam hsol hG'
  let u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hlimit
  have hlimitU := Classical.choose_spec hlimit
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hlimitU
  have hlimitH := Classical.choose_spec hlimitU
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := hlimitH.1
  have hcont : ContinuousOn h (Icc a b) := hlimitH.2.2.1
  have hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := hlimitH.2.2.2.1
  have hinit : h a = h₀ := hlimitH.2.2.2.2
  have hfunctionals := hCdata R hR t₀ x₀ D hDB f hf hN
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hfunctionals
  have hfunctionalsF := Classical.choose_spec hfunctionals
  let Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hfunctionalsF
  have hfunctionalProperties := Classical.choose_spec hfunctionalsF
  have hFbound := hfunctionalProperties.1
  have hFeval := hfunctionalProperties.2.2.1
  have hFₙeval := hfunctionalProperties.2.2.2.1
  have hFconv : Filter.Tendsto Fₙ Filter.atTop (𝓝 F) :=
    hfunctionalProperties.2.2.2.2
  have hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W :=
    mixedSource_approximation_pairing (d := d) (s := s) (D := D) (I := Ioo a b)
      f hf G hG' Fₙ hFₙeval
  refine ⟨u, h, F, hFbound, hcont, hae, hinit, hFeval, ?_⟩
  intro η hη hc hI v
  exact parabolic_energyDual_tensor_equation_limit
    (V := HsZero d s D) (H := Lp ℝ 2 (volume.restrict D))
    (K := Lp ℝ 2 (volume : Measure (Space d))) T A
    (parabolicEnergyInclusion d s D) a b F₀ k h₀ G U g hFam hsol u hU
    Fₙ F hFconv hpair η hη hc hI v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
