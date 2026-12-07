/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedDerivativeTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedDerivativeCrossTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedWeightedTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedWeightedCrossTesting
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Weighted derivative-only adapters for the original strict mixed-source
tensor equations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

/-- A continuous scalar weight can be passed through the sum of an L² dual
source and the actual L² time action of a measurable form. -/
theorem dualSource_add_timeAction_weighted_pair
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {I : Set ℝ}
    {c e : ℝ} (hce : c ≤ e) (hI : Ioo c e ⊆ I)
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (u v : Lp V 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContinuousOn η (Icc c e)) :
    IntegrableOn (fun t => η t * g t (v t)) (Ioo c e) volume ∧
    IntegrableOn (fun t => η t * A.formOperator t (u t) (v t))
      (Ioo c e) volume ∧
    (∫ t in c..e, η t * (g + A.timeAction (volume.restrict I) u) t (v t)) =
      (∫ t in c..e, η t * g t (v t)) +
        ∫ t in c..e, η t * A.formOperator t (u t) (v t) := by
  let μ : Measure ℝ := volume.restrict I
  have hg : Integrable (fun t => g t (v t)) μ := dualPair_integrable g v
  have haction : Integrable
      (fun t => (A.timeAction μ u) t (v t)) μ :=
    dualPair_integrable (A.timeAction μ u) v
  have hgOn : IntegrableOn (fun t => g t (v t)) (Ioo c e) volume := by
    exact IntegrableOn.mono_set (s := Ioo c e) hg hI
  have hactionOn : IntegrableOn
      (fun t => (A.timeAction μ u) t (v t)) (Ioo c e) volume := by
    exact IntegrableOn.mono_set (s := Ioo c e) haction hI
  have hηg : IntegrableOn (fun t => η t * g t (v t)) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη hgOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hηaction : IntegrableOn
      (fun t => η t * (A.timeAction μ u) t (v t)) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη hactionOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hformAE : (fun t => η t * (A.timeAction μ u) t (v t)) =ᵐ[
      volume.restrict (Ioo c e)]
      (fun t => η t * A.formOperator t (u t) (v t)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI
      (A.timeAction_apply_ae u)] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => η t * L (v t)) ht
  have hηA : IntegrableOn
      (fun t => η t * A.formOperator t (u t) (v t)) (Ioo c e) volume :=
    hηaction.congr hformAE
  have hpoint :
      (fun t => η t * (g + A.timeAction μ u) t (v t)) =ᵐ[
        volume.restrict (Ioo c e)]
      (fun t => η t * g t (v t) + η t * (A.timeAction μ u) t (v t)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI
      (Lp.coeFn_add g (A.timeAction μ u))] with t ht
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L (v t)) ht
    have hv' : (g + A.timeAction μ u) t (v t) =
        g t (v t) + (A.timeAction μ u) t (v t) := by
      simpa only [Pi.add_apply, _root_.add_apply] using hv
    exact (congrArg (fun x : ℝ => η t * x) hv').trans (mul_add _ _ _)
  have hηgI : IntervalIntegrable (fun t => η t * g t (v t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηg
  have hηactionI : IntervalIntegrable
      (fun t => η t * (A.timeAction μ u) t (v t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηaction
  have hpointI :
      (∫ t in c..e, η t * (g + A.timeAction μ u) t (v t)) =
        (∫ t in c..e, η t * g t (v t)) +
          ∫ t in c..e, η t * (A.timeAction μ u) t (v t) := by
    calc
      _ = ∫ t in c..e,
          (η t * g t (v t) + η t * (A.timeAction μ u) t (v t)) := by
        simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
          using (integral_congr_ae hpoint)
      _ = (∫ t in c..e, η t * g t (v t)) +
          ∫ t in c..e, η t * (A.timeAction μ u) t (v t) :=
        intervalIntegral.integral_add hηgI hηactionI
  have hformI :
      (∫ t in c..e, η t * (A.timeAction μ u) t (v t)) =
        ∫ t in c..e, η t * A.formOperator t (u t) (v t) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
      using (integral_congr_ae hformAE)
  refine ⟨hηg, hηA, ?_⟩
  exact hpointI.trans (congrArg (fun x : ℝ =>
    (∫ t in c..e, η t * g t (v t)) + x) hformI)

private theorem mixedDerivativeWeighted_add_form (p x y z A F : ℝ)
    (hp : p = x + y + z) (hF : F = x + A) :
    p + A = F + y + z := by
  linarith only [hp, hF]

private theorem mixedDerivativeWeighted_cancel
    (p A D F G K S : ℝ)
    (hbalance : p + A = D + F + K + S)
    (hF : F = G + A) :
    p = D + G + K + S := by
  linarith only [hbalance, hF]

private theorem mixedDerivativeWeightedCross_add_form
    (p x y z A F : ℝ) (hp : p = x + y + z) (hF : F = x + A) :
    p + A = F + y + z := by
  linarith only [hp, hF]

private theorem mixedDerivativeWeightedCross_cancel
    (p A B D F₁ F₂ G₁ G₂ K₁ K₂ S₁ S₂ : ℝ)
    (hbalance : p + A + B = D + F₁ + F₂ + K₁ + K₂ + S₁ + S₂)
    (hF₁ : F₁ = G₁ + A) (hF₂ : F₂ = G₂ + B) :
    p = D + G₁ + G₂ + K₁ + K₂ + S₁ + S₂ := by
  linarith only [hbalance, hF₁, hF₂]

/-- Weighted energy testing for an arbitrary derivative-only strict
mixed-source tensor path. The path has no assumed L² derivative: its actual
dual source is retained after cancellation of the auxiliary form action. -/
theorem mixed_derivative_weighted_energy_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
    (∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
      ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) =
        (∫ t in Ioo a b, ζ t * g t v) +
          (∫ t in Ioo a b, ζ t * T.pivot (k t) v) +
          (∫ t in Ioo a b, ζ t *
            ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
        IntervalIntegrable
          (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => η t * g t ((u : ℝ → HsZero d s D) t))
          volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
          (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            (∫ t in c..e, η t * g t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * ⟪k t, h t⟫_ℝ) +
            ∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT f hf hN g k hk u hEq
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let A : MeasurableEnergyForm T := varyingInnerForm T
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ := g + A.timeAction μ u
  have hEqForm : ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
      ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          ζ t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, ζ t * F₀ t v) +
          (∫ t in Ioo a b, ζ t * T.pivot (k t) v) +
          (∫ t in Ioo a b,
            ζ t * ∫ x in D, f (t, x) * energyTestRep v x) := by
    intro ζ hζ hc hζI v
    exact mixedDerivativeWeighted_add_form _ _ _ _ _ _
      (hEq ζ hζ hc hζI v)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g u ζ hζ hc v)
  have hweighted := mixed_energy_weighted_test_on_subinterval
    hs hd q r hq hr hgap a b hab D hD hbD T A hT f hf hN F₀ k hk u hEqForm
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hweighted
  have hx₁ := Classical.choose_spec hweighted
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let φ : SpaceTime d → ℝ := Classical.choose hx₂
  have hp := Classical.choose_spec hx₂
  have hfst := hp.1
  have hrep := hp.2.1
  have hcont := hp.2.2.1
  have hae := hp.2.2.2.1
  have hsource := hp.2.2.2.2.1
  have hAC := hp.2.2.2.2.2.1
  have hendpoint := hp.2.2.2.2.2.2
  refine ⟨h, U, φ, hfst, hrep, hcont, hae, hsource, hAC, ?_⟩
  intro c e hc he hce η hη
  have hendpointData := hendpoint c e hc he hce η hη
  have hderiv := hendpointData.1
  have hK := hendpointData.2.2.2.1
  have hsourceWeighted := hendpointData.2.2.2.2.1
  have hbalance := hendpointData.2.2.2.2.2
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hpairs := dualSource_add_timeAction_weighted_pair T A hce hsub g u u
    η hη.continuous.continuousOn
  have hgI : IntervalIntegrable
      (fun t => η t * g t ((u : ℝ → HsZero d s D) t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hpairs.1
  have hF₀pair :
      (∫ t in c..e, η t * F₀ t ((u : ℝ → HsZero d s D) t)) =
        (∫ t in c..e, η t * g t ((u : ℝ → HsZero d s D) t)) +
          ∫ t in c..e, η t * A.formOperator t
            ((u : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t) := by
    simpa only [F₀] using hpairs.2.2
  have hfinal := mixedDerivativeWeighted_cancel
    (η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
      η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2))
    (∫ t in c..e, η t * A.formOperator t
      ((u : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2))
    (∫ t in c..e, η t * F₀ t ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * g t ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * ⟪k t, h t⟫_ℝ)
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f z * φ z))
    hbalance hF₀pair
  exact ⟨hderiv, hgI, hK, hsourceWeighted, hfinal⟩

/-- Weighted two-path integration by parts for arbitrary derivative-only
strict mixed-source tensor paths. The two original dual sources are retained,
and both added auxiliary form actions cancel from the final identity. -/
theorem mixed_derivative_weighted_integration_by_parts_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (g₁ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₁ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₁ : Integrable k₁ (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₁ : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
        ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) =
          (∫ t in Ioo a b, ζ t * g₁ t w) +
            (∫ t in Ioo a b, ζ t * T.pivot (k₁ t) w) +
            (∫ t in Ioo a b,
              ζ t * ∫ x in D, f₁ (t, x) * energyTestRep w x))
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
      (g₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₂ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₂ : Integrable k₂ (volume.restrict (Ioo a b)))
      (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₂ : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
        ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv ζ t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) =
          (∫ t in Ioo a b, ζ t * g₂ t w) +
            (∫ t in Ioo a b, ζ t * T.pivot (k₂ t) w) +
            (∫ t in Ioo a b,
              ζ t * ∫ x in D, f₂ (t, x) * energyTestRep w x)),
    ∃ (h q : ℝ → Lp ℝ 2 (volume.restrict D))
      (U V : ParabolicEnergy d s D (Ioo a b))
      (φ ψ : SpaceTime d → ℝ),
      U.val.1 = u ∧ V.val.1 = v ∧
      ParabolicEnergy.Represents U φ ∧ ParabolicEnergy.Represents V ψ ∧
      ContinuousOn h (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      q =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((v : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f₁ z * ψ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      AbsolutelyContinuousOnInterval (fun t => ⟪h t, q t⟫_ℝ) a b ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
        IntervalIntegrable (fun t => deriv η t * ⟪h t, q t⟫_ℝ) volume c e ∧
        IntervalIntegrable
          (fun t => η t * g₁ t ((v : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable
          (fun t => η t * g₂ t ((u : ℝ → HsZero d s D) t)) volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪k₁ t, q t⟫_ℝ) volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪k₂ t, h t⟫_ℝ) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f₁ z * ψ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f₂ z * φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        η e * ⟪h e, q e⟫_ℝ - η c * ⟪h c, q c⟫_ℝ =
          (∫ t in c..e, deriv η t * ⟪h t, q t⟫_ℝ) +
            (∫ t in c..e, η t * g₁ t ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * g₂ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, η t * ⟪k₁ t, q t⟫_ℝ) +
            (∫ t in c..e, η t * ⟪k₂ t, h t⟫_ℝ) +
            (∫ z in Ioo c e ×ˢ D, η z.1 * (f₁ z * ψ z)) +
            (∫ z in Ioo c e ×ˢ D, η z.1 * (f₂ z * φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT f₁ f₂ hf₁ hN₁ g₁ k₁ hk₁ u hEq₁ hf₂ hN₂ g₂ k₂ hk₂ v hEq₂
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let A : MeasurableEnergyForm T := varyingInnerForm T
  let F₀₁ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ := g₁ + A.timeAction μ u
  let F₀₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ := g₂ + A.timeAction μ v
  have hEqForm₁ : ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
      ∀ w : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv ζ t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) +
        (∫ t in Ioo a b,
          ζ t * A.formOperator t ((u : ℝ → HsZero d s D) t) w) =
        (∫ t in Ioo a b, ζ t * F₀₁ t w) +
          (∫ t in Ioo a b, ζ t * T.pivot (k₁ t) w) +
          (∫ t in Ioo a b,
            ζ t * ∫ x in D, f₁ (t, x) * energyTestRep w x) := by
    intro ζ hζ hc hζI w
    exact mixedDerivativeWeightedCross_add_form _ _ _ _ _ _
      (hEq₁ ζ hζ hc hζI w)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g₁ u ζ hζ hc w)
  have hEqForm₂ : ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
      ∀ w : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv ζ t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) +
        (∫ t in Ioo a b,
          ζ t * A.formOperator t ((v : ℝ → HsZero d s D) t) w) =
        (∫ t in Ioo a b, ζ t * F₀₂ t w) +
          (∫ t in Ioo a b, ζ t * T.pivot (k₂ t) w) +
          (∫ t in Ioo a b,
            ζ t * ∫ x in D, f₂ (t, x) * energyTestRep w x) := by
    intro ζ hζ hc hζI w
    exact mixedDerivativeWeightedCross_add_form _ _ _ _ _ _
      (hEq₂ ζ hζ hc hζI w)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g₂ v ζ hζ hc w)
  have hweighted := mixed_energy_weighted_integration_by_parts_on_subinterval
    hs hd q₁ r₁ q₂ r₂ hq₁ hr₁ hgap₁ hq₂ hr₂ hgap₂ a b hab D hD hbD
    T A A hT f₁ f₂ hf₁ hN₁ F₀₁ k₁ hk₁ u hEqForm₁
    hf₂ hN₂ F₀₂ k₂ hk₂ v hEqForm₂
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hweighted
  have hx₁ := Classical.choose_spec hweighted
  let q : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₂
  have hx₃ := Classical.choose_spec hx₂
  let V : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₃
  have hx₄ := Classical.choose_spec hx₃
  let φ : SpaceTime d → ℝ := Classical.choose hx₄
  have hx₅ := Classical.choose_spec hx₄
  let ψ : SpaceTime d → ℝ := Classical.choose hx₅
  have hp := Classical.choose_spec hx₅
  have hfst := hp.1
  have vfst := hp.2.1
  have hrep := hp.2.2.1
  have vrep := hp.2.2.2.1
  have hcont := hp.2.2.2.2.1
  have vcont := hp.2.2.2.2.2.1
  have hae := hp.2.2.2.2.2.2.1
  have vae := hp.2.2.2.2.2.2.2.1
  have hsource₁ := hp.2.2.2.2.2.2.2.2.1
  have hsource₂ := hp.2.2.2.2.2.2.2.2.2.1
  have hAC := hp.2.2.2.2.2.2.2.2.2.2.1
  have hendpoint := hp.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨h, q, U, V, φ, ψ, hfst, vfst, hrep, vrep, hcont, vcont,
    hae, vae, hsource₁, hsource₂, hAC, ?_⟩
  intro c e hc he hce η hη
  have hendpointData := hendpoint c e hc he hce η hη
  have hderiv := hendpointData.1
  have hK₁ := hendpointData.2.2.2.2.2.1
  have hK₂ := hendpointData.2.2.2.2.2.2.1
  have hprod₁ := hendpointData.2.2.2.2.2.2.2.1
  have hprod₂ := hendpointData.2.2.2.2.2.2.2.2.1
  have hbalance := hendpointData.2.2.2.2.2.2.2.2.2
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hpairs₁ := dualSource_add_timeAction_weighted_pair T A hce hsub g₁ u v
    η hη.continuous.continuousOn
  have hpairs₂ := dualSource_add_timeAction_weighted_pair T A hce hsub g₂ v u
    η hη.continuous.continuousOn
  have hg₁ : IntervalIntegrable
      (fun t => η t * g₁ t ((v : ℝ → HsZero d s D) t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hpairs₁.1
  have hg₂ : IntervalIntegrable
      (fun t => η t * g₂ t ((u : ℝ → HsZero d s D) t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hpairs₂.1
  have hF₁pair :
      (∫ t in c..e, η t * F₀₁ t ((v : ℝ → HsZero d s D) t)) =
        (∫ t in c..e, η t * g₁ t ((v : ℝ → HsZero d s D) t)) +
          ∫ t in c..e, η t * A.formOperator t
            ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t) := by
    simpa only [F₀₁] using hpairs₁.2.2
  have hF₂pair :
      (∫ t in c..e, η t * F₀₂ t ((u : ℝ → HsZero d s D) t)) =
        (∫ t in c..e, η t * g₂ t ((u : ℝ → HsZero d s D) t)) +
          ∫ t in c..e, η t * A.formOperator t
            ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t) := by
    simpa only [F₀₂] using hpairs₂.2.2
  have hfinal := mixedDerivativeWeightedCross_cancel
    (η e * ⟪h e, q e⟫_ℝ - η c * ⟪h c, q c⟫_ℝ)
    (∫ t in c..e, η t * A.formOperator t
      ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * A.formOperator t
      ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, deriv η t * ⟪h t, q t⟫_ℝ)
    (∫ t in c..e, η t * F₀₁ t ((v : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * F₀₂ t ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * g₁ t ((v : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * g₂ t ((u : ℝ → HsZero d s D) t))
    (∫ t in c..e, η t * ⟪k₁ t, q t⟫_ℝ)
    (∫ t in c..e, η t * ⟪k₂ t, h t⟫_ℝ)
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f₁ z * ψ z))
    (∫ z in Ioo c e ×ˢ D, η z.1 * (f₂ z * φ z))
    hbalance hF₁pair hF₂pair
  exact ⟨hderiv, hg₁, hg₂, hK₁, hK₂, hprod₁, hprod₂, hfinal⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
