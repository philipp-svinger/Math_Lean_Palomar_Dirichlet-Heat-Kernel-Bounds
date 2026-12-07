/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedDerivativeTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedCrossTesting

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! Two-path integration by parts for the original derivative-only strict
mixed-source equations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem mixedDerivativeCross_add_form (p x y z form source : ℝ)
    (hraw : p = x + y + z) (hsource : source = x + form) :
    p + form = source + y + z := by
  linarith only [hraw, hsource]

private theorem mixedDerivativeCross_cancel
    (E A₁ A₂ F₁ F₂ G₁ G₂ K₁ K₂ S₁ S₂ : ℝ)
    (hcross : E + A₁ + A₂ = F₁ + F₂ + K₁ + K₂ + S₁ + S₂)
    (hF₁ : F₁ = G₁ + A₁) (hF₂ : F₂ = G₂ + A₂) :
    E = G₁ + G₂ + K₁ + K₂ + S₁ + S₂ := by
  linarith only [hcross, hF₁, hF₂]

/-- Two arbitrary derivative-only strict mixed-source tensor paths have
continuous compatible H traces and satisfy the actual-source cross energy
identity on every ordered closed subinterval. The two paths may have
independent strict mixed exponents and different actual sources. -/
theorem mixed_derivative_integration_by_parts_on_subinterval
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
      (_hEq₁ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
        ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) =
          (∫ t in Ioo a b, η t * g₁ t w) +
            (∫ t in Ioo a b, η t * T.pivot (k₁ t) w) +
              (∫ t in Ioo a b,
                η t * ∫ x in D, f₁ (t, x) * energyTestRep w x))
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
      (g₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₂ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₂ : Integrable k₂ (volume.restrict (Ioo a b)))
      (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₂ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
        ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) =
          (∫ t in Ioo a b, η t * g₂ t w) +
            (∫ t in Ioo a b, η t * T.pivot (k₂ t) w) +
              (∫ t in Ioo a b,
                η t * ∫ x in D, f₂ (t, x) * energyTestRep w x)),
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
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => g₁ t ((v : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => g₂ t ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₁ t, q t⟫_ℝ) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₂ t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * ψ z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * φ z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        ⟪h e, q e⟫_ℝ - ⟪h c, q c⟫_ℝ =
          (∫ t in c..e, g₁ t ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, g₂ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k₁ t, q t⟫_ℝ) +
            (∫ t in c..e, ⟪k₂ t, h t⟫_ℝ) +
            (∫ z in Ioo c e ×ˢ D, f₁ z * ψ z) +
            (∫ z in Ioo c e ×ˢ D, f₂ z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT f₁ f₂ hf₁ hN₁ g₁ k₁ hk₁ u hEq₁ hf₂ hN₂ g₂ k₂ hk₂ v hEq₂
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let A : MeasurableEnergyForm T := varyingInnerForm T
  let F₀₁ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ :=
    g₁ + A.timeAction μ u
  let F₀₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ :=
    g₂ + A.timeAction μ v
  have hEqForm₁ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((u : ℝ → HsZero d s D) t) w) =
        (∫ t in Ioo a b, η t * F₀₁ t w) +
          (∫ t in Ioo a b, η t * T.pivot (k₁ t) w) +
          (∫ t in Ioo a b,
            η t * ∫ x in D, f₁ (t, x) * energyTestRep w x) := by
    intro η hη hc hηI w
    exact mixedDerivativeCross_add_form _ _ _ _ _ _
      (hEq₁ η hη hc hηI w)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g₁ u η hη hc w)
  have hEqForm₂ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((v : ℝ → HsZero d s D) t) w) =
        (∫ t in Ioo a b, η t * F₀₂ t w) +
          (∫ t in Ioo a b, η t * T.pivot (k₂ t) w) +
          (∫ t in Ioo a b,
            η t * ∫ x in D, f₂ (t, x) * energyTestRep w x) := by
    intro η hη hc hηI w
    exact mixedDerivativeCross_add_form _ _ _ _ _ _
      (hEq₂ η hη hc hηI w)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g₂ v η hη hc w)
  have hconstructed := mixed_energy_integration_by_parts_on_subinterval
    hs hd q₁ r₁ q₂ r₂ hq₁ hr₁ hgap₁ hq₂ hr₂ hgap₂ a b hab D hD hbD
    T A A hT f₁ f₂ hf₁ hN₁ F₀₁ k₁ hk₁ u hEqForm₁
    hf₂ hN₂ F₀₂ k₂ hk₂ v hEqForm₂
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hconstructed
  have hAfterh := Classical.choose_spec hconstructed
  let q : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterh
  have hAfterq := Classical.choose_spec hAfterh
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterq
  have hAfterU := Classical.choose_spec hAfterq
  let V : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterU
  have hAfterV := Classical.choose_spec hAfterU
  let φ : SpaceTime d → ℝ := Classical.choose hAfterV
  have hAfterφ := Classical.choose_spec hAfterV
  let ψ : SpaceTime d → ℝ := Classical.choose hAfterφ
  have hresult := Classical.choose_spec hAfterφ
  refine ⟨h, q, U, V, φ, ψ,
    hresult.1, hresult.2.1, hresult.2.2.1, hresult.2.2.2.1,
    hresult.2.2.2.2.1, hresult.2.2.2.2.2.1,
    hresult.2.2.2.2.2.2.1, hresult.2.2.2.2.2.2.2.1,
    hresult.2.2.2.2.2.2.2.2.1, hresult.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro c e hc he hce
  have hsubinterval := hresult.2.2.2.2.2.2.2.2.2.2 c e hc he hce
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hg₁int : IntegrableOn
      (fun t => g₁ t ((v : ℝ → HsZero d s D) t)) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) (dualPair_integrable g₁ v) hsub
  have hg₂int : IntegrableOn
      (fun t => g₂ t ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) (dualPair_integrable g₂ u) hsub
  have hF₀₁pair :
      (∫ t in c..e, F₀₁ t ((v : ℝ → HsZero d s D) t)) =
        (∫ t in c..e, g₁ t ((v : ℝ → HsZero d s D) t)) +
          ∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            ((v : ℝ → HsZero d s D) t) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      dualSource_add_timeAction_pair_setIntegral T A hsub g₁ u v
  have hF₀₂pair :
      (∫ t in c..e, F₀₂ t ((u : ℝ → HsZero d s D) t)) =
        (∫ t in c..e, g₂ t ((u : ℝ → HsZero d s D) t)) +
          ∫ t in c..e, A.formOperator t ((v : ℝ → HsZero d s D) t)
            ((u : ℝ → HsZero d s D) t) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      dualSource_add_timeAction_pair_setIntegral T A hsub g₂ v u
  have hbalance := hsubinterval.2.2.2.2.2.2.2.2
  refine ⟨hg₁int, hg₂int, hsubinterval.2.2.2.2.1,
    hsubinterval.2.2.2.2.2.1, hsubinterval.2.2.2.2.2.2.1,
    hsubinterval.2.2.2.2.2.2.2.1, ?_⟩
  exact mixedDerivativeCross_cancel _ _ _ _ _ _ _ _ _ _ _ hbalance
    hF₀₁pair hF₀₂pair

end MathLeanDirichletHeatKernelBounds.Internal.Variational
