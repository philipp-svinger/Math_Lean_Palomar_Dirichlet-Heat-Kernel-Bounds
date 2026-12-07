/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.IndependentMixedPotentialTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelChainL2

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NegativeChainL2

/-! Actual positive-part, negative-part, and nonnegative-level testing for a
tensor path with two independently admissible strict mixed physical sources.
The potential adapter constructs the trace, energy test, and both represented
sources from the tensor equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

/-- Test an actual two-source strict mixed tensor path by its positive part on
every ordered closed subinterval. Each physical source retains its own strict
mixed exponent pair; the dual and L¹(H) pivot sources remain separate. -/
theorem independentMixed_positivePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ : ℝ≥0∞) (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (q₂ r₂ : ℝ≥0∞) (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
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
          ((∫ t in Ioo a b,
              η t * ∫ x in D, f₁ (t, x) * energyTestRep v x) -
            (∫ t in Ioo a b,
              η t * ∫ x in D, f₂ (t, x) * energyTestRep v x))) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f₁ z * positivePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * positivePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      IntegrableOn
        (fun t => F₀ t (HsZero.positivePart s D
          ((u : ℝ → HsZero d s D) t))) (Ioo a b) volume ∧
      IntegrableOn
        (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t)))
        (Ioo a b) volume ∧
      IntegrableOn (fun t => ⟪k t, positivePartL2 (h t)⟫_ℝ)
        (Ioo a b) volume ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t (HsZero.positivePart s D
            ((u : ℝ → HsZero d s D) t))) (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, positivePartL2 (h t)⟫_ℝ)
          (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * positivePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * positivePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ((1 / 2 : ℝ) * ‖positivePartL2 (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖positivePartL2 (h c)‖ ^ 2 +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t)))) =
          (∫ t in c..e,
            F₀ t (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t))) +
          (∫ t in c..e, ⟪k t, positivePartL2 (h t)⟫_ℝ) +
          ((∫ z in Ioo c e ×ˢ D, f₁ z * positivePart (φ z)) -
            ∫ z in Ioo c e ×ˢ D, f₂ z * positivePart (φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  exact independentMixed_potential_test_on_subinterval hs hd
    q₁ r₁ hq₁ hr₁ hgap₁ q₂ r₂ hq₂ hr₂ hgap₂
    a b hab D hD hbD positivePart positivePart_lipschitz
    (by simp only [positivePart, max_self]) positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq

private def reflectedNegativePart (x : ℝ) : ℝ := -negativePart x

private theorem reflectedNegativePart_lipschitz :
    LipschitzWith 1 reflectedNegativePart := by
  change LipschitzWith 1 (fun x : ℝ => -negativePart x)
  exact negativePart_lipschitz.neg

private theorem reflectedNegativePart_zero : reflectedNegativePart 0 = 0 := by
  simp [reflectedNegativePart, negativePart]

/-- The L² realization of the signed negative-part contraction is the
negative of Mathlib's nonnegative `Lp.negPart`. -/
private theorem reflectedNegativePart_compLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) :
    reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero u =
      -Lp.negPart u := by
  apply Lp.ext
  have hcomp := reflectedNegativePart_lipschitz.coeFn_compLp
    reflectedNegativePart_zero u
  have hneg := Lp.coeFn_negPart_eq_max u
  filter_upwards [hcomp, hneg, Lp.coeFn_neg (Lp.negPart u)] with x hcomp hneg hn
  calc
    (reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero u) x =
        reflectedNegativePart (u x) := hcomp
    _ = -(max (-(u x)) 0) := rfl
    _ = -(Lp.negPart u x) := congrArg Neg.neg hneg.symm
    _ = (-Lp.negPart u) x := hn.symm

/-- The genuine Hˢ-zero realization of the signed negative-part contraction
is the negative of the actual zero-exterior negative part. This uses
injectivity of the spatial L² inclusion, not a difference-Lipschitz claim in
the Hˢ norm. -/
private theorem hsZero_comp_lipschitz_reflectedNegativePart
    {d : ℕ} (s : ℝ) (D : Set (Space d)) (v : HsZero d s D) :
    HsZero.comp_lipschitz s D v reflectedNegativePart_lipschitz
      reflectedNegativePart_zero = -HsZero.negativePart s D v := by
  apply HsZero.toL2Domain_injective s D
  calc
    HsZero.toL2Domain s D
        (HsZero.comp_lipschitz s D v reflectedNegativePart_lipschitz
          reflectedNegativePart_zero) =
        reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero
          (HsZero.toL2Domain s D v) :=
      hsZero_toL2Domain_comp_lipschitz s D v reflectedNegativePart_lipschitz
        reflectedNegativePart_zero
    _ = -Lp.negPart (HsZero.toL2Domain s D v) :=
      reflectedNegativePart_compLp (HsZero.toL2Domain s D v)
    _ = HsZero.toL2Domain s D (-HsZero.negativePart s D v) := by
      change -Lp.negPart (HsZero.toL2Domain s D v) =
        (HsZero.toL2DomainCLM s D) (-HsZero.negativePart s D v)
      exact (congrArg Neg.neg (hsZero_toL2Domain_negativePart s D v).symm).trans
        ((HsZero.toL2DomainCLM s D).map_neg (HsZero.negativePart s D v)).symm

private theorem reflectedNegativePart_dual_apply {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (L : HsZero d s D →L[ℝ] ℝ) (v : HsZero d s D) :
    L (HsZero.comp_lipschitz s D v reflectedNegativePart_lipschitz
      reflectedNegativePart_zero) = -L (HsZero.negativePart s D v) :=
  (congrArg L (hsZero_comp_lipschitz_reflectedNegativePart s D v)).trans
    (L.map_neg _)

private theorem reflectedNegativePart_inner {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (k u : Lp ℝ 2 μ) :
    ⟪k, reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero u⟫_ℝ =
      -⟪k, Lp.negPart u⟫_ℝ :=
  (congrArg (fun v : Lp ℝ 2 μ => ⟪k, v⟫_ℝ)
    (reflectedNegativePart_compLp u)).trans (inner_neg_right _ _)

private theorem integrable_of_eq_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ)
    (he : ∀ x, f x = -(g x)) : Integrable g μ :=
  integrable_neg_iff.mp (hf.congr (Filter.Eventually.of_forall he))

private theorem intervalIntegral_eq_neg_of_eq_neg (a b : ℝ) (f g : ℝ → ℝ)
    (he : ∀ t, f t = -(g t)) :
    (∫ t in a..b, f t) = -(∫ t in a..b, g t) := by
  calc
    (∫ t in a..b, f t) = ∫ t in a..b, -(g t) :=
      intervalIntegral.integral_congr (fun t _ => he t)
    _ = -(∫ t in a..b, g t) := intervalIntegral.integral_neg

private theorem integral_eq_neg_of_eq_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (he : ∀ x, f x = -(g x)) :
    (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  calc
    (∫ x, f x ∂μ) = ∫ x, -(g x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = -(∫ x, g x ∂μ) := integral_neg _

private theorem independentMixed_negative_balance_transfer
    (Je Jc Ee Ec A F K S₁ S₂ An Fn Kn G₁ G₂ : ℝ)
    (hb : Je - Jc + An = Fn + Kn + (G₁ - G₂))
    (he : Je = Ee) (hc : Jc = Ec) (ha : An = -A)
    (hf : Fn = -F) (hk : Kn = -K)
    (hG₁ : G₁ = -S₁) (hG₂ : G₂ = -S₂) :
    Ee - Ec - A = -F - K - (S₁ - S₂) := by
  linarith only [hb, he, hc, ha, hf, hk, hG₁, hG₂]

/-- Test an actual two-source strict mixed tensor path by its nonnegative
negative part on every ordered closed subinterval. Its signed normal
contraction is the negative of the actual zero-exterior negative part, so the
form, dual, pivot, and source-difference terms all retain their signs. -/
theorem independentMixed_negativePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ : ℝ≥0∞) (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (q₂ r₂ : ℝ≥0∞) (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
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
          ((∫ t in Ioo a b,
              η t * ∫ x in D, f₁ (t, x) * energyTestRep v x) -
            (∫ t in Ioo a b,
              η t * ∫ x in D, f₂ (t, x) * energyTestRep v x))) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f₁ z * negativePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * negativePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      IntegrableOn
        (fun t => F₀ t (HsZero.negativePart s D
          ((u : ℝ → HsZero d s D) t))) (Ioo a b) volume ∧
      IntegrableOn
        (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))
        (Ioo a b) volume ∧
      IntegrableOn (fun t => ⟪k t, Lp.negPart (h t)⟫_ℝ)
        (Ioo a b) volume ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t (HsZero.negativePart s D
            ((u : ℝ → HsZero d s D) t))) (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, Lp.negPart (h t)⟫_ℝ)
          (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * negativePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * negativePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ((1 / 2 : ℝ) * ‖Lp.negPart (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖Lp.negPart (h c)‖ ^ 2 -
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))) =
          -(∫ t in c..e,
            F₀ t (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t))) -
          (∫ t in c..e, ⟪k t, Lp.negPart (h t)⟫_ℝ) -
          ((∫ z in Ioo c e ×ˢ D, f₁ z * negativePart (φ z)) -
            ∫ z in Ioo c e ×ˢ D, f₂ z * negativePart (φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  have hJcont : Continuous (negativePartPotential :
      Lp ℝ 2 (volume.restrict D) → ℝ) :=
    contDiff_negativePartPotential.continuous
  have hJ (x : Lp ℝ 2 (volume.restrict D)) :
      HasFDerivAt negativePartPotential
        (innerSL ℝ
          (reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero x)) x := by
    simpa only [reflectedNegativePart_compLp, map_neg] using
      hasFDerivAt_negativePartPotential x
  have hgeneric := independentMixed_potential_test_on_subinterval hs hd
    q₁ r₁ hq₁ hr₁ hgap₁ q₂ r₂ hq₂ hr₂ hgap₂
    a b hab D hD hbD reflectedNegativePart reflectedNegativePart_lipschitz
    reflectedNegativePart_zero negativePartPotential hJcont hJ
    T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  rcases hgeneric with
    ⟨h, U, φ, hUfst, hrep, hcont, hae,
      hsource₁SignedGlobal, hsource₂SignedGlobal,
      hdualSignedGlobal, hformSignedGlobal, hpivotSignedGlobal, hendpoints⟩
  have hsource₁Global := integrable_of_eq_neg _ _ _ hsource₁SignedGlobal
    (fun z => mul_neg (f₁ z) (negativePart (φ z)))
  have hsource₂Global := integrable_of_eq_neg _ _ _ hsource₂SignedGlobal
    (fun z => mul_neg (f₂ z) (negativePart (φ z)))
  have hdual (t : ℝ) := reflectedNegativePart_dual_apply s D (F₀ t)
    ((u : ℝ → HsZero d s D) t)
  have hform (t : ℝ) := reflectedNegativePart_dual_apply s D
    (A.formOperator t ((u : ℝ → HsZero d s D) t))
    ((u : ℝ → HsZero d s D) t)
  have hpivot (t : ℝ) := reflectedNegativePart_inner (k t) (h t)
  have hscalar₁ (z : SpaceTime d) :
      f₁ z * reflectedNegativePart (φ z) = -(f₁ z * negativePart (φ z)) :=
    mul_neg _ _
  have hscalar₂ (z : SpaceTime d) :
      f₂ z * reflectedNegativePart (φ z) = -(f₂ z * negativePart (φ z)) :=
    mul_neg _ _
  have hdualGlobal := integrable_of_eq_neg _ _ _ hdualSignedGlobal hdual
  have hformGlobal := integrable_of_eq_neg _ _ _ hformSignedGlobal hform
  have hpivotGlobal := integrable_of_eq_neg _ _ _ hpivotSignedGlobal hpivot
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae,
    hsource₁Global, hsource₂Global, hdualGlobal, hformGlobal, hpivotGlobal, ?_⟩
  intro c e hc he hce
  have hstep := hendpoints c e hc he hce
  have hsource₁ (z : SpaceTime d) :
      f₁ z * reflectedNegativePart (φ z) = -(f₁ z * negativePart (φ z)) :=
    hscalar₁ z
  have hsource₂ (z : SpaceTime d) :
      f₂ z * reflectedNegativePart (φ z) = -(f₂ z * negativePart (φ z)) :=
    hscalar₂ z
  refine ⟨integrable_of_eq_neg _ _ _ hstep.1 hdual,
    integrable_of_eq_neg _ _ _ hstep.2.1 hform,
    integrable_of_eq_neg _ _ _ hstep.2.2.1 hpivot,
    integrable_of_eq_neg _ _ _ hstep.2.2.2.1 hsource₁,
    integrable_of_eq_neg _ _ _ hstep.2.2.2.2.1 hsource₂, ?_⟩
  exact independentMixed_negative_balance_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hstep.2.2.2.2.2
    (negativePartPotential_eq_norm (h e)) (negativePartPotential_eq_norm (h c))
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hform)
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hdual)
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hpivot)
    (integral_eq_neg_of_eq_neg _ _ _ hsource₁)
    (integral_eq_neg_of_eq_neg _ _ _ hsource₂)

/-- Test an actual two-source strict mixed tensor path by every nonnegative
shifted level on every ordered closed subinterval. Each level is a genuine
zero-preserving contraction, so no global L² constant is used. -/
theorem independentMixed_levelPositivePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ : ℝ≥0∞) (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (q₂ r₂ : ℝ≥0∞) (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {ell : ℝ} (hell : 0 ≤ ell) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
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
          ((∫ t in Ioo a b,
              η t * ∫ x in D, f₁ (t, x) * energyTestRep v x) -
            (∫ t in Ioo a b,
              η t * ∫ x in D, f₂ (t, x) * energyTestRep v x))) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f₁ z * levelPositivePart ell (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * levelPositivePart ell (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      IntegrableOn
        (fun t => F₀ t
          (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))
        (Ioo a b) volume ∧
      IntegrableOn
        (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))
        (Ioo a b) volume ∧
      IntegrableOn
        (fun t => ⟪k t, levelPositivePartL2 hell (h t)⟫_ℝ)
        (Ioo a b) volume ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t
            (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))
          (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))
          (Ioo c e) volume ∧
        IntegrableOn
          (fun t => ⟪k t, levelPositivePartL2 hell (h t)⟫_ℝ)
          (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * levelPositivePart ell (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * levelPositivePart ell (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ((1 / 2 : ℝ) * ‖levelPositivePartL2 hell (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖levelPositivePartL2 hell (h c)‖ ^ 2 +
          (∫ t in c..e,
            A.formOperator t ((u : ℝ → HsZero d s D) t)
              (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))) =
          (∫ t in c..e,
            F₀ t
              (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell)) +
          (∫ t in c..e, ⟪k t, levelPositivePartL2 hell (h t)⟫_ℝ) +
          ((∫ z in Ioo c e ×ˢ D, f₁ z * levelPositivePart ell (φ z)) -
            ∫ z in Ioo c e ×ˢ D, f₂ z * levelPositivePart ell (φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  exact independentMixed_potential_test_on_subinterval hs hd
    q₁ r₁ hq₁ hr₁ hgap₁ q₂ r₂ hq₂ hr₂ hgap₂
    a b hab D hD hbD (levelPositivePart ell) (levelPositivePart_lipschitz ell)
    (levelPositivePart_zero hell) (levelPositivePartPotential hell)
    (contDiff_levelPositivePartPotential hell).continuous
    (hasFDerivAt_levelPositivePartPotential hell)
    T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
