/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPotentialTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelChainL2

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NegativeChainL2

/-! Actual negative-part and nonnegative shifted-level testing for strict
mixed-source tensor paths. Both adapters use the generic scalar-potential
construction, so the approximating solutions, trace, and representative are
constructed from the actual equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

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
    (he : ∀ t, f t = -(g t)) : (∫ t in a..b, f t) = -(∫ t in a..b, g t) := by
  calc
    (∫ t in a..b, f t) = ∫ t in a..b, -(g t) :=
      intervalIntegral.integral_congr (fun t _ => he t)
    _ = -(∫ t in a..b, g t) := intervalIntegral.integral_neg

private theorem integral_eq_neg_of_eq_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (he : ∀ x, f x = -(g x)) :
    (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  calc
    (∫ x, f x ∂μ) = ∫ x, -(g x) ∂μ := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = -(∫ x, g x ∂μ) := integral_neg _

private theorem negative_balance_transfer (Je Jc Ee Ec A F K S An Fn Kn Sn : ℝ)
    (hb : Je - Jc + An = Fn + Kn + Sn) (he : Je = Ee) (hc : Jc = Ec)
    (ha : An = -A) (hf : Fn = -F) (hk : Kn = -K) (hs : Sn = -S) :
    Ee - Ec - A = -F - K - S := by
  linarith only [hb, he, hc, ha, hf, hk, hs]

/-- Test an actual strict mixed-source tensor path by its nonnegative
negative part on every ordered closed subinterval. The potential and signed
normal contraction are used directly, preserving the negative sign on both
the dual and pivot source terms. -/
theorem mixed_negativePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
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
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * negativePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, Lp.negPart (h t)⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f z * negativePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ((1 / 2 : ℝ) * ‖Lp.negPart (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖Lp.negPart (h c)‖ ^ 2 -
          (∫ t in c..e,
            A.formOperator t ((u : ℝ → HsZero d s D) t)
              (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t)))) =
          -(∫ t in c..e,
            F₀ t (HsZero.negativePart s D ((u : ℝ → HsZero d s D) t))) -
          (∫ t in c..e, ⟪k t, Lp.negPart (h t)⟫_ℝ) -
          ∫ z in Ioo c e ×ˢ D, f z * negativePart (φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  have hJcont : Continuous (negativePartPotential :
      Lp ℝ 2 (volume.restrict D) → ℝ) := contDiff_negativePartPotential.continuous
  have hJ (x : Lp ℝ 2 (volume.restrict D)) :
      HasFDerivAt negativePartPotential
        (innerSL ℝ
          (reflectedNegativePart_lipschitz.compLp reflectedNegativePart_zero x)) x := by
    simpa only [reflectedNegativePart_compLp, map_neg] using
      hasFDerivAt_negativePartPotential x
  have hgeneric := mixed_potential_test_on_subinterval hs hd q r hq hr hgap
    a b hab D hD hbD reflectedNegativePart reflectedNegativePart_lipschitz
    reflectedNegativePart_zero negativePartPotential hJcont hJ T A hT f hf hN
    F₀ k hk u hEq
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hgeneric
  have hx₁ := Classical.choose_spec hgeneric
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let φ : SpaceTime d → ℝ := Classical.choose hx₂
  have hp := Classical.choose_spec hx₂
  have hUfst : U.val.1 = u := hp.1
  have hrep : ParabolicEnergy.Represents U φ := hp.2.1
  have hcont := hp.2.2.1
  have hae := hp.2.2.2.1
  have hsourceGlobal := hp.2.2.2.2.1
  have hendpoints := hp.2.2.2.2.2
  have hsourceGlobalUnsigned :
      Integrable (fun z => f z * negativePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) :=
    integrable_of_eq_neg _ _ _ hsourceGlobal (fun z => mul_neg (f z) (negativePart (φ z)))
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae, hsourceGlobalUnsigned, ?_⟩
  intro c e hc he hce
  have hstep := hendpoints c e hc he hce
  have hdual (t : ℝ) :=
    reflectedNegativePart_dual_apply s D (F₀ t) ((u : ℝ → HsZero d s D) t)
  have hform (t : ℝ) := reflectedNegativePart_dual_apply s D
    (A.formOperator t ((u : ℝ → HsZero d s D) t)) ((u : ℝ → HsZero d s D) t)
  have hpivot (t : ℝ) := reflectedNegativePart_inner (k t) (h t)
  have hscalar (z : SpaceTime d) :
      f z * reflectedNegativePart (φ z) = -(f z * negativePart (φ z)) :=
    mul_neg _ _
  refine ⟨integrable_of_eq_neg _ _ _ hstep.1 hdual,
    integrable_of_eq_neg _ _ _ hstep.2.1 hform,
    integrable_of_eq_neg _ _ _ hstep.2.2.1 hpivot,
    integrable_of_eq_neg _ _ _ hstep.2.2.2.1 hscalar, ?_⟩
  exact negative_balance_transfer _ _ _ _ _ _ _ _ _ _ _ _ hstep.2.2.2.2
    (negativePartPotential_eq_norm (h e)) (negativePartPotential_eq_norm (h c))
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hform)
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hdual)
    (intervalIntegral_eq_neg_of_eq_neg c e _ _ hpivot)
    (integral_eq_neg_of_eq_neg _ _ _ hscalar)

/-- Test an actual strict mixed-source tensor path by every nonnegative
shifted level on every ordered closed subinterval. The level map fixes zero,
so its actual `HsZero` and `L²` realizations are the ones used by the generic
potential tester without placing a constant in global `L²`. -/
theorem mixed_levelPositivePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {ell : ℝ} (hell : 0 ≤ ell) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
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
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * levelPositivePart ell (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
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
        Integrable (fun z => f z * levelPositivePart ell (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ((1 / 2 : ℝ) * ‖levelPositivePartL2 hell (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖levelPositivePartL2 hell (h c)‖ ^ 2 +
          (∫ t in c..e,
            A.formOperator t ((u : ℝ → HsZero d s D) t)
              (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell))) =
          (∫ t in c..e,
            F₀ t (HsZero.levelPositivePart s D ((u : ℝ → HsZero d s D) t) hell)) +
          (∫ t in c..e, ⟪k t, levelPositivePartL2 hell (h t)⟫_ℝ) +
          ∫ z in Ioo c e ×ˢ D, f z * levelPositivePart ell (φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  exact mixed_potential_test_on_subinterval hs hd q r hq hr hgap
    a b hab D hD hbD (levelPositivePart ell) (levelPositivePart_lipschitz ell)
    (levelPositivePart_zero hell) (levelPositivePartPotential hell)
    (contDiff_levelPositivePartPotential hell).continuous
    (hasFDerivAt_levelPositivePartPotential hell) T A hT f hf hN F₀ k hk u hEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
