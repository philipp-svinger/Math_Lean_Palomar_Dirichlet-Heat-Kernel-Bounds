/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedEnergyTesting

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! Legal time testing for the original derivative-only strict mixed-source equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

/-- Adding the actual form action to a dual source adds its scalar tensor integral. -/
theorem dualSource_add_timeAction_tensor
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (I : Set ℝ)
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (u : Lp V 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hc : HasCompactSupport η) (v : V) :
    (∫ t in I, η t * (g + A.timeAction (volume.restrict I) u) t v) =
      (∫ t in I, η t * g t v) + ∫ t in I, η t * A.formOperator t (u t) v := by
  let μ := volume.restrict I
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hi (P : Lp (V →L[ℝ] ℝ) 2 μ) : Integrable (fun t => η t * P t v) μ :=
    memLp_one_iff_integrable.mp (hη₂.mul (E.comp_memLp' (Lp.memLp P)))
  have hpoint : (fun t => η t * (g + A.timeAction μ u) t v) =ᵐ[μ]
      (fun t => η t * g t v + η t * (A.timeAction μ u) t v) := by
    filter_upwards [Lp.coeFn_add g (A.timeAction μ u)] with t ht
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    simp only [Pi.add_apply, _root_.add_apply] at hv
    exact (congrArg (fun x : ℝ => η t * x) hv).trans (mul_add _ _ _)
  have hform : (∫ t in I, η t * (A.timeAction μ u) t v) =
      ∫ t in I, η t * A.formOperator t (u t) v := by
    apply integral_congr_ae
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => η t * L v) ht
  exact ((integral_congr_ae hpoint).trans
    (integral_add (hi g) (hi (A.timeAction μ u)))).trans
      (congrArg (fun x : ℝ => (∫ t in I, η t * g t v) + x) hform)

/-- The same added action pairs with an arbitrary L² energy test on a smaller set. -/
theorem dualSource_add_timeAction_pair_setIntegral
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {I J : Set ℝ}
    (hJ : J ⊆ I) (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (u v : Lp V 2 (volume.restrict I)) :
    (∫ t in J, (g + A.timeAction (volume.restrict I) u) t (v t)) =
      (∫ t in J, g t (v t)) + ∫ t in J, A.formOperator t (u t) (v t) := by
  let μ := volume.restrict I
  have hg : IntegrableOn (fun t => g t (v t)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable g v) hJ
  have hA : IntegrableOn (fun t => (A.timeAction μ u) t (v t)) J volume :=
    IntegrableOn.mono_set (s := J) (dualPair_integrable (A.timeAction μ u) v) hJ
  have hpoint : (fun t => (g + A.timeAction μ u) t (v t)) =ᵐ[μ]
      (fun t => g t (v t) + (A.timeAction μ u) t (v t)) := by
    filter_upwards [Lp.coeFn_add g (A.timeAction μ u)] with t ht
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L (v t)) ht
    simpa only [Pi.add_apply, _root_.add_apply] using hv
  have hform : (fun t => (A.timeAction μ u) t (v t)) =ᵐ[μ]
      (fun t => A.formOperator t (u t) (v t)) := by
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => L (v t)) ht
  exact ((integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hJ hpoint)).trans
    (integral_add hg hA)).trans
      (congrArg (fun x : ℝ => (∫ t in J, g t (v t)) + x)
        (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hJ hform)))

private theorem mixedDerivative_add_form (p x y z A F : ℝ)
    (hp : p = x + y + z) (hF : F = x + A) : p + A = F + y + z := by
  linarith only [hp, hF]

private theorem mixedDerivative_cancel (E A F G K S : ℝ)
    (h : E + A = F + K + S) (hF : F = G + A) : E = G + K + S := by
  linarith only [h, hF]

/-- An arbitrary derivative-only strict mixed-source tensor path has a
continuous compatible H trace and the actual-source energy formula on every
ordered closed subinterval. The proof adds a coercive auxiliary form to the
dual source, applies the form-equation energy consumer, and cancels that same
form action on each subinterval. -/
theorem mixed_derivative_energy_test_on_subinterval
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
    (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) =
        (∫ t in Ioo a b, η t * g t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => g t ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 =
          (∫ t in c..e, g t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k t, h t⟫_ℝ) +
              ∫ z in Ioo c e ×ˢ D, f z * φ z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT f hf hN g k hk u hEq
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let A : MeasurableEnergyForm T := varyingInnerForm T
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ := g + A.timeAction μ u
  have hEqForm : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x) := by
    intro η hη hc hηI v
    exact mixedDerivative_add_form _ _ _ _ _ _ (hEq η hη hc hηI v)
      (dualSource_add_timeAction_tensor T A (Ioo a b) g u η hη hc v)
  have hex := mixed_energy_test_on_subinterval hs hd q r hq hr hgap a b hab D hD hbD
    T A hT f hf hN F₀ k hk u hEqForm
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hex
  have hx₁ := Classical.choose_spec hex
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let φ : SpaceTime d → ℝ := Classical.choose hx₂
  have hp := Classical.choose_spec hx₂
  refine ⟨h, U, φ, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  intro c e hc he hce
  have hendpoint := hp.2.2.2.2.2 c e hc he hce
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hgint : IntegrableOn (fun t => g t ((u : ℝ → HsZero d s D) t))
      (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) (dualPair_integrable g u) hsub
  have hFint : (∫ t in c..e, F₀ t ((u : ℝ → HsZero d s D) t)) =
      (∫ t in c..e, g t ((u : ℝ → HsZero d s D) t)) +
        ∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
          ((u : ℝ → HsZero d s D) t) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      dualSource_add_timeAction_pair_setIntegral T A hsub g u u
  exact ⟨hgint, hendpoint.2.2.1, hendpoint.2.2.2.1,
    mixedDerivative_cancel _ _ _ _ _ _ hendpoint.2.2.2.2 hFint⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
