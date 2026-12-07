/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPathApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.CrossEnergyIdentityLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedSourceAction

/-! Two-path integration by parts for arbitrary strict mixed-source tensor paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem mixedCross_balance_rearrange
    (x y z w p q r t r' t' E : ℝ)
    (h : x + y - z - w + p + q + r + t = E)
    (hr : r = r') (ht : t = t') :
    E + z + w = x + y + p + q + r' + t' := by
  linarith only [h, hr, ht]

/-- Transport two named paths without rewriting their concrete instances. -/
private theorem mixedCross_transport {α β : Type*} (R : α → β → Prop)
    {x x' : α} {y y' : β} (hx : x = x') (hy : y = y')
    (h : R x y) : R x' y' := by
  cases hx
  cases hy
  exact h

/-- Consume both actual solved families in a context independent of choosing
those families. Source localization uses the opposite represented limit. -/
private theorem mixedCross_subinterval_of_approximation
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (a b : ℝ) (hab : a < b) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A B : MeasurableEnergyForm T)
      (F₀₁ F₀₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₁ k₂ : ℝ → Lp ℝ 2 (volume.restrict D))
      (h₀ q₀ : Lp ℝ 2 (volume.restrict D))
      (Gₙ Jₙ gₙ jₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)))
      (hₙ qₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (Uₙ Vₙ : ℕ → ParabolicEnergy d s D (Ioo a b))
      (Fₙ Pₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (F P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (U V : ParabolicEnergy d s D (Ioo a b))
      (h q : ℝ → Lp ℝ 2 (volume.restrict D))
      (u v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hUfst : U.val.1 = u) (_hVfst : V.val.1 = v)
      (_hUsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀₁ + Gₙ n) k₁ h₀
        (Uₙ n).val.1 (gₙ n) (hₙ n))
      (_hVsol : ∀ n, IsParabolicSolutionL1H T B a b (F₀₂ + Jₙ n) k₂ q₀
        (Vₙ n).val.1 (jₙ n) (qₙ n))
      (_hUtrace : TendstoUniformlyOn hₙ h atTop (Icc a b))
      (_hVtrace : TendstoUniformlyOn qₙ q atTop (Icc a b))
      (_hUcont : ContinuousOn h (Icc a b)) (_hVcont : ContinuousOn q (Icc a b))
      (_hUlim : Tendsto Uₙ atTop (𝓝 U)) (_hVlim : Tendsto Vₙ atTop (𝓝 V))
      (_hFlim : Tendsto Fₙ atTop (𝓝 F)) (_hPlim : Tendsto Pₙ atTop (𝓝 P))
      (_hFpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b, Gₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W)
      (_hPpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b, Jₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) = Pₙ n W)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hFsource : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (χ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W χ →
        Integrable (fun z => f₁ z * χ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f₁ z * χ z)
      (_hPsource : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (χ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W χ →
        Integrable (fun z => f₂ z * χ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        P W = ∫ z in Ioo a b ×ˢ D, f₂ z * χ z)
      (φ ψ : SpaceTime d → ℝ)
      (_hUrep : ParabolicEnergy.Represents U φ)
      (_hVrep : ParabolicEnergy.Represents V ψ),
    ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => F₀₁ t ((v : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => F₀₂ t ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => A.formOperator t
          ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => B.formOperator t
          ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₁ t, q t⟫_ℝ) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₂ t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * ψ z)
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * φ z)
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ⟪h e, q e⟫_ℝ - ⟪h c, q c⟫_ℝ +
            (∫ t in c..e, A.formOperator t
              ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, B.formOperator t
              ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, F₀₁ t ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, F₀₂ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k₁ t, q t⟫_ℝ) +
            (∫ t in c..e, ⟪k₂ t, h t⟫_ℝ) +
            (∫ z in Ioo c e ×ˢ D, f₁ z * ψ z) +
            (∫ z in Ioo c e ×ˢ D, f₂ z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A B F₀₁ F₀₂ k₁ k₂ h₀ q₀ Gₙ Jₙ gₙ jₙ hₙ qₙ Uₙ Vₙ Fₙ Pₙ F P U V h q u v hUfst hVfst hUsol
    hVsol hUtrace hVtrace hUcont hVcont hUlim hVlim hFlim hPlim hFpair hPpair f₁ f₂ hFsource
    hPsource φ ψ hUrep hVrep c e hc he hce
  have hlimit := approximating_energy_integration_by_parts_limit
    T A B (parabolicEnergyInclusion d s D) a b hab
    F₀₁ F₀₂ k₁ k₂ h₀ q₀ Gₙ Jₙ gₙ jₙ hₙ qₙ Uₙ Vₙ Fₙ Pₙ F P
    hUsol hVsol hFpair hPpair U V hUlim hVlim hFlim hPlim h q
    hUcont hVcont hUtrace hVtrace c e hc he hce
  have hUfun : (U.val.1 : ℝ → HsZero d s D) = (u : ℝ → HsZero d s D) :=
    congrArg (fun w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      (w : ℝ → HsZero d s D)) hUfst
  have hVfun : (V.val.1 : ℝ → HsZero d s D) = (v : ℝ → HsZero d s D) :=
    congrArg (fun w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      (w : ℝ → HsZero d s D)) hVfst
  have hlimit_uv := mixedCross_transport
    (fun (u' v' : ℝ → HsZero d s D) =>
      IntegrableOn (fun t => F₀₁ t (v' t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => F₀₂ t (u' t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => A.formOperator t (u' t) (v' t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => B.formOperator t (v' t) (u' t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => ⟪k₁ t, q t⟫_ℝ) (Ioo c e) volume ∧
      IntegrableOn (fun t => ⟪k₂ t, h t⟫_ℝ) (Ioo c e) volume ∧
      ((∫ t in c..e, F₀₁ t (v' t)) +
        (∫ t in c..e, F₀₂ t (u' t)) -
        (∫ t in c..e, A.formOperator t (u' t) (v' t)) -
        (∫ t in c..e, B.formOperator t (v' t) (u' t)) +
        (∫ t in c..e, ⟪k₁ t, q t⟫_ℝ) +
        (∫ t in c..e, ⟪k₂ t, h t⟫_ℝ) +
        F (EnergyIntersection.timeIndicator V (Ioo c e) measurableSet_Ioo) +
        P (EnergyIntersection.timeIndicator U (Ioo c e) measurableSet_Ioo) =
        ⟪h e, q e⟫_ℝ - ⟪h c, q c⟫_ℝ)) hUfun hVfun hlimit
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hlocalized₁ := parabolicEnergy_sourceAction_timeIndicator F f₁ hFsource
    V ψ hVrep measurableSet_Ioo hsub
  have hlocalized₂ := parabolicEnergy_sourceAction_timeIndicator P f₂ hPsource
    U φ hUrep measurableSet_Ioo hsub
  refine ⟨hlimit_uv.1, hlimit_uv.2.1, hlimit_uv.2.2.1, hlimit_uv.2.2.2.1,
    hlimit_uv.2.2.2.2.1, hlimit_uv.2.2.2.2.2.1,
    hlocalized₁.1, hlocalized₂.1, ?_⟩
  have hbalance := hlimit_uv.2.2.2.2.2.2
  exact mixedCross_balance_rearrange _ _ _ _ _ _ _ _ _ _ _ hbalance
    hlocalized₁.2 hlocalized₂.2

/-- Two arbitrary strict mixed-source tensor paths satisfy the cross energy
identity on every ordered closed subinterval. Each approximation family is
constructed from its own raw tensor equation and actual source. The sources and
representatives are full-space spacetime functions; their norms and products
are integrated on the explicit cylinder `(Ioo a b) × D`. -/
theorem mixed_energy_integration_by_parts_on_subinterval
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
      (A B : MeasurableEnergyForm T)
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < ∞)
      (F₀₁ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₁ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₁ : Integrable k₁ (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₁ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) w) +
          (∫ t in Ioo a b,
            η t * A.formOperator t ((u : ℝ → HsZero d s D) t) w) =
          (∫ t in Ioo a b, η t * F₀₁ t w) +
            (∫ t in Ioo a b, η t * T.pivot (k₁ t) w) +
            (∫ t in Ioo a b,
              η t * ∫ x in D, f₁ (t, x) * energyTestRep w x))
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < ∞)
      (F₀₂ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k₂ : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk₂ : Integrable k₂ (volume.restrict (Ioo a b)))
      (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hEq₂ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ w : HsZero d s D,
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion ((v : ℝ → HsZero d s D) t)) w) +
          (∫ t in Ioo a b,
            η t * B.formOperator t ((v : ℝ → HsZero d s D) t) w) =
          (∫ t in Ioo a b, η t * F₀₂ t w) +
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
        IntegrableOn (fun t => F₀₁ t ((v : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => F₀₂ t ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => A.formOperator t
          ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => B.formOperator t
          ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₁ t, q t⟫_ℝ) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k₂ t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * ψ z)
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * φ z)
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        ⟪h e, q e⟫_ℝ - ⟪h c, q c⟫_ℝ +
            (∫ t in c..e, A.formOperator t
              ((u : ℝ → HsZero d s D) t) ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, B.formOperator t
              ((v : ℝ → HsZero d s D) t) ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, F₀₁ t ((v : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, F₀₂ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k₁ t, q t⟫_ℝ) +
            (∫ t in c..e, ⟪k₂ t, h t⟫_ℝ) +
            (∫ z in Ioo c e ×ˢ D, f₁ z * ψ z) +
            (∫ z in Ioo c e ×ˢ D, f₂ z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A B hT f₁ f₂ hf₁ hN₁ F₀₁ k₁ hk₁ u hEq₁ hf₂ hN₂ F₀₂ k₂ hk₂ v hEq₂
  have hApproxU := mixed_tensorPath_exists_energy_approximation
    hs hd q₁ r₁ hq₁ hr₁ hgap₁ a b hab D hD hbD T A hT f₁ hf₁ hN₁ F₀₁ k₁ hk₁ u hEq₁
  let h₀ : Lp ℝ 2 (volume.restrict D) := Classical.choose hApproxU
  have hAfterH₀ := Classical.choose_spec hApproxU
  let Gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hAfterH₀
  have hAfterG := Classical.choose_spec hAfterH₀
  let gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hAfterG
  have hAfterg := Classical.choose_spec hAfterG
  let hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterg
  have hAfterhn := Classical.choose_spec hAfterg
  let Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterhn
  have hAfterUn := Classical.choose_spec hAfterhn
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterUn
  have hAfterU := Classical.choose_spec hAfterUn
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterU
  have hAfterh := Classical.choose_spec hAfterU
  let Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hAfterh
  have hAfterFn := Classical.choose_spec hAfterh
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hAfterFn
  have hPu := Classical.choose_spec hAfterFn
  have hUfst : U.val.1 = u := hPu.1
  have hUsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀₁ + Gₙ n) k₁ h₀
      (Uₙ n).val.1 (gₙ n) (hₙ n) := hPu.2.1
  have hUtrace : TendstoUniformlyOn hₙ h atTop (Icc a b) := hPu.2.2.1
  have hUcont : ContinuousOn h (Icc a b) := hPu.2.2.2.1
  have hUae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := hPu.2.2.2.2.1
  have hUlim : Tendsto Uₙ atTop (𝓝 U) := hPu.2.2.2.2.2.2.1
  have hFlim : Tendsto Fₙ atTop (𝓝 F) := hPu.2.2.2.2.2.2.2.1
  have hFpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, Gₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W :=
    hPu.2.2.2.2.2.2.2.2.1
  have hFsource := hPu.2.2.2.2.2.2.2.2.2.1
  have hUrepExists := hPu.2.2.2.2.2.2.2.2.2.2.1
  let φ : SpaceTime d → ℝ := Classical.choose hUrepExists
  have hUrep : ParabolicEnergy.Represents U φ := Classical.choose_spec hUrepExists
  have hApproxV := mixed_tensorPath_exists_energy_approximation
    hs hd q₂ r₂ hq₂ hr₂ hgap₂ a b hab D hD hbD T B hT f₂ hf₂ hN₂ F₀₂ k₂ hk₂ v hEq₂
  let q₀ : Lp ℝ 2 (volume.restrict D) := Classical.choose hApproxV
  have hAfterQ₀ := Classical.choose_spec hApproxV
  let Jₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hAfterQ₀
  have hAfterJ := Classical.choose_spec hAfterQ₀
  let jₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := Classical.choose hAfterJ
  have hAfterj := Classical.choose_spec hAfterJ
  let qₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterj
  have hAfterqn := Classical.choose_spec hAfterj
  let Vₙ : ℕ → ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterqn
  have hAfterVn := Classical.choose_spec hAfterqn
  let V : ParabolicEnergy d s D (Ioo a b) := Classical.choose hAfterVn
  have hAfterV := Classical.choose_spec hAfterVn
  let q : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hAfterV
  have hAfterq := Classical.choose_spec hAfterV
  let Pₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
    Classical.choose hAfterq
  have hAfterPn := Classical.choose_spec hAfterq
  let P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hAfterPn
  have hPv := Classical.choose_spec hAfterPn
  have hVfst : V.val.1 = v := hPv.1
  have hVsol : ∀ n, IsParabolicSolutionL1H T B a b (F₀₂ + Jₙ n) k₂ q₀
      (Vₙ n).val.1 (jₙ n) (qₙ n) := hPv.2.1
  have hVtrace : TendstoUniformlyOn qₙ q atTop (Icc a b) := hPv.2.2.1
  have hVcont : ContinuousOn q (Icc a b) := hPv.2.2.2.1
  have hVae : q =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((v : ℝ → HsZero d s D) t)) := hPv.2.2.2.2.1
  have hVlim : Tendsto Vₙ atTop (𝓝 V) := hPv.2.2.2.2.2.2.1
  have hPlim : Tendsto Pₙ atTop (𝓝 P) := hPv.2.2.2.2.2.2.2.1
  have hPpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, Jₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) = Pₙ n W :=
    hPv.2.2.2.2.2.2.2.2.1
  have hPsource := hPv.2.2.2.2.2.2.2.2.2.1
  have hVrepExists := hPv.2.2.2.2.2.2.2.2.2.2.1
  let ψ : SpaceTime d → ℝ := Classical.choose hVrepExists
  have hVrep : ParabolicEnergy.Represents V ψ := Classical.choose_spec hVrepExists
  have hglobal₁ := hFsource V ψ hVrep
  have hglobal₂ := hPsource U φ hUrep
  refine ⟨h, q, U, V, φ, ψ, hUfst, hVfst, hUrep, hVrep, hUcont, hVcont,
    hUae, hVae, hglobal₁.1, hglobal₂.1, ?_⟩
  exact mixedCross_subinterval_of_approximation a b hab T A B
    F₀₁ F₀₂ k₁ k₂ h₀ q₀ Gₙ Jₙ gₙ jₙ hₙ qₙ Uₙ Vₙ Fₙ Pₙ F P
    U V h q u v hUfst hVfst hUsol hVsol hUtrace hVtrace hUcont hVcont
    hUlim hVlim hFlim hPlim hFpair hPpair f₁ f₂ hFsource hPsource φ ψ hUrep hVrep

end MathLeanDirichletHeatKernelBounds.Internal.Variational
