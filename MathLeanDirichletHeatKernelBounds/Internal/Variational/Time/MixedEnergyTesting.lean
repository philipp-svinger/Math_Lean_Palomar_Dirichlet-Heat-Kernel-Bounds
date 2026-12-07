/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPathApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.EnergyIdentityLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedSourceAction

/-! All-endpoint energy testing of an arbitrary strict mixed-source tensor path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem mixedEnergy_balance_rearrange (x y z w S E : ℝ)
    (h : x - y + z + w = E) (hw : w = S) : E + y = x + z + S := by
  linarith only [h, hw]

/-- Consume the actual solved family independently of its witness construction.
The equality transport acts on the Lp path; the source action is localized on
this same represented energy lift. -/
private theorem mixedEnergy_subinterval_of_approximation
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (a b : ℝ) (hab : a < b) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T)
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (h₀ : Lp ℝ 2 (volume.restrict D))
      (G g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
      (Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b))
      (U : ParabolicEnergy d s D (Ioo a b))
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (_hUfst : U.val.1 = u)
      (_hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀
        (Uₙ n).val.1 (g n) (hₙ n))
      (_htrace : TendstoUniformlyOn hₙ h atTop (Icc a b))
      (_hcont : ContinuousOn h (Icc a b))
      (_henergy : Tendsto Uₙ atTop (𝓝 U))
      (_hF : Tendsto Fₙ atTop (𝓝 F))
      (_hpair : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
        (∫ t in Ioo a b, G n t ((W.val.1 : ℝ → HsZero d s D) t)) = Fₙ n W)
      (f : SpaceTime d → ℝ)
      (_hsource : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (ψ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W ψ →
        Integrable (fun z => f z * ψ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        F W = ∫ z in Ioo a b ×ˢ D, f z * ψ z)
      (φ : SpaceTime d → ℝ) (_hrep : ParabolicEnergy.Represents U φ),
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => F₀ t ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
        IntegrableOn (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, F₀ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k t, h t⟫_ℝ) + ∫ z in Ioo c e ×ˢ D, f z * φ z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A F₀ k h₀ G g hₙ Uₙ U h Fₙ F u hUfst hsol htrace hcont henergy hF hpair f hsource φ hrep
    c e hc he hce
  have hlimit := approximating_energy_identity_limit T A
    (parabolicEnergyInclusion d s D) a b hab F₀ k h₀ G g hₙ Uₙ Fₙ F hsol
    h hcont htrace U henergy hF hpair c e hc he hce
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hlocalized := parabolicEnergy_sourceAction_timeIndicator F f hsource
    U φ hrep measurableSet_Ioo hsub
  have hlimit_u :
      IntegrableOn (fun t => F₀ t ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
        ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume ∧
      ((∫ t in c..e, F₀ t ((u : ℝ → HsZero d s D) t)) -
        (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
          ((u : ℝ → HsZero d s D) t)) + (∫ t in c..e, ⟪k t, h t⟫_ℝ) +
        F (EnergyIntersection.timeIndicator U (Ioo c e) measurableSet_Ioo) =
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2) := by
    exact Eq.mp (congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      IntegrableOn (fun t => F₀ t ((v : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => A.formOperator t ((v : ℝ → HsZero d s D) t)
        ((v : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
      IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume ∧
      ((∫ t in c..e, F₀ t ((v : ℝ → HsZero d s D) t)) -
        (∫ t in c..e, A.formOperator t ((v : ℝ → HsZero d s D) t)
          ((v : ℝ → HsZero d s D) t)) + (∫ t in c..e, ⟪k t, h t⟫_ℝ) +
        F (EnergyIntersection.timeIndicator U (Ioo c e) measurableSet_Ioo) =
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2)) hUfst) hlimit
  refine ⟨hlimit_u.1, hlimit_u.2.1, hlimit_u.2.2.1, hlocalized.1, ?_⟩
  have hbalance := hlimit_u.2.2.2
  exact mixedEnergy_balance_rearrange _ _ _ _ _ _ hbalance hlocalized.2


/-- An arbitrary strict mixed-source tensor path has a continuous compatible
trace and a represented energy lift satisfying the energy formula on every
ordered closed subinterval. The mixed term is the actual spacetime source
integral. No individual dual derivative, initial trace, approximation family
or energy formula is assumed. -/
theorem mixed_energy_test_on_subinterval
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
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => F₀ t ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
        IntegrableOn (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          ((u : ℝ → HsZero d s D) t)) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            ((u : ℝ → HsZero d s D) t)) =
          (∫ t in c..e, F₀ t ((u : ℝ → HsZero d s D) t)) +
            (∫ t in c..e, ⟪k t, h t⟫_ℝ) + ∫ z in Ioo c e ×ˢ D, f z * φ z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  have hx := mixed_tensorPath_exists_energy_approximation hs hd q r hq hr hgap
    a b hab D hD hbD T A hT f hf hN F₀ k hk u hEq
  let h₀ : Lp ℝ 2 (volume.restrict D) := Classical.choose hx
  have hx₁ := Classical.choose_spec hx
  let G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let g : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hx₂
  have hx₃ := Classical.choose_spec hx₂
  let hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hx₃
  have hx₄ := Classical.choose_spec hx₃
  let Uₙ : ℕ → ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₄
  have hx₅ := Classical.choose_spec hx₄
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hx₅
  have hx₆ := Classical.choose_spec hx₅
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hx₆
  have hx₇ := Classical.choose_spec hx₆
  let Fₙ : ℕ → ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hx₇
  have hx₈ := Classical.choose_spec hx₇
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hx₈
  have hp := Classical.choose_spec hx₈
  have hUfst : U.val.1 = u := hp.1
  have hsol := hp.2.1
  have htrace := hp.2.2.1
  have hcont := hp.2.2.2.1
  have hae := hp.2.2.2.2.1
  have henergy := hp.2.2.2.2.2.2.1
  have hF := hp.2.2.2.2.2.2.2.1
  have hpair := hp.2.2.2.2.2.2.2.2.1
  have hsource := hp.2.2.2.2.2.2.2.2.2.1
  have hexrep := hp.2.2.2.2.2.2.2.2.2.2.1
  let φ : SpaceTime d → ℝ := Classical.choose hexrep
  have hrep : ParabolicEnergy.Represents U φ := Classical.choose_spec hexrep
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae, (hsource U φ hrep).1, ?_⟩
  exact mixedEnergy_subinterval_of_approximation a b hab T A F₀ k h₀
    G g hₙ Uₙ U h Fₙ F u hUfst hsol htrace hcont henergy hF hpair
    f hsource φ hrep

end MathLeanDirichletHeatKernelBounds.Internal.Variational
