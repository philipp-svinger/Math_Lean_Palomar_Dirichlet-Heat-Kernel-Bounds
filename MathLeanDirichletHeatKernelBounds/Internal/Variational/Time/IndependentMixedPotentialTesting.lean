/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPotentialTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.IndependentMixedPathApproximation

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConvexIdentityLimit

/-! Generic normal-contraction potential testing for an arbitrary tensor path
with two independent strict mixed sources. The scalar contraction, its actual
parabolic-energy realization, and both represented sources are constructed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private theorem independentMixedPotential_balance_sources_rearrange
    (E A B C S₁ S₂ : ℝ)
    (hb : E = A + B + C) (hB : B = S₁ - S₂) :
    E = A + C + (S₁ - S₂) := by
  calc
    E = A + B + C := hb
    _ = A + (S₁ - S₂) + C := congrArg (fun x : ℝ => A + x + C) hB
    _ = A + C + (S₁ - S₂) := by ac_rfl

/-- Test an arbitrary tensor path with two independent strict mixed sources by
its actual scalar normal contraction on every ordered closed subinterval. The
continuous trace, energy test, nonlinear pivot, and both represented sources
are constructed from the equation; no derivative or approximation family for
the original path is assumed. -/
theorem independentMixed_potential_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q₁ r₁ : ℝ≥0∞) (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (q₂ r₂ : ℝ≥0∞) (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (Φ : ℝ → ℝ) (hΦ : LipschitzWith 1 Φ) (hΦ0 : Φ 0 = 0)
      (J : Lp ℝ 2 (volume.restrict D) → ℝ) (_hJcont : Continuous J)
      (_hJ : ∀ x, HasFDerivAt J (innerSL ℝ (hΦ.compLp hΦ0 x)) x)
      (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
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
      Integrable (fun z => f₁ z * Φ (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * Φ (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      IntegrableOn
        (fun t => F₀ t (HsZero.comp_lipschitz s D
          ((u : ℝ → HsZero d s D) t) hΦ hΦ0))
        (Ioo a b) volume ∧
      IntegrableOn
        (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))
        (Ioo a b) volume ∧
      IntegrableOn (fun t => ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ)
        (Ioo a b) volume ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t (HsZero.comp_lipschitz s D
            ((u : ℝ → HsZero d s D) t) hΦ hΦ0))
          (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ)
          (Ioo c e) volume ∧
        Integrable (fun z => f₁ z * Φ (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        Integrable (fun z => f₂ z * Φ (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        (J (h e) - J (h c) +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))) =
          (∫ t in c..e,
            F₀ t (HsZero.comp_lipschitz s D
              ((u : ℝ → HsZero d s D) t) hΦ hΦ0)) +
            (∫ t in c..e, ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ) +
            ((∫ z in Ioo c e ×ˢ D, f₁ z * Φ (φ z)) -
              ∫ z in Ioo c e ×ˢ D, f₂ z * Φ (φ z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro Φ hΦ hΦ0 J hJcont hJ T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  have hx := independentMixed_tensorPath_exists_energy_approximation
    hs hd q₁ r₁ hq₁ hr₁ hgap₁ q₂ r₂ hq₂ hr₂ hgap₂
    a b hab D hD hbD T A hT f₁ f₂ hf₁ hN₁ hf₂ hN₂ F₀ k hk u hEq
  rcases hx with
    ⟨h₀, Gₙ, gₙ, hₙ, Uₙ, U, h, F₁ₙ, F₂ₙ, F₁, F₂, hpacket⟩
  rcases hpacket with
    ⟨hUfst, hsol, htrace, hcont, hae, _hinit, henergy,
      hF₁tendsto, hF₂tendsto, hpair, hchar₁, hchar₂, hrepresented⟩
  rcases hrepresented with ⟨φ, hrep⟩
  let P : HsZero d s D → HsZero d s D :=
    fun v => HsZero.comp_lipschitz s D v hΦ hΦ0
  have hP : Continuous P := hsZero_comp_lipschitz_continuous s D hΦ hΦ0
  have hbound : ∀ v, ‖P v‖ ≤ ‖v‖ :=
    hsZero_comp_lipschitz_norm_le s D hΦ hΦ0
  let PH : Lp ℝ 2 (volume.restrict D) → Lp ℝ 2 (volume.restrict D) :=
    hΦ.compLp hΦ0
  have hPH : LipschitzWith 1 PH := hΦ.lipschitzWith_compLp hΦ0
  have hPH0 : PH 0 = 0 := hΦ.compLp_zero hΦ0
  have hTapply (v : HsZero d s D) :
      T.inclusion v = HsZero.toL2Domain s D v := by
    simp only [hT, HsZero.toL2DomainCLM_apply]
  have hcompat (v : HsZero d s D) : T.inclusion (P v) = PH (T.inclusion v) := by
    calc
      T.inclusion (P v) = HsZero.toL2Domain s D (P v) := hTapply _
      _ = PH (HsZero.toL2Domain s D v) :=
        hsZero_toL2Domain_comp_lipschitz s D v hΦ hΦ0
      _ = PH (T.inclusion v) := congrArg PH (hTapply v).symm
  let R : ParabolicEnergy d s D (Ioo a b) → ParabolicEnergy d s D (Ioo a b) :=
    fun W => ParabolicEnergy.comp_lipschitz hΦ hΦ0 W
  have hRcont : Continuous R :=
    ParabolicEnergy.comp_lipschitz_continuous hΦ hΦ0
  have hR : ∀ W, (R W).val.1 =ᵐ[volume.restrict (Ioo a b)]
      (fun t => P (W.val.1 t)) := by
    intro W
    filter_upwards [ParabolicEnergy.comp_lipschitz_fst_ae hΦ hΦ0 W] with t ht
    exact ht
  let φΦ : SpaceTime d → ℝ := fun z => Φ (φ z)
  have hrepΦ : ParabolicEnergy.Represents (R U) φΦ := by
    change ParabolicEnergy.Represents
      (ParabolicEnergy.comp_lipschitz hΦ hΦ0 U)
      (fun z => Φ (φ z))
    exact ParabolicEnergy.comp_lipschitz_represents hΦ hΦ0 U hrep
  have hFsub : Tendsto (fun n => F₁ₙ n - F₂ₙ n) atTop (𝓝 (F₁ - F₂)) :=
    hF₁tendsto.sub hF₂tendsto
  have hpairDiff : ∀ n (W : ParabolicEnergy d s D (Ioo a b)),
      (∫ t in Ioo a b, Gₙ n t ((W.val.1 : ℝ → HsZero d s D) t)) =
        (F₁ₙ n - F₂ₙ n) W := by
    intro n W
    exact hpair n W
  have hlimit := approximating_convex_identity_limit
    T A (parabolicEnergyInclusion d s D) a b hab F₀ k h₀
    P hP hbound PH hPH hPH0 J hJcont hJ hcompat
    Gₙ gₙ hₙ Uₙ (fun n => F₁ₙ n - F₂ₙ n) (F₁ - F₂)
    hsol h hcont htrace U henergy R hRcont hR hFsub hpairDiff
  have hsourceGlobal₁ := hchar₁ (R U) φΦ hrepΦ
  have hsourceGlobal₂ := hchar₂ (R U) φΦ hrepΦ
  have hwhole := hlimit a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  rcases hwhole with ⟨hF₀global, hAglobal, hkglobal, _hwholeBalance⟩
  rw [hUfst] at hF₀global hAglobal
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae,
    hsourceGlobal₁.1, hsourceGlobal₂.1, hF₀global, hAglobal, hkglobal, ?_⟩
  intro c e hc he hce
  have hlim := hlimit c e hc he hce
  rw [hUfst] at hlim
  have hsub : Ioo c e ⊆ Ioo a b := Ioo_subset_Ioo hc.1 he.2
  have hlocalized₁ := parabolicEnergy_sourceAction_timeIndicator F₁ f₁ hchar₁
    (R U) φΦ hrepΦ measurableSet_Ioo hsub
  have hlocalized₂ := parabolicEnergy_sourceAction_timeIndicator F₂ f₂ hchar₂
    (R U) φΦ hrepΦ measurableSet_Ioo hsub
  rcases hlim with ⟨hF₀, hA, hk, hbalance⟩
  refine ⟨hF₀, hA, hk, hlocalized₁.1, hlocalized₂.1, ?_⟩
  have hbalance' :
      (J (h e) - J (h c) +
        (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))) =
      (∫ t in c..e,
        F₀ t (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0)) +
        (F₁ - F₂)
          (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) +
        (∫ t in c..e, ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ) := by
    exact hbalance
  have hsourceDiff :
      (F₁ - F₂)
          (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) =
        (∫ z in Ioo c e ×ˢ D, f₁ z * φΦ z) -
          ∫ z in Ioo c e ×ˢ D, f₂ z * φΦ z := by
    calc
      _ = F₁ (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) -
          F₂ (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) := by
        rfl
      _ = _ := congrArg₂ (fun x y : ℝ => x - y) hlocalized₁.2 hlocalized₂.2
  exact independentMixedPotential_balance_sources_rearrange _ _ _ _ _ _
    hbalance' hsourceDiff

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
