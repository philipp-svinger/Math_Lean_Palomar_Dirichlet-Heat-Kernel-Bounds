/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPathApproximation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedSourceAction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationContinuity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationPaths

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConvexIdentityLimit

/-! Generic normal-contraction potential testing for an arbitrary strict
mixed-source tensor path. The scalar contraction, its actual parabolic-energy
realization, and its represented source are constructed in this module. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

/-- Restriction to the domain commutes with the actual zero-exterior
realization of a zero-preserving scalar Lipschitz composition. -/
theorem hsZero_toL2Domain_comp_lipschitz {d : ℕ} (s : ℝ) (D : Set (Space d))
    (v : HsZero d s D) {Φ : ℝ → ℝ} (hΦ : LipschitzWith 1 Φ) (hΦ0 : Φ 0 = 0) :
    HsZero.toL2Domain s D (HsZero.comp_lipschitz s D v hΦ hΦ0) =
      hΦ.compLp hΦ0 (HsZero.toL2Domain s D v) := by
  change LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
      (Hs.toL2 s (HsZero.comp_lipschitz s D v hΦ hΦ0 : Hs d s)) =
    hΦ.compLp hΦ0
      (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
        (Hs.toL2 s (v : Hs d s)))
  apply Lp.ext
  have hfull :
      (Hs.toL2 s (HsZero.comp_lipschitz s D v hΦ hΦ0 : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => Φ (Hs.toL2 s (v : Hs d s) x)) := by
    simpa only [Function.comp_def] using
      (HsZero.comp_lipschitz_ae s D v hΦ hΦ0 :
        (Hs.toL2 s (HsZero.comp_lipschitz s D v hΦ hΦ0 : Hs d s) : Space d → ℝ) =ᵐ[volume]
          Φ ∘ (Hs.toL2 s (v : Hs d s) : Space d → ℝ))
  have hfullD :
      (Hs.toL2 s (HsZero.comp_lipschitz s D v hΦ hΦ0 : Hs d s) : Space d → ℝ)
          =ᵐ[volume.restrict D]
        (fun x => Φ (Hs.toL2 s (v : Hs d s) x)) :=
    ae_restrict_of_ae (s := D) hfull
  have hdomain :
      (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have hdomainΦ :
      (fun x => Φ (Hs.toL2 s (v : Hs d s) x)) =ᵐ[volume.restrict D]
        (fun x => Φ (HsZero.toL2Domain s D v x)) := by
    filter_upwards [hdomain] with x hx
    exact congrArg Φ hx.symm
  have hcompLp :
      (hΦ.compLp hΦ0 (HsZero.toL2Domain s D v) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => Φ (HsZero.toL2Domain s D v x)) :=
    hΦ.coeFn_compLp hΦ0 (HsZero.toL2Domain s D v)
  exact (LpToLpRestrictCLM_coeFn ℝ D
      (Hs.toL2 s (HsZero.comp_lipschitz s D v hΦ hΦ0 : Hs d s))).trans
    (hfullD.trans (hdomainΦ.trans hcompLp.symm))

private theorem mixedPotential_balance_source_rearrange (E A B C S : ℝ)
    (hb : E = A + B + C) (hB : B = S) : E = A + C + S := by
  calc
    E = A + B + C := hb
    _ = A + S + C := congrArg (fun x : ℝ => A + x + C) hB
    _ = A + C + S := by ac_rfl

/-- Test an arbitrary strict mixed-source tensor path by its actual scalar
normal contraction on every ordered closed subinterval. The continuous trace,
energy test, nonlinear pivot, and represented source are all constructed from
the equation; no derivative or approximation family for the original path is
assumed. -/
theorem mixed_potential_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (Φ : ℝ → ℝ) (hΦ : LipschitzWith 1 Φ) (hΦ0 : Φ 0 = 0)
      (J : Lp ℝ 2 (volume.restrict D) → ℝ) (_hJcont : Continuous J)
      (_hJ : ∀ x, HasFDerivAt J (innerSL ℝ (hΦ.compLp hΦ0 x)) x)
      (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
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
      Integrable (fun z => f z * Φ (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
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
        Integrable (fun z => f z * Φ (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        (J (h e) - J (h c) +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))) =
          (∫ t in c..e,
            F₀ t (HsZero.comp_lipschitz s D
              ((u : ℝ → HsZero d s D) t) hΦ hΦ0)) +
            (∫ t in c..e, ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ) +
            ∫ z in Ioo c e ×ˢ D, f z * Φ (φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro Φ hΦ hΦ0 J hJcont hJ T A hT f hf hN F₀ k hk u hEq
  have hx := mixed_tensorPath_exists_energy_approximation hs hd q r hq hr hgap
    a b hab D hD hbD T A hT f hf hN F₀ k hk u hEq
  let h₀ : Lp ℝ 2 (volume.restrict D) := Classical.choose hx
  have hx₁ := Classical.choose_spec hx
  let Gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hx₁
  have hx₂ := Classical.choose_spec hx₁
  let gₙ : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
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
  have hlimit := approximating_convex_identity_limit
    T A (parabolicEnergyInclusion d s D) a b hab F₀ k h₀
    P hP hbound PH hPH hPH0 J hJcont hJ hcompat
    Gₙ gₙ hₙ Uₙ Fₙ F hsol h hcont htrace U henergy R hRcont hR hF hpair
  have hsourceGlobal := hsource (R U) φΦ hrepΦ
  refine ⟨h, U, φ, hUfst, hrep, hcont, hae, hsourceGlobal.1, ?_⟩
  intro c e hc he hce
  have hlim := hlimit c e hc he hce
  have hlim_u :
      IntegrableOn
        (fun t => F₀ t (P ((u : ℝ → HsZero d s D) t))) (Ioo c e) volume ∧
      IntegrableOn
        (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
          (P ((u : ℝ → HsZero d s D) t))) (Ioo c e) volume ∧
      IntegrableOn (fun t => ⟪k t, PH (h t)⟫_ℝ) (Ioo c e) volume ∧
      (J (h e) - J (h c) +
        (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
          (P ((u : ℝ → HsZero d s D) t))) =
        (∫ t in c..e, F₀ t (P ((u : ℝ → HsZero d s D) t))) +
          F (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) +
          (∫ t in c..e, ⟪k t, PH (h t)⟫_ℝ)) := by
    exact Eq.mp (congrArg
      (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
        IntegrableOn (fun t => F₀ t (P ((v : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => A.formOperator t ((v : ℝ → HsZero d s D) t)
          (P ((v : ℝ → HsZero d s D) t))) (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, PH (h t)⟫_ℝ) (Ioo c e) volume ∧
        (J (h e) - J (h c) +
          (∫ t in c..e, A.formOperator t ((v : ℝ → HsZero d s D) t)
            (P ((v : ℝ → HsZero d s D) t))) =
          (∫ t in c..e, F₀ t (P ((v : ℝ → HsZero d s D) t))) +
            F (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) +
            (∫ t in c..e, ⟪k t, PH (h t)⟫_ℝ))) hUfst) hlim
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hlocalized := parabolicEnergy_sourceAction_timeIndicator F f hsource
    (R U) φΦ hrepΦ measurableSet_Ioo hsub
  rcases hlim_u with ⟨hF₀, hA, hk, hbalance⟩
  refine ⟨hF₀, hA, hk, hlocalized.1, ?_⟩
  have hbalance' :
      (J (h e) - J (h c) +
        (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
          (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0))) =
      (∫ t in c..e,
        F₀ t (HsZero.comp_lipschitz s D ((u : ℝ → HsZero d s D) t) hΦ hΦ0)) +
        F (EnergyIntersection.timeIndicator (R U) (Ioo c e) measurableSet_Ioo) +
        (∫ t in c..e, ⟪k t, hΦ.compLp hΦ0 (h t)⟫_ℝ) := by
    exact hbalance
  exact mixedPotential_balance_source_rearrange _ _ _ _ _ hbalance' hlocalized.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
