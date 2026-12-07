/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRepresentedMixedEnergyTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedCommonSource

/-! The physical endpoint formula with the original represented total forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

private theorem representedBalance_product_add
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (c f u : X → ℝ)
    (hc : Integrable (fun z => c z * u z) μ)
    (hf : Integrable (fun z => f z * u z) μ) :
    Integrable (fun z => (c z + f z) * u z) μ ∧
    (∫ z, (c z + f z) * u z ∂μ) =
      (∫ z, c z * u z ∂μ) + ∫ z, f z * u z ∂μ := by
  have heq : (fun z => (c z + f z) * u z) =
      (fun z => c z * u z + f z * u z) := funext fun z => add_mul _ _ _
  rw [heq]
  exact ⟨hc.add hf, integral_add hc hf⟩

private theorem representedBalance_total (E A G K C F R : ℝ)
    (hbalance : E + A = G + K + F) (hcommon : G + K = C)
    (htotal : R = C + F) : E + A = R := by
  linarith only [hbalance, hcommon, htotal]

/-- The true continuous trace of an arbitrary public zero-exterior solution
satisfies the physical energy identity with its original total forcing. The
common forcing class is characterized on all energy tests independently of
the solution; its subinterval pairing is proved by actual time cutoffs. -/
theorem public_strictMixed_representedCommon_energy_balance
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) {D : Set (Space d)} {K : Kernel d}
    {u c f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun z => c z + f z))
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a b ×ˢ D))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v z, A.formOperator t v z =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (χ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W χ →
        Integrable (fun z => c z * χ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
          (∫ t in Ioo a b, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
            ∫ z in Ioo a b ×ˢ D, c z * χ z),
      ∃ (U : ParabolicEnergy d s D (Ioo a b))
        (h : ℝ → Lp ℝ 2 (volume.restrict D)),
        ParabolicEnergy.Represents U u ∧ ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)) ∧
        ∀ c₀ e : ℝ, c₀ ∈ Icc a b → e ∈ Icc a b → c₀ ≤ e →
          IntegrableOn (fun t => energyForm K t (fun x => u (t, x))
            (fun x => u (t, x))) (Ioo c₀ e) volume ∧
          Integrable (fun z => (c z + f z) * u z)
            (volume.restrict (Ioo c₀ e ×ˢ D)) ∧
          (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c₀‖ ^ 2 +
              (∫ t in c₀..e, energyForm K t (fun x => u (t, x))
                (fun x => u (t, x))) =
            ∫ z in Ioo c₀ e ×ˢ D, (c z + f z) * u z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA F₀ k hk hcommon
  have hpub := public_strictMixed_representedCommon_energy_test_on_subinterval
    hs hd q r hq hr hgap a b hab hu hz hf hN hc T hT A hA F₀ k hk hcommon
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hpub
  have hw := Classical.choose_spec hpub
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hw
  have hU := Classical.choose_spec hw
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hU
  have hh := Classical.choose_spec hU
  have hdata := Classical.choose_spec hh
  have hfst : U.val.1 = w := hdata.1
  have hrep : ParabolicEnergy.Represents U u := hdata.2.1
  have hcont : ContinuousOn h (Icc a b) := hdata.2.2.2.2.2.2.1
  have hcanonical := hdata.2.2.2.2.2.2.2.1
  have hendpoint := hdata.2.2.2.2.2.2.2.2.2.2
  have hfstFn : (U.val.1 : ℝ → HsZero d s D) = (w : ℝ → HsZero d s D) :=
    congrArg (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      (v : ℝ → HsZero d s D)) hfst
  have hcanonicalU : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)) := by
    filter_upwards [hcanonical] with t ht
    exact ht.trans (congrArg (HsZero.toL2Domain s D) (congrFun hfstFn t)).symm
  have hcompat : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((U.val.1 : ℝ → HsZero d s D) t)) := by
    filter_upwards [hcanonicalU] with t ht
    have hi := congrArg
      (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) =>
        L ((U.val.1 : ℝ → HsZero d s D) t)) hT
    exact ht.trans (hi.trans (HsZero.toL2DomainCLM_apply s D _)).symm
  refine ⟨U, h, hrep, hcont, hcanonicalU, ?_⟩
  intro c₀ e hc₀ he hce
  have hsub : Ioo c₀ e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc₀.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hlocal := parabolicEnergy_commonSource_timeIndicator T F₀ k c hcommon
    U u hrep h hcompat measurableSet_Ioo hsub
  have hF : (∫ t in Ioo c₀ e, F₀ t ((U.val.1 : ℝ → HsZero d s D) t)) =
      ∫ t in Ioo c₀ e, F₀ t ((w : ℝ → HsZero d s D) t) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact congrArg (fun v : HsZero d s D => F₀ t v) (congrFun hfstFn t)
  have hlocalW := (congrArg₂ (fun x y : ℝ => x + y) hF
    (rfl : (∫ t in Ioo c₀ e, ⟪k t, h t⟫_ℝ) = _)).symm.trans hlocal.2
  have hcommonInterval :
      (∫ t in c₀..e, F₀ t ((w : ℝ → HsZero d s D) t)) +
        (∫ t in c₀..e, ⟪k t, h t⟫_ℝ) = ∫ z in Ioo c₀ e ×ˢ D, c z * u z := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
      using hlocalW
  have hbalance := hendpoint c₀ e hc₀ he hce
  have htotal := representedBalance_product_add (volume.restrict (Ioo c₀ e ×ˢ D))
    c f u hlocal.1 hbalance.2.2.2.1
  refine ⟨hbalance.2.2.1, htotal.1, ?_⟩
  exact representedBalance_total _ _ _ _ _ _ _ hbalance.2.2.2.2
    hcommonInterval htotal.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
