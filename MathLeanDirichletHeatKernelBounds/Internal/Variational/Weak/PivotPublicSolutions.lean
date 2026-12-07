/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! Public testing for an interior pivot path with its actual interaction-energy action. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem pivot_public_balance {x y z k f : ℝ}
    (h : -x = (y - z) + k + f) : -x + z = y + k + f := by
  linarith only [h]

/-- An interior pivot tensor equation implies the literal public weak equation
when the dual energy action and total source have their actual physical
representations. The solution need not have zero exterior data or global energy. -/
theorem pivotTensor_isWeakSolution_of_represented_source
    {d : ℕ} (hd : 0 < d) {s Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (K : Kernel d) (_hΛ : 0 ≤ Λ)
      (_hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
      (_hK : ∀ t x y, x ≠ y →
        K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
      (U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (B F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D)) (_hk : Integrable k (volume.restrict (Ioo a b)))
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (u f : SpaceTime d → ℝ)
      (_hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_huinf : mixedLpNorm ∞ 2 (Ioo a b) D u < ∞)
      (_hu2 : mixedLpNorm 2 2 (Ioo a b) D u < ∞)
      (_huE : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
      (_hutail : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞)
      (_hU : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
      (_hB : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        B t v = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (v : Hs d s)))
      (_hF : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
          (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) + F W =
          ∫ z in Ioo a b ×ˢ D, f z * φ z)
      (_heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
        -(∫ t in Ioo a b, deriv η t * T.pivot (U t) v) =
          (∫ t in Ioo a b, η t * (F₀ - B) t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          F (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)),
      IsWeakSolution s K (Ioo a b) D u f := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT K hΛ hKm hK U B F₀ k hk F u f hum hf huinf hu2 huE hutail hU hB hF heq
  have humD := hum.mono_measure
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b) measure_Ioo_lt_top
      D hbD.measure_lt_top u humD hu2
  refine ⟨isOpen_Ioo, hD, hbD, hum, hf, huinf, hu2,
    ⟨univ, isOpen_univ, subset_univ _, huE⟩, hutail, ?_⟩
  intro φ φt hφ
  have hex := pivotTensor_publicTest_variational_identity hd hs0 hs1 hab hD hbD
    T hT U (F₀ - B) k hk F heq φ φt hφ
  let v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hex
  have pv := Classical.choose_spec hex
  let z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose pv
  have pz := Classical.choose_spec pv
  let W : ParabolicEnergy d s D (Ioo a b) := Classical.choose pz
  have p := Classical.choose_spec pz
  have hWv : W.val.1 = v := p.1
  have hWrep : ParabolicEnergy.Represents W φ := p.2.1
  have hz : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x)) := p.2.2.1
  have he : -(∫ t in Ioo a b, ⟪U t, z t⟫_ℝ) =
      (∫ t in Ioo a b, (F₀ - B) t (v t)) +
      (∫ t in Ioo a b, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W := p.2.2.2.2.2.2
  have hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
    simpa only [hWv, parabolicEnergyInclusion, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Hs.toL2CLM_apply] using hWrep.2
  have htime : (∫ t in Ioo a b, ⟪U t, z t⟫_ℝ) =
      ∫ t in Ioo a b, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hU, hz] with t hut hzt
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hut, hzt] with x hx hxt
    simp only [RCLike.inner_apply, conj_trivial, hx, hxt, mul_comm]
  have hform : (∫ t in Ioo a b, B t (v t)) =
      ∫ t in Ioo a b, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) := by
    apply integral_congr_ae
    filter_upwards [hB, hv] with t hbt hvt
    exact (hbt (v t)).trans (energyForm_congr_ae K t (EventuallyEq.rfl) hvt)
  have hsub : (∫ t in Ioo a b, (F₀ - B) t (v t)) =
      (∫ t in Ioo a b, F₀ t (v t)) - (∫ t in Ioo a b, B t (v t)) := by
    calc
      _ = ∫ t in Ioo a b, F₀ t (v t) - B t (v t) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub F₀ B] with t ht
        exact congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (v t)) ht
      _ = _ := integral_sub (dualPair_integrable F₀ v) (dualPair_integrable B v)
  have hsource := hF W φ hWrep
  have hsourceEq : (∫ t in Ioo a b, F₀ t (v t)) +
      (∫ t in Ioo a b, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W =
      ∫ z in Ioo a b ×ˢ D, f z * φ z := by
    simpa only [hWv, HilbertTriple.pivot_apply] using hsource.2
  have hprod : Integrable (fun z => f z * φ z)
      ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hsource.1
  have hsourceIterated : (∫ z in Ioo a b ×ˢ D, f z * φ z) =
      ∫ t in Ioo a b, ∫ x in D, f (t, x) * φ (t, x) := by
    rw [spacetime_restrict_eq_prod]
    exact integral_prod _ hprod
  refine ⟨(publicTest_l2Pair_integrable huL2 huL2 hφ).1, hsource.1,
    publicTest_interactionFullPair_integrable hD.measurableSet hΛ hKm hK hum huE hφ, ?_⟩
  have hscalar := he.trans (congrArg
    (fun r : ℝ => r + (∫ t in Ioo a b, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W) hsub)
  have hbalance := pivot_public_balance hscalar
  have hleft := congrArg₂ (fun x y : ℝ => -x + y) htime hform
  exact hleft.symm.trans (hbalance.trans (hsourceEq.trans hsourceIterated))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
