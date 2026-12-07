/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTensorPublic
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AffineCorrection
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Exterior evolution for an actually represented common source.

The lift has interaction energy and an interior continuous trace with a mixed
distributional derivative. Only its zero-exterior correction is an `HsZero`
path. The source representation below is a solution-independent data premise;
it does not assert unrestricted equivalence with the public forcing class.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem exterior_tensor_integral_split
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    (∫ t in I, η t * (F t + T.pivot (k t)) v) =
      (∫ t in I, η t * F t v) + (∫ t in I, η t * T.pivot (k t) v) := by
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hηTop : MemLp η ∞ (volume.restrict I) :=
    hη.memLp_top_of_hasCompactSupport hc _
  have hFi : Integrable (fun t => η t * F t v) (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hη₂.mul (E.comp_memLp' (Lp.memLp F)))
  have hki : Integrable (fun t => η t * T.pivot (k t) v) (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hηTop.mul
      (memLp_one_iff_integrable.mpr ((E.comp T.pivotCLM).integrable_comp hk)))
  calc
    _ = ∫ t in I, η t * F t v + η t * T.pivot (k t) v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by simp only [add_apply, mul_add]
    _ = _ := integral_add hFi hki

private theorem exterior_append_zero_functional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (a b : ℝ) (hab : a = b) : a = b + (0 : E →L[ℝ] ℝ) v := by
  simpa only [zero_apply, add_zero] using hab

/-- Exterior weak solvability for a represented `L² V* + L¹ H` source. The selected solution has
pointwise exterior values, a continuous interior L² trace, and a right initial trace on every
subset of the domain. -/
theorem parabolic_exterior_represented_source_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (originalg : SpaceTime d → ℝ)
    (hgm : AEStronglyMeasurable originalg (volume.restrict (Ioo a b ×ˢ univ)))
    (hgL2 : MemLp originalg 2 (volume.restrict (Ioo a b ×ˢ D)))
    (hgE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => originalg (t, x))) < ∞)
    (hgtail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => originalg (t, x))) < ∞)
    (hg : ℝ → Lp ℝ 2 (volume.restrict D))
    (hgc : ContinuousOn hg (Icc a b))
    (hgsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hg t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => originalg (t, x))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (gD F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (gK k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hgK : Integrable gK (volume.restrict (Ioo a b)))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hgd : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
        HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
        -(∫ t in Ioo a b, deriv η t * ⟪hg t, HsZero.toL2Domain s D v⟫_ℝ) =
          ∫ t in Ioo a b, η t *
            (gD t v + ⟪gK t, HsZero.toL2Domain s D v⟫_ℝ))
      (h₀ : Lp ℝ 2 (volume.restrict D))
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hsource : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents Z φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
          (∫ t in Ioo a b, ⟪k t, HsZero.toL2Domain s D (Z.val.1 t)⟫_ℝ) =
            ∫ z in Ioo a b ×ˢ D, f z * φ z),
      ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
        (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
        IsWeakSolution s K (Ioo a b) D u f ∧
        (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
        ContinuousOn h (Icc a b) ∧ h a = h₀ ∧
        (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
            (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
        (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
          hg₀.toLp g₀ = h₀ → ∀ E : Set (Space d), E ⊆ D →
          Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict E))
            (𝓝[>] a) (𝓝 0)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro gD F₀ gK k hgK hk hgd h₀ f hf hsource
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 D hD hbD hK hlambda hLambda
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd hs0 hs1 D hD hbD hK hlambda hLambda
  have hexAg := interactionLift_timeFunctional hd hK hlambda hLambda
    (Ioo a b) D originalg hgm hgL2 hgE
  let Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hexAg
  have hAgRaw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ v : HsZero d s D, Ag t v =
        energyForm K t (fun x => originalg (t, x)) (Hs.toL2 s (v : Hs d s))) ∧
      (∀ v : HsZero d s D, Integrable
        (energyIntegrand K t (fun x => originalg (t, x))
          (Hs.toL2 s (v : Hs d s))) volume) ∧
      ‖Ag t‖ ≤ (Lambda / 2) *
        (fractionalEnergy s D univ (fun x => originalg (t, x))).toReal ^
          (1 / 2 : ℝ) :=
    (Classical.choose_spec (Classical.choose_spec hexAg)).2.2.1
  have hAg : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ v : HsZero d s D, Ag t v =
        energyForm K t (fun x => originalg (t, x)) (Hs.toL2 s (v : Hs d s))) ∧
      (∀ v : HsZero d s D, Integrable
        (energyIntegrand K t (fun x => originalg (t, x))
          (Hs.toL2 s (v : Hs d s))) volume) := by
    filter_upwards [hAgRaw] with t ht
    exact ⟨ht.1, ht.2.1⟩
  have hgdT : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        ∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v := by
    intro η hη hc hi v
    simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply,
      add_apply] using hgd η hη hc hi v
  have hexW := parabolic_affine_correction_exists T A a b hab
    F₀ gD Ag k gK hk hgK hg hgc hgdT h₀
  let W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hexW
  let dw : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose (Classical.choose_spec hexW)
  let hw : ℝ → Lp ℝ 2 (volume.restrict D) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hexW))
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => hw t + hg t
  have phw : IsParabolicSolutionL1H T A a b (F₀ - gD - Ag)
      (fun t => k t - gK t) (h₀ - hg a) W dw hw ∧
      ContinuousOn h (Icc a b) ∧ h a = h₀ ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
        HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
        -(∫ t in Ioo a b, deriv η t * T.pivot (h t) v) =
          ∫ t in Ioo a b, η t *
            ((F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t +
              T.pivot (k t)) v :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hexW))
  have hsol : IsParabolicSolutionL1H T A a b (F₀ - gD - Ag)
      (fun t => k t - gK t) (h₀ - hg a) W dw hw := phw.1
  have hcont : ContinuousOn h (Icc a b) := phw.2.1
  have hinit : h a = h₀ := phw.2.2.1
  have hsourceT : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) +
          (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) Z =
            ∫ z in Ioo a b ×ˢ D, f z * φ z := by
    intro Z φ hZ
    simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply,
      zero_apply, add_zero] using hsource Z φ hZ
  have heqTotal : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v) =
        (∫ t in Ioo a b, η t *
          (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) := by
    intro η hη hc hi v
    exact exterior_append_zero_functional
      (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) _ _
      ((phw.2.2.2 η hη hc hi v).trans
        (exterior_tensor_integral_split T (Ioo a b)
          (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag)
          k hk η hη.continuous hc v))
  have hexu :=
    affineTensor_exists_public_representative hd hs0 hs1 hab D hD hbD K hK
      hlambda hLambda T hT A hA W hw hsol.2.2.2.1 hsol.2.2.2.2.1
      originalg hgm hgE hgtail hg hgc hgsections Ag F₀ hAg k hk 0 f hf
      hsourceT heqTotal
  let u : SpaceTime d → ℝ := Classical.choose hexu
  have pu := Classical.choose_spec hexu
  have hu : IsWeakSolution s K (Ioo a b) D u f := pu.1
  have hout : ∀ t x, x ∉ D → u (t, x) = originalg (t, x) := pu.2.1
  have hsections : ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t := pu.2.2.1
  have hsub := pu.2.2.2.1
  have htrace := pu.2.2.2.2
  refine ⟨u, h, W, hu, hout, hcont, hinit, hsections, hsub, ?_⟩
  intro g₀ hg₀ hg₀init E hED
  exact htrace g₀ hg₀ (hg₀init.trans hinit.symm) E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
