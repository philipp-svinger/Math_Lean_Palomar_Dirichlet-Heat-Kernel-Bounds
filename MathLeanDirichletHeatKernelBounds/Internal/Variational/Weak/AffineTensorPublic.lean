/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineEnergyAction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions

/-! Public representatives of actual affine energy paths satisfying a total tensor equation.

This adapter does not solve the correction equation. It consumes the actual correction
constructed upstream and preserves its energy-functional remainder, including zero.
Only the correction has full-space energy; the exterior lift has interaction energy.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem affineTensor_trace_memLp
    {H : Type*} [NormedAddCommGroup H] {a b : ℝ}
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b)) :
    MemLp h 2 (volume.restrict (Ioo a b)) := by
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht))
  exact MemLp.of_bound hm C hbnd

private theorem affineTensor_subtract_action {X : Type*} [AddCommGroup X]
    (F B G : X) : F - B - G = F - (B + G) := by
  abel

private theorem affineTensor_equation_transport
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (R S : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) (hRS : R = S)
    (U : Lp H 2 (volume.restrict I)) (h : ℝ → H)
    (hU : (U : ℝ → H) =ᵐ[volume.restrict I] h)
    (k : ℝ → H) (η : ℝ → ℝ) (v : V) (p : ℝ)
    (hraw : -(∫ t in I, deriv η t * T.pivot (h t) v) =
      (∫ t in I, η t * R t v) + (∫ t in I, η t * T.pivot (k t) v) + p) :
    -(∫ t in I, deriv η t * T.pivot (U t) v) =
      (∫ t in I, η t * S t v) + (∫ t in I, η t * T.pivot (k t) v) + p := by
  have htime : (∫ t in I, deriv η t * T.pivot (U t) v) =
      ∫ t in I, deriv η t * T.pivot (h t) v := by
    apply integral_congr_ae
    filter_upwards [hU] with t ht
    exact congrArg (fun z : H => deriv η t * T.pivot z v) ht
  have hdual : (∫ t in I, η t * R t v) = ∫ t in I, η t * S t v :=
    congrArg (fun L : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) =>
      ∫ t in I, η t * L t v) hRS
  exact (congrArg (fun r : ℝ => -r) htime).trans
    (hraw.trans (congrArg
      (fun r : ℝ => r + (∫ t in I, η t * T.pivot (k t) v) + p) hdual))

/-- A zero-exterior correction, an exterior lift, and their total tensor equation give a weak
solution with pointwise exterior agreement, the sum interior trace, and a right initial trace on
every subset of the domain. -/
theorem affineTensor_exists_public_representative
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v w, A.formOperator t v w =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
      (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (hw : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hwc : ContinuousOn hw (Icc a b))
      (_hwae : hw =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t)))
      (originalg : SpaceTime d → ℝ)
      (_hgm : AEStronglyMeasurable originalg (volume.restrict (Ioo a b ×ˢ univ)))
      (_hgE : (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => originalg (t, x))) < ∞)
      (_hgtail : (∫⁻ t in Ioo a b,
        weightedTailNorm s (fun x => originalg (t, x))) < ∞)
      (hg : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hgc : ContinuousOn hg (Icc a b))
      (_hgsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (hg t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => originalg (t, x)))
      (Ag F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (_hAg : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (∀ v : HsZero d s D, Ag t v =
          energyForm K t (fun x => originalg (t, x)) (Hs.toL2 s (v : Hs d s))) ∧
        (∀ v : HsZero d s D, Integrable
          (energyIntegrand K t (fun x => originalg (t, x))
            (Hs.toL2 s (v : Hs d s))) volume))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hsource : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents Z φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
          (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) + P Z =
            ∫ z in Ioo a b ×ˢ D, f z * φ z)
      (_heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
        -(∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v) =
          (∫ t in Ioo a b, η t *
            (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          P (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)),
      ∃ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) D u f ∧
        (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
        (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = hw t + hg t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
            (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
        (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
          hg₀.toLp g₀ = hw a + hg a → ∀ E : Set (Space d), E ⊆ D →
          Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict E))
            (𝓝[>] a) (𝓝 0)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA W hw hwc hwae originalg hgm hgE hgtail hg hgc hgsections
    Ag F₀ hAg k hk P f hf hsource heq
  have hwrep : hw =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (W t)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hwae
  have hsweight : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hexu := affine_exterior_energy_spacetime_representative hsweight
    D hD.measurableSet hbD W (Lp.memLp W) hw hwc hwrep
    originalg hgm hg hgc hgsections hgE hgtail
  let u : SpaceTime d → ℝ := Classical.choose hexu
  have pu : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))) ∧
      (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = hw t + hg t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
          (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
      mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) D u < ∞ ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => u (t, x))) < ∞ ∧
      (∫⁻ t in Ioo a b,
        weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    Classical.choose_spec hexu
  have hum : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := pu.1
  have hout : ∀ t x, x ∉ D → u (t, x) = originalg (t, x) := pu.2.1
  have hsections : ∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = hw t + hg t := pu.2.2.1
  have hsub : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) := pu.2.2.2.1
  have huinf : mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ := pu.2.2.2.2.1
  have hu2 : mixedLpNorm 2 2 (Ioo a b) D u < ∞ := pu.2.2.2.2.2.1
  have huE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := pu.2.2.2.2.2.2.1
  have hutail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < ∞ := pu.2.2.2.2.2.2.2
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => hw t + hg t
  have hcont : ContinuousOn h (Icc a b) := hwc.add hgc
  have hmem : MemLp h 2 (volume.restrict (Ioo a b)) :=
    affineTensor_trace_memLp h hcont
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) := hmem.toLp h
  have hUae : (U : ℝ → Lp ℝ 2 (volume.restrict D)) =ᵐ[volume.restrict (Ioo a b)] h :=
    hmem.coeFn_toLp
  have hU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)) := by
    filter_upwards [hUae] with t ht
    obtain ⟨hmsection, hsection⟩ := hsections t
    have hclass : U t = hmsection.toLp (fun x => u (t, x)) :=
      ht.trans hsection.symm
    filter_upwards [hmsection.coeFn_toLp] with x hx
    exact (congrArg (fun z : Lp ℝ 2 (volume.restrict D) => z x) hclass).trans hx
  let B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    A.timeAction (volume.restrict (Ioo a b)) W + Ag
  have hB : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      B t v = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (v : Hs d s)) :=
    affine_energyAction_represents hd hK hlambda hLambda
      (Ioo a b) D T A hA W Ag u originalg hsub hAg
  have hclass : F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag = F₀ - B :=
    affineTensor_subtract_action F₀ (A.timeAction (volume.restrict (Ioo a b)) W) Ag
  have heqU : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (U t) v) =
        (∫ t in Ioo a b, η t * (F₀ - B) t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        P (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) := by
    intro η hη hc hi v
    exact affineTensor_equation_transport T (Ioo a b)
      (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) (F₀ - B) hclass
      U h hUae k η v
      (P (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v))
      (heq η hη hc hi v)
  have hpublic : IsWeakSolution s K (Ioo a b) D u f :=
    pivotTensor_isWeakSolution_of_represented_source hd hs0 hs1 hab D hD hbD
      T hT K (hlambda.le.trans hLambda) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
      U B F₀ k hk P u f hum hf huinf hu2 huE hutail hU hB hsource heqU
  refine ⟨u, hpublic, hout, hsections, hsub, ?_⟩
  intro g₀ hg₀ hg₀init E hED
  exact energyRepresentative_shiftedInitialTrace D hab u h hcont
    (fun t _ => hsections t) g₀ hg₀ hg₀init E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
