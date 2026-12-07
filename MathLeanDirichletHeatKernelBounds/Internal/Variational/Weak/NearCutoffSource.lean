/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! The actual near commutator source as a continuous-dual L² path.

Only the original local product L², integrated interaction energy, and local
zero exterior data are used. No weak equation, derivative, or trace is an
input. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem memLp_restrict_of_localZero_nearSource
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (D N : Set α) (hD : MeasurableSet D) (v : α → ℝ)
    (hv : MemLp v 2 (μ.restrict D))
    (hz : v =ᵐ[μ.restrict (N \ D)] 0) :
    MemLp v 2 (μ.restrict N) := by
  have hrestrict : (μ.restrict N).restrict Dᶜ = μ.restrict (N \ D) := by
    rw [Measure.restrict_restrict hD.compl]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    exact and_comm
  have hz' : v =ᵐ[(μ.restrict N).restrict Dᶜ] 0 := by
    rwa [hrestrict]
  have heq : v =ᵐ[μ.restrict N] D.indicator v :=
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hD hz').symm
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  calc
    eLpNorm v 2 (μ.restrict N) = eLpNorm (D.indicator v) 2 (μ.restrict N) :=
      eLpNorm_congr_ae heq
    _ = eLpNorm v 2 ((μ.restrict N).restrict D) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
    _ = eLpNorm v 2 (μ.restrict (N ∩ D)) := by
      rw [Measure.restrict_restrict hD, Set.inter_comm D N]
    _ ≤ eLpNorm v 2 (μ.restrict D) :=
      eLpNorm_mono_measure v (Measure.restrict_mono_set μ Set.inter_subset_right)
    _ < ∞ := hv.eLpNorm_lt_top

private theorem cutoffDual_sub_norm_le
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Fc Fu : H →L[ℝ] ℝ) (M : H →L[ℝ] H) (j : V →L[ℝ] H) (hj : ‖j‖ ≤ 1) :
    ‖Fc.comp j - Fu.comp (M.comp j)‖ ≤ ‖Fc‖ + ‖Fu‖ * ‖M‖ := by
  have hMj : ‖M.comp j‖ ≤ ‖M‖ :=
    (ContinuousLinearMap.opNorm_comp_le M j).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (norm_nonneg M))
  calc
    _ ≤ ‖Fc.comp j‖ + ‖Fu.comp (M.comp j)‖ := norm_sub_le _ _
    _ ≤ ‖Fc‖ * ‖j‖ + ‖Fu‖ * ‖M.comp j‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le Fc j)
        (ContinuousLinearMap.opNorm_comp_le Fu (M.comp j))
    _ ≤ _ := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (norm_nonneg Fc))
      (mul_le_mul_of_nonneg_left hMj (norm_nonneg Fu))

/-- Construct the actual cutoff path and its near regional commutator dual.

For `I = Ioo a b`, `N = B_(2R)(x₀)`, and `D₁ = Ω ∩ B_R(x₀)`, the output
retains `W : L²(I; Hˢ₀(D₁))` with its actual spacetime representation and
`G : L²(I; Hˢ₀(D₁)*)`. On one common a.e. time set, `G` acts on every energy
test by the difference of the two actual regional pairings. Its norm estimate
uses the original regional energy on `u` and the actual regional energy of
`ηu`; neither quantity is a premise. -/
theorem ballCutoff_nearSource_of_localZero
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} {D₀ U Ω : Set (Space d)}
    (hD₀ : MeasurableSet D₀) (hU : MeasurableSet U)
    (hΩ : MeasurableSet Ω) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hNU : Metric.ball x₀ (2 * R) ⊆ U)
    (hΩN : Ω ∩ Metric.ball x₀ (2 * R) ⊆ D₀)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D₀)))
    (hE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D₀ U (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ (2 * R) \ Ω))] 0)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let I : Set ℝ := Ioo a b
    let N : Set (Space d) := Metric.ball x₀ (2 * R)
    let D₁ : Set (Space d) := Ω ∩ Metric.ball x₀ R
    letI : NormedAddCommGroup (HsZero d s D₁) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D₁) := inferInstance
    ∃ W : Lp (HsZero d s D₁) 2 (volume.restrict I),
      (∀ᵐ t ∂(volume.restrict I),
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
      ∃ G : Lp (HsZero d s D₁ →L[ℝ] ℝ) 2 (volume.restrict I),
        ∀ᵐ t ∂(volume.restrict I),
          (∀ v : HsZero d s D₁,
            G t v =
              localInteractionPair K t N N
                (fun x => ballCutoff x₀ R hR x * u (t, x))
                (energyTestRep v) -
              localInteractionPair K t N N (fun x => u (t, x))
                (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) ∧
          ‖G t‖ ≤ (Lambda / 2) *
            ((fractionalEnergy s N N
                (fun x => ballCutoff x₀ R hR x * u (t, x))).toReal ^
                  (1 / 2 : ℝ) +
              ‖ballCutoffHsCLM hd hs0 hs1 x₀ R hR‖ *
                (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
                  (1 / 2 : ℝ)) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let V := HsZero d s D
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let : NormedAddCommGroup V := inferInstance
  let : InnerProductSpace ℝ V := inferInstance
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hD : MeasurableSet D := hΩ.inter Metric.isOpen_ball.measurableSet
  have hNminusD₀ : N \ D₀ ⊆ N \ Ω := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxΩ
    exact hx.2 (hΩN ⟨hxΩ, hx.1⟩)
  have hzeroNminusD₀ : u =ᵐ[volume.restrict (I ×ˢ (N \ D₀))] 0 :=
    hzero.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono Subset.rfl hNminusD₀) le_rfl))
  have hproductDiff : (I ×ˢ N) \ (I ×ˢ D₀) = I ×ˢ (N \ D₀) := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_prod]
    tauto
  have hzeroProductDiff : u =ᵐ[volume.restrict ((I ×ˢ N) \ (I ×ˢ D₀))] 0 := by
    rw [hproductDiff]
    exact hzeroNminusD₀
  have hL2N : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    memLp_restrict_of_localZero_nearSource volume (I ×ˢ D₀) (I ×ˢ N)
      (measurableSet_Ioo.prod hD₀) u hL2 hzeroProductDiff
  have hEN : (∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x))) < ∞ := by
    apply (fractionalEnergy_localZero_spacetime_le_interaction
      hD₀ hN hU hNU u hzeroNminusD₀).trans_lt
    exact hE
  have hpath := ballCutoff_energyClass_of_localZero hd hs0 hs1
    (I := I) hD₀ hU hΩ x₀ hR hNU hΩN u hu hL2 hE hzero
  let W : Lp V 2 (volume.restrict I) := Classical.choose hpath
  have hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (((W : ℝ → V) t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => ballCutoff x₀ R hR x * u (t, x)) := Classical.choose_spec hpath
  let q : SpaceTime d → ℝ := fun z => η z.2 * u z
  have hηm : Measurable (fun z : SpaceTime d => η z.2) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd
  have hqm : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)) :=
    hηm.aestronglyMeasurable.mul hu
  let w : ℝ → Hs d s := fun t => (W t : Hs d s)
  have hWmem := Lp.memLp W
  have hwHs : MemLp w 2 (volume.restrict I) :=
    (HsZero d s D).subtypeL.comp_memLp' hWmem
  have hqrep : ∀ᵐ t ∂(volume.restrict I),
      (fun x => q (t, x)) =ᵐ[volume] (Hs.toL2 s (w t) : Space d → ℝ) := by
    filter_upwards [hW] with t ht
    simpa only [q, η, w] using ht.symm
  have hqGlobal := energyRepresentative_integratedEnergy w hwHs q hqm hqrep
  have hqL2 : MemLp q 2 (volume.restrict (I ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hqGlobal.1
  have hqL2N : MemLp q 2 (volume.restrict (I ×ˢ N)) :=
    hqL2.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ N)) le_rfl)
  have hqEN : (∫⁻ t in I, fractionalEnergy s N N
      (fun x => q (t, x))) < ∞ := by
    apply (lintegral_mono fun t =>
      fractionalEnergy_mono s (fun x => q (t, x)) (subset_univ N) (subset_univ N)).trans_lt
    exact hqGlobal.2
  have hcdata := localInteractionTimeFunctional
    hd hK hlambda hLambda I N N q hqm hqL2N hqEN
  let Fc : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose hcdata
  have hFc := (Classical.choose_spec (Classical.choose_spec hcdata)).2.2
  have hudata := localInteractionTimeFunctional
    hd hK hlambda hLambda I N N u hu hL2N hEN
  let Fu : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose hudata
  have hFu := (Classical.choose_spec (Classical.choose_spec hudata)).2.2
  let M : Hs d s →L[ℝ] Hs d s := ballCutoffHsCLM hd hs0 hs1 x₀ R hR
  let j : V →L[ℝ] Hs d s := (HsZero d s D).subtypeL
  let Pj : (Hs d s →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (Hs d s) ℝ).flip j
  let Pm : (Hs d s →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (Hs d s) ℝ).flip (M.comp j)
  let G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Pj.compLp Fc - Pm.compLp Fu
  have hGpoint : ∀ᵐ t ∂(volume.restrict I),
      G t = Pj (Fc t) - Pm (Fu t) := by
    filter_upwards [Lp.coeFn_sub (Pj.compLp Fc) (Pm.compLp Fu),
      Pj.coeFn_compLp Fc, Pm.coeFn_compLp Fu] with t hsub hFc' hFu'
    exact hsub.trans (congrArg₂ (fun f g => f - g) hFc' hFu')
  have hjnorm : ‖j‖ ≤ 1 := by
    simpa only [j] using Submodule.norm_subtypeL_le (HsZero d s D)
  have hGspec : ∀ᵐ t ∂(volume.restrict I),
      (∀ v : V,
        G t v =
          localInteractionPair K t N N
            (fun x => η x * u (t, x)) (energyTestRep v) -
          localInteractionPair K t N N (fun x => u (t, x))
            (fun x => η x * energyTestRep v x)) ∧
      ‖G t‖ ≤ (Lambda / 2) *
        ((fractionalEnergy s N N (fun x => η x * u (t, x))).toReal ^
            (1 / 2 : ℝ) +
          ‖M‖ * (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
            (1 / 2 : ℝ)) := by
    filter_upwards [hGpoint, hFc, hFu] with t hGt hFct hFut
    constructor
    · intro v
      have hvRep : (Hs.toL2 s (j v) : Space d → ℝ) =ᵐ[volume]
          energyTestRep v := by
        change (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          energyTestRep v
        exact (energyTestRep_spec hD v).1.symm
      have hcutTest : (Hs.toL2 s ((M.comp j) v) : Space d → ℝ) =ᵐ[volume]
          (fun x => η x * energyTestRep v x) := by
        have hmul : (Hs.toL2 s ((M.comp j) v) : Space d → ℝ) =ᵐ[volume]
            (fun x => η x * Hs.toL2 s (j v) x) := by
          simpa only [M, j, ballCutoffHsCLM_apply, ContinuousLinearMap.comp_apply]
            using ballCutoffHs_ae hd hs0 hs1 x₀ R hR (j v)
        filter_upwards [hmul, hvRep] with x hmulx hrep
        rw [hmulx, hrep]
      calc
        G t v = Fc t (j v) - Fu t ((M.comp j) v) :=
          congrArg (fun L : V →L[ℝ] ℝ => L v) hGt
        _ = localInteractionPair K t N N (fun x => q (t, x))
              (Hs.toL2 s (j v)) -
            localInteractionPair K t N N (fun x => u (t, x))
              (Hs.toL2 s ((M.comp j) v)) := by
          exact congrArg₂ (fun a b : ℝ => a - b)
            (hFct.1 (j v)) (hFut.1 ((M.comp j) v))
        _ = localInteractionPair K t N N
              (fun x => η x * u (t, x)) (energyTestRep v) -
            localInteractionPair K t N N (fun x => u (t, x))
              (fun x => η x * energyTestRep v x) := by
          exact congrArg₂ (fun a b : ℝ => a - b)
            (localInteractionPair_congr_right_ae K t N N
              (g := fun x => q (t, x)) hvRep)
            (localInteractionPair_congr_right_ae K t N N
              (g := fun x => u (t, x)) hcutTest)
    · have hnorm : ‖G t‖ ≤ ‖Fc t‖ + ‖Fu t‖ * ‖M‖ := by
        rw [hGt]
        exact cutoffDual_sub_norm_le (Fc t) (Fu t) M j hjnorm
      calc
        ‖G t‖ ≤ ‖Fc t‖ + ‖Fu t‖ * ‖M‖ := hnorm
        _ ≤ (Lambda / 2) *
              (fractionalEnergy s N N (fun x => q (t, x))).toReal ^
                (1 / 2 : ℝ) +
            ((Lambda / 2) *
              (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
                (1 / 2 : ℝ)) * ‖M‖ := by
          exact add_le_add hFct.2
            (mul_le_mul_of_nonneg_right hFut.2 (norm_nonneg M))
        _ = (Lambda / 2) *
              ((fractionalEnergy s N N (fun x => η x * u (t, x))).toReal ^
                  (1 / 2 : ℝ) +
                ‖M‖ *
                  (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
                    (1 / 2 : ℝ)) := by
          simp only [q, η]
          ring
  exact ⟨W, hW, G, hGspec⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
end
