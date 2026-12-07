/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! The actual near regional commutator as a continuous-dual `L²` path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Construct the actual cutoff path and its near regional commutator dual
from product `L²` and integrated regional energy on the cutoff ball. The test
domain is arbitrary: the functional is obtained by restriction from the
global energy dual, with no geometric relation between it and the ball. -/
theorem ballCutoff_nearSource_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hL2 : MemLp u 2
      (volume.restrict (Ioo a b ×ˢ Metric.ball x₀ R)))
    (hEreg : (∫⁻ t in Ioo a b,
      fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
        (fun x => u (t, x))) < ∞)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ W : Lp (Hs d s) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂(volume.restrict (Ioo a b)),
        (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
      ∃ G : Lp (HsZero d s E →L[ℝ] ℝ) 2
          (volume.restrict (Ioo a b)),
        ∀ᵐ t ∂(volume.restrict (Ioo a b)),
          (∀ v : HsZero d s E,
            G t v =
              localInteractionPair K t (Metric.ball x₀ R) (Metric.ball x₀ R)
                (fun x => ballCutoff x₀ R hR x * u (t, x))
                (energyTestRep v) -
              localInteractionPair K t (Metric.ball x₀ R) (Metric.ball x₀ R)
                (fun x => u (t, x))
                (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) ∧
          ‖G t‖ ≤ (Lambda / 2) *
            ((fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
                (fun x => ballCutoff x₀ R hR x * u (t, x))).toReal ^
                  (1 / 2 : ℝ) +
              ‖ballCutoffHsCLM hd hs0 hs1 x₀ R hR‖ *
                (fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
                  (fun x => u (t, x))).toReal ^ (1 / 2 : ℝ)) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let V := HsZero d s E
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let : NormedAddCommGroup V := inferInstance
  let : InnerProductSpace ℝ V := inferInstance
  have hpath := ballCutoff_energyPath_of_exactRegional hd hs0 hs1 I x₀ R hR
    u hu hL2 hEreg
  let W : Lp (Hs d s) 2 (volume.restrict I) := Classical.choose hpath
  have hW := Classical.choose_spec hpath
  let q : SpaceTime d → ℝ := fun z => η z.2 * u z
  have hηm : Measurable (fun z : SpaceTime d => η z.2) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd
  have hqm : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)) :=
    hηm.aestronglyMeasurable.mul hu
  let w : ℝ → Hs d s := fun t => (W t : Hs d s)
  have hwHs : MemLp w 2 (volume.restrict I) := Lp.memLp W
  have hqrep : ∀ᵐ t ∂(volume.restrict I),
      (fun x => q (t, x)) =ᵐ[volume]
        (Hs.toL2 s (w t) : Space d → ℝ) := by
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
    calc
      _ ≤ ∫⁻ t in I, fractionalEnergy s univ univ (fun x => q (t, x)) :=
        lintegral_mono fun t =>
          fractionalEnergy_mono s (fun x => q (t, x))
            (subset_univ N) (subset_univ N)
      _ < ∞ := hqGlobal.2
  have hcdata := localInteractionTimeFunctional
    hd hK hlambda hLambda I N N q hqm hqL2N hqEN
  let Fc : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hcdata
  have hFc := (Classical.choose_spec (Classical.choose_spec hcdata)).2.2
  have hudata := localInteractionTimeFunctional
    hd hK hlambda hLambda I N N u hu hL2 hEreg
  let Fu : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hudata
  have hFu := (Classical.choose_spec (Classical.choose_spec hudata)).2.2
  let M : Hs d s →L[ℝ] Hs d s :=
    ballCutoffHsCLM hd hs0 hs1 x₀ R hR
  let j : V →L[ℝ] Hs d s := (HsZero d s E).subtypeL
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
    simpa only [j] using Submodule.norm_subtypeL_le (HsZero d s E)
  have hMjnorm : ‖M.comp j‖ ≤ ‖M‖ := by
    calc
      ‖M.comp j‖ ≤ ‖M‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le M j
      _ ≤ ‖M‖ := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hjnorm (norm_nonneg M))
  have hGspec : ∀ᵐ t ∂(volume.restrict I),
      (∀ v : V,
        G t v =
          localInteractionPair K t N N (fun x => q (t, x)) (energyTestRep v) -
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
        exact (energyTestRep_spec hE v).1.symm
      have hcutTest :
          (Hs.toL2 s ((M.comp j) v) : Space d → ℝ) =ᵐ[volume]
            (fun x => η x * energyTestRep v x) := by
        have hmul :
            (Hs.toL2 s ((M.comp j) v) : Space d → ℝ) =ᵐ[volume]
              (fun x => η x * Hs.toL2 s (j v) x) := by
          simpa only [M, j, ballCutoffHsCLM_apply,
            ContinuousLinearMap.comp_apply] using
              ballCutoffHs_ae hd hs0 hs1 x₀ R hR (j v)
        filter_upwards [hmul, hvRep] with x hmulx hrep
        rw [hmulx, hrep]
      calc
        G t v = Fc t (j v) - Fu t ((M.comp j) v) :=
          congrArg (fun L : V →L[ℝ] ℝ => L v) hGt
        _ = localInteractionPair K t N N (fun x => q (t, x))
              (Hs.toL2 s (j v)) -
            localInteractionPair K t N N (fun x => u (t, x))
              (Hs.toL2 s ((M.comp j) v)) :=
          congrArg₂ (fun a b : ℝ => a - b)
            (hFct.1 (j v)) (hFut.1 ((M.comp j) v))
        _ = localInteractionPair K t N N (fun x => q (t, x))
              (energyTestRep v) -
            localInteractionPair K t N N (fun x => u (t, x))
              (fun x => η x * energyTestRep v x) :=
          congrArg₂ (fun a b : ℝ => a - b)
            (localInteractionPair_congr_right_ae K t N N
              (g := fun x => q (t, x)) hvRep)
            (localInteractionPair_congr_right_ae K t N N
              (g := fun x => u (t, x)) hcutTest)
    · have hnorm : ‖G t‖ ≤ ‖Fc t‖ + ‖Fu t‖ * ‖M‖ := by
        calc
          ‖G t‖ = ‖(Fc t).comp j - (Fu t).comp (M.comp j)‖ :=
            congrArg (fun L : V →L[ℝ] ℝ => ‖L‖) hGt
          _ ≤ ‖(Fc t).comp j‖ + ‖(Fu t).comp (M.comp j)‖ := norm_sub_le _ _
          _ ≤ ‖Fc t‖ * ‖j‖ + ‖Fu t‖ * ‖M.comp j‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le (Fc t) j)
              (ContinuousLinearMap.opNorm_comp_le (Fu t) (M.comp j))
          _ ≤ ‖Fc t‖ + ‖Fu t‖ * ‖M‖ := by
            apply add_le_add
            · calc
                ‖Fc t‖ * ‖j‖ ≤ ‖Fc t‖ * 1 :=
                  mul_le_mul_of_nonneg_left hjnorm (norm_nonneg (Fc t))
                _ = ‖Fc t‖ := mul_one _
            · exact mul_le_mul_of_nonneg_left hMjnorm (norm_nonneg (Fu t))
      calc
        ‖G t‖ ≤ ‖Fc t‖ + ‖Fu t‖ * ‖M‖ := hnorm
        _ ≤ (Lambda / 2) *
              (fractionalEnergy s N N (fun x => q (t, x))).toReal ^
                (1 / 2 : ℝ) +
            ((Lambda / 2) *
              (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
                (1 / 2 : ℝ)) * ‖M‖ :=
          add_le_add hFct.2
            (mul_le_mul_of_nonneg_right hFut.2 (norm_nonneg M))
        _ = (Lambda / 2) *
              ((fractionalEnergy s N N (fun x => q (t, x))).toReal ^
                  (1 / 2 : ℝ) +
                ‖M‖ *
                  (fractionalEnergy s N N (fun x => u (t, x))).toReal ^
                    (1 / 2 : ℝ)) := by ring
  exact ⟨W, hW, G, hGspec⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
