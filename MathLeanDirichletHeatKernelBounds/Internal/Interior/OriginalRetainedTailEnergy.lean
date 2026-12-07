/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPowerEnergyData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PublicTailRelocation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.RetainedPositiveTailEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Original natural weak solutions produce the
retained positive-tail signed estimate at theta=1/2, following the spatial
`tailkey` argument of Kassmann2024-v2-main.tex:797--896. No time integration of the retained-tail
  inequality or Harnack claim is made.
The common continuous trace is chosen before epsilon. Raw closed-time values
are never identified with that trace. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem retained_measurable_power {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 < f x) (q : ℝ) :
    Measurable (fun x => f x ^ q) := by
  have heq : (fun x => f x ^ q) = fun x => Real.exp (q * Real.log (f x)) := by
    funext x
    simpa only [mul_comm] using Real.rpow_def_of_pos (hf0 x) q
  rw [heq]
  exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hf))

private theorem retained_negative_form {d : ℕ} (K : Kernel d) (t : ℝ)
    (v eta : Space d → ℝ) (ε : ℝ) :
    energyForm K t v (fun x => -(eta x ^ 2) * (v x + ε) ^ (-1 / 2 : ℝ)) =
      -energyForm K t v (fun x => eta x ^ 2 * (v x + ε) ^ (-1 / 2 : ℝ)) := by
  unfold energyForm
  have heq (x y : Space d) :
      (v x - v y) * (-(eta x ^ 2) * (v x + ε) ^ (-1 / 2 : ℝ) -
        -(eta y ^ 2) * (v y + ε) ^ (-1 / 2 : ℝ)) * (K t x y).toReal =
      -((v x - v y) * (eta x ^ 2 * (v x + ε) ^ (-1 / 2 : ℝ) -
        eta y ^ 2 * (v y + ε) ^ (-1 / 2 : ℝ)) * (K t x y).toReal) := by ring
  simp_rw [heq, integral_neg]
  ring

private theorem retained_memLp_slices
    {d : ℕ} {v : SpaceTime d → ℝ} (hv : Measurable v)
    {μ : Measure ℝ} [SigmaFinite μ] {ν : Measure (Space d)} [SigmaFinite ν]
    (hvL2 : MemLp v 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x => v (t, x)) 2 ν := by
  filter_upwards [hvL2.integrable_sq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq
    (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 ht

private theorem retained_tail_integrable
    {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ≥0∞} {F : ℝ → ℝ≥0∞}
    (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hF : eLpNorm F p μ < ∞) :
    Integrable (fun t => (F t).toReal) μ := by
  apply MemLp.integrable hp1
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_toReal_of_lt_top μ p hp0 F hF]
  exact hF

/-- Actual original-PDE producer for the retained positive tail. All constants
precede the geometry and PDE. The original finite extended tail exponent may
be infinity. No model, local slice condition, energy bound, weighted identity,
or strong time derivative is an input. -/
theorem publicWeak_original_retained_tail_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cdata : ℝ, 0 < Cdata ∧
      ∃ ctail : ℝ, 0 < ctail ∧
      ∀ (x₀ : Space d) (rparent : ℝ) (hrparent : 0 < rparent),
      ∀ R : ℝ, 0 < R → R ≤ rparent / 2 →
      ∃ eta : Space d → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall x₀ (R / 2), eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball x₀ (3 * R / 4) ∧
        LipschitzWith (Real.toNNReal (2 * Cchi / R)) eta ∧
        ∀ (a b : ℝ), a < b → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * rparent / 7)) u 0 →
          ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo a b) s (8 * rparent / 7) x₀ u < ∞ →
          (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
          ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * rparent))),
            ContinuousOn h (Icc a b) ∧
            (∀ᵐ t ∂volume.restrict (Ioo a b),
              (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * rparent))]
                (fun x => ballCutoff x₀ (16 * rparent / 7) (by positivity) x * u (t, x))) ∧
            (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (2 * rparent)),
              0 ≤ (h t : Space d → ℝ) x) ∧
            ∀ ε : ℝ, 0 < ε →
              let M : ℝ → ℝ := fun t =>
                ∫ x in Metric.ball x₀ R, (u (t, x) + ε) ^ (1 / 2 : ℝ)
              let Eplus : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
                (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (-1 / 2 : ℝ))
              let T : ℝ → ℝ := fun t => (tail s R x₀ u t).toReal
              let A : ℝ → ℝ := fun t =>
                ∫ x in Metric.ball x₀ (R / 2), (u (t, x) + ε) ^ (-1 / 2 : ℝ)
              let H : ℝ → ℝ := fun t => ∫ x in Metric.ball x₀ (2 * rparent),
                eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ))
              Integrable M (volume.restrict (Ioo a b)) ∧
              Integrable Eplus (volume.restrict (Ioo a b)) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                Integrable (energyIntegrand K t (fun x => u (t, x))
                  (fun x => -(eta x ^ 2) * (u (t, x) + ε) ^ (-1 / 2 : ℝ))) volume) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b), tail s R x₀ u t < ∞) ∧
              Integrable T (volume.restrict (Ioo a b)) ∧
              AEStronglyMeasurable A (volume.restrict (Ioo a b)) ∧
              Integrable A (volume.restrict (Ioo a b)) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                Integrable (fun x => (u (t, x) + ε) ^ (-1 / 2 : ℝ))
                  (volume.restrict (Metric.ball x₀ (R / 2)))) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                ctail * R ^ (-2 * s) * T t * A t ≤
                  -Eplus t + Cdata * R ^ (-2 * s) * M t) ∧
              (∀ t ∈ Icc a b, Integrable
                (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)))
                (volume.restrict (Metric.ball x₀ (2 * rparent)))) ∧
              (∀ t ∈ Icc a b, 0 ≤ H t) ∧
              AbsolutelyContinuousOnInterval H a b ∧
              (∀ t₁ t₂ : ℝ, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
                H t₂ - H t₁ + (1 / 2 : ℝ) * (∫ t in t₁..t₂, Eplus t) = 0) := by
  obtain ⟨Cchi, hCchi, Cnested, hCnested, hfamily⟩ :=
    publicWeak_nested_power_energy_data hd hs0 hs1 hlambda hLambda
  -- The static Lipschitz datum is 2*Cchi, selected before every radius.
  obtain ⟨Cdata, hCdata, ctail, hctail, hstatic⟩ :=
    retained_positive_tail_energy_exists hd hs0 hs1 hlambda hLambda
      (Cchi := 2 * Cchi) (by positivity)
  refine ⟨Cchi, hCchi, Cdata, hCdata, ctail, hctail, ?_⟩
  intro x₀ rparent hrparent R hR hRparent
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, hPDE⟩ :=
    hfamily x₀ rparent hrparent (R / 2) R (by positivity)
      (by linarith only [hR]) hRparent
  have hsupp' : tsupport eta ⊆ Metric.ball x₀ (3 * R / 4) := by
    simpa only [show (R / 2 + R) / 2 = 3 * R / 4 by ring] using hsupp
  have hlip' : LipschitzWith (Real.toNNReal (2 * Cchi / R)) eta := by
    have heq : Cchi / (R - R / 2) = 2 * Cchi / R := by
      rw [show R - R / 2 = R / 2 by ring, div_div_eq_mul_div]
      ring
    simpa only [heq] using hlip
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp', hlip', ?_⟩
  intro a b hab K hK u hweak pTail hpTail hTail hu0
  obtain ⟨h, hcont, htrace, hh0, hdata⟩ :=
    hPDE a b hab K hK u hweak pTail hpTail hTail hu0
  refine ⟨h, hcont, htrace, hh0, ?_⟩
  -- This model is constructed internally, globally measurable and pointwise
  -- nonnegative; only its AE slices, never endpoint values, represent raw u.
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let S : Set (Space d) := Metric.ball x₀ R
  let Bcore : Set (Space d) := Metric.ball x₀ (R / 2)
  let P : Set (Space d) := Metric.ball x₀ (16 * rparent / 7)
  let ν : Measure (Space d) := volume.restrict S
  let νcore : Measure (Space d) := volume.restrict Bcore
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure νcore := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hweak.2.2.2.1
  let v : SpaceTime d → ℝ := fun z => max (hum.mk u z) 0
  have hv : Measurable v := hum.measurable_mk.max measurable_const
  have hv0 (z : SpaceTime d) : 0 ≤ v z := le_max_right _ _
  have hrep : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] v := by
    filter_upwards [hum.ae_eq_mk, hu0] with z hz hz0
    dsimp only [v]
    rw [← hz, max_eq_left hz0]
  have hslices : ∀ᵐ t ∂μ, (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hrep
  have hSP : S ⊆ P := Metric.ball_subset_ball (by linarith only [hRparent, hrparent])
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP hweak.2.2.2.2.2.2.1
  have huL2S : MemLp u 2 (μ.prod ν) := by
    rw [← spacetime_restrict_eq_prod I S]
    exact huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hSP) le_rfl)
  have hrepS : u =ᵐ[μ.prod ν] v := by
    rw [← spacetime_restrict_eq_prod I S]
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ S)) hrep
  have hvLpSlices := retained_memLp_slices hv ((memLp_congr_ae hrepS).1 huL2S)
  -- Relocate the ORIGINAL EXTENDED tail before converting it to real values.
  have hp1 : (1 : ℝ≥0∞) ≤ pTail := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hpTail
  have hp0 : pTail ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hpTail)
  have hTailR : tailTimeNorm pTail I s R x₀ u < ∞ := by
    apply publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 x₀
      (16 * rparent / 7) (by positivity) K u 0 hweak pTail hp1
      (by simpa only [show (16 * rparent / 7) / 2 = 8 * rparent / 7 by ring] using hTail)
      x₀ R hR
  have hfinite := ae_lt_top_of_ennreal_eLpNorm_lt_top μ pTail hp0
    (fun t => tail s R x₀ u t) hTailR
  have hTint : Integrable (fun t => (tail s R x₀ u t).toReal) μ :=
    retained_tail_integrable hp0 hp1 hTailR
  intro ε hε
  obtain ⟨hMint, hEint, hnegative, hDint, hHs, hgradient, hcoarse,
      hHint, hH0, hHM, hHac, hbalance⟩ :=
    hdata ε (1 / 2) hε (by norm_num) (by norm_num)
  simp only [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at hEint hnegative hbalance
  dsimp only
  -- Inverse-half integrability follows from epsilon alone, on the finite
  -- time/core product; no local inverse moment is required as a premise.
  let W : SpaceTime d → ℝ := fun z => (v z + ε) ^ (-1 / 2 : ℝ)
  have hWmeas : Measurable W := retained_measurable_power
    (hv.add measurable_const) (fun z => add_pos_of_nonneg_of_pos (hv0 z) hε) _
  have hWint : Integrable W (μ.prod νcore) := by
    apply Integrable.mono' (integrable_const (ε ^ (-1 / 2 : ℝ))) hWmeas.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (add_nonneg (hv0 z) hε.le) _)]
    exact Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left (hv0 z)) (by norm_num)
  have hrepCore : (fun z : SpaceTime d => (u z + ε) ^ (-1 / 2 : ℝ)) =ᵐ[
      μ.prod νcore] W := by
    have heq : u =ᵐ[μ.prod νcore] v := by
      rw [← spacetime_restrict_eq_prod I Bcore]
      exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ Bcore)) hrep
    filter_upwards [heq] with z hz
    dsimp only [W]
    rw [hz]
  have hRawInverse : Integrable (fun z : SpaceTime d =>
      (u z + ε) ^ (-1 / 2 : ℝ)) (μ.prod νcore) := hWint.congr hrepCore.symm
  have hAint : Integrable (fun t => ∫ x, (u (t, x) + ε) ^ (-1 / 2 : ℝ) ∂νcore) μ :=
    hRawInverse.integral_prod_left
  have hretained : ∀ᵐ t ∂μ,
      ctail * R ^ (-2 * s) * (tail s R x₀ u t).toReal *
        (∫ x in Bcore, (u (t, x) + ε) ^ (-1 / 2 : ℝ)) ≤
      -energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (-1 / 2 : ℝ)) +
        Cdata * R ^ (-2 * s) * (∫ x in S, (u (t, x) + ε) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hslices, hvLpSlices, hnegative, hfinite] with t ht hvlp hpair htail
    let ut : Space d → ℝ := fun x => u (t, x)
    let vt : Space d → ℝ := fun x => v (t, x)
    let testu : Space d → ℝ := fun x => -(eta x ^ 2) * (ut x + ε) ^ (-1 / 2 : ℝ)
    let testv : Space d → ℝ := fun x => -(eta x ^ 2) * (vt x + ε) ^ (-1 / 2 : ℝ)
    have htest : testu =ᵐ[volume] testv := by
      filter_upwards [ht] with x hx
      dsimp only [testu, testv, ut, vt]
      rw [hx]
    have hpairEq : energyIntegrand K t ut testu =ᵐ[volume]
        energyIntegrand K t vt testv := by
      filter_upwards [ae_pair_difference_product ht htest] with z hz
      exact congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hz
    have hmodelPair : Integrable (energyIntegrand K t vt testv) volume :=
      hpair.congr hpairEq
    have htailEq : tail s R x₀ u t = tail s R x₀ (fun z => vt z.2) 0 :=
      tail_congr_ae s R x₀ t ht
    have hcoreEq : (∫ x in Bcore, (ut x + ε) ^ (-1 / 2 : ℝ)) =
        ∫ x in Bcore, (vt x + ε) ^ (-1 / 2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ht] with x hx
      rw [show ut x = vt x from hx]
    have hmassEq : (∫ x in S, (ut x + ε) ^ (1 / 2 : ℝ)) =
        ∫ x in S, (vt x + ε) ^ (1 / 2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ht] with x hx
      rw [show ut x = vt x from hx]
    have hz := hstatic K hK t x₀ R hR eta hsmooth.continuous.measurable hrange
      (fun x hx => hone x hx) (fun x hx => hsupp' (subset_tsupport eta hx)) hlip'
      vt (hv.comp (measurable_const.prodMk measurable_id)) (fun x => hv0 (t, x))
      hvlp ε hε hmodelPair (by rw [← htailEq]; exact htail)
    have henergy : energyForm K t vt testv = -energyForm K t ut
        (fun x => eta x ^ 2 * (ut x + ε) ^ (-1 / 2 : ℝ)) :=
      (energyForm_congr_ae K t ht htest).symm.trans
        (retained_negative_form K t ut eta ε)
    rw [henergy, ← htailEq, ← hcoreEq, ← hmassEq] at hz
    exact hz
  exact ⟨hMint, hEint, hnegative, hfinite, hTint, hAint.aestronglyMeasurable,
    hAint, hRawInverse.prod_right_ae, hretained, hHint, hH0, hHac, hbalance⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
