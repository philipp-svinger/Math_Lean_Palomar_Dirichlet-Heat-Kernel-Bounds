/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NestedClippedPowerBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedPowerSpatialEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nested power energy estimates for nonnegative unforced weak solutions with a finite ordinary
time tail. One closed trace works for all power exponents and regularizations. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Finite-measure regularized power integrability, including negative powers.
The regularization enters only this finiteness proof. -/
private theorem nested_regularized_power_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → ℝ} (hv : MemLp v 2 μ) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    Integrable (fun x => (v x + ε) ^ θ) μ := by
  let m : X → ℝ := hv.aestronglyMeasurable.mk v
  let V : X → ℝ := fun x => max (m x) 0 + ε
  have hm : Measurable m := hv.aestronglyMeasurable.measurable_mk
  have hV : Measurable V := (hm.max measurable_const).add measurable_const
  have hVpos (x : X) : 0 < V x :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hrep : (fun x => v x + ε) =ᵐ[μ] V := by
    filter_upwards [hv.aestronglyMeasurable.ae_eq_mk, hv0] with x hx hx0
    dsimp only [V, m]
    rw [← hx, max_eq_left hx0]
  have hVlp : MemLp V 2 μ :=
    (memLp_congr_ae hrep).1 (hv.add (memLp_const ε))
  have hVsq : Integrable (fun x => V x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hVlp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hpowmeas : Measurable (fun x => V x ^ θ) := by
    have heq : (fun x => V x ^ θ) = fun x => Real.exp (θ * Real.log (V x)) := by
      funext x
      simpa only [mul_comm] using Real.rpow_def_of_pos (hVpos x) θ
    rw [heq]
    exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hV))
  have hmodel : Integrable (fun x => V x ^ θ) μ := by
    by_cases hθpos : 0 < θ
    · apply Integrable.mono' ((integrable_const (1 : ℝ)).add hVsq)
        hpowmeas.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
      by_cases hx : V x ≤ 1
      · exact (Real.rpow_le_one (hVpos x).le hx hθpos.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · have hpow : V x ^ θ ≤ V x ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by linarith only [hθ])
        rw [Real.rpow_two] at hpow
        exact hpow.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    · apply Integrable.mono' (integrable_const (ε ^ θ)) hpowmeas.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
      exact Real.rpow_le_rpow_of_nonpos hε
        (le_add_of_nonneg_left (le_max_right _ _)) (le_of_not_gt hθpos)
  apply hmodel.congr
  filter_upwards [hrep] with x hx
  exact congrArg (fun q : ℝ => q ^ θ) hx.symm

/-- AE time measurability for the actual power-cutoff energy. A global
measurable nonnegative model is used only to establish measurability. -/
private theorem nested_power_energy_aemeasurable
    {d : ℕ} (s : ℝ) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (hu0 : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ u z)
    (eta : Space d → ℝ) (heta : Measurable eta)
    {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    AEMeasurable (fun t => fractionalEnergy s univ univ
      (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))) (volume.restrict I) := by
  let V : SpaceTime d → ℝ := fun z => max (hu.mk u z) 0 + ε
  have hV : Measurable V :=
    (hu.measurable_mk.max measurable_const).add measurable_const
  have hVpos (z : SpaceTime d) : 0 < V z :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hpow : Measurable (fun z => V z ^ (θ / 2)) := by
    have heq : (fun z => V z ^ (θ / 2)) =
        fun z => Real.exp ((θ / 2) * Real.log (V z)) := by
      funext z
      simpa only [mul_comm] using Real.rpow_def_of_pos (hVpos z) (θ / 2)
    rw [heq]
    exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hV))
  let W : SpaceTime d → ℝ := fun z => eta z.2 * V z ^ (θ / 2)
  have hW : Measurable W := (heta.comp measurable_snd).mul hpow
  have hrep : (fun z : SpaceTime d => eta z.2 * (u z + ε) ^ (θ / 2)) =ᵐ[
      volume.restrict (I ×ˢ (univ : Set (Space d)))] W := by
    filter_upwards [hu.ae_eq_mk, hu0] with z hz hz0
    dsimp only [W, V]
    rw [← hz, max_eq_left hz0]
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => eta x * (u (t, x) + ε) ^ (θ / 2)) =ᵐ[volume]
        (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hrep
  have henergy := measurable_fractionalEnergy_time s univ univ hW
  apply (henergy.aemeasurable.mono_measure Measure.restrict_le_self).congr
  filter_upwards [hslices] with t ht
  exact (fractionalEnergy_congr_ae s univ univ ht).symm

private theorem nested_energyForm_negative_test {d : ℕ} (K : Kernel d) (t : ℝ)
    (v eta : Space d → ℝ) (ε θ : ℝ) :
    energyForm K t v (fun x => -(eta x ^ 2) * (v x + ε) ^ (θ - 1)) =
      -energyForm K t v (fun x => eta x ^ 2 * (v x + ε) ^ (θ - 1)) := by
  unfold energyForm
  have heq (x y : Space d) :
      (v x - v y) *
        (-(eta x ^ 2) * (v x + ε) ^ (θ - 1) -
          -(eta y ^ 2) * (v y + ε) ^ (θ - 1)) * (K t x y).toReal =
      -((v x - v y) *
        (eta x ^ 2 * (v x + ε) ^ (θ - 1) -
          eta y ^ 2 * (v y + ε) ^ (θ - 1)) * (K t x y).toReal) := by ring
  simp_rw [heq, integral_neg]
  ring

private theorem nested_weighted_trace_mass_le
    {d : ℕ} {S B : Set (Space d)} (hB : MeasurableSet B) (hSB : S ⊆ B)
    {η trace raw parent : Space d → ℝ} {ε θ : ℝ} (hε : 0 < ε)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hηS : Function.support η ⊆ S)
    (hparent : ∀ x ∈ S, parent x = 1)
    (htrace : trace =ᵐ[volume.restrict B] fun x => parent x * raw x)
    (htraceInt : IntegrableOn (fun x => η x ^ 2 * (trace x + ε) ^ θ) B)
    (hraw : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ raw x)
    (hrawInt : IntegrableOn (fun x => (raw x + ε) ^ θ) S) :
    (∫ x in B, η x ^ 2 * (trace x + ε) ^ θ) ≤ ∫ x in S, (raw x + ε) ^ θ := by
  have hlocal :
      (∫ x in B, η x ^ 2 * (trace x + ε) ^ θ) =
        ∫ x in S, η x ^ 2 * (trace x + ε) ^ θ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB hSB ?_
    intro x hx
    have hzero : η x = 0 := by
      by_contra h
      exact hx.2 (hηS h)
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hWeightedEq :
      (fun x => η x ^ 2 * (trace x + ε) ^ θ) =ᵐ[volume.restrict S]
        (fun x => η x ^ 2 * (raw x + ε) ^ θ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB htrace] with x hx
    by_cases heta : η x = 0
    · simp only [heta, zero_pow (by decide : 2 ≠ 0), zero_mul]
    · rw [hx, hparent x (hηS heta), one_mul]
  have hRawWeightedInt :=
    (htraceInt.mono_set hSB).congr hWeightedEq
  calc
    _ = ∫ x in S, η x ^ 2 * (raw x + ε) ^ θ := hlocal.trans (integral_congr_ae hWeightedEq)
    _ ≤ _ := by
      apply integral_mono_ae hRawWeightedInt hrawInt
      filter_upwards [ae_restrict_of_ae hraw] with x hx
      exact (mul_le_mul_of_nonneg_right (givenScalarWeight_sq_mem_Icc η hη x).2
        (Real.rpow_nonneg (add_nonneg hx hε.le) _)).trans_eq (one_mul _)

private theorem integrable_of_coercive_energy
    {μ : Measure ℝ} {D E M : ℝ → ℝ} {alpha C : ℝ} (halpha : 0 < alpha)
    (hDmeas : AEStronglyMeasurable D μ) (hD : ∀ t, 0 ≤ D t)
    (hE : Integrable E μ) (hM : Integrable M μ)
    (hcoercive : ∀ᵐ t ∂μ, alpha * D t ≤ -E t + C * M t) :
    Integrable D μ := by
  apply Integrable.mono' ((hE.abs.add (hM.const_mul C)).div_const alpha) hDmeas
  filter_upwards [hcoercive] with t ht
  have hbound := ht.trans (add_le_add (neg_le_abs (E t)) (le_refl (C * M t)))
  rw [Real.norm_eq_abs, abs_of_nonneg (hD t)]
  exact (le_div_iff₀ halpha).2 (by simpa only [mul_comm, Pi.add_apply] using hbound)

/-- Actual original-PDE nested power energy data, with the coarse signed
bound kept separately from the product-energy bound. No supplied local
integrability, energy inequality, or strong time derivative is consumed. -/
theorem publicWeak_nested_power_energy_data
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cdata : ℝ, 0 < Cdata ∧
      ∀ (x₀ : Space d) (r : ℝ) (hr : 0 < r),
        ∀ rho sigma : ℝ, 0 ≤ rho → rho < sigma → sigma ≤ r / 2 →
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
          ∀ (a b : ℝ), a < b → ∀ (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0 →
            ∀ p : ℝ≥0∞, 2 ≤ p →
            tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞ →
            (∀ᵐ z ∂volume.restrict
              (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
            ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
              ContinuousOn h (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
                  (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
              (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (2 * r)),
                0 ≤ (h t : Space d → ℝ) x) ∧
              ∀ (ε θ : ℝ), 0 < ε → θ < 1 → θ ≠ 0 →
                let M : ℝ → ℝ := fun t =>
                  ∫ x in Metric.ball x₀ sigma, (u (t, x) + ε) ^ θ
                let Eplus : ℝ → ℝ := fun t =>
                  energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (θ - 1))
                let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
                  (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
                let H : ℝ → ℝ := fun t => ∫ x in Metric.ball x₀ (2 * r),
                  eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)
                Integrable M (volume.restrict (Ioo a b)) ∧
                Integrable Eplus (volume.restrict (Ioo a b)) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => -(eta x ^ 2) * (u (t, x) + ε) ^ (θ - 1))) volume) ∧
                Integrable D (volume.restrict (Ioo a b)) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  MemHs s (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  (lambda * (1 - θ) / (4 * θ ^ 2)) * D t ≤
                    -Eplus t + Cdata *
                      (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) *
                        ((sigma - rho) / 2) ^ (-2 * s) * M t) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  Eplus t ≤ Cdata * (1 + 2 / (1 - θ)) *
                    ((sigma - rho) / 2) ^ (-2 * s) * M t) ∧
                (∀ t ∈ Icc a b, Integrable
                  (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ))
                  (volume.restrict (Metric.ball x₀ (2 * r)))) ∧
                (∀ t ∈ Icc a b, 0 ≤ H t) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b), H t ≤ M t) ∧
                AbsolutelyContinuousOnInterval H a b ∧
                (∀ rtime ttime : ℝ, rtime ∈ Icc a b → ttime ∈ Icc a b →
                  rtime ≤ ttime → H ttime - H rtime +
                    θ * (∫ t in rtime..ttime, Eplus t) = 0) := by
  obtain ⟨Cchi, hCchi, Cenergy, hCenergy, hfamily⟩ :=
    publicWeak_nested_original_clipped_power_balance hd hs0 hs1 hlambda hLambda
  obtain ⟨Cdata, hCdata, hspace⟩ :=
    buffered_power_spatial_energy_exists hd hs0 hs1 hlambda hLambda hCchi.le
  refine ⟨Cchi, hCchi, Cdata, hCdata, ?_⟩
  intro x₀ r hr rho sigma hrho hrs hsig
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, hPDE⟩ :=
    hfamily x₀ r hr rho sigma hrho hrs hsig
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, ?_⟩
  intro a b hab K hK u hu p hp htail hu0
  obtain ⟨h, hcont, htrace, hh0, hbalance⟩ := hPDE a b hab K hK u hu p hp htail hu0
  refine ⟨h, hcont, htrace, hh0, ?_⟩
  intro ε θ hε hθ hθ0
  dsimp only
  let I : Set ℝ := Ioo a b
  let B : Set (Space d) := Metric.ball x₀ (2 * r)
  let S : Set (Space d) := Metric.ball x₀ sigma
  let P : Set (Space d) := Metric.ball x₀ (16 * r / 7)
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume.restrict S
  let M : ℝ → ℝ := fun t => ∫ x, (u (t, x) + ε) ^ θ ∂ν
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (θ - 1))
  let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
    (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
  let H : ℝ → ℝ := fun t => ∫ x,
    eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ) ∂(volume.restrict B)
  let alpha : ℝ := lambda * (1 - θ) / (4 * θ ^ 2)
  let C : ℝ := Cdata * (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) *
    ((sigma - rho) / 2) ^ (-2 * s)
  have halpha : 0 < alpha := by
    dsimp only [alpha]
    exact div_pos (mul_pos hlambda (sub_pos.mpr hθ))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hθ0))
  have hgap : 0 < (sigma - rho) / 2 := by linarith only [hrs]
  have hsigma : 0 < sigma := lt_of_le_of_lt hrho hrs
  have hgapSigma : (sigma - rho) / 2 ≤ sigma := by
    linarith only [hrho, hsigma]
  have hsuppBuffer : Function.support eta ⊆
      Metric.ball x₀ (sigma - (sigma - rho) / 2) := by
    intro x hx
    have hi : dist x x₀ < (rho + sigma) / 2 :=
      hsupp (subset_tsupport eta hx)
    change dist x x₀ < sigma - (sigma - rho) / 2
    linarith only [hi]
  have hsuppS : Function.support eta ⊆ S :=
    hsuppBuffer.trans (Metric.ball_subset_ball (sub_le_self _ hgap.le))
  have hlipBuffer : LipschitzWith
      (Real.toNNReal (Cchi / ((sigma - rho) / 2))) eta := by
    apply hlip.weaken
    apply Real.toNNReal_mono
    exact div_le_div_of_nonneg_left hCchi.le hgap (by linarith only [hrs])
  have hSP : S ⊆ P := Metric.ball_subset_ball (by linarith only [hsig, hr])
  have hSB : S ⊆ B := Metric.ball_subset_ball (by linarith only [hsig, hr])
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP hu.2.2.2.2.2.2.1
  have huL2S : MemLp u 2 (volume.restrict (I ×ˢ S)) :=
    huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hSP) le_rfl)
  have hprod : (volume : Measure (SpaceTime d)).restrict (I ×ˢ S) = μ.prod ν :=
    spacetime_restrict_eq_prod I S
  have huL2 : MemLp u 2 (μ.prod ν) := by rwa [hprod] at huL2S
  have hu0prod : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z := by
    rw [← hprod]
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (subset_univ S)) hu0
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpower : Integrable (fun z : SpaceTime d => (u z + ε) ^ θ) (μ.prod ν) :=
    nested_regularized_power_integrable huL2 hu0prod hε hθ
  have hMint : Integrable M μ := hpower.integral_prod_left
  have hMassSlices : ∀ᵐ t ∂μ, Integrable (fun x => (u (t, x) + ε) ^ θ) ν :=
    hpower.prod_right_ae
  have huGlobalSlices := Variational.Applications.ae_aemeasurable_spatial_section I u hum
  have huNonnegSlices : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
  have huLpSlices : ∀ᵐ t ∂μ, MemLp (fun x => u (t, x)) 2 ν := by
    filter_upwards [huGlobalSlices, huL2.integrable_sq.prod_right_ae] with t ht hsqt
    exact (memLp_two_iff_integrable_sq
      (ht.mono_measure Measure.restrict_le_self).aestronglyMeasurable).2 hsqt
  obtain ⟨hHint, hnegative, hEint, hHac, hclosedBalance⟩ := hbalance ε θ hε hθ hθ0
  have hspatial : ∀ᵐ t ∂μ,
      MemHs s (fun x => eta x * (u (t, x) + ε) ^ (θ / 2)) ∧
      alpha * D t ≤ -E t + C * M t ∧
      E t ≤ Cdata * (1 + 2 / (1 - θ)) * ((sigma - rho) / 2) ^ (-2 * s) * M t := by
    filter_upwards [huGlobalSlices, huNonnegSlices, huLpSlices, hnegative]
      with t htmeas ht0 htlp htpair
    have hz := hspace θ hθ hθ0 K hK t x₀ sigma hsigma
      ((sigma - rho) / 2) hgap hgapSigma
      eta hsmooth.continuous.measurable hrange hsuppBuffer hlipBuffer
      (fun x => u (t, x)) htmeas ht0 htlp ε hε htpair
    have hneg := nested_energyForm_negative_test K t (fun x => u (t, x)) eta ε θ
    rw [hneg] at hz
    refine ⟨hz.1, ?_, ?_⟩
    · simpa only [alpha, D, E, C, M, mul_assoc] using hz.2.1
    · have hcoarse := hz.2.2
      change -Cdata * (1 + 2 / (1 - θ)) * ((sigma - rho) / 2) ^ (-2 * s) * M t ≤ -E t at hcoarse
      linarith only [hcoarse]
  have hDmeas : AEStronglyMeasurable D μ :=
    (nested_power_energy_aemeasurable s I u hum hu0 eta
      hsmooth.continuous.measurable hε θ).ennreal_toReal.aestronglyMeasurable
  have hDint : Integrable D μ :=
    integrable_of_coercive_energy halpha hDmeas (fun _ => ENNReal.toReal_nonneg)
      hEint hMint (hspatial.mono fun _ ht => ht.2.1)
  have hHnonneg : ∀ t ∈ Icc a b, 0 ≤ H t := by
    intro t ht
    apply integral_nonneg_of_ae
    filter_upwards [hh0 t ht] with x hx
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith only [hx, hε]) _)
  have hparent (x : Space d) (hx : x ∈ S) :
      ballCutoff x₀ (16 * r / 7) (by positivity) x = 1 := by
    apply ballCutoff_one
    rw [Metric.mem_closedBall]
    linarith only [Metric.mem_ball.mp hx, hsig, hr]
  have hHM : ∀ᵐ t ∂μ, H t ≤ M t := by
    filter_upwards [htrace, huNonnegSlices, hMassSlices, ae_restrict_mem measurableSet_Ioo]
      with t htr ht0 htint htI
    exact nested_weighted_trace_mass_le Metric.isOpen_ball.measurableSet hSB hε hrange
      hsuppS hparent htr (hHint t (Ioo_subset_Icc_self htI)) ht0 htint
  refine ⟨hMint, hEint, hnegative, hDint, ?_, ?_, ?_, hHint,
    hHnonneg, hHM, hHac, hclosedBalance⟩
  · exact hspatial.mono fun _ ht => ht.1
  · exact hspatial.mono fun _ ht => ht.2.1
  · exact hspatial.mono fun _ ht => ht.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
