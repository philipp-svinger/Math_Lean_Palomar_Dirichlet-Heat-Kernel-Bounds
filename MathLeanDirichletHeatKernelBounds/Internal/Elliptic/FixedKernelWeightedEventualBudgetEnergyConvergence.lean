/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.UniformEnergySmoothDensity
public import Mathlib.Topology.Defs.Filter
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedL1PairingConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyWeightedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Fixed-kernel energy-pairing convergence from eventual local budgets. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

private theorem fixedKernel_budget_bound {d : ℕ} {s : ℝ} {D U : Set (Space d)}
    {B L T : ℝ≥0∞} (hB : B < ⊤) (hL : L < ⊤) (hT : T < ⊤)
    (f : Space d → ℝ) (hf : MemLocalEnergy s D U f)
    (hfe : fractionalEnergy s D U f ≤ B)
    (hfl : eLpNorm f 2 ((volume : Measure (Space d)).restrict D) ≤ L)
    (hft : weightedTailNorm s f ≤ T) :
    let M : ℝ := B.toReal ^ (1 / 2 : ℝ) + L.toReal + T.toReal
    (fractionalEnergy s D U f).toReal ^ (1 / 2 : ℝ) ≤ M ∧
      ‖hf.2.1.toLp f‖ ≤ M ∧ (weightedTailNorm s f).toReal ≤ M := by
  let M : ℝ := B.toReal ^ (1 / 2 : ℝ) + L.toReal + T.toReal
  have hroot : 0 ≤ B.toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he : (fractionalEnergy s D U f).toReal ^ (1 / 2 : ℝ) ≤
      B.toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hB.ne hfe) (by norm_num)
  have hl : ‖hf.2.1.toLp f‖ ≤ L.toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hL.ne hfl
  have ht : (weightedTailNorm s f).toReal ≤ T.toReal :=
    ENNReal.toReal_mono hT.ne hft
  have hln : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  have htn : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  dsimp [M]
  exact ⟨by linarith only [he, hln, htn],
    by linarith only [hl, hroot, htn],
    by linarith only [ht, hroot, hln]⟩

/-- For one fixed static kernel, eventual local-energy, local-L² and weighted-tail
budgets together with strong weighted-tail convergence imply convergence of all
supported `Hˢ` energy pairings. The limit's local-energy membership and bounds
are produced from the actual sequence budgets. -/
theorem fixed_kernel_weighted_eventual_budget_energy_tendsto
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (htrans : ∀ x y a : Space d, K (x + a) (y + a) = K x y)
    (α : ℝ) (D U : Set (Space d))
    (hD : IsC1AlphaDomain α D) (hα : α ∈ Ioo 0 1)
    (hDbounded : Bornology.IsBounded D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (un : ℕ → Space d → ℝ) (u : Space d → ℝ)
    (hun : ∀ n, AEMeasurable (un n) (volume : Measure (Space d)))
    (hu : AEMeasurable u (volume : Measure (Space d)))
    (hconv : Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
      atTop (𝓝 0))
    (B L T : ℝ≥0∞) (hB : B < ⊤) (hL : L < ⊤) (hT : T < ⊤)
    (hbudget : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s D U (un n) ≤ B ∧
        eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
        weightedTailNorm s (un n) ≤ T) :
    MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
      ∀ (v : Space d → ℝ), MemHs s v →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0) →
        Tendsto
          (fun n => energyForm (fun _ : ℝ => K) 0 (un n) v)
          atTop (𝓝 (energyForm (fun _ : ℝ => K) 0 u v)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbudget
  let useq : ℕ → Space d → ℝ := fun n => if N ≤ n then un n else 0
  have huseq (n : ℕ) : AEMeasurable (useq n) (volume : Measure (Space d)) := by
    by_cases hn : N ≤ n
    · simpa only [useq, ite_eq_left hn] using hun n
    · simp only [useq, ite_eq_right hn]
      exact aemeasurable_const
  have henergy (n : ℕ) : fractionalEnergy s D U (useq n) ≤ B := by
    by_cases hn : N ≤ n
    · simpa only [useq, ite_eq_left hn] using (hN n hn).1
    · simp [useq, hn, fractionalEnergy]
  have hL2 (n : ℕ) :
      eLpNorm (useq n) 2 ((volume : Measure (Space d)).restrict D) ≤ L := by
    by_cases hn : N ≤ n
    · simpa only [useq, ite_eq_left hn] using (hN n hn).2.1
    · simp [useq, hn]
  have htail (n : ℕ) : weightedTailNorm s (useq n) ≤ T := by
    by_cases hn : N ≤ n
    · simpa only [useq, ite_eq_left hn] using (hN n hn).2.2
    · simp [useq, hn, weightedTailNorm]
  have hconvUseq :
      Tendsto (fun n => weightedTailNorm s (fun x => useq n x - u x))
        atTop (𝓝 0) := by
    apply hconv.congr'
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp only [useq, ite_eq_left hn]
  have hlimit := memLocalEnergy_of_weightedTailNorm_tendsto_of_uniform_budgets
    s D U useq u huseq hu hconvUseq B L T henergy hL2 htail hB hL hT
  let hlocal : ∀ n, MemLocalEnergy s D U (useq n) := fun n =>
    ⟨(huseq n).restrict (s := U),
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 ((hL2 n).trans_lt hL),
      (henergy n).trans_lt hB⟩
  have htailFinite (n : ℕ) : weightedTailNorm s (useq n) < ⊤ :=
    (htail n).trans_lt hT
  have hlimitTail : weightedTailNorm s u < ⊤ := hlimit.2.2.2.2
  let M : ℝ := B.toReal ^ (1 / 2 : ℝ) + L.toReal + T.toReal
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hbounds := fixedKernel_budget_bound (s := s) (D := D) (U := U) hB hL hT
  have hboundSeq (n : ℕ) :=
    hbounds (useq n) (hlocal n) (henergy n) (hL2 n) (htail n)
  have hboundLimit :=
    hbounds u hlimit.1 hlimit.2.1 hlimit.2.2.1 hlimit.2.2.2.1
  have hextSeq (n : ℕ) :
      AEMeasurable (useq n) ((volume : Measure (Space d)).restrict Uᶜ) :=
    (huseq n).restrict (s := Uᶜ)
  have hextLimit :
      AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) :=
    hu.restrict (s := Uᶜ)
  have hconvSmooth :
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        Tendsto
          (fun n => energyForm (fun _ : ℝ => K) 0 (useq n) φ)
          atTop (𝓝 (energyForm (fun _ : ℝ => K) 0 u φ)) := by
    intro φ hφ hcompact hsupport
    let weight : Space d → ℝ := fun x =>
      1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)
    let F : Space d → ℝ := fun x =>
      ∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K 0 h).toReal
    let Fseq : ℕ → Space d → ℝ := fun _ => F
    obtain ⟨C, hC, hdecay⟩ := smooth_compact_kernel_operator_decay
      hd hs0 hs1 (hlower.trans_le hlowerupper) φ hφ hcompact
    have hFmeas : Measurable F := by
      simpa only [F] using (hdecay lower hlower hlowerupper K hK).1
    have hFseqMeas (n : ℕ) : Measurable (Fseq n) := by
      simpa only [Fseq] using hFmeas
    have hweightNonneg : 0 ≤ᵐ[volume] weight :=
      Filter.Eventually.of_forall fun x => by
        dsimp [weight]
        positivity
    have huWeighted :
        Integrable (fun x => |u x| * weight x) (volume : Measure (Space d)) := by
      simpa only [weight, mul_one_div] using
        integrable_weightedTailIntegrand s u hu hlimitTail
    have hdiffFinite (n : ℕ) :
        weightedTailNorm s (fun x => useq n x - u x) < ⊤ :=
      weightedTailNorm_sub_lt_top s (useq n) u (huseq n) hu
        (htailFinite n) hlimitTail
    have hdiffWeighted (n : ℕ) :
        Integrable
          (fun x => |useq n x - u x| * weight x)
          (volume : Measure (Space d)) := by
      simpa only [weight, mul_one_div] using
        integrable_weightedTailIntegrand s (fun x => useq n x - u x)
          ((huseq n).sub hu) (hdiffFinite n)
    have hdiffTendsto :
        Tendsto
          (fun n => ∫ x, |useq n x - u x| * weight x
            ∂(volume : Measure (Space d))) atTop (𝓝 0) := by
      have h := weightedTailNorm_tendsto_zero_integral s
        (fun n x => useq n x - u x)
        (fun n => (huseq n).sub hu) hdiffFinite hconvUseq
      simpa only [weight, mul_one_div, Function.comp_def] using h
    have hFBounds (n : ℕ) :
        ∀ᵐ x ∂(volume : Measure (Space d)), |Fseq n x| ≤ C * weight x := by
      filter_upwards [] with x
      simpa only [Fseq, F, weight, mul_one_div] using
        ((hdecay lower hlower hlowerupper K hK).2 x).2
    have hFLimit :
        ∀ᵐ x ∂(volume : Measure (Space d)),
          Tendsto (fun n => Fseq n x) atTop (𝓝 (F x)) := by
      filter_upwards [] with x
      simpa only [Fseq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => F x) atTop (𝓝 (F x)))
    obtain ⟨_, _, hpairTendsto⟩ :=
      integrable_pairings_and_tendsto_of_weightedL1 hC hweightNonneg
        hu.aestronglyMeasurable
        (fun n => (huseq n).aestronglyMeasurable)
        hFmeas.aestronglyMeasurable
        (fun n => (hFseqMeas n).aestronglyMeasurable)
        huWeighted hdiffWeighted hdiffTendsto hFBounds hFLimit
    have henergySeq (n : ℕ) :
        2 * energyForm (fun _ : ℝ => K) 0 (useq n) φ =
          ∫ x, useq n x * F x ∂(volume : Measure (Space d)) := by
      have hidentity := local_energy_smooth_kernel_identity
        hd hs0 hs1 hlower hlowerupper D U hDbounded hD.1.measurableSet hU hDU
        δ hδ hsep K hK htrans (useq n) φ (hlocal n) (hextSeq n)
        (htailFinite n) hφ hcompact ((subset_tsupport φ).trans hsupport)
      simpa only [F] using hidentity.2
    have henergyLimit :
        2 * energyForm (fun _ : ℝ => K) 0 u φ =
          ∫ x, u x * F x ∂(volume : Measure (Space d)) := by
      have hidentity := local_energy_smooth_kernel_identity
        hd hs0 hs1 hlower hlowerupper D U hDbounded hD.1.measurableSet hU hDU
        δ hδ hsep K hK htrans u φ hlimit.1 hextLimit hlimitTail
        hφ hcompact ((subset_tsupport φ).trans hsupport)
      simpa only [F] using hidentity.2
    have hformSeq (n : ℕ) :
        energyForm (fun _ : ℝ => K) 0 (useq n) φ =
          (1 / 2 : ℝ) * ∫ x, useq n x * F x ∂(volume : Measure (Space d)) := by
      calc
        _ = (1 / 2 : ℝ) *
            (2 * energyForm (fun _ : ℝ => K) 0 (useq n) φ) := by ring
        _ = _ := congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) (henergySeq n)
    have hformLimit :
        energyForm (fun _ : ℝ => K) 0 u φ =
          (1 / 2 : ℝ) * ∫ x, u x * F x ∂(volume : Measure (Space d)) := by
      calc
        _ = (1 / 2 : ℝ) *
            (2 * energyForm (fun _ : ℝ => K) 0 u φ) := by ring
        _ = _ := congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) henergyLimit
    have hformTendsto :
        Tendsto
          (fun n => energyForm (fun _ : ℝ => K) 0 (useq n) φ)
          atTop (𝓝 (energyForm (fun _ : ℝ => K) 0 u φ)) := by
      rw [show (fun n => energyForm (fun _ : ℝ => K) 0 (useq n) φ) =
          (fun n => (1 / 2 : ℝ) * ∫ x, useq n x * F x
            ∂(volume : Measure (Space d))) from funext hformSeq,
        hformLimit]
      exact hpairTendsto.const_mul (1 / 2 : ℝ)
    apply hformTendsto.congr'
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp only [useq, ite_eq_left hn]
  have htests := localEnergy_tendsto_of_smooth_tests
    hd hs0 hs1 hD hα hDbounded hlower hlowerupper U hU hDU δ hδ hsep M hM
    (fun _ : ℕ => fun _ : ℝ => K) (fun _ : ℝ => K)
    (fun _ => hK) hK (fun _ => 0) 0 useq u hlocal hlimit.1 hextSeq
    hextLimit (fun n => htailFinite n) hlimitTail
    (fun n => (hboundSeq n).1) hboundLimit.1
    (fun n => (hboundSeq n).2.1) hboundLimit.2.1
    (fun n => (hboundSeq n).2.2) hboundLimit.2.2 hconvSmooth
  refine ⟨hlimit.1, hlimitTail, ?_⟩
  intro v hv hsupport
  apply (htests v hv hsupport).congr'
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  simp only [useq, ite_eq_left hn]

end MathLeanDirichletHeatKernelBounds.Internal
