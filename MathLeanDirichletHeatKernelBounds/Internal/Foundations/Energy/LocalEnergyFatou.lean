/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Fatou bounds and the resulting local-energy consumer. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

/-- Lower semicontinuity of the literal local fractional interaction energy under
global almost-everywhere pointwise convergence. -/
theorem fractionalEnergy_liminf_le_of_ae_restrict
    (s : ℝ) (D U : Set (Space d))
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    fractionalEnergy s D U v ≤
      liminf (fun n => fractionalEnergy s D U (u n)) atTop := by
  let F : ℕ → Space d × Space d → ℝ≥0∞ :=
    fun n z => fractionalEnergyIntegrand s (u n) z
  have hFmeas (n : ℕ) :
      AEMeasurable (F n) (volume : Measure (Space d × Space d)) := by
    exact aemeasurable_fractionalEnergyIntegrand s (hu n)
  have hconvTrue :
      (fun x : Space d => Tendsto (fun n => u n x) atTop (𝓝 (v x))) =ᵐ[
        (volume : Measure (Space d))] (fun _ => True) := by
    filter_upwards [hconv] with x hx
    exact propext ⟨fun _ => trivial, fun _ => hx⟩
  have hpoint : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      Tendsto (fun n => F n z) atTop (𝓝 (fractionalEnergyIntegrand s v z)) := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hconvTrue hconvTrue] with z hz
    have hx : Tendsto (fun n => u n z.1) atTop (𝓝 (v z.1)) :=
      hz.1.symm ▸ trivial
    have hy : Tendsto (fun n => u n z.2) atTop (𝓝 (v z.2)) :=
      hz.2.symm ▸ trivial
    dsimp only [F]
    exact ENNReal.tendsto_ofReal
      (((hx.sub hy).pow 2).div_const
        (‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)))
  have hFmeasRestr : ∀ n,
      AEMeasurable (F n)
        ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U)) :=
    fun n => (hFmeas n).restrict
  have hpointRestr := ae_restrict_of_ae (s := energyInteraction D U) hpoint
  have hlim :
      (fun z : Space d × Space d => liminf (fun n => F n z) atTop) =ᵐ[
        (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)]
        (fun z => fractionalEnergyIntegrand s v z) := by
    filter_upwards [hpointRestr] with z hz
    exact hz.liminf_eq
  have hfatou := lintegral_liminf_le' (u := atTop)
    (μ := (volume : Measure (Space d × Space d)).restrict (energyInteraction D U))
    hFmeasRestr
  rw [lintegral_congr_ae hlim] at hfatou
  simpa only [fractionalEnergy, energyInteraction, fractionalEnergyIntegrand, F]
    using hfatou

/-- Fatou lower semicontinuity for the actual weighted tail integrand. -/
theorem weightedTailNorm_liminf_le_of_ae
    (s : ℝ) (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    weightedTailNorm s v ≤ liminf (fun n => weightedTailNorm s (u n)) atTop := by
  let G : ℕ → Space d → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (|u n x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
  have hGmeas (n : ℕ) : AEMeasurable (G n) (volume : Measure (Space d)) := by
    let w : Space d → ℝ := (hu n).mk (u n)
    have hden : Measurable (fun x : Space d =>
        (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
      fun_prop
    have hmeas : Measurable (fun x : Space d =>
        ENNReal.ofReal (|w x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) := by
      have hnum : Measurable (fun x : Space d => |w x|) := by
        simpa only [Real.norm_eq_abs] using (hu n).measurable_mk.norm
      exact ENNReal.measurable_ofReal.comp (hnum.div hden)
    have heq : G n =ᵐ[(volume : Measure (Space d))] (fun x : Space d =>
        ENNReal.ofReal (|w x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) := by
      filter_upwards [(hu n).ae_eq_mk] with x hx
      simp only [G, w, hx]
    exact hmeas.aemeasurable.congr heq.symm
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => G n x) atTop
        (𝓝 (ENNReal.ofReal (|v x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)))) := by
    filter_upwards [hconv] with x hx
    have habs : Tendsto (fun n => |u n x|) atTop (𝓝 (|v x|)) := by
      have hcont : Continuous (fun r : ℝ => |r|) := by fun_prop
      exact hcont.continuousAt.tendsto.comp hx
    dsimp only [G]
    exact ENNReal.tendsto_ofReal
      (habs.div_const ((1 + ‖x‖) ^ ((d : ℝ) + 2 * s)))
  have hlim :
      (fun x : Space d => liminf (fun n => G n x) atTop) =ᵐ[
        (volume : Measure (Space d))]
        (fun x => ENNReal.ofReal (|v x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) := by
    filter_upwards [hpoint] with x hx
    exact hx.liminf_eq
  have hfatou := lintegral_liminf_le' (u := atTop)
    (μ := (volume : Measure (Space d))) hGmeas
  rw [lintegral_congr_ae hlim] at hfatou
  simpa only [weightedTailNorm, G] using hfatou

/-- Uniform finite local budgets pass to an almost-everywhere pointwise limit.
The L² budget is only on `D`; no global L² hypothesis is used. -/
theorem memLocalEnergy_of_ae_tendsto_of_uniform_budgets
    (s : ℝ) (D U : Set (Space d))
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (B L T : ℝ≥0∞)
    (henergy : ∀ n, fractionalEnergy s D U (u n) ≤ B)
    (hL2 : ∀ n,
      eLpNorm (u n) 2 ((volume : Measure (Space d)).restrict D) ≤ L)
    (htail : ∀ n, weightedTailNorm s (u n) ≤ T)
    (hB : B < ⊤) (hL : L < ⊤) (hT : T < ⊤) :
    MemLocalEnergy s D U v ∧
      fractionalEnergy s D U v ≤ B ∧
      eLpNorm v 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
      weightedTailNorm s v ≤ T ∧ weightedTailNorm s v < ⊤ := by
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  have hL2Limit : eLpNorm v 2 μD ≤ L := by
    exact Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
      (Filter.Eventually.of_forall hL2)
      (fun n => ((hu n).restrict (s := D)).aestronglyMeasurable)
      ((hv.restrict (s := D)).aestronglyMeasurable)
      (ae_restrict_of_ae (s := D) hconv)
  have hvL2 : MemLp v 2 μD := by
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hL2Limit.trans_lt hL)
  have henergyLimit : fractionalEnergy s D U v ≤ B := by
    calc
      fractionalEnergy s D U v ≤
          liminf (fun n => fractionalEnergy s D U (u n)) atTop :=
        fractionalEnergy_liminf_le_of_ae_restrict s D U u v hu hconv
      _ ≤ B := by
        refine liminf_le_of_le (by isBoundedDefault) ?_
        intro b hb
        obtain ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall henergy)).exists
        exact hn.1.trans hn.2
  have htailLimit : weightedTailNorm s v ≤ T := by
    calc
      weightedTailNorm s v ≤
          liminf (fun n => weightedTailNorm s (u n)) atTop :=
        weightedTailNorm_liminf_le_of_ae s u v hu hconv
      _ ≤ T := by
        refine liminf_le_of_le (by isBoundedDefault) ?_
        intro b hb
        obtain ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall htail)).exists
        exact hn.1.trans hn.2
  have henergyFinite : fractionalEnergy s D U v < ⊤ :=
    lt_of_le_of_lt henergyLimit hB
  have htailFinite : weightedTailNorm s v < ⊤ :=
    lt_of_le_of_lt htailLimit hT
  refine ⟨⟨hv.restrict (s := U), hvL2, henergyFinite⟩, henergyLimit, ?_, htailLimit,
    htailFinite⟩
  simpa only [μD] using hL2Limit

end MathLeanDirichletHeatKernelBounds.Internal
