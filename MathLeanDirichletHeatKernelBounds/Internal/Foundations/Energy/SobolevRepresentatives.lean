/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SuperlevelSequence
/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.FractionalSobolev

open MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory
open scoped ENNReal

/-- The sequence inequality and the pointwise interaction estimate apply to
the same bounded finite-support function. -/
theorem bounded_superlevel_interaction {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvL2 : MemLp v 2 volume)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    (∃ u : ℤ, (∀ k, u ≤ k → a k = 0) ∧
      (∑' k : ℤ, (4 : ℝ) ^ k * (a k) ^ (1 - 2 * s / (d : ℝ))) ≤
        8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) *
          ∑' k : ℤ, if 0 < a k then
            (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) ∧
    ∀ (x y : Space d) (k : ℤ),
      (2 : ℝ) ^ (k + 1) < |v x| → |v y| ≤ (2 : ℝ) ^ k →
      ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        fractionalEnergyIntegrand s v (x, y) := by
  dsimp
  obtain ⟨u, hu, hsequence, _, _⟩ :=
    SobolevSequence.dyadic_superlevel_sequence hs hd v hvL2 E hEfin
      hsupport B hB
  exact ⟨⟨u, hu, hsequence⟩,
    fun x y k hx hy => dyadic_interaction_integrand_le s v x y k hx hy⟩


/-- On an arbitrary bounded measurable zero-exterior domain, every finite
collection of active dyadic interactions is controlled by the same global
Gagliardo integrand, with a domain-independent constant. -/
theorem zero_exterior_dyadic_sum {d : ℕ} {s : ℝ}
    (_hs : 0 < s ∧ s < 1) (_hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (_hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0)
    (x y : Space d) (_hx : x ∈ D) (hy : y ∉ D) (l u : ℤ) :
    (∑ k ∈ Finset.Icc l u,
      if (2 : ℝ) ^ (k + 1) < |v x| then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergyIntegrand s v (x, y) ∧
    (∫⁻ z : Space d × Space d,
      ∑ k ∈ Finset.Icc l u,
        if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
          ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v ∧
    (∑' k : ℤ, ∫⁻ z : Space d × Space d,
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  refine ⟨?_, ?_, ?_⟩
  · have h := dyadic_active_integrand_finite_sum_le s v x y l u
    simpa [hzero y hy, zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using h
  · exact dyadic_active_integrand_finite_lintegral_le s v l u
  · exact dyadic_interaction_series_le_of_memHs s v hv

/-- The measurable representative of a zero-exterior Hˢ test has the genuine
dyadic layer lower bound on any bounded measurable domain. -/
theorem zero_exterior_dyadic_layer {d : ℕ} {s : ℝ}
    (_hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0) (k : ℤ) :
    let w := hv.1.aemeasurable.mk v
    (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0) ∧
    (0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |w y|} →
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |w x|} *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |w y|}) ^
            (-2 * s / (d : ℝ))) ≤
        ∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |w x|},
          ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |w y|}ᶜ,
            fractionalEnergyIntegrand s w (x, y)) ∧
    (0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |w y|} →
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |w x|} *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |w y|}) ^
            (-2 * s / (d : ℝ))) ≤
        ∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |w x|},
          ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |w y|}ᶜ,
            ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s))) ∧
    (0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |w y|} →
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |w x|} *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |w y|}) ^
            (-2 * s / (d : ℝ))) ≤
        ∫⁻ z : Space d × Space d,
          if (2 : ℝ) ^ (k + 1) < |w z.1| ∧ |w z.2| ≤ (2 : ℝ) ^ k then
            ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) := by
  dsimp
  let w := hv.1.aemeasurable.mk v
  have hwmeas : Measurable w := hv.1.aemeasurable.measurable_mk
  have hwL2 : MemLp w 2 volume :=
    (memLp_congr_ae hv.1.aemeasurable.ae_eq_mk).mp hv.1
  have hdpos : 0 < d := by
    have hdreal : (0 : ℝ) < (d : ℝ) := by linarith [_hs.1]
    exact_mod_cast hdreal
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hv.1.aemeasurable.ae_eq_mk,
      ae_restrict_mem hDmeas.compl] with y hy hyD
    exact hy.symm.trans (hzero y hyD)
  · intro hpos
    exact dyadic_superlevel_layer_energy_lower_bound hdpos _hs.1 w hwmeas hwL2 k hpos
  · intro hpos
    exact dyadic_superlevel_layer_kernel_lower_bound hdpos _hs.1 w hwmeas hwL2 k hpos
  · intro hpos
    exact dyadic_weighted_layer_le_active_integral hdpos _hs.1 w hwmeas hwL2 k hpos

/-- For an actual zero-exterior Hˢ test, all weighted dyadic layers are
controlled by its original global energy, independent of the domain. -/
theorem zero_exterior_weighted_series {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0) :
    let w := hv.1.aemeasurable.mk v
    (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0) ∧
    (∑' k : ℤ,
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |w x|} *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |w y|}) ^
            (-2 * s / (d : ℝ)))) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  dsimp
  let w := hv.1.aemeasurable.mk v
  have hwmeas : Measurable w := hv.1.aemeasurable.measurable_mk
  have hwL2 : MemLp w 2 volume :=
    (memLp_congr_ae hv.1.aemeasurable.ae_eq_mk).mp hv.1
  have hdpos : 0 < d := by
    have hdreal : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
    exact_mod_cast hdreal
  constructor
  · filter_upwards [ae_restrict_of_ae hv.1.aemeasurable.ae_eq_mk,
      ae_restrict_mem hDmeas.compl] with y hy hyD
    exact hy.symm.trans (hzero y hyD)
  · calc
      _ ≤ 2 * fractionalEnergy s Set.univ Set.univ w :=
        dyadic_weighted_series_le_energy hdpos hs.1 w hwmeas hwL2
      _ = _ := by
        rw [← fractionalEnergy_congr_ae s Set.univ Set.univ
          hv.1.aemeasurable.ae_eq_mk]

/-- The real series needed by the sharp sequence inequality is bounded for
the measurable representative of a zero-exterior Hˢ test on any bounded
measurable domain, with a constant fixed by dimension and order alone. -/
theorem zero_exterior_real_interaction {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0) :
    let w := hv.1.aemeasurable.mk v
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |w x|}
    (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0) ∧
      (∑' k : ℤ, if 0 < a k then
        (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) ≤
        (2 * fractionalEnergy s Set.univ Set.univ v).toReal /
          complementInteractionConstant d s := by
  dsimp
  let w := hv.1.aemeasurable.mk v
  have hwmeas : Measurable w := hv.1.aemeasurable.measurable_mk
  have hwHs : MemHs s w := by
    refine ⟨(memLp_congr_ae hv.1.aemeasurable.ae_eq_mk).mp hv.1, ?_⟩
    simpa only [fractionalEnergy_congr_ae s Set.univ Set.univ
      hv.1.aemeasurable.ae_eq_mk] using hv.2
  have hdpos : 0 < d := by
    have hdreal : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
    exact_mod_cast hdreal
  constructor
  · filter_upwards [ae_restrict_of_ae hv.1.aemeasurable.ae_eq_mk,
      ae_restrict_mem hDmeas.compl] with y hy hyD
    exact hy.symm.trans (hzero y hyD)
  · have h := dyadic_real_interaction_series_le_energy hdpos hs.1 w hwmeas hwHs
    simpa only [w, fractionalEnergy_congr_ae s Set.univ Set.univ
      hv.1.aemeasurable.ae_eq_mk] using h

/-- Combining the discrete sharp-exponent estimate with the global energy
bound controls the full weighted level series for bounded supported data. -/
theorem bounded_sharp_level_series {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvmeas : Measurable v) (hv : MemHs s v)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    (∑' k : ℤ, (4 : ℝ) ^ k * (a k) ^ (1 - 2 * s / (d : ℝ))) ≤
      (8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ)))) *
        ((2 * fractionalEnergy s Set.univ Set.univ v).toReal /
          complementInteractionConstant d s) := by
  dsimp
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  obtain ⟨⟨_, _, hseq⟩, _⟩ :=
    bounded_superlevel_interaction hs.1 hd v hv.1 E hEfin hsupport B hB
  have hinteraction := dyadic_real_interaction_series_le_energy (by
    have hdreal : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
    exact_mod_cast hdreal) hs.1 v hvmeas hv
  have hfactor : 0 ≤
      (8 : ℝ) * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) := by positivity
  exact hseq.trans (mul_le_mul_of_nonneg_left hinteraction hfactor)

/-- Under the actual zero-exterior hypotheses, a measurable representative
admits bounded finite-superlevel-support approximants with the original
Gagliardo energy bound and the low-level L² estimate. -/
theorem zero_exterior_threshold_clip {d : ℕ} {s : ℝ}
    (_hs : 0 < s ∧ s < 1) (_hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0)
    (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) :
    let w := hv.1.aemeasurable.mk v
    let u := sobolevThresholdClip ε B w
    (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0) ∧
      (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), u y = 0) ∧
      MemHs s u ∧
      fractionalEnergy s Set.univ Set.univ u ≤
        fractionalEnergy s Set.univ Set.univ v ∧
      (volume : Measure (Space d)) {x | ε < |w x|} < ∞ ∧
      (∀ x, u x ≠ 0 → ε < |w x|) ∧
      (∀ x, |u x| ≤ B) ∧
      (∀ x, |w x| ≤ B → |u x - (|w x|)| ≤ ε) ∧
      ∀ k : ℤ,
        ENNReal.ofReal ((4 : ℝ) ^ k) *
            (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |u x|} ≤
          (eLpNorm u 2 volume) ^ (2 : ℝ) := by
  dsimp
  let w := hv.1.aemeasurable.mk v
  let u := sobolevThresholdClip ε B w
  have hwHs : MemHs s w := by
    refine ⟨(memLp_congr_ae hv.1.aemeasurable.ae_eq_mk).mp hv.1, ?_⟩
    simpa only [fractionalEnergy_congr_ae s Set.univ Set.univ
      hv.1.aemeasurable.ae_eq_mk] using hv.2
  have hwzero : ∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0 := by
    filter_upwards [ae_restrict_of_ae hv.1.aemeasurable.ae_eq_mk,
      ae_restrict_mem hDmeas.compl] with y hy hyD
    exact hy.symm.trans (hzero y hyD)
  refine ⟨hwzero, ?_, sobolevThresholdClip_memHs s w hwHs hε.le hB, ?_,
    measure_abs_superlevel_lt_top hwHs.1 hε, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hwzero] with y hy
    change max (min (max (|w y| - ε) 0) B) 0 = 0
    rw [hy]
    simp [hε.le, hB]
  · calc
      fractionalEnergy s Set.univ Set.univ u ≤
          fractionalEnergy s Set.univ Set.univ w :=
        sobolevThresholdClip_energy_le s w ε B
      _ = fractionalEnergy s Set.univ Set.univ v :=
        fractionalEnergy_congr_ae s Set.univ Set.univ
          hv.1.aemeasurable.ae_eq_mk.symm
  · intro x hx
    exact sobolevThresholdClip_support w hε.le hB hx
  · intro x
    exact sobolevThresholdClip_bound w hB x
  · intro x hx
    exact sobolevThresholdClip_pointwise_error w hε.le hx
  · intro k
    exact dyadic_superlevel_l2_control u
      (sobolevThresholdClip_memHs s w hwHs hε.le hB).1 k

/-- The critical spatial moment of a zero-exterior test is bounded by its dyadic superlevel
series. -/
theorem zero_exterior_critical_layer {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0) :
    let w := hv.1.aemeasurable.mk v
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), w y = 0) ∧
      (∫⁻ x : Space d, ENNReal.ofReal (|w x| ^ p)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) *
          (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
            (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |w x|}) := by
  dsimp
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
  have hden : (0 : ℝ) < (d : ℝ) - 2 * s := by linarith
  have hp : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2 * s) := by positivity
  constructor
  · filter_upwards [ae_restrict_of_ae hv.1.aemeasurable.ae_eq_mk,
      ae_restrict_mem hDmeas.compl] with y hy hyD
    exact hy.symm.trans (hzero y hyD)
  · exact dyadic_abs_power_lintegral_le_series _
      hv.1.aemeasurable.measurable_mk _ hp

/-- Concavity bounds the critical spatial moment by a weighted series of dyadic superlevel
measures. -/
theorem zero_exterior_critical_moment {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (_hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (_hzero : ∀ y ∉ D, v y = 0) :
    let w := hv.1.aemeasurable.mk v
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    let q := ((d : ℝ) - 2 * s) / (d : ℝ)
    (∫⁻ x : Space d, ENNReal.ofReal (|w x| ^ p)) ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) ^ q *
        (∑' k : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |w x|}) ^ q) := by
  dsimp
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
  have hden : (0 : ℝ) < (d : ℝ) - 2 * s := by linarith
  have hp : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2 * s) := by positivity
  have hq : 0 < ((d : ℝ) - 2 * s) / (d : ℝ) := by positivity
  have hq1 : ((d : ℝ) - 2 * s) / (d : ℝ) ≤ 1 :=
    (div_le_one hdim).mpr (by linarith [hs.1])
  exact dyadic_abs_power_moment_le_weighted _
    hv.1.aemeasurable.measurable_mk _ _ hp hq hq1

/-- A zero-exterior Hˢ test on any bounded measurable domain has the exact
critical exponent used in `Lem:EstimateOnHsw`, with a domain-free constant. -/
theorem zero_exterior_sharp_sobolev {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (_hDbounded : Bornology.IsBounded D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : ∀ y ∉ D, v y = 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), v y = 0) ∧
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume) ^ 2 ≤
        ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume).toReal ^ 2 ≤
        C * (fractionalEnergy s Set.univ Set.univ v).toReal := by
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev s hs hd
  obtain ⟨hLp, hBound⟩ := hSob v hv
  have hzeroae : ∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), v y = 0 := by
    filter_upwards [ae_restrict_mem hDmeas.compl] with y hyD
    exact hzero y hyD
  have hright : ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne
  have hreal := ENNReal.toReal_mono hright hBound
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] at hreal
  exact ⟨C, hC, hzeroae, hLp, hBound, hreal⟩

/-- The spatial estimate used in `Lem:EstimateOnHsw`, with the constant
chosen before the arbitrary bounded measurable domain and its test function.
The a.e. exterior condition identifies the interaction energy with the same
global Gagliardo energy appearing in the sharp embedding. -/
theorem zero_exterior_uniform_sharp_sobolev {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space d)), MeasurableSet D →
      Bornology.IsBounded D → ∀ (v : Space d → ℝ), MemHs s v →
      (∀ᵐ y ∂((volume : Measure (Space d)).restrict Dᶜ), v y = 0) →
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        (volume.restrict D) ∧
      fractionalEnergy s D Set.univ v < ∞ ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        (volume.restrict D)) ^ 2 ≤
          ENNReal.ofReal C * fractionalEnergy s D Set.univ v ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        (volume.restrict D)).toReal ^ 2 ≤
          C * (fractionalEnergy s D Set.univ v).toReal := by
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev s hs hd
  refine ⟨C, hC, ?_⟩
  intro D hD _hDbounded v hv hzero
  obtain ⟨hLp, hBound⟩ := hSob v hv
  have henergy := fractionalEnergy_zeroExterior_ae_eq_global s D hD v hzero
  have hfinite : fractionalEnergy s D Set.univ v < ∞ := by
    rw [henergy]
    exact hv.2
  have hrestricted :
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        (volume.restrict D)) ^ 2 ≤
          ENNReal.ofReal C * fractionalEnergy s D Set.univ v := by
    rw [henergy]
    calc
      _ ≤ (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
          volume) ^ 2 := pow_le_pow_left' (eLpNorm_mono_measure v Measure.restrict_le_self) 2
      _ ≤ _ := hBound
  have hright : ENNReal.ofReal C * fractionalEnergy s D Set.univ v ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  have hreal := ENNReal.toReal_mono hright hrestricted
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] at hreal
  exact ⟨hLp.restrict D, hfinite, hrestricted, hreal⟩

end MathLeanDirichletHeatKernelBounds.Internal.FractionalSobolev
