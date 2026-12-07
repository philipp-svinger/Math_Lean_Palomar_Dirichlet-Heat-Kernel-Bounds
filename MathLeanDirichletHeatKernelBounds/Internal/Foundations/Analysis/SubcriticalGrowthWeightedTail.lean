/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailTightnessConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A global subcritical polynomial growth bound gives finite weighted tails and a uniform
exterior-tail radius. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem subcritical_exponent_lt_neg_dimension {d : ℕ}
    {s β : ℝ} (hβ : β < 2 * s) :
    β - ((d : ℝ) + 2 * s) < -(d : ℝ) := by
  linarith

/-- The radial weight left after dividing a subcritical polynomial profile by
the literal weighted-tail denominator is integrable in every positive
dimension. -/
theorem integrable_subcritical_weighted_profile {d : ℕ} (hd : 0 < d)
    {s β : ℝ} (_hs : 0 < s) (hβ : β < 2 * s) :
    Integrable
      (fun x : Space d => (1 + ‖x‖) ^ (β - ((d : ℝ) + 2 * s))) volume := by
  let a : ℝ := β - ((d : ℝ) + 2 * s)
  let H : Space d → ℝ := fun x => (1 + ‖x‖) ^ a
  let B : Set (Space d) := ball (0 : Space d) 1
  have ha : a < -(d : ℝ) := by
    dsimp [a]
    exact subcritical_exponent_lt_neg_dimension hβ
  have ha0 : a ≤ 0 := by
    have hdreal : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    dsimp [a]
    linarith
  have hHmeas : Measurable H := by
    dsimp [H]
    fun_prop
  have hHrestrict : AEStronglyMeasurable H
      ((volume : Measure (Space d)).restrict B) :=
    hHmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hnearConst : Integrable (fun _ : Space d => (1 : ℝ))
      ((volume : Measure (Space d)).restrict B) :=
    integrableOn_const measure_ball_lt_top.ne
  have hnearBound : ∀ᵐ x ∂((volume : Measure (Space d)).restrict B),
      ‖H x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg x)) ha0
  have hnear : Integrable H ((volume : Measure (Space d)).restrict B) :=
    hnearConst.mono' hHrestrict hnearBound
  have hfarRadial : Integrable (fun x : Space d => ‖x‖ ^ a)
      ((volume : Measure (Space d)).restrict Bᶜ) :=
    by simpa only [B, sub_zero, IntegrableOn] using
      integrableOn_norm_rpow_compl_ball hd ha (0 : Space d) (R := 1) (by positivity)
  have hHfarRestrict : AEStronglyMeasurable H
      ((volume : Measure (Space d)).restrict Bᶜ) :=
    hHmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hfarBound : ∀ᵐ x ∂((volume : Measure (Space d)).restrict Bᶜ),
      ‖H x‖ ≤ ‖‖x‖ ^ a‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hxnot : x ∉ ball (0 : Space d) 1 := hx
    have hnorm : 1 ≤ ‖x‖ := by
      have hnotlt : ¬ ‖x‖ < 1 := by
        simpa only [mem_ball_zero_iff] using hxnot
      exact le_of_not_gt hnotlt
    have hnormpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hnorm
    have hbase : ‖x‖ ≤ 1 + ‖x‖ := by linarith
    have hpow : (1 + ‖x‖) ^ a ≤ ‖x‖ ^ a :=
      Real.rpow_le_rpow_of_nonpos hnormpos hbase ha0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpow
  have hfar : Integrable H ((volume : Measure (Space d)).restrict Bᶜ) :=
    hfarRadial.mono hHfarRestrict hfarBound
  have hwhole : IntegrableOn H (B ∪ Bᶜ) (volume : Measure (Space d)) :=
    IntegrableOn.union hnear hfar
  rw [Set.union_compl_self] at hwhole
  simpa only [IntegrableOn, Measure.restrict_univ] using hwhole

private theorem weightedTailNorm_subcritical_profile_lt_top {d : ℕ}
    (hd : 0 < d) {s β : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) :
    weightedTailNorm s (fun x : Space d => (1 + ‖x‖) ^ β) < ∞ := by
  let q : ℝ := (d : ℝ) + 2 * s
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  let H : Space d → ℝ := fun x => (1 + ‖x‖) ^ (β - q)
  have hH : Integrable H (volume : Measure (Space d)) := by
    simpa only [H, q] using integrable_subcritical_weighted_profile hd hs hβ
  have hHmeas : AEStronglyMeasurable H (volume : Measure (Space d)) :=
    hH.aestronglyMeasurable
  have hHnonneg : 0 ≤ᵐ[volume] H :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (by positivity) _
  have hfinite : (∫⁻ x, ENNReal.ofReal (H x)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hHmeas hHnonneg).2 hH
  have hprofileEq :
      weightedTailNorm s φ = ∫⁻ x, ENNReal.ofReal (H x) := by
    unfold weightedTailNorm
    apply lintegral_congr_ae
    filter_upwards [] with x
    have hbase : 0 < 1 + ‖x‖ := by positivity
    have hφnonneg : 0 ≤ (1 + ‖x‖) ^ β :=
      le_trans zero_le_one (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hβ₀)
    rw [abs_of_nonneg hφnonneg, ← Real.rpow_sub hbase β q]
  rw [hprofileEq]
  exact (lt_top_iff_ne_top).2 hfinite

/-- An AE global subcritical polynomial bound gives finiteness of the existing
`weightedTailNorm`. -/
theorem weightedTailNorm_lt_top_of_ae_subcritical_growth {d : ℕ}
    (hd : 0 < d) (s β C : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hC : 0 ≤ C) {u : Space d → ℝ}
    (hu : AEMeasurable u (volume : Measure (Space d)))
    (hgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |u x| ≤ C * (1 + ‖x‖) ^ β) :
    weightedTailNorm s u < ∞ := by
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  have hmkGrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |hu.mk u x| ≤ C * (1 + ‖x‖) ^ β := by
    filter_upwards [hgrowth, hu.ae_eq_mk] with x hx hxeq
    rw [← hxeq]
    exact hx
  have hφfinite := weightedTailNorm_subcritical_profile_lt_top hd hs hβ₀ hβ
  have hcompare : weightedTailNorm s (hu.mk u) ≤
      ENNReal.ofReal C * weightedTailNorm s φ := by
    unfold weightedTailNorm
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal C *
          ENNReal.ofReal (|φ x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [hmkGrowth] with x hx
        have hφnonneg : 0 ≤ φ x := by
          dsimp [φ]
          exact le_trans zero_le_one
            (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hβ₀)
        have hdenpos : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_pos_of_pos (by positivity) _
        have hreal : |hu.mk u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
            C * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
          calc
            _ ≤ (C * φ x) / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
              div_le_div_of_nonneg_right hx hdenpos.le
            _ = _ := by rw [mul_div_assoc]
        calc
          _ ≤ ENNReal.ofReal
              (C * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal C *
              ENNReal.ofReal (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :=
            ENNReal.ofReal_mul hC
          _ = ENNReal.ofReal C *
              ENNReal.ofReal (|φ x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
            rw [abs_of_nonneg hφnonneg]
      _ = ENNReal.ofReal C * weightedTailNorm s φ := by
        rw [weightedTailNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmkFinite : weightedTailNorm s (hu.mk u) < ∞ := hcompare.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφfinite)
  rw [weightedTailNorm_congr_ae s hu.ae_eq_mk]
  exact hmkFinite

private theorem weightedTailNorm_indicator_le_of_ae_subcritical_growth
    {d : ℕ} (s β C : ℝ) (hβ₀ : 0 ≤ β) (hC : 0 ≤ C)
    (R : ℝ) {u : Space d → ℝ}
    (hgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |u x| ≤ C * (1 + ‖x‖) ^ β) :
    weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator u) ≤
      ENNReal.ofReal C * weightedTailNorm s
        ((ball (0 : Space d) R)ᶜ.indicator (fun x : Space d => (1 + ‖x‖) ^ β)) := by
  let A : Set (Space d) := (ball (0 : Space d) R)ᶜ
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)),
      ENNReal.ofReal (|(A.indicator u) x| /
        (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (|(A.indicator φ) x| /
          (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
    filter_upwards [hgrowth] with x hx
    by_cases hxA : x ∈ A
    · have hφnonneg : 0 ≤ φ x := by
        dsimp [φ]
        exact le_trans zero_le_one (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hβ₀)
      have hdenpos : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hreal : |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
          C * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
        calc
          _ ≤ (C * φ x) / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
            div_le_div_of_nonneg_right hx hdenpos.le
          _ = _ := by rw [mul_div_assoc]
      have hinside : (A.indicator u) x = u x := Set.indicator_of_mem hxA u
      have hinsideφ : (A.indicator φ) x = φ x := Set.indicator_of_mem hxA φ
      rw [hinside, hinsideφ, abs_of_nonneg hφnonneg]
      calc
        _ ≤ ENNReal.ofReal
            (C * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal C *
            ENNReal.ofReal (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :=
          ENNReal.ofReal_mul hC
    · have houtside : (A.indicator u) x = 0 := Set.indicator_of_notMem hxA u
      have houtsideφ : (A.indicator φ) x = 0 := Set.indicator_of_notMem hxA φ
      rw [houtside, houtsideφ]
      simp
  unfold weightedTailNorm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C *
        ENNReal.ofReal (|(A.indicator φ) x| /
          (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal C * weightedTailNorm s (A.indicator φ) := by
      rw [weightedTailNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem tendsto_subcritical_profile_exterior_tails {d : ℕ}
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) :
    Tendsto
      (fun n : ℕ => weightedTailNorm s
        ((ball (0 : Space d) (n : ℝ))ᶜ.indicator
          (fun x : Space d => (1 + ‖x‖) ^ β))) atTop (𝓝 0) := by
  classical
  let q : ℝ := (d : ℝ) + 2 * s
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  let F : ℕ → Space d → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (|((ball (0 : Space d) (n : ℝ))ᶜ.indicator φ) x| /
      (1 + ‖x‖) ^ q)
  let G : Space d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|φ x| / (1 + ‖x‖) ^ q)
  have hprofileFinite := weightedTailNorm_subcritical_profile_lt_top hd hs hβ₀ hβ
  have hGfinite : (∫⁻ x, G x) < ∞ := by
    simpa only [G, weightedTailNorm] using hprofileFinite
  have hφmeas : Measurable φ := by
    dsimp [φ]
    fun_prop
  have hdenmeas : Measurable (fun x : Space d => (1 + ‖x‖) ^ q) := by
    fun_prop
  have hFmeas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    have hB : MeasurableSet ((ball (0 : Space d) (n : ℝ))ᶜ) :=
      measurableSet_ball.compl
    have hφtail : Measurable ((ball (0 : Space d) (n : ℝ))ᶜ.indicator φ) :=
      hφmeas.indicator hB
    dsimp [F]
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hφtail).div hdenmeas)
  have hFbound : ∀ n : ℕ, F n ≤ᵐ[volume] G := by
    intro n
    filter_upwards [] with x
    by_cases hx : x ∈ (ball (0 : Space d) (n : ℝ))ᶜ
    · have hφnonneg : 0 ≤ φ x := by
        dsimp [φ]
        exact Real.rpow_nonneg (by positivity) _
      simp [F, G, Set.indicator_of_mem hx, abs_of_nonneg hφnonneg]
    · simp [F, G, Set.indicator_of_notMem hx]
  have hFzero : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n : ℕ => F n x) atTop (𝓝 (0 : ℝ≥0∞)) := by
    filter_upwards [] with x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hball : ∀ᶠ n : ℕ in atTop, x ∈ ball (0 : Space d) (n : ℝ) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      have hnreal : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hxnorm : ‖x‖ < (n : ℝ) := lt_of_lt_of_le hN hnreal
      simpa only [mem_ball_zero_iff] using hxnorm
    have hzero : (fun n : ℕ => F n x) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [hball] with n hn
      have hxnot : x ∉ (ball (0 : Space d) (n : ℝ))ᶜ := by
        exact fun h => h hn
      simp [F, Set.indicator_of_notMem hxnot]
    exact tendsto_const_nhds.congr' hzero.symm
  have hDCT := tendsto_lintegral_of_dominated_convergence G hFmeas hFbound
    (ne_of_lt hGfinite) hFzero
  simpa [F, weightedTailNorm, q] using hDCT

/-- A single radius, selected before the function, controls every actual
AE-measurable function under the same global polynomial profile. -/
theorem uniform_exterior_tail_tightness_of_ae_subcritical_growth {d : ℕ}
    (hd : 0 < d) (s β C : ℝ) (hs : 0 < s) (hβ₀ : 0 ≤ β)
    (hβ : β < 2 * s) (hC : 0 ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ u : Space d → ℝ, AEMeasurable u (volume : Measure (Space d)) →
        (∀ᵐ x ∂(volume : Measure (Space d)),
          |u x| ≤ C * (1 + ‖x‖) ^ β) →
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator u) ≤
          ENNReal.ofReal ε := by
  intro ε hε
  have hprofileTendsto := tendsto_subcritical_profile_exterior_tails hd s β hs hβ₀ hβ
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let q : ℝ≥0∞ := ENNReal.ofReal δ
  have hq : 0 < q := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hprofileTendsto) q hq)
  let M : ℕ := N + 1
  let R : ℝ := (M : ℝ)
  have hNleM : N ≤ M := by
    dsimp [M]
    exact Nat.le_add_right N 1
  have hprofileSmall :
      weightedTailNorm s
        ((ball (0 : Space d) (M : ℝ))ᶜ.indicator
          (fun x : Space d => (1 + ‖x‖) ^ β)) ≤ q := hN M hNleM
  have hR : 0 < R := by
    dsimp [R, M]
    positivity
  have hprofileSmallR :
      weightedTailNorm s
        ((ball (0 : Space d) R)ᶜ.indicator
          (fun x : Space d => (1 + ‖x‖) ^ β)) ≤ q := by
    simpa only [R] using hprofileSmall
  have hCδ : C * δ ≤ ε := by
    have hratio : C / (C + 1) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    calc
      C * δ = (C / (C + 1)) * ε := by
        dsimp [δ]
        ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hratio hε.le
      _ = ε := by ring
  refine ⟨R, hR, ?_⟩
  intro u hu hgrowth
  have hmkGrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |hu.mk u x| ≤ C * (1 + ‖x‖) ^ β := by
    filter_upwards [hgrowth, hu.ae_eq_mk] with x hx hxeq
    rw [← hxeq]
    exact hx
  have htailEq :
      ((ball (0 : Space d) R)ᶜ.indicator u) =ᵐ[volume]
        ((ball (0 : Space d) R)ᶜ.indicator (hu.mk u)) := by
    filter_upwards [hu.ae_eq_mk] with x hxeq
    by_cases hx : x ∈ (ball (0 : Space d) R)ᶜ
    · simp [hx, hxeq]
    · simp [hx]
  calc
    _ = weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (hu.mk u)) :=
      weightedTailNorm_congr_ae s htailEq
    _ ≤ ENNReal.ofReal C * weightedTailNorm s
          ((ball (0 : Space d) R)ᶜ.indicator
            (fun x : Space d => (1 + ‖x‖) ^ β)) :=
      weightedTailNorm_indicator_le_of_ae_subcritical_growth
        s β C hβ₀ hC R hmkGrowth
    _ ≤ ENNReal.ofReal C * q :=
      mul_le_mul_of_nonneg_left hprofileSmallR bot_le
    _ = ENNReal.ofReal (C * δ) := by
      dsimp only [q]
      rw [← ENNReal.ofReal_mul hC]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hCδ

private theorem ae_ball_bound_of_ae_subcritical_growth {d : ℕ}
    (β C R : ℝ) (hβ₀ : 0 ≤ β) (hC : 0 ≤ C) {u : Space d → ℝ}
    (hgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |u x| ≤ C * (1 + ‖x‖) ^ β) :
    ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) R)),
      |u x| ≤ C * (1 + R) ^ β := by
  filter_upwards [ae_restrict_of_ae hgrowth,
    ae_restrict_mem isOpen_ball.measurableSet] with x hxgrowth hxball
  have hnorm : ‖x‖ < R := by
    simpa only [mem_ball_zero_iff] using hxball
  have hbase : 1 + ‖x‖ ≤ 1 + R := by linarith
  have hpow : (1 + ‖x‖) ^ β ≤ (1 + R) ^ β :=
    Real.rpow_le_rpow (by positivity) hbase hβ₀
  calc
    |u x| ≤ C * (1 + ‖x‖) ^ β := hxgrowth
    _ ≤ C * (1 + R) ^ β := mul_le_mul_of_nonneg_left hpow hC

/-- Global AE pointwise convergence under one common subcritical polynomial
profile implies strong convergence in the existing weighted-tail norm. The
proof derives the local bounds and tail tightness from the common profile;
no limit growth or norm bound is a premise. -/
theorem weightedTailNorm_tendsto_zero_of_ae_tendsto_of_common_subcritical_growth
    {d : ℕ} (hd : 0 < d) (s β C : ℝ) (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ : β < 2 * s) (hC : 0 ≤ C)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hgrowth : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)),
      |u n x| ≤ C * (1 + ‖x‖) ^ β) :
    Tendsto (fun n => weightedTailNorm s (fun x => u n x - v x))
      atTop (𝓝 0) := by
  have hlocal : ∀ R : ℝ, 0 < R → ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) R)),
          |u n x| ≤ C' := by
    intro R hR
    refine ⟨C * (1 + R) ^ β,
      mul_nonneg hC (Real.rpow_nonneg (by positivity) _), ?_⟩
    exact Filter.Eventually.of_forall fun n =>
      ae_ball_bound_of_ae_subcritical_growth β C R hβ₀ hC (hgrowth n)
  have htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (u n)) ≤
          ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨R, hR, hbound⟩ :=
      uniform_exterior_tail_tightness_of_ae_subcritical_growth
        hd s β C hs hβ₀ hβ hC ε hε
    exact ⟨R, hR, Filter.Eventually.of_forall fun n => hbound (u n) (hu n) (hgrowth n)⟩
  exact weightedTailNorm_tendsto_zero_of_ae_tendsto_of_eventual_local_bound_of_vanishing_tails
    s hs.le u v hu hv hconv hlocal htail

end MathLeanDirichletHeatKernelBounds.Internal
