/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevSequence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevLevelSets
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Dyadic interaction estimates for the sharp fractional Sobolev inequality. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- Points on opposite sides of consecutive dyadic superlevels have a gap of
at least the lower threshold. -/
theorem dyadic_superlevel_gap (v : Space d → ℝ) (x y : Space d) (k : ℤ)
    (hx : (2 : ℝ) ^ (k + 1) < |v x|) (hy : |v y| ≤ (2 : ℝ) ^ k) :
    (4 : ℝ) ^ k ≤ (v x - v y) ^ 2 := by
  have hpow : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hstep : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  have hgap : (2 : ℝ) ^ k < |v x - v y| := by
    have h := abs_sub_abs_le_abs_sub (v x) (v y)
    rw [hstep] at hx
    linarith
  have hsquare : ((2 : ℝ) ^ k) ^ 2 ≤ (v x - v y) ^ 2 := by
    nlinarith [sq_abs (v x - v y)]
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      (4 : ℝ) ^ k = ((2 : ℝ) ^ (2 : ℤ)) ^ k := by norm_num
      _ = ((2 : ℝ) ^ k) ^ (2 : ℤ) := zpow_comm _ _ _
      _ = ((2 : ℝ) ^ k) ^ 2 := by norm_num
  simpa only [h4] using hsquare

/-- A single dyadic interaction is pointwise dominated by the same
Gagliardo integrand used in `fractionalEnergy`. -/
theorem dyadic_interaction_integrand_le (s : ℝ) (v : Space d → ℝ)
    (x y : Space d) (k : ℤ)
    (hx : (2 : ℝ) ^ (k + 1) < |v x|) (hy : |v y| ≤ (2 : ℝ) ^ k) :
    ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
      fractionalEnergyIntegrand s v (x, y) := by
  unfold fractionalEnergyIntegrand
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (dyadic_superlevel_gap v x y k hx hy) (by positivity)


/-- The endpoint recursion for integer dyadic intervals. -/
private theorem dyadic_Icc_succ (l u : ℤ) (hlu : l ≤ u) :
    Finset.Icc l (u + 1) = insert (u + 1) (Finset.Icc l u) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · intro h
    by_cases hk : k = u + 1
    · exact Or.inl hk
    · right
      constructor
      · exact h.1
      · omega
  · rintro (rfl | h)
    · constructor <;> omega
    · constructor <;> omega

/-- A finite interval of dyadic weights is bounded by its top weight. -/
private theorem dyadic_Icc_geometric (l u : ℤ) :
    (∑ k ∈ Finset.Icc l u, (4 : ℝ) ^ k) ≤ 2 * (4 : ℝ) ^ u := by
  by_cases hlu : l ≤ u
  · induction u, hlu using Int.leInduction with
    | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hp : 0 ≤ (4 : ℝ) ^ l := by positivity
        linarith
    | succ u hlu ih =>
        rw [dyadic_Icc_succ l u hlu, Finset.sum_insert]
        · have hp : 0 ≤ (4 : ℝ) ^ u := by positivity
          have hs : (4 : ℝ) ^ (u + 1) = 4 * (4 : ℝ) ^ u := by
            rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
            norm_num
            ring
          rw [hs]
          linarith
        · simp only [Finset.mem_Icc, not_and]
          intro _
          omega
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hlu), Finset.sum_empty]
    positivity

/-- The geometric sum below a pointwise active top level is controlled by the difference. -/
theorem dyadic_interaction_finite_sum_le {d : ℕ} (v : Space d → ℝ)
    (x y : Space d) (l u : ℤ)
    (hx : (2 : ℝ) ^ (u + 1) < |v x|)
    (hy : |v y| ≤ (2 : ℝ) ^ u) :
    (∑ k ∈ Finset.Icc l u, (4 : ℝ) ^ k) ≤ 2 * (v x - v y) ^ 2 := by
  calc
    _ ≤ 2 * (4 : ℝ) ^ u := dyadic_Icc_geometric l u
    _ ≤ 2 * (v x - v y) ^ 2 := by
      gcongr
      exact dyadic_superlevel_gap v x y u hx hy

/-- The weights of all active levels in a finite interval have a uniform pointwise bound. -/
theorem dyadic_active_interaction_finite_sum_le {d : ℕ} (v : Space d → ℝ)
    (x y : Space d) (l u : ℤ) :
    (∑ k ∈ Finset.Icc l u,
      if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k
      then (4 : ℝ) ^ k else 0) ≤ 2 * (v x - v y) ^ 2 := by
  classical
  let A := (Finset.Icc l u).filter
    (fun k => (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k)
  have hsum : (∑ k ∈ Finset.Icc l u,
      if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k
      then (4 : ℝ) ^ k else 0) = ∑ k ∈ A, (4 : ℝ) ^ k := by
    simp [A, Finset.sum_filter]
  rw [hsum]
  by_cases hA : A.Nonempty
  · let m := A.max' hA
    have hmA : m ∈ A := Finset.max'_mem A hA
    have hactive : (2 : ℝ) ^ (m + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ m :=
      (Finset.mem_filter.mp hmA).2
    have hsub : A ⊆ Finset.Icc l m := by
      intro k hk
      have hku : k ≤ m := Finset.le_max' A k hk
      have hkl : l ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      exact Finset.mem_Icc.mpr ⟨hkl, hku⟩
    calc
      _ ≤ ∑ k ∈ Finset.Icc l m, (4 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ 2 * (v x - v y) ^ 2 :=
        dyadic_interaction_finite_sum_le v x y l m hactive.1 hactive.2
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [hzero, Finset.sum_empty]
    positivity

/-- Finite sums of the actual dyadic interaction integrands are bounded by the
Gagliardo integrand with a constant independent of the interval and data. -/
theorem dyadic_active_integrand_finite_sum_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (x y : Space d) (l u : ℤ) :
    (∑ k ∈ Finset.Icc l u,
      if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergyIntegrand s v (x, y) := by
  let p : ℤ → Prop := fun k =>
    (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k
  let q : ℤ → ℝ := fun k => if p k then (4 : ℝ) ^ k else 0
  let denom : ℝ := ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have hq (k : ℤ) : 0 ≤ q k := by
    dsimp [q]
    split_ifs <;> positivity
  have hden : 0 ≤ denom := by positivity
  have hsum := dyadic_active_interaction_finite_sum_le v x y l u
  have hreal : (∑ k ∈ Finset.Icc l u, q k / denom) ≤
      2 * ((v x - v y) ^ 2 / denom) := by
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hsum hden).trans_eq (by ring)
  have heq : (∑ k ∈ Finset.Icc l u,
      if p k then ENNReal.ofReal ((4 : ℝ) ^ k / denom) else 0) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc l u, q k / denom) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hq k) hden)]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : p k <;> simp [q, hk]
  rw [show (∑ k ∈ Finset.Icc l u,
      if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) else 0) =
      (∑ k ∈ Finset.Icc l u,
      if p k then ENNReal.ofReal ((4 : ℝ) ^ k / denom) else 0) from rfl, heq]
  calc
    _ ≤ ENNReal.ofReal (2 * ((v x - v y) ^ 2 / denom)) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * fractionalEnergyIntegrand s v (x, y) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp [fractionalEnergyIntegrand, denom]

/-- Every finite partial sum of dyadic interactions is bounded globally by
the same fractional energy, with a uniform constant. -/
theorem dyadic_active_integrand_finite_lintegral_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (l u : ℤ) :
    (∫⁻ z : Space d × Space d,
      ∑ k ∈ Finset.Icc l u,
        if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
          ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  calc
    _ ≤ ∫⁻ z : Space d × Space d, 2 * fractionalEnergyIntegrand s v z := by
      apply lintegral_mono
      intro z
      exact dyadic_active_integrand_finite_sum_le s v z.1 z.2 l u
    _ = 2 * fractionalEnergy s Set.univ Set.univ v := by
      rw [lintegral_const_mul' 2 _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      simp [fractionalEnergy, fractionalEnergyIntegrand]

/-- The full dyadic interaction series has a uniform pointwise bound. -/
theorem dyadic_active_integrand_tsum_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (x y : Space d) :
    (∑' k : ℤ,
      if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergyIntegrand s v (x, y) := by
  let f : ℤ → ℝ≥0∞ := fun k =>
    if (2 : ℝ) ^ (k + 1) < |v x| ∧ |v y| ≤ (2 : ℝ) ^ k then
      ENNReal.ofReal ((4 : ℝ) ^ k / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) else 0
  apply tsum_le_of_sum_le' (by positivity)
  intro t
  by_cases ht : t.Nonempty
  · let l := t.min' ht
    let u := t.max' ht
    have hsub : t ⊆ Finset.Icc l u := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le t k hk, Finset.le_max' t k hk⟩
    calc
      ∑ k ∈ t, f k ≤ ∑ k ∈ Finset.Icc l u, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ 2 * fractionalEnergyIntegrand s v (x, y) :=
        dyadic_active_integrand_finite_sum_le s v x y l u
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [he]

/-- The integral of the full interaction series is bounded by the global energy. -/
theorem dyadic_active_integrand_tsum_lintegral_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) :
    (∫⁻ z : Space d × Space d,
      ∑' k : ℤ,
        if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
          ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  calc
    _ ≤ ∫⁻ z : Space d × Space d, 2 * fractionalEnergyIntegrand s v z := by
      apply lintegral_mono
      intro z
      exact dyadic_active_integrand_tsum_le s v z.1 z.2
    _ = 2 * fractionalEnergy s Set.univ Set.univ v := by
      rw [lintegral_const_mul' 2 _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      simp [fractionalEnergy, fractionalEnergyIntegrand]


/-- For measurable data, Tonelli bounds the series of dyadic interaction integrals
by the same global Gagliardo energy. -/
theorem dyadic_active_integrand_lintegral_tsum_le {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (hv : Measurable v) :
    (∑' k : ℤ, ∫⁻ z : Space d × Space d,
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  have hf (k : ℤ) : Measurable (fun z : Space d × Space d =>
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) := by
    have h₁ : Measurable (fun z : Space d × Space d => v z.1) := hv.comp measurable_fst
    have h₂ : Measurable (fun z : Space d × Space d => v z.2) := hv.comp measurable_snd
    have hpow : Measurable (fun z : Space d × Space d =>
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
    have hc1 : MeasurableSet {z : Space d × Space d |
        (2 : ℝ) ^ (k + 1) < |v z.1|} :=
      (continuous_abs.measurable.comp h₁) measurableSet_Ioi
    have hc2 : MeasurableSet {z : Space d × Space d |
        |v z.2| ≤ (2 : ℝ) ^ k} :=
      (continuous_abs.measurable.comp h₂) measurableSet_Iic
    have hc : MeasurableSet {z : Space d × Space d |
        (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k} :=
      hc1.inter hc2
    exact (ENNReal.measurable_ofReal.comp (measurable_const.div hpow)).ite hc measurable_const
  rw [← lintegral_tsum (fun k => (hf k).aemeasurable)]
  exact dyadic_active_integrand_tsum_lintegral_le s v


/-- The dyadic interaction integrand is a.e. measurable for any a.e. measurable
scalar function. -/
theorem dyadic_active_integrand_aemeasurable {d : ℕ} (s : ℝ)
    {v : Space d → ℝ} (hv : AEMeasurable v (volume : Measure (Space d)))
    (k : ℤ) :
    AEMeasurable (fun z : Space d × Space d =>
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0)
      (volume : Measure (Space d × Space d)) := by
  let w := hv.mk v
  have hw : Measurable w := hv.measurable_mk
  have hp : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      v z.1 = w z.1 ∧ v z.2 = w z.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae hv.ae_eq_mk hv.ae_eq_mk
  have hm : Measurable (fun z : Space d × Space d =>
      if (2 : ℝ) ^ (k + 1) < |w z.1| ∧ |w z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) := by
    have h₁ : Measurable (fun z : Space d × Space d => w z.1) := hw.comp measurable_fst
    have h₂ : Measurable (fun z : Space d × Space d => w z.2) := hw.comp measurable_snd
    have hpow : Measurable (fun z : Space d × Space d =>
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
    have hc1 : MeasurableSet {z : Space d × Space d |
        (2 : ℝ) ^ (k + 1) < |w z.1|} :=
      (continuous_abs.measurable.comp h₁) measurableSet_Ioi
    have hc2 : MeasurableSet {z : Space d × Space d |
        |w z.2| ≤ (2 : ℝ) ^ k} :=
      (continuous_abs.measurable.comp h₂) measurableSet_Iic
    have hc : MeasurableSet {z : Space d × Space d |
        (2 : ℝ) ^ (k + 1) < |w z.1| ∧ |w z.2| ≤ (2 : ℝ) ^ k} :=
      hc1.inter hc2
    exact (ENNReal.measurable_ofReal.comp (measurable_const.div hpow)).ite hc measurable_const
  have heq : (fun z : Space d × Space d =>
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) =ᵐ[
      (volume : Measure (Space d × Space d))] (fun z : Space d × Space d =>
      if (2 : ℝ) ^ (k + 1) < |w z.1| ∧ |w z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) := by
    filter_upwards [hp] with z hz
    simp [hz.1, hz.2]
  exact hm.aemeasurable.congr heq.symm

/-- Tonelli bounds the full dyadic interaction series for a.e. measurable data. -/
theorem dyadic_active_integrand_lintegral_tsum_le_ae {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (hv : AEMeasurable v (volume : Measure (Space d))) :
    (∑' k : ℤ, ∫⁻ z : Space d × Space d,
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  rw [← lintegral_tsum (fun k => dyadic_active_integrand_aemeasurable s hv k)]
  exact dyadic_active_integrand_tsum_lintegral_le s v


/-- The full dyadic interaction series for a concrete Hˢ function is bounded
by its global Gagliardo energy. -/
theorem dyadic_interaction_series_le_of_memHs {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (hv : MemHs s v) :
    (∑' k : ℤ, ∫⁻ z : Space d × Space d,
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0) ≤
      2 * fractionalEnergy s Set.univ Set.univ v :=
  dyadic_active_integrand_lintegral_tsum_le_ae s v hv.1.aemeasurable

/-- The complement bound at a genuine dyadic level, scaled by the level's
quadratic weight. This retains the precise interaction integral needed for
the subsequent layer calculation. -/
theorem dyadic_superlevel_complement_kernel_lower_bound {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume)
    (k : ℤ)
    (hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|})
    (x : Space d) :
    ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
      ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
        (-2 * s / (d : ℝ))) ≤
      ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
        ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  let A : Set (Space d) := {y | (2 : ℝ) ^ k < |v y|}
  have hpow : 0 ≤ (4 : ℝ) ^ k := by positivity
  have hfin : (volume : Measure (Space d)) A < ∞ :=
    measure_abs_superlevel_lt_top hvL2 (by positivity)
  have hkernel := complement_interaction_lower_bound hd hs
    (measurableSet_abs_superlevel hv _) hpos hfin x
  have hscaled := mul_le_mul_of_nonneg_left hkernel
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((4 : ℝ) ^ k) by positivity)
  rw [← ENNReal.ofReal_mul hpow] at hscaled
  rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)] at hscaled
  convert hscaled using 1
  · congr 1
    ring
  · congr 1
    ext y
    rw [ENNReal.ofReal_mul hpow]

/-- A positive dyadic level contributes its exact weighted complement mass
to the Gagliardo energy at every point of the next superlevel. -/
theorem dyadic_superlevel_energy_lower_bound {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume)
    (k : ℤ)
    (hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|})
    (x : Space d) (hx : (2 : ℝ) ^ (k + 1) < |v x|) :
    ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
      ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
        (-2 * s / (d : ℝ))) ≤
      ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
        fractionalEnergyIntegrand s v (x, y) := by
  let A : Set (Space d) := {y | (2 : ℝ) ^ k < |v y|}
  have hA : MeasurableSet A := measurableSet_abs_superlevel hv _
  calc
    _ ≤ ∫⁻ y : Space d in Aᶜ,
          ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) :=
      dyadic_superlevel_complement_kernel_lower_bound hd hs v hv hvL2 k hpos x
    _ ≤ ∫⁻ y : Space d in Aᶜ, fractionalEnergyIntegrand s v (x, y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA.compl] with y hy
      have hy' : |v y| ≤ (2 : ℝ) ^ k := le_of_not_gt hy
      have hgap := dyadic_superlevel_gap v x y k hx hy'
      unfold fractionalEnergyIntegrand
      change ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) ≤
        ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
      have hexp : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
      rw [hexp]
      rw [Real.rpow_neg (norm_nonneg (y - x))]
      rw [show ‖y - x‖ = ‖x - y‖ from norm_sub_rev y x]
      apply ENNReal.ofReal_le_ofReal
      simpa only [div_eq_mul_inv] using
        (mul_le_mul_of_nonneg_right hgap (show 0 ≤ (‖x - y‖ ^ ((d : ℝ) + 2 * s))⁻¹ by positivity))

/-- Integrating the dyadic lower bound over the next superlevel supplies
the exact weighted volume term for the sequence inequality. -/
theorem dyadic_superlevel_layer_energy_lower_bound {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume)
    (k : ℤ)
    (hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|}) :
    (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |v x|} *
      ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
        ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
          (-2 * s / (d : ℝ))) ≤
      ∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |v x|},
        ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
          fractionalEnergyIntegrand s v (x, y) := by
  let B : Set (Space d) := {x | (2 : ℝ) ^ (k + 1) < |v x|}
  have hB : MeasurableSet B := measurableSet_abs_superlevel hv _
  have hconst :
      (volume : Measure (Space d)) B *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
            (-2 * s / (d : ℝ))) =
        ∫⁻ _x : Space d in B,
          ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
            ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
              (-2 * s / (d : ℝ))) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_comm _ _
  rw [hconst]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  exact dyadic_superlevel_energy_lower_bound hd hs v hv hvL2 k hpos x hx

/-- The same integrated layer bound in kernel form, ready for the geometric
summation of active dyadic levels. -/
theorem dyadic_superlevel_layer_kernel_lower_bound {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume)
    (k : ℤ)
    (hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|}) :
    (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |v x|} *
      ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
        ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
          (-2 * s / (d : ℝ))) ≤
      ∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |v x|},
        ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
          ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  let B : Set (Space d) := {x | (2 : ℝ) ^ (k + 1) < |v x|}
  have hB : MeasurableSet B := measurableSet_abs_superlevel hv _
  have hconst :
      (volume : Measure (Space d)) B *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
            (-2 * s / (d : ℝ))) =
        ∫⁻ _x : Space d in B,
          ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
            ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
              (-2 * s / (d : ℝ))) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_comm _ _
  rw [hconst]
  apply lintegral_mono
  intro x
  exact dyadic_superlevel_complement_kernel_lower_bound hd hs v hv hvL2 k hpos x

/-- Tonelli identifies the restricted dyadic layer interaction with the
active term in the global interaction series. -/
theorem dyadic_layer_kernel_eq_active_lintegral {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (hv : Measurable v) (k : ℤ) :
    (∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |v x|},
      ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
        ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s))) =
    ∫⁻ z : Space d × Space d,
      if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
        ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0 := by
  let B : Set (Space d) := {x | (2 : ℝ) ^ (k + 1) < |v x|}
  let A : Set (Space d) := {y | (2 : ℝ) ^ k < |v y|}
  let f : Space d × Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((4 : ℝ) ^ k * ‖z.2 - z.1‖ ^ (-(d : ℝ) - 2 * s))
  have hB : MeasurableSet B := measurableSet_abs_superlevel hv _
  have hA : MeasurableSet A := measurableSet_abs_superlevel hv _
  have hf : Measurable f := by
    unfold f
    fun_prop
  calc
    _ = ∫⁻ z : Space d × Space d, f z
          ∂(((volume : Measure (Space d)).restrict B).prod
            ((volume : Measure (Space d)).restrict Aᶜ)) := by
      rw [lintegral_prod f (hf.aemeasurable)]
    _ = ∫⁻ z : Space d × Space d in B ×ˢ Aᶜ, f z := by
      rw [space_pair_restrict_eq_prod]
    _ = ∫⁻ z : Space d × Space d, (B ×ˢ Aᶜ).indicator f z := by
      rw [lintegral_indicator (hB.prod hA.compl)]
    _ = _ := by
      apply lintegral_congr
      intro z
      by_cases hz : (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k
      · have hmem : z ∈ B ×ˢ Aᶜ := by
          refine ⟨hz.1, ?_⟩
          change ¬((2 : ℝ) ^ k < |v z.2|)
          exact not_lt.mpr hz.2
        rw [Set.indicator_of_mem hmem]
        simp only [hz]
        unfold f
        have hexp : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
        rw [hexp, Real.rpow_neg (norm_nonneg (z.2 - z.1)), norm_sub_rev z.2 z.1]
        simp [div_eq_mul_inv]
      · have hnot : z ∉ B ×ˢ Aᶜ := by
          intro hh
          exact hz ⟨hh.1, le_of_not_gt hh.2⟩
        rw [Set.indicator_of_notMem hnot]
        simp [hz]

/-- Each term of the discrete Sobolev interaction sum is controlled by its
matching term in the global dyadic kernel series. -/
theorem dyadic_weighted_layer_le_active_integral {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume)
    (k : ℤ)
    (hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|}) :
    (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |v x|} *
      ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
        ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
          (-2 * s / (d : ℝ))) ≤
      ∫⁻ z : Space d × Space d,
        if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
          ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0 := by
  calc
    _ ≤ ∫⁻ x : Space d in {x | (2 : ℝ) ^ (k + 1) < |v x|},
          ∫⁻ y : Space d in {y | (2 : ℝ) ^ k < |v y|}ᶜ,
            ENNReal.ofReal ((4 : ℝ) ^ k * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) :=
      dyadic_superlevel_layer_kernel_lower_bound hd hs v hv hvL2 k hpos
    _ = _ := dyadic_layer_kernel_eq_active_lintegral s v hv k

/-- The complete weighted volume series is bounded by one global Gagliardo
energy, including levels whose lower superlevel has zero volume. -/
theorem dyadic_weighted_series_le_energy {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvL2 : MemLp v 2 volume) :
    (∑' k : ℤ,
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |v x|} *
        ENNReal.ofReal ((4 : ℝ) ^ k * complementInteractionConstant d s *
          ((volume : Measure (Space d)).real {y | (2 : ℝ) ^ k < |v y|}) ^
            (-2 * s / (d : ℝ)))) ≤
      2 * fractionalEnergy s Set.univ Set.univ v := by
  calc
    _ ≤ ∑' k : ℤ, ∫⁻ z : Space d × Space d,
          if (2 : ℝ) ^ (k + 1) < |v z.1| ∧ |v z.2| ≤ (2 : ℝ) ^ k then
            ENNReal.ofReal ((4 : ℝ) ^ k / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) else 0 := by
      apply tsum_le_tsum
      intro k
      by_cases hpos : 0 < (volume : Measure (Space d)) {y | (2 : ℝ) ^ k < |v y|}
      · exact dyadic_weighted_layer_le_active_integral hd hs v hv hvL2 k hpos
      · have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
          have hp : 0 < (2 : ℝ) ^ k := by positivity
          nlinarith
        have hsub : {x : Space d | (2 : ℝ) ^ (k + 1) < |v x|} ⊆
            {y : Space d | (2 : ℝ) ^ k < |v y|} := by
          intro x hx
          exact lt_trans hpow hx
        have hzero : (volume : Measure (Space d))
            {x | (2 : ℝ) ^ (k + 1) < |v x|} = 0 :=
          le_antisymm ((measure_mono hsub).trans (le_of_not_gt hpos)) bot_le
        simp [hzero]
    _ ≤ _ := dyadic_active_integrand_lintegral_tsum_le s v hv

/-- The weighted ENNReal interaction bound also controls the real interaction
series used by the discrete Sobolev inequality. -/
theorem dyadic_real_interaction_series_le_energy {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : Measurable v) (hvHs : MemHs s v) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    (∑' k : ℤ, if 0 < a k then
      (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) ≤
      (2 * fractionalEnergy s Set.univ Set.univ v).toReal /
        complementInteractionConstant d s := by
  dsimp
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  let C := complementInteractionConstant d s
  let F (k : ℤ) : ℝ≥0∞ :=
    (volume : Measure (Space d)) {x | (2 : ℝ) ^ (k + 1) < |v x|} *
      ENNReal.ofReal ((4 : ℝ) ^ k * C * a k ^ (-(2 * s / (d : ℝ))))
  have hfin (k : ℤ) :
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} < ∞ :=
    measure_abs_superlevel_lt_top hvHs.1 (by positivity)
  have hC : 0 < C := complementInteractionConstant_pos hd s
  have hterm (k : ℤ) :
      (F k).toReal = C * (if 0 < a k then
        (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) := by
    have hreal (j : ℤ) :
        ((volume : Measure (Space d)) {x | (2 : ℝ) ^ j < |v x|}).toReal = a j := rfl
    dsimp only [F]
    rw [ENNReal.toReal_mul, hreal, ENNReal.toReal_ofReal (by positivity)]
    by_cases hk : 0 < a k
    · simp only [ite_eq_left hk]
      ring
    · have ha0 : a k = 0 := le_antisymm (le_of_not_gt hk) (by simp [a, Measure.real_def])
      have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        have hp : 0 < (2 : ℝ) ^ k := by positivity
        nlinarith
      have hsub : {x : Space d | (2 : ℝ) ^ (k + 1) < |v x|} ⊆
          {x : Space d | (2 : ℝ) ^ k < |v x|} :=
        fun _ hx => lt_trans hpow hx
      have ha1 : a (k + 1) = 0 := by
        apply le_antisymm
        · exact ENNReal.toReal_mono (hfin k).ne (measure_mono hsub) |>.trans_eq ha0
        · simp [a, Measure.real_def]
      simp [hk, ha1]
  have hF (k : ℤ) : F k ≠ ∞ := by
    unfold F
    exact ENNReal.mul_ne_top (hfin (k + 1)).ne ENNReal.ofReal_ne_top
  have hsum : (∑' k : ℤ, F k) ≤ 2 * fractionalEnergy s Set.univ Set.univ v :=
    by
      have hexp : -2 * s / (d : ℝ) = -(2 * s / (d : ℝ)) := by ring
      simpa only [F, C, a, hexp] using
        (dyadic_weighted_series_le_energy hd hs v hv hvHs.1)
  have henergy : 2 * fractionalEnergy s Set.univ Set.univ v ≠ ∞ := by
    exact ENNReal.mul_ne_top (by norm_num) hvHs.2.ne
  have hrealbound : (∑' k : ℤ, F k).toReal ≤
      (2 * fractionalEnergy s Set.univ Set.univ v).toReal :=
    ENNReal.toReal_mono henergy hsum
  rw [ENNReal.tsum_toReal_eq hF] at hrealbound
  simp_rw [hterm] at hrealbound
  rw [tsum_mul_left] at hrealbound
  exact (le_div_iff₀ hC).2 (by simpa [C, mul_comm] using hrealbound)

/-- The L² norm gives a quantitative bound on every dyadic superlevel,
including the low levels where their volume need not be uniformly bounded. -/
theorem dyadic_superlevel_l2_control {d : ℕ} (v : Space d → ℝ)
    (hv : MemLp v 2 volume) (k : ℤ) :
    ENNReal.ofReal ((4 : ℝ) ^ k) *
        (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} ≤
      (eLpNorm v 2 volume) ^ (2 : ℝ) := by
  have hpow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      (4 : ℝ) ^ k = ((2 : ℝ) ^ (2 : ℤ)) ^ k := by norm_num
      _ = ((2 : ℝ) ^ k) ^ (2 : ℤ) := zpow_comm _ _ _
      _ = ((2 : ℝ) ^ k) ^ 2 := by norm_num
  have hsub : {x : Space d | (2 : ℝ) ^ k < |v x|} ⊆
      {x | ENNReal.ofReal ((4 : ℝ) ^ k) ≤ ‖v x‖ₑ ^ (2 : ℝ)} := by
    intro x hx
    change (2 : ℝ) ^ k < |v x| at hx
    change ENNReal.ofReal ((4 : ℝ) ^ k) ≤ ‖v x‖ₑ ^ (2 : ℝ)
    have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ |v x| ^ 2 := by
      have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    simpa only [hpow, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_two] using
      (ENNReal.ofReal_le_ofReal hsq)
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ k) *
        (volume : Measure (Space d))
          {x | ENNReal.ofReal ((4 : ℝ) ^ k) ≤ ‖v x‖ₑ ^ (2 : ℝ)} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)
    _ ≤ ∫⁻ x : Space d, ‖v x‖ₑ ^ (2 : ℝ) :=
      mul_meas_ge_le_lintegral₀ (hv.aestronglyMeasurable.eNorm.pow_const _) _
    _ = (eLpNorm v 2 volume) ^ (2 : ℝ) :=
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
        (by norm_num) hv.aestronglyMeasurable).symm

/-- Thresholding away small values and clipping large values gives bounded
finite-superlevel-support data without increasing the global energy. -/
def sobolevThresholdClip (ε B : ℝ) (v : Space d → ℝ) : Space d → ℝ :=
  clip 0 B ∘ levelPositivePart ε ∘ (fun x => |v x|)

theorem sobolevThresholdClip_memHs (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    MemHs s (sobolevThresholdClip ε B v) := by
  exact ((hv.abs s).levelPositivePart s hε).clip s (by norm_num) hB

theorem sobolevThresholdClip_energy_le (s : ℝ) (v : Space d → ℝ)
    (ε B : ℝ) :
    fractionalEnergy s Set.univ Set.univ (sobolevThresholdClip ε B v) ≤
      fractionalEnergy s Set.univ Set.univ v := by
  exact (fractionalEnergy_clip_le s Set.univ Set.univ
    (levelPositivePart ε ∘ (fun x => |v x|)) 0 B).trans
    ((fractionalEnergy_levelPositivePart_le s Set.univ Set.univ
      (fun x => |v x|) ε).trans
      (fractionalEnergy_abs_le s Set.univ Set.univ v))

theorem sobolevThresholdClip_support (v : Space d → ℝ) {ε B : ℝ}
    (_hε : 0 ≤ ε) (hB : 0 ≤ B) {x : Space d}
    (hx : sobolevThresholdClip ε B v x ≠ 0) : ε < |v x| := by
  by_contra h
  have hlevel : levelPositivePart ε |v x| = 0 := by
    simp [levelPositivePart, max_eq_right (by linarith : |v x| - ε ≤ 0)]
  have hclip : clip 0 B 0 = 0 := by simp [clip, hB]
  exact hx (by simpa [sobolevThresholdClip, hlevel] using hclip)

theorem sobolevThresholdClip_bound (v : Space d → ℝ) {ε B : ℝ}
    (hB : 0 ≤ B) (x : Space d) :
    |sobolevThresholdClip ε B v x| ≤ B := by
  have hnonneg : 0 ≤ sobolevThresholdClip ε B v x := by
    simp [sobolevThresholdClip, clip]
  have hle : sobolevThresholdClip ε B v x ≤ B := by
    simp [sobolevThresholdClip, clip, hB]
  simpa [abs_of_nonneg hnonneg] using hle

/-- Once the clipping height exceeds the value at a point, only the lower
threshold changes that value. -/
theorem sobolevThresholdClip_eq_levelPositivePart (v : Space d → ℝ)
    {ε B : ℝ} (hε : 0 ≤ ε) {x : Space d} (hB : |v x| ≤ B) :
    sobolevThresholdClip ε B v x = max (|v x| - ε) 0 := by
  have hupper : max (|v x| - ε) 0 ≤ B := by
    apply max_le
    · linarith
    · linarith [abs_nonneg (v x)]
  simp [sobolevThresholdClip, clip, levelPositivePart, min_eq_left hupper]

/-- The pointwise approximation error is bounded by the threshold wherever
the upper clipping height is inactive. -/
theorem sobolevThresholdClip_pointwise_error (v : Space d → ℝ)
    {ε B : ℝ} (hε : 0 ≤ ε) {x : Space d} (hB : |v x| ≤ B) :
    |sobolevThresholdClip ε B v x - (|v x|)| ≤ ε := by
  rw [sobolevThresholdClip_eq_levelPositivePart v hε hB]
  rcases le_total (|v x|) ε with h | h
  · rw [max_eq_right (by linarith : |v x| - ε ≤ 0)]
    simp [abs_of_nonneg (abs_nonneg (v x)), h]
  · rw [max_eq_left (by linarith : 0 ≤ |v x| - ε)]
    simp [abs_of_nonneg hε]

/-- Every nonzero value lies in a dyadic layer. -/
theorem dyadic_abs_level (v : Space d → ℝ) (x : Space d) (hx : v x ≠ 0) :
    ∃ k : ℤ, (2 : ℝ) ^ k < |v x| ∧ |v x| ≤ (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_mem_Ioc_zpow (x := |v x|) (y := (2 : ℝ))
    (abs_pos.mpr hx) (by norm_num)
  exact ⟨k, hk.1, hk.2⟩

/-- The power of a value is bounded by the weight of its dyadic layer. -/
theorem dyadic_abs_level_power (v : Space d → ℝ) (x : Space d)
    (p : ℝ) (hp : 0 ≤ p) (hx : v x ≠ 0) :
    ∃ k : ℤ, (2 : ℝ) ^ k < |v x| ∧
      |v x| ^ p ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p := by
  obtain ⟨k, hk, hk'⟩ := dyadic_abs_level v x hx
  refine ⟨k, hk, ?_⟩
  have hpow := Real.rpow_le_rpow (abs_nonneg (v x)) hk' hp
  have hstep : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  rw [hstep, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at hpow
  exact hpow

/-- A pointwise dyadic series controls every positive power. -/
theorem dyadic_abs_power_le_tsum (v : Space d → ℝ) (x : Space d)
    (p : ℝ) (hp : 0 < p) :
    ENNReal.ofReal (|v x| ^ p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        (∑' k : ℤ, if (2 : ℝ) ^ k < |v x| then
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) := by
  by_cases hx : v x = 0
  · simp [hx, Real.zero_rpow hp.ne']
  · obtain ⟨k, hk, hpow⟩ := dyadic_abs_level_power v x p hp.le hx
    calc
      ENNReal.ofReal (|v x| ^ p) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p) :=
        ENNReal.ofReal_le_ofReal hpow
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) :=
        ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          (∑' j : ℤ, if (2 : ℝ) ^ j < |v x| then
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) := by
        gcongr
        simpa [hk] using (le_tsum (f := fun j : ℤ =>
          if (2 : ℝ) ^ j < |v x| then
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) k)

/-- Integrating the dyadic layers bounds the positive moment by actual
superlevel volumes; this is the layer decomposition for the sharp exponent. -/
theorem dyadic_abs_power_lintegral_le_series (v : Space d → ℝ)
    (hv : Measurable v) (p : ℝ) (hp : 0 < p) :
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) := by
  let A (k : ℤ) : Set (Space d) := {x | (2 : ℝ) ^ k < |v x|}
  let c (k : ℤ) : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)
  have hA (k : ℤ) : MeasurableSet (A k) := measurableSet_abs_superlevel hv _
  have hterm (k : ℤ) :
      (∫⁻ x : Space d, if x ∈ A k then c k else 0) =
        c k * (volume : Measure (Space d)) (A k) := by
    change (∫⁻ x : Space d, (A k).indicator (fun _ => c k) x) = _
    rw [lintegral_indicator (hA k), lintegral_const]
    simp
  calc
    _ ≤ ∫⁻ x : Space d, ENNReal.ofReal ((2 : ℝ) ^ p) *
          (∑' k : ℤ, if x ∈ A k then c k else 0) := by
      apply lintegral_mono
      intro x
      exact dyadic_abs_power_le_tsum v x p hp
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          (∫⁻ x : Space d, ∑' k : ℤ, if x ∈ A k then c k else 0) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          (∑' k : ℤ, ∫⁻ x : Space d, if x ∈ A k then c k else 0) := by
      rw [lintegral_tsum]
      intro k
      exact (measurable_const.indicator (hA k)).aemeasurable
    _ = _ := by simp_rw [hterm]; rfl

/-- Concavity of a power at most one passes from finite sums to an
arbitrary ENNReal series, including when the series is infinite. -/
theorem ennreal_rpow_tsum_le_tsum_rpow {ι : Type*} (f : ι → ℝ≥0∞)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑' i : ι, f i) ^ q ≤ ∑' i : ι, (f i) ^ q := by
  classical
  have hfinite (t : Finset ι) :
      (∑ i ∈ t, f i) ^ q ≤ ∑ i ∈ t, (f i) ^ q := by
    induction t using Finset.induction_on with
    | empty => simp [hq]
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans
          (add_le_add (le_refl _) ih)
  have hbound : (∑' i : ι, f i) ≤ (∑' i : ι, (f i) ^ q) ^ q⁻¹ := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro t
    apply (ENNReal.rpow_le_rpow_iff hq).mp
    rw [ENNReal.rpow_inv_rpow hq.ne']
    exact (hfinite t).trans (sum_le_tsum t)
  exact (ENNReal.rpow_le_rpow hbound hq.le).trans_eq
    (ENNReal.rpow_inv_rpow hq.ne' _)

/-- The squared critical moment will use `q = 2 / p`. This estimate
places that concave power inside the dyadic series. -/
theorem dyadic_abs_power_moment_le_weighted (v : Space d → ℝ)
    (hv : Measurable v) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) ^ q *
        (∑' k : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) ^ q) := by
  have hbase := dyadic_abs_power_lintegral_le_series v hv p hp
  have hconcave := ennreal_rpow_tsum_le_tsum_rpow
    (fun k : ℤ => ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) hq hq1
  calc
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p) *
        (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|})) ^ q :=
      ENNReal.rpow_le_rpow hbase hq.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) ^ q *
        (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) ^ q := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hconcave (by positivity)

/-- The powered dyadic moment term is exactly the weighted superlevel term
when the two exponents multiply to two. -/
theorem dyadic_power_term_eq (v : Space d → ℝ)
    (p q : ℝ) (_hp : 0 < p) (hq : 0 < q) (hpq : p * q = 2)
    (k : ℤ)
    (hfin : (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} ≠ ∞) :
    (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) ^ q =
      ENNReal.ofReal ((4 : ℝ) ^ k *
        ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q) := by
  have hpbase : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hmbase : 0 ≤ (volume : Measure (Space d)).real
      {x | (2 : ℝ) ^ k < |v x|} := ENNReal.toReal_nonneg
  have hpow : (((2 : ℝ) ^ k) ^ p) ^ q = (4 : ℝ) ^ k := by
    rw [← Real.rpow_mul hpbase, hpq, Real.rpow_two]
    calc
      ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k) ^ (2 : ℤ) := by norm_num
      _ = ((2 : ℝ) ^ (2 : ℤ)) ^ k := zpow_comm _ _ _
      _ = (4 : ℝ) ^ k := by norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    show (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} =
      ENNReal.ofReal ((volume : Measure (Space d)).real
        {x | (2 : ℝ) ^ k < |v x|}) from
        (ENNReal.ofReal_toReal hfin).symm,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpbase p) hq.le,
    ENNReal.ofReal_rpow_of_nonneg hmbase hq.le,
    ← ENNReal.ofReal_mul (by positivity), hpow]

/-- For finite superlevel volumes and a summable weighted series, the
critical moment is controlled by four times that real series. -/
theorem dyadic_abs_power_moment_le_real_series (v : Space d → ℝ)
    (hv : Measurable v) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hq1 : q ≤ 1) (hpq : p * q = 2)
    (hfin : ∀ k : ℤ, (volume : Measure (Space d))
      {x | (2 : ℝ) ^ k < |v x|} ≠ ∞)
    (hsum : Summable (fun k : ℤ => (4 : ℝ) ^ k *
      ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q)) :
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      4 * ENNReal.ofReal (∑' k : ℤ, (4 : ℝ) ^ k *
        ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q) := by
  have hmoment := dyadic_abs_power_moment_le_weighted v hv p q hp hq hq1
  have hconstant : ENNReal.ofReal ((2 : ℝ) ^ p) ^ q = 4 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hpq]
    norm_num
  have hsum_nonneg (k : ℤ) : 0 ≤ (4 : ℝ) ^ k *
      ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q := by
    positivity
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) ^ q *
        (∑' k : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|}) ^ q) := hmoment
    _ = 4 * (∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k *
        ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q)) := by
      rw [hconstant]
      congr 1
      apply tsum_congr
      intro k
      exact dyadic_power_term_eq v p q hp hq hpq k (hfin k)
    _ = _ := by rw [ENNReal.ofReal_tsum_of_nonneg hsum_nonneg hsum]

/-- Bounded data supported on a finite-measure set have a summable weighted
dyadic volume series at the sharp exponent. -/
theorem dyadic_weighted_summable_of_bounded_support {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    Summable (fun k : ℤ => (4 : ℝ) ^ k *
      ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^
        (1 - 2 * s / (d : ℝ))) := by
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  have ha (k : ℤ) : 0 ≤ a k := by simp [a, Measure.real_def]
  have hM (k : ℤ) : a k ≤ (volume : Measure (Space d)).real E := by
    apply ENNReal.toReal_mono hEfin.ne
    apply measure_mono
    intro x hx
    apply hsupport
    apply (abs_pos.mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hx.le))
  have hex : ∃ u : ℤ, B < (2 : ℝ) ^ u := by
    obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop B
        |>.exists
    exact ⟨n, by simpa only [zpow_natCast] using hn⟩
  obtain ⟨u, hu⟩ := hex
  have hzero (k : ℤ) (hk : u ≤ k) : a k = 0 := by
    have hpow : B < (2 : ℝ) ^ k :=
      lt_of_lt_of_le hu (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    have hempty : {x : Space d | (2 : ℝ) ^ k < |v x|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt_of_ge ((hB x).trans hpow.le)
    simp [a, hempty, Measure.real_def]
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith
  have hδ1 : 2 * s / (d : ℝ) < 1 := (div_lt_one hdim).mpr hd
  exact sobolevSequence_summable_weighted hδ1 a ha
    ((volume : Measure (Space d)).real E) hM u hzero

/-- Actual superlevel volumes of bounded finite-support data satisfy the
monotonicity and endpoint hypotheses of the discrete inequality. -/
theorem dyadic_superlevel_sequence_data {d : ℕ}
    (v : Space d → ℝ) (hvL2 : MemLp v 2 volume)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    (∀ k, 0 ≤ a k) ∧
    (∀ k, a (k + 1) ≤ a k) ∧
    (∀ k, a k ≤ (volume : Measure (Space d)).real E) ∧
    ∃ u : ℤ, ∀ k, u ≤ k → a k = 0 := by
  dsimp
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  have ha (k : ℤ) : 0 ≤ a k := by simp [a, Measure.real_def]
  have hfin (k : ℤ) :
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} < ∞ :=
    measure_abs_superlevel_lt_top hvL2 (by positivity)
  have hmono (k : ℤ) : a (k + 1) ≤ a k := by
    apply ENNReal.toReal_mono (hfin k).ne
    apply measure_mono
    intro x hx
    exact lt_of_le_of_lt
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ k + 1)) hx
  have hM (k : ℤ) : a k ≤ (volume : Measure (Space d)).real E := by
    apply ENNReal.toReal_mono hEfin.ne
    apply measure_mono
    intro x hx
    apply hsupport
    apply (abs_pos.mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hx.le))
  have hex : ∃ u : ℤ, B < (2 : ℝ) ^ u := by
    obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop B
        |>.exists
    exact ⟨n, by simpa only [zpow_natCast] using hn⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨ha, hmono, hM, u, ?_⟩
  intro k hk
  have hpow : B < (2 : ℝ) ^ k :=
    lt_of_lt_of_le hu (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hempty : {x : Space d | (2 : ℝ) ^ k < |v x|} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge ((hB x).trans hpow.le)
  simp [hempty, Measure.real_def]

/-- The sharp weighted level series of bounded finite-support data is
controlled by its global Gagliardo energy. -/
theorem bounded_sharp_level_series_le_energy {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvmeas : Measurable v) (hv : MemHs s v)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    (∑' k : ℤ, (4 : ℝ) ^ k *
      ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^
        (1 - 2 * s / (d : ℝ))) ≤
      (8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ)))) *
        ((2 * fractionalEnergy s Set.univ Set.univ v).toReal /
          complementInteractionConstant d s) := by
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  obtain ⟨ha, hmono, hM, u, hu⟩ :=
    dyadic_superlevel_sequence_data v hv.1 E hEfin hsupport B hB
  have hdreal : (0 : ℝ) < (d : ℝ) := by linarith
  have hδ : 0 < 2 * s / (d : ℝ) := div_pos (by positivity) hdreal
  have hδ1 : 2 * s / (d : ℝ) < 1 := (div_lt_one hdreal).mpr hd
  have hseq := sobolevSequence_inequality hδ hδ1 a ha hmono
    ((volume : Measure (Space d)).real E) hM u hu
  have hinteraction := dyadic_real_interaction_series_le_energy
    (by exact_mod_cast hdreal) hs v hvmeas hv
  have hfactor : 0 ≤
      (8 : ℝ) * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) := by
    positivity
  exact hseq.trans (mul_le_mul_of_nonneg_left hinteraction hfactor)


/-- Bounded finite-support Hˢ data satisfy the sharp critical moment bound
with a constant depending only on dimension and order. -/
theorem bounded_sharp_moment_energy {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvmeas : Measurable v) (hv : MemHs s v)
    (E : Set (Space d)) (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    let q := 1 - 2 * s / (d : ℝ)
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      ENNReal.ofReal (4 * (8 * 8 ^ ((2 * s / (d : ℝ)) / q)) *
        (2 / complementInteractionConstant d s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  dsimp
  let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
  let q := 1 - 2 * s / (d : ℝ)
  let S := (8 : ℝ) * 8 ^ ((2 * s / (d : ℝ)) / q)
  let C := complementInteractionConstant d s
  let W := ∑' k : ℤ, (4 : ℝ) ^ k *
    ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith
  have hden : (0 : ℝ) < (d : ℝ) - 2 * s := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; rw [sub_pos]; exact (div_lt_one hdim).mpr hd
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [div_pos (by positivity : 0 < 2 * s) hdim]
  have hpq : p * q = 2 := by
    dsimp [p, q]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdim
    have hdene : (d : ℝ) - 2 * s ≠ 0 := ne_of_gt hden
    field_simp
  have hsum : Summable (fun k : ℤ => (4 : ℝ) ^ k *
      ((volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}) ^ q) := by
    simpa only [q] using
      dyadic_weighted_summable_of_bounded_support hs hd v E hEfin hsupport B hB
  have hfin (k : ℤ) : (volume : Measure (Space d))
      {x | (2 : ℝ) ^ k < |v x|} ≠ ∞ :=
    (measure_abs_superlevel_lt_top hv.1 (by positivity)).ne
  have hmoment : (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      4 * ENNReal.ofReal W := by
    exact dyadic_abs_power_moment_le_real_series v hvmeas p q hp hq hq1 hpq hfin hsum
  have hW : W ≤ S * ((2 * fractionalEnergy s Set.univ Set.univ v).toReal / C) := by
    exact bounded_sharp_level_series_le_energy hs hd v hvmeas hv E hEfin hsupport B hB
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hdpos : 0 < d := by exact_mod_cast hdim
  have hC : 0 < C := complementInteractionConstant_pos hdpos s
  have henergy : fractionalEnergy s Set.univ Set.univ v ≠ ∞ := hv.2.ne
  calc
    _ ≤ 4 * ENNReal.ofReal W := hmoment
    _ ≤ 4 * ENNReal.ofReal (S *
        ((2 * fractionalEnergy s Set.univ Set.univ v).toReal / C)) := by
      gcongr
    _ = ENNReal.ofReal (4 * S * (2 / C) *
        (fractionalEnergy s Set.univ Set.univ v).toReal) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [ENNReal.toReal_mul]
      norm_num
      ring
    _ = ENNReal.ofReal (4 * S * (2 / C)) *
        fractionalEnergy s Set.univ Set.univ v := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * S * (2 / C)),
        ENNReal.ofReal_toReal henergy]
    _ = _ := rfl

/-- Threshold clips converge pointwise to the absolute value as their
threshold decreases and their clipping height increases. -/
theorem sobolevThresholdClip_tendsto_abs (v : Space d → ℝ) (x : Space d) :
    Filter.Tendsto (fun n : ℕ =>
      sobolevThresholdClip ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) v x)
      Filter.atTop (nhds (|v x|)) := by
  have hnat : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ))
      Filter.atTop Filter.atTop := by
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have hε : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp hnat
  have hupper : ∀ᶠ n : ℕ in Filter.atTop, |v x| ≤ (n + 1 : ℝ) :=
    hnat.eventually (Filter.eventually_ge_atTop (|v x|))
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      sobolevThresholdClip ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) v x =
        max (|v x| - (n + 1 : ℝ)⁻¹) 0 := by
    filter_upwards [hupper] with n hn
    exact sobolevThresholdClip_eq_levelPositivePart v (by positivity) hn
  have hlim : Filter.Tendsto (fun n : ℕ =>
      max (|v x| - (n + 1 : ℝ)⁻¹) 0) Filter.atTop (nhds (|v x|)) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => |v x|) Filter.atTop
        (nhds (|v x|)) := tendsto_const_nhds
    have hzero : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
        (nhds 0) := tendsto_const_nhds
    have h := (hconst.sub hε).max hzero
    simpa [max_eq_left (abs_nonneg (v x))] using h
  exact hlim.congr' (heq.mono (fun n hn => hn.symm))

/-- Fatou extends the sharp ENNReal moment estimate from bounded
finite-support clips to every measurable Hˢ representative. -/
theorem sharp_moment_energy_of_measurable {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvmeas : Measurable v) (hv : MemHs s v) :
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    let q := 1 - 2 * s / (d : ℝ)
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      ENNReal.ofReal (4 * (8 * 8 ^ ((2 * s / (d : ℝ)) / q)) *
        (2 / complementInteractionConstant d s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  dsimp
  let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
  let q := 1 - 2 * s / (d : ℝ)
  let C := 4 * (8 * 8 ^ ((2 * s / (d : ℝ)) / q)) *
    (2 / complementInteractionConstant d s)
  let u (n : ℕ) := sobolevThresholdClip ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) v
  let f (n : ℕ) (x : Space d) : ℝ≥0∞ := ENNReal.ofReal (|u n x| ^ p)
  let g (x : Space d) : ℝ≥0∞ := ENNReal.ofReal (|v x| ^ p)
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith
  have hq : 0 < q := by
    dsimp [q]
    rw [sub_pos]
    exact (div_lt_one hdim).mpr hd
  have hp : 0 < p := by
    dsimp [p]
    have hden : 0 < (d : ℝ) - 2 * s := by linarith
    positivity
  have hdpos : 0 < d := by exact_mod_cast hdim
  have hCpos : 0 < C := by
    dsimp [C]
    have hbase := complementInteractionConstant_pos hdpos s
    positivity
  have huMeas (n : ℕ) : Measurable (u n) := by
    dsimp [u, sobolevThresholdClip, levelPositivePart, clip]
    have habs : Measurable (fun x : Space d => |v x|) := by
      simpa only [Real.norm_eq_abs] using hvmeas.norm
    exact (((habs.sub_const _).max measurable_const).min measurable_const).max measurable_const
  have hmeas (n : ℕ) : Measurable (f n) := by
    dsimp [f]
    have habs : Measurable (fun x : Space d => |u n x|) := by
      simpa only [Real.norm_eq_abs] using (huMeas n).norm
    exact (habs.pow_const p).ennreal_ofReal
  have hlim (x : Space d) : Filter.Tendsto (fun n => f n x)
      Filter.atTop (nhds (g x)) := by
    have hclip := sobolevThresholdClip_tendsto_abs v x
    have habs := hclip.abs
    have hpow := (Real.continuous_rpow_const hp.le).tendsto (|v x|)
    have hcomp := hpow.comp (by simpa only [abs_abs] using habs)
    have hreal : Filter.Tendsto (fun n => |u n x| ^ p)
        Filter.atTop (nhds (|v x| ^ p)) := by
      simpa only [Function.comp_def, u] using hcomp
    exact ENNReal.tendsto_ofReal hreal
  have hbound (n : ℕ) : (∫⁻ x : Space d, f n x) ^ q ≤
      ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v := by
    have hε : 0 < (n + 1 : ℝ)⁻¹ := by positivity
    have hB : 0 ≤ (n + 1 : ℝ) := by positivity
    have huHs : MemHs s (u n) := sobolevThresholdClip_memHs s v hv hε.le hB
    have hEfin : (volume : Measure (Space d))
        {x | (n + 1 : ℝ)⁻¹ < |v x|} < ∞ :=
      measure_abs_superlevel_lt_top hv.1 hε
    have hsupport (x : Space d) (hx : u n x ≠ 0) :
        x ∈ {x | (n + 1 : ℝ)⁻¹ < |v x|} :=
      sobolevThresholdClip_support v hε.le hB hx
    have hBnd (x : Space d) : |u n x| ≤ (n + 1 : ℝ) :=
      sobolevThresholdClip_bound v hB x
    have h := bounded_sharp_moment_energy hs hd (u n) (huMeas n) huHs
      _ hEfin hsupport _ hBnd
    have henergy := sobolevThresholdClip_energy_le s v
      ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
    exact h.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hM (n : ℕ) : (∫⁻ x : Space d, f n x) ≤
      (ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v) ^ q⁻¹ := by
    apply (ENNReal.rpow_le_rpow_iff hq).mp
    rw [ENNReal.rpow_inv_rpow hq.ne']
    exact hbound n
  have hFatou : (∫⁻ x : Space d, g x) ≤
      Filter.liminf (fun n : ℕ => ∫⁻ x : Space d, f n x) Filter.atTop := by
    have h := lintegral_liminf_le (μ := (volume : Measure (Space d))) (u := Filter.atTop) hmeas
    have heq : (∫⁻ x : Space d,
        Filter.liminf (fun n : ℕ => f n x) Filter.atTop) =
        ∫⁻ x : Space d, g x := by
      apply lintegral_congr
      intro x
      exact (hlim x).liminf_eq
    simpa only [heq] using h
  have hlimbound : Filter.liminf (fun n : ℕ => ∫⁻ x : Space d, f n x)
      Filter.atTop ≤ (ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v) ^ q⁻¹ := by
    exact Filter.liminf_le_of_frequently_le
      ((Filter.Eventually.of_forall hM).frequently)
  have htarget := hFatou.trans hlimbound
  have hresult := ENNReal.rpow_le_rpow htarget hq.le
  rw [ENNReal.rpow_inv_rpow hq.ne'] at hresult
  exact hresult

/-- The sharp ENNReal critical moment estimate holds for every concrete
Hˢ function, independently of the chosen a.e. representative. -/
theorem sharp_moment_energy {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hv : MemHs s v) :
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    let q := 1 - 2 * s / (d : ℝ)
    (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q ≤
      ENNReal.ofReal (4 * (8 * 8 ^ ((2 * s / (d : ℝ)) / q)) *
        (2 / complementInteractionConstant d s)) *
        fractionalEnergy s Set.univ Set.univ v := by
  dsimp
  let w := hv.1.aemeasurable.mk v
  have hwmeas : Measurable w := hv.1.aemeasurable.measurable_mk
  have hwHs : MemHs s w := by
    refine ⟨(memLp_congr_ae hv.1.aemeasurable.ae_eq_mk).mp hv.1, ?_⟩
    simpa only [fractionalEnergy_congr_ae s Set.univ Set.univ
      hv.1.aemeasurable.ae_eq_mk] using hv.2
  have h := sharp_moment_energy_of_measurable hs hd w hwmeas hwHs
  have hmoment : (∫⁻ x : Space d,
      ENNReal.ofReal (|v x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))) =
      ∫⁻ x : Space d,
        ENNReal.ofReal (|w x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) := by
    apply lintegral_congr_ae
    filter_upwards [hv.1.aemeasurable.ae_eq_mk] with x hx
    rw [hx]
  rw [hmoment, fractionalEnergy_congr_ae s Set.univ Set.univ
    hv.1.aemeasurable.ae_eq_mk]
  exact h

/-- The critical ENNReal moment is exactly the square of the finite
critical Lᵖ seminorm for any L² measurable representative. -/
theorem critical_eLpNorm_sq_eq_moment {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hv : MemLp v 2 volume) :
    let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
    let q := 1 - 2 * s / (d : ℝ)
    (eLpNorm v (ENNReal.ofReal p) volume) ^ (2 : ℝ) =
      (∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p)) ^ q := by
  dsimp
  let p := 2 * (d : ℝ) / ((d : ℝ) - 2 * s)
  let q := 1 - 2 * s / (d : ℝ)
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith
  have hden : (0 : ℝ) < (d : ℝ) - 2 * s := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hpq : p * q = 2 := by
    dsimp [p, q]
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdim
    have hdene : (d : ℝ) - 2 * s ≠ 0 := ne_of_gt hden
    field_simp
  let pn : NNReal := ⟨p, hp.le⟩
  have hpn : pn ≠ 0 := by
    change (⟨p, hp.le⟩ : NNReal) ≠ 0
    simp [hp.ne']
  have hnorm : (eLpNorm v (pn : ENNReal) volume) ^ p =
      ∫⁻ x : Space d, ENNReal.ofReal (|v x| ^ p) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := pn) hpn
      hv.aestronglyMeasurable
    convert h using 1
    · rfl
    · apply lintegral_congr
      intro x
      simp only [Real.eNorm_eq_ofReal_abs, show (pn : ℝ) = p from rfl,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
  change (eLpNorm v (pn : ENNReal) volume) ^ (2 : ℝ) = _
  conv_lhs => rw [← hpq, ENNReal.rpow_mul, hnorm]

/-- The sharp fractional Sobolev embedding, with one positive constant
depending only on dimension and order, for every global Hˢ function. -/
theorem fractionalSobolev {d : ℕ}
    (s : ℝ) (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume) ^ 2 ≤
        ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v := by
  let q := 1 - 2 * s / (d : ℝ)
  let C := 4 * (8 * 8 ^ ((2 * s / (d : ℝ)) / q)) *
    (2 / complementInteractionConstant d s)
  have hdim : (0 : ℝ) < (d : ℝ) := by linarith [hs.1]
  have hdpos : 0 < d := by exact_mod_cast hdim
  have hC : 0 < C := by
    dsimp [C]
    have hbase := complementInteractionConstant_pos hdpos s
    positivity
  refine ⟨C, hC, ?_⟩
  intro v hv
  have hnorm := critical_eLpNorm_sq_eq_moment hs.1 hd v hv.1
  have hmoment := sharp_moment_energy hs.1 hd v hv
  have hbound : (eLpNorm v
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume) ^ 2 ≤
      ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v := by
    simpa only [C, q, ENNReal.rpow_two, ← hnorm] using hmoment
  have hfinite : (eLpNorm v
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume) ^ 2 < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2)
  have hnormfinite : eLpNorm v
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume < ∞ := by
    by_contra h
    have ht : eLpNorm v
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume = ∞ :=
      top_unique (le_of_not_gt h)
    simp [ht] at hfinite
  have hp : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2 * s) :=
    div_pos (mul_pos (by norm_num) hdim) (sub_pos.mpr hd)
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).2 hnormfinite, hbound⟩

/-- The finite real form of the sharp Sobolev estimate follows from its
ENNReal form and finite Hˢ energy. -/
theorem fractionalSobolev_real {d : ℕ}
    (s : ℝ) (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) volume).toReal ^ 2 ≤
        C * (fractionalEnergy s Set.univ Set.univ v).toReal := by
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev s hs hd
  refine ⟨C, hC, ?_⟩
  intro v hv
  obtain ⟨hLp, hBound⟩ := hSob v hv
  have hright : ENNReal.ofReal C * fractionalEnergy s Set.univ Set.univ v ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne
  have hreal := ENNReal.toReal_mono hright hBound
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] at hreal
  exact ⟨hLp, hreal⟩

end MathLeanDirichletHeatKernelBounds.Internal
