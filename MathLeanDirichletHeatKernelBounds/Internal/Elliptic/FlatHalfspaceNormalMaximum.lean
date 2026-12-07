/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceTangentialDifference
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryWeightedInteriorLowerBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailNormalization
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConstantPhysicalData
import Mathlib.Topology.Order.Compact

/-! The maximum principle for profiles depending on the normal coordinate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A normal profile with nonpositive exterior and nonpositive large heights
is nonpositive everywhere. A positive maximum would give a nonnegative
harmonic profile with positive weighted mass vanishing at an interior point. -/
theorem flat_halfspace_normal_nonpos_of_large_height_nonpos
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huTail : weightedTailNorm s u < ∞)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (huNormal : ∀ x, u x = u ((inner ℝ x ν) • ν))
    (huExt : ∀ x, inner ℝ x ν ≤ 0 → u x ≤ 0)
    (huFar : ∀ᶠ t : ℝ in atTop, u (t • ν) ≤ 0) : ∀ x, u x ≤ 0 := by
  have hHeight (t : ℝ) : inner ℝ (t • ν) ν = t := by
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp huFar
  let R := max 1 R₀
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  let f : ℝ → ℝ := fun t => u (t • ν)
  have hf : Continuous f := hu.comp (continuous_id.smul continuous_const)
  obtain ⟨t, ht, hMax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, le_rfl, hR⟩ hf.continuousOn
  intro x
  by_contra! hx
  let x₀ := t • ν
  let M := u x₀
  have hOutside (q : ℝ) (hq : q ∉ Icc (0 : ℝ) R) : u (q • ν) ≤ 0 := by
    by_cases hq₀ : 0 ≤ q
    · have hqR : R ≤ q := (lt_of_not_ge (fun h => hq ⟨hq₀, h⟩)).le
      exact hR₀ q ((le_max_right _ _).trans hqR)
    · exact huExt (q • ν) ((hHeight q).le.trans (le_of_not_ge hq₀))
  have hM : 0 < M := by
    let q := inner ℝ x ν
    have hqx : f q = u x := (huNormal x).symm
    have hq : q ∈ Icc (0 : ℝ) R := by
      by_contra h
      exact (not_le_of_gt hx) (hqx ▸ hOutside q h)
    exact hx.trans_le (hqx ▸ hMax hq)
  have ht₀ : 0 < t := by
    by_contra! h
    exact (not_le_of_gt hM) (huExt x₀ ((hHeight t).le.trans h))
  have hGlobal (y : Space d) : u y ≤ M := by
    let q := inner ℝ y ν
    have hqy : f q = u y := (huNormal y).symm
    by_cases hq : q ∈ Icc (0 : ℝ) R
    · exact hqy ▸ hMax hq
    · exact hqy ▸ (hOutside q hq).trans hM.le
  let g : Space d → ℝ := fun y => 1 * M + (-1) * u y
  have hConstLocal (L : ℝ) (_ : 0 < L) :
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (fun _ => M) := by
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball 0 L)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    refine ⟨aemeasurable_const, memLp_const M, ?_⟩
    simp [fractionalEnergy]
  have hConstTail : weightedTailNorm s (fun _ : Space d => M) < ∞ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 M hs le_rfl (by linarith)
      hM.le aemeasurable_const
    exact Eventually.of_forall fun _ => by
      simp only [abs_of_pos hM, Real.rpow_zero, mul_one, le_rfl]
  obtain ⟨hg, hgLocal, hgTail⟩ := natural_local_energy_linear_combination (fun _ => M) u
    continuous_const hu hConstLocal huLocal hConstTail huTail 1 (-1)
  have hgNonneg (y : Space d) : 0 ≤ g y := by
    simpa only [g, one_mul, neg_one_mul, ← sub_eq_add_neg] using sub_nonneg.mpr (hGlobal y)
  have hgForm (L : ℝ) (hL : 0 < L)
      (p : HsZero d s (ball (0 : Space d) L ∩ {y | 0 < inner ℝ y ν})) :
      energyForm (fun _ : ℝ => K₀) 0 g (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hH : IsOpen {y : Space d | 0 < inner ℝ y ν} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have he := natural_energyForm_linear_combination hd hs hK hlower hupper 0
      (fun _ => M) u continuous_const hu hConstLocal huLocal hConstTail huTail _
      (isBounded_ball.subset inter_subset_left) (measurableSet_ball.inter hH.measurableSet)
      p 1 (-1)
    simpa only [g, Variational.energyForm_const_left_eq_zero, huForm L hL p, mul_zero, add_zero]
      using he
  let v : Space d → ℝ := fun y => g (y + x₀)
  obtain ⟨hv, hvLocal, hvTail⟩ :=
    natural_stationary_shift_carrier hd hs g hg hgLocal hgTail x₀
  have hv₀ : v 0 = 0 := by simp only [v, zero_add, g, M, one_mul, neg_one_mul, add_neg_cancel]
  let ρ := min (1 / 4 : ℝ) (t / 4)
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos ht₀ (by norm_num))
  have hρone : ρ ≤ 1 / 4 := min_le_left _ _
  have hρt : ρ ≤ t / 4 := min_le_right _ _
  obtain ⟨C, _, hLower⟩ := elliptic_natural_stationary_weighted_interior_lower_bound_exists
    hd hs hs₁ hlower hupper ρ hρ hρone
  have hShift (p : HsZero d s (ball (0 : Space d) (2 * ρ))) :
      energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hBall : ball x₀ (2 * ρ) ⊆ ball (0 : Space d) (‖x₀‖ + 2 * ρ + 1) ∩
        {y | 0 < inner ℝ y ν} := by
      intro y hy
      have hdist : ‖y - x₀‖ < 2 * ρ := by
        simpa only [mem_ball, dist_eq_norm] using hy
      have htri := norm_add_le (y - x₀) x₀
      rw [sub_add_cancel] at htri
      have hip := abs_real_inner_le_norm (y - x₀) ν
      rw [hν, mul_one, inner_sub_left, hHeight] at hip
      exact ⟨mem_ball.mpr (by rw [dist_zero_right]; linarith only [htri, hdist]),
        by
          change 0 < inner ℝ y ν
          linarith only [neg_le_of_abs_le hip, hdist, hρt, hρ]⟩
    have hSub : ball (0 : Space d) (2 * ρ) ⊆ (fun y => y + x₀) ⁻¹' ball x₀ (2 * ρ) := by
      intro y hy
      simpa only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hy
    exact natural_stationary_shift_form_on_subset hd hs hlower hupper K₀ hK htrans x₀ g hg
      hgLocal hgTail isBounded_ball measurableSet_ball hSub
      (energyForm_harmonic_on_subdomain hBall (hgForm _ (by positivity))) p
  have hVposPoint : 0 < v (-x₀) := by
    have hu₀ : u 0 ≤ 0 := huExt 0 (by simp only [inner_zero_left, le_rfl])
    change 0 < g (-x₀ + x₀)
    simp only [neg_add_cancel, g, one_mul, neg_one_mul]
    linarith only [hM, hu₀]
  have htPos := weightedTailNorm_toReal_pos_of_continuous_pos s v hv hvTail (-x₀) hVposPoint
  have hLE := hLower 0 (by simp only [norm_zero]; norm_num) K₀ hK v hv hvLocal hvTail
    hShift (Eventually.of_forall fun y => hgNonneg (y + x₀)) 0 (mem_ball_self hρ)
  rw [hv₀, mul_zero] at hLE
  exact (not_le_of_gt htPos) hLE

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
