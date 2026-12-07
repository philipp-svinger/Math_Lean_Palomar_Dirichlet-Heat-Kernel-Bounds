/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The signed normal marginal of a smooth compact positive-half-space test
is an actual supported HsZero test on a positive one-dimensional ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

private theorem normalMarginal_dist (x y : Space 1) : dist x y = |x 0 - y 0| := by
  rw [PiLp.dist_eq_of_L2]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem normalMarginal_tangent_norm_le {d : ℕ}
    (ν : Space d) (hν : ‖ν‖ = 1) (z : TangentPlane ν) (t : ℝ) :
    ‖z‖ ≤ ‖(z : Space d) + t • ν‖ := by
  have hperp : ⟪(z : Space d), ν⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  have hsq : ‖(z : Space d) + t • ν‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [real_inner_smul_right, hperp, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs, Submodule.norm_coe]
  nlinarith only [hsq, sq_nonneg t, norm_nonneg z, norm_nonneg ((z : Space d) + t • ν)]

private theorem normalMarginal_sections_lipschitz {d : ℕ}
    (ν : Space d) (hν : ‖ν‖ = 1) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcompact : HasCompactSupport φ) :
    let Φ : Space 1 → ℝ := fun x => ∫ z : TangentPlane ν, φ ((z : Space d) + x 0 • ν)
    (∀ x : Space 1, Integrable (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν)) volume) ∧
      ∃ L : ℝ≥0, LipschitzWith L Φ := by
  classical
  dsimp only
  let Φ : Space 1 → ℝ := fun x => ∫ z : TangentPlane ν, φ ((z : Space d) + x 0 • ν)
  have hScompact : IsCompact (tsupport φ) := hcompact
  obtain ⟨R, hR⟩ := hScompact.isBounded.subset_ball (0 : Space d)
  let A : ℝ := |R| + 1
  let T : Set (TangentPlane ν) := ball 0 A
  have hsupp (x : Space 1) : Function.support
      (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν)) ⊆ T := by
    intro z hz
    have hw : ‖(z : Space d) + x 0 • ν‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hR (subset_tsupport φ hz)
    have hzn := normalMarginal_tangent_norm_le ν hν z (x 0)
    change dist z 0 < A
    rw [dist_zero_right]
    dsimp only [A]
    linarith only [hw, hzn, le_abs_self R]
  have hsectionCompact (x : Space 1) : HasCompactSupport
      (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : TangentPlane ν) A)
    intro z hz
    exact Function.notMem_support.mp (fun hn => hz (ball_subset_closedBall (hsupp x hn)))
  have hsections (x : Space 1) : Integrable
      (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν)) volume :=
    (hφ.continuous.comp (continuous_subtypeVal.add
      continuous_const)).integrable_of_hasCompactSupport
      (hsectionCompact x)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hφ (by simp)
  let V : ℝ≥0 := ⟨(volume T).toReal, ENNReal.toReal_nonneg⟩
  refine ⟨hsections, V * L, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcoordinate : |x 0 - y 0| ≤ dist x y := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - y) (0 : Fin 1))
  have hpoint (z : TangentPlane ν) :
      |φ ((z : Space d) + x 0 • ν) - φ ((z : Space d) + y 0 • ν)| ≤ (L : ℝ) * dist x y := by
    have hnormal : dist ((z : Space d) + x 0 • ν) ((z : Space d) + y 0 • ν) ≤ dist x y := by
      calc
        _ = |x 0 - y 0| := by
          rw [dist_eq_norm, show ((z : Space d) + x 0 • ν) - ((z : Space d) + y 0 • ν) =
            (x 0 - y 0) • ν by rw [sub_smul]; abel,
            norm_smul, Real.norm_eq_abs, hν, mul_one]
        _ ≤ _ := hcoordinate
    have h := (hL.dist_le_mul ((z : Space d) + x 0 • ν) ((z : Space d) + y 0 • ν)).trans
      (mul_le_mul_of_nonneg_left hnormal L.coe_nonneg)
    simpa only [Real.dist_eq] using h
  have hmajor : Integrable (T.indicator (fun _ : TangentPlane ν => (L : ℝ) * dist x y)) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have hpointMajor : ∀ᵐ (z : TangentPlane ν) ∂(volume : Measure (TangentPlane ν)),
      |φ ((z : Space d) + x 0 • ν) - φ ((z : Space d) + y 0 • ν)| ≤
        T.indicator (fun _ => (L : ℝ) * dist x y) z := by
    filter_upwards with z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      exact hpoint z
    · have hxzero : φ ((z : Space d) + x 0 • ν) = 0 :=
        Function.notMem_support.mp (fun hn => hz (hsupp x hn))
      have hyzero : φ ((z : Space d) + y 0 • ν) = 0 :=
        Function.notMem_support.mp (fun hn => hz (hsupp y hn))
      simp only [hxzero, hyzero, sub_self, abs_zero, indicator_of_notMem hz, le_refl]
  rw [Real.dist_eq]
  calc
    |Φ x - Φ y| = |∫ z : TangentPlane ν,
        φ ((z : Space d) + x 0 • ν) - φ ((z : Space d) + y 0 • ν)| := by
      rw [integral_sub (hsections x) (hsections y)]
    _ ≤ ∫ z : TangentPlane ν,
        |φ ((z : Space d) + x 0 • ν) - φ ((z : Space d) + y 0 • ν)| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν) - φ ((z : Space d) + y 0 • ν)))
    _ ≤ ∫ z : TangentPlane ν, T.indicator (fun _ => (L : ℝ) * dist x y) z :=
      integral_mono_ae ((hsections x).sub (hsections y)).abs hmajor hpointMajor
    _ = ((V * L : ℝ≥0) : ℝ) * dist x y := by
      have hVL : ((V * L : ℝ≥0) : ℝ) = (volume T).toReal * (L : ℝ) :=
        NNReal.coe_mul V L
      rw [hVL, integral_indicator measurableSet_ball, setIntegral_const]
      simp only [smul_eq_mul, Measure.real_def, T]
      ring

/-- The literal signed normal marginal is integrable on every tangent section,
globally Lipschitz, compactly supported and in Hs. It is represented by an
actual HsZero vector on one ball strictly inside the positive half-line. -/
theorem exists_normal_marginal_hsZero_test
    {d : ℕ} (_hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ν : Space d) (hν : ‖ν‖ = 1) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcompact : HasCompactSupport φ)
    (hsupport : tsupport φ ⊆ {x : Space d | 0 < ⟪x, ν⟫_ℝ}) :
    let Φ : Space 1 → ℝ := fun x => ∫ z : TangentPlane ν, φ ((z : Space d) + x 0 • ν)
    (∀ x : Space 1, Integrable (fun z : TangentPlane ν => φ ((z : Space d) + x 0 • ν)) volume) ∧
      ∃ L : ℝ≥0, LipschitzWith L Φ ∧ HasCompactSupport Φ ∧ MemHs s Φ ∧
        ∃ (a : Space 1) (r : ℝ), 0 < r ∧ ball a r ⊆ {x : Space 1 | 0 < x 0} ∧
          ∃ p : HsZero 1 s (ball a r),
            (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] Φ := by
  classical
  dsimp only
  let Φ : Space 1 → ℝ := fun x => ∫ z : TangentPlane ν, φ ((z : Space d) + x 0 • ν)
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  by_cases hempty : tsupport φ = ∅
  · have hφzero (x : Space d) : φ x = 0 := by
      apply Function.notMem_support.mp
      intro hx
      have hxt := subset_tsupport φ hx
      simp only [hempty, mem_empty_iff_false] at hxt
    have hΦzero (x : Space 1) : Φ x = 0 := by simp only [Φ, hφzero, integral_zero]
    have hΦfun : Φ = (0 : Space 1 → ℝ) := funext hΦzero
    have hΦcompact : HasCompactSupport Φ := by
      apply HasCompactSupport.intro (isCompact_singleton : IsCompact ({0} : Set (Space 1)))
      intro x _hx
      exact hΦzero x
    have hΦmem : MemHs s Φ := by
      rw [hΦfun]
      exact ⟨MemLp.zero, by simp [fractionalEnergy]⟩
    let a : Space 1 := e.symm 1
    have ha : a 0 = 1 := by
      change e (e.symm 1) = 1
      exact e.apply_symm_apply _
    have hball : ball a (1 / 2) ⊆ {x : Space 1 | 0 < x 0} := by
      intro x hx
      have habs : |x 0 - 1| < (1 / 2 : ℝ) := by
        simpa only [mem_ball, normalMarginal_dist, ha] using hx
      have hlo := (abs_lt.mp habs).1
      change (0 : ℝ) < x 0
      linarith only [hlo]
    refine ⟨?_, 0, ?_, hΦcompact, hΦmem, a, 1 / 2, by norm_num, hball,
      (0 : HsZero 1 s (ball a (1 / 2))), ?_⟩
    · intro x
      simp only [hφzero]
      exact integrable_zero _ _ _
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [hφzero, integral_zero, dist_self, NNReal.coe_zero, zero_mul, le_refl]
    · have hL2zero : Hs.toL2 s ((0 : HsZero 1 s (ball a (1 / 2))) : Hs 1 s) = 0 := by
        change Hs.toL2CLM s (0 : Hs 1 s) = 0
        exact map_zero _
      rw [hL2zero]
      exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (Space 1)))).trans
        (Filter.Eventually.of_forall fun x => (hΦzero x).symm)
  · obtain ⟨hsections, L, hLip⟩ := normalMarginal_sections_lipschitz ν hν φ hφ hcompact
    have hheight : Continuous (fun x : Space d => ⟪x, ν⟫_ℝ) := continuous_id.inner continuous_const
    have hScompact : IsCompact (tsupport φ) := hcompact
    have hnonempty : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hempty
    obtain ⟨xmin, hxmin, hmin⟩ := hScompact.exists_isMinOn hnonempty hheight.continuousOn
    obtain ⟨xmax, hxmax, hmax⟩ := hScompact.exists_isMaxOn hnonempty hheight.continuousOn
    let m : ℝ := ⟪xmin, ν⟫_ℝ
    let M : ℝ := ⟪xmax, ν⟫_ℝ
    have hm : 0 < m := hsupport hxmin
    have hmM : m ≤ M := hmin hxmax
    have hbounds (x : Space d) (hx : x ∈ tsupport φ) : m ≤ ⟪x, ν⟫_ℝ ∧ ⟪x, ν⟫_ℝ ≤ M :=
      ⟨hmin hx, hmax hx⟩
    have hnormal (z : TangentPlane ν) (t : ℝ) : ⟪(z : Space d) + t • ν, ν⟫_ℝ = t := by
      simpa only [tangentNormalMap_apply] using tangentNormalMap_inner_normal ν hν (z, t)
    have hΦbounds (x : Space 1) (hx : x ∈ Function.support Φ) : m ≤ x 0 ∧ x 0 ≤ M := by
      by_contra hnot
      apply hx
      change (∫ z : TangentPlane ν, φ ((z : Space d) + x 0 • ν)) = 0
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun z => by
        apply Function.notMem_support.mp
        intro hz
        have hb := hbounds _ (subset_tsupport φ hz)
        rw [hnormal] at hb
        exact hnot hb
    let K : Set (Space 1) := e.symm '' Icc m M
    have hKcompact : IsCompact K := isCompact_Icc.image e.symm.continuous
    have hΦsupport : Function.support Φ ⊆ K := by
      intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      change m ≤ x 0 ∧ x 0 ≤ M
      exact hΦbounds x hx
    have hΦcompact : HasCompactSupport Φ := by
      apply HasCompactSupport.intro hKcompact
      intro x hx
      exact Function.notMem_support.mp (fun hn => hx (hΦsupport hn))
    obtain ⟨B, hB⟩ := hΦcompact.exists_bound_of_continuous hLip.continuous
    have hΦLp : MemLp Φ 2 (volume : Measure (Space 1)) :=
      hΦcompact.memLp_of_bound hLip.continuous.measurable.aestronglyMeasurable B
        (Filter.Eventually.of_forall hB)
    have hΦmem : MemHs s Φ := memHs_of_supported_lipschitz (by norm_num : 0 < 1)
      hs0 hs1 Φ hLip.continuous.measurable hΦLp hLip
      (fun x => by simpa only [Real.norm_eq_abs] using hB x)
      K hKcompact.measurableSet hKcompact.measure_lt_top.ne hΦsupport
    let a : Space 1 := e.symm ((m + M) / 2)
    let r : ℝ := (M - m) / 2 + m / 4
    have ha : a 0 = (m + M) / 2 := by
      change e (e.symm ((m + M) / 2)) = _
      exact e.apply_symm_apply _
    have hr : 0 < r := by dsimp only [r]; linarith only [hm, hmM]
    have hball : ball a r ⊆ {x : Space 1 | 0 < x 0} := by
      intro x hx
      have habs : |x 0 - a 0| < r := by simpa only [mem_ball, normalMarginal_dist] using hx
      have hlo := (abs_lt.mp habs).1
      rw [ha] at hlo
      dsimp only [r] at hlo
      change (0 : ℝ) < x 0
      linarith only [hlo, hm]
    have hΦball : Function.support Φ ⊆ ball a r := by
      intro x hx
      obtain ⟨hxlo, hxhi⟩ := hΦbounds x hx
      have habs : |x 0 - a 0| ≤ (M - m) / 2 := by
        rw [ha, abs_le]
        constructor <;> linarith only [hxlo, hxhi]
      have hdist : |x 0 - a 0| < r := by dsimp only [r]; linarith only [habs, hm]
      simpa only [mem_ball, normalMarginal_dist] using hdist
    let p : HsZero 1 s (ball a r) := HsZero.ofMemHs_support s (ball a r) measurableSet_ball Φ
      hΦmem hΦball
    exact ⟨hsections, L, hLip, hΦcompact, hΦmem, a, r, hr, hball, p, Hs.ofMemHs_ae s Φ hΦmem⟩

end MathLeanDirichletHeatKernelBounds.Internal
