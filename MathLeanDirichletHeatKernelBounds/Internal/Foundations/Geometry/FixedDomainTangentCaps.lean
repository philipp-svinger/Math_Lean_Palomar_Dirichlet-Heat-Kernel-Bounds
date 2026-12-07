/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Rescalings of the fixed domain capture compact subsets of both tangent sides. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped InnerProductSpace Topology

private theorem normal_derivative_eq_inner
    {d : ℕ} (L : Space d →L[ℝ] ℝ) (ν : Space d) (hν : ‖ν‖ = 1)
    (hKer : ∀ x : Space d, inner ℝ ν x = 0 ↔ L x = 0) (x : Space d) :
    L x = L ν * inner ℝ x ν := by
  have hNormal : inner ℝ ν (x - inner ℝ x ν • ν) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    simp only [one_pow, mul_one, real_inner_comm ν x, sub_self]
  have h := (hKer _).1 hNormal
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h.trans (mul_comm _ _)

/-- A single inward normal for the fixed physical domain controls both sides
of every dilated bounded cap, uniformly outside any prescribed tangent strip. -/
theorem exists_fixed_domain_inward_normal_for_tangent_caps
    {d : ℕ} {α : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hOrigin : (0 : Space d) ∈ frontier Ω) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧
      ∀ R δ : ℝ, 0 < R → 0 < δ → ∃ r₀ > 0,
        ∀ r : ℝ, 0 < r → r < r₀ → ∀ x : Space d, ‖x‖ ≤ R →
        (δ ≤ inner ℝ x ν → r • x ∈ Ω) ∧
        (inner ℝ x ν ≤ -δ → r • x ∉ Ω) := by
  obtain ⟨ρR, hρR, ρ, _, hρ₀, hρreg, hSide, hDer⟩ :=
    IsC1AlphaDomain.exists_local_defining_data hΩ (0 : Space d) hOrigin
  let L := fderiv ℝ ρ (0 : Space d)
  obtain ⟨ν, hν, hLν, hKer⟩ := exists_oriented_normal ρ 0 hρreg
  refine ⟨ν, hν, ?_⟩
  intro R δ hR hδ
  let ε := (-L ν) * δ / (2 * R)
  have hε : 0 < ε := div_pos (mul_pos (neg_pos.mpr hLν) hδ) (mul_pos (by norm_num) hR)
  have hNear : ∀ᶠ y in 𝓝 (0 : Space d), |ρ y - L y| ≤ ε * ‖y‖ := by
    simpa only [hρ₀, sub_zero, Real.norm_eq_abs, L] using hDer.hasFDerivAt.isLittleO.def hε
  obtain ⟨r₁, hr₁, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let a := min ρR r₁
  let r₀ := a / R
  have ha : 0 < a := lt_min hρR hr₁
  refine ⟨r₀, div_pos ha hR, ?_⟩
  intro r hr hsmall x hx
  have hra : r * R < a := (lt_div_iff₀ hR).mp hsmall
  have hsize : ‖r • x‖ ≤ r * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hx hr.le
  have hmem (T : ℝ) (hT : a ≤ T) : r • x ∈ ball (0 : Space d) T :=
    mem_ball_zero_iff.mpr ((hsize.trans_lt hra).trans_le hT)
  have hErr := hBall (hmem r₁ (min_le_right _ _))
  change |ρ (r • x) - L (r • x)| ≤ ε * ‖r • x‖ at hErr
  have hErr' : |ρ (r • x) - r * (L ν * inner ℝ x ν)| ≤ r * ((-L ν) * δ / 2) := by
    rw [← normal_derivative_eq_inner L ν hν hKer x, ← smul_eq_mul, ← map_smul]
    calc
      _ ≤ ε * ‖r • x‖ := hErr
      _ ≤ ε * (r * R) := mul_le_mul_of_nonneg_left hsize hε.le
      _ = _ := by dsimp only [ε]; field_simp
  have hSign := hSide (r • x) (hmem ρR (min_le_left _ _))
  have hGap : 0 < r * ((-L ν) * δ / 2) :=
    mul_pos hr (div_pos (mul_pos (neg_pos.mpr hLν) hδ) (by norm_num))
  constructor
  · intro hIn
    apply hSign.mpr
    have hLin := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hIn hLν.le) hr.le
    linarith only [(abs_le.mp hErr').2, hLin, hGap]
  · intro hOut hMem
    have hLin := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hOut hLν.le) hr.le
    linarith only [(abs_le.mp hErr').1, hLin, hGap, hSign.mp hMem]

private theorem compact_positive_uniform_margin
    {d : ℕ} (A : Set (Space d)) (hA : IsCompact A)
    (f : Space d → ℝ) (hf : Continuous f) (hPos : ∀ x ∈ A, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, δ ≤ f x := by
  by_cases hn : A.Nonempty
  · obtain ⟨x, hx, hm⟩ := hA.exists_isMinOn hn hf.continuousOn
    exact ⟨f x, hPos x hx, fun _ hy => hm hy⟩
  · exact ⟨1, one_pos, fun x hx => (hn ⟨x, hx⟩).elim⟩

/-- Compact tests in the inward half-space are eventually captured by every
fixed cap containing their support. Compact exterior subsets are excluded. -/
theorem exists_fixed_domain_tangent_compact_capture
    {d : ℕ} {α : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hOrigin : (0 : Space d) ∈ frontier Ω) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧
      ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
          ∀ᶠ n in atTop, A ⊆ {x | r n • x ∈ Ω}) ∧
        (∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
          ∀ᶠ n in atTop, A ⊆ {x | r n • x ∉ Ω}) := by
  obtain ⟨ν, hν, hCaps⟩ := exists_fixed_domain_inward_normal_for_tangent_caps hΩ hOrigin
  refine ⟨ν, hν, fun r hr hLim => ⟨?_, ?_⟩⟩
  · intro A hA hInner
    obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_positive_uniform_margin A hA (fun x => inner ℝ x ν)
      (continuous_id.inner continuous_const) hInner
    obtain ⟨r₀, hr₀, hCapture⟩ := hCaps R δ hR hδ
    filter_upwards [hLim.eventually_lt_const hr₀] with n hn x hx
    exact (hCapture (r n) (hr n) hn x (mem_ball_zero_iff.mp (hAR hx)).le).1 (hMargin x hx)
  · intro A hA hOuter
    obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_positive_uniform_margin A hA (fun x => -inner ℝ x ν)
      (continuous_id.inner continuous_const).neg (fun x hx => neg_pos.mpr (hOuter hx))
    obtain ⟨r₀, hr₀, hCapture⟩ := hCaps R δ hR hδ
    filter_upwards [hLim.eventually_lt_const hr₀] with n hn x hx
    exact (hCapture (r n) (hr n) hn x (mem_ball_zero_iff.mp (hAR hx)).le).2
      (le_neg.mp (hMargin x hx))

/-- A strict derivative at the limiting center controls the domain after
rescaling about any converging boundary centers. The difference is taken
between the shifted point and the moving boundary center. -/
theorem exists_moving_boundary_tangent_compact_capture
    {d : ℕ} {α : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) {z : Space d} (hz : z ∈ frontier Ω) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧
      ∀ (c : ℕ → Space d), (∀ n, c n ∈ frontier Ω) → Tendsto c atTop (𝓝 z) →
      ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
          ∀ᶠ n in atTop, A ⊆ {x | c n + r n • x ∈ Ω}) ∧
        (∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
          ∀ᶠ n in atTop, A ⊆ {x | c n + r n • x ∉ Ω}) := by
  obtain ⟨R₀, hR₀, ρ, hDiff, _, hReg, _, hSide⟩ := hΩ.2.2 z hz
  let L := fderiv ℝ ρ z
  have hStrict : HasStrictFDerivAt ρ L z :=
    (hDiff.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR₀))).hasStrictFDerivAt_fderiv
      (by decide)
  obtain ⟨ν, hν, hLν, hKer⟩ := exists_oriented_normal ρ z hReg
  have hZero (w : Space d) (hw : w ∈ frontier Ω) (hwb : w ∈ ball z R₀) : ρ w = 0 := by
    have hUpper : ρ w ≤ 0 := by
      let : NeBot (𝓝[Ω] w) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hw)
      have hLimit : Tendsto ρ (𝓝[Ω] w) (𝓝 (ρ w)) :=
        ((hDiff.continuousOn.continuousAt (isOpen_ball.mem_nhds hwb)).tendsto).mono_left
          nhdsWithin_le_nhds
      apply le_of_tendsto hLimit
      filter_upwards [self_mem_nhdsWithin,
        (show ball z R₀ ∈ 𝓝[Ω] w from nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwb))]
        with y hy hyb
      exact ((hSide y hyb).mp hy).le
    have hLower : 0 ≤ ρ w := by
      apply le_of_not_gt
      intro hNeg
      have hw' := hw
      rw [hΩ.1.frontier_eq] at hw'
      exact hw'.2 ((hSide w hwb).mpr hNeg)
    exact le_antisymm hUpper hLower
  refine ⟨ν, hν, ?_⟩
  intro c hc hcLim r hr hrLim
  have hBound (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x : Space d, ‖x‖ ≤ R →
        (δ ≤ inner ℝ x ν → c n + r n • x ∈ Ω) ∧
        (inner ℝ x ν ≤ -δ → c n + r n • x ∉ Ω) := by
    let ε := (-L ν) * δ / (2 * R)
    have hL : L ν < 0 := hLν
    have hε : 0 < ε := div_pos (mul_pos (neg_pos.mpr hL) hδ) (mul_pos (by norm_num) hR)
    have hNear := hStrict.isLittleO.def hε
    rw [nhds_prod_eq] at hNear
    obtain ⟨U, hU, V, hV, hRem⟩ := Filter.mem_prod_iff.mp hNear
    obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp hV
    let η := min (min a b) R₀ / 2
    have hη : 0 < η := half_pos (lt_min (lt_min ha hb) hR₀)
    have hη₂ : 2 * η = min (min a b) R₀ := by dsimp only [η]; ring
    have hηa : 2 * η ≤ a := by rw [hη₂]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hηb : 2 * η ≤ b := by rw [hη₂]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hηR : 2 * η ≤ R₀ := by rw [hη₂]; exact min_le_right _ _
    filter_upwards [hcLim.eventually (ball_mem_nhds z hη),
      hrLim.eventually_lt_const (div_pos hη hR)] with n hcn hrn x hx
    have hcDist : dist (c n) z < η := mem_ball.mp hcn
    have hrη : r n * R < η := (lt_div_iff₀ hR).mp hrn
    have hDist : dist (c n + r n • x) (c n) = r n * ‖x‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr n).le]
    have hShift : dist (c n + r n • x) z < 2 * η := by
      have hStep : r n * ‖x‖ < η :=
        (mul_le_mul_of_nonneg_left hx (hr n).le).trans_lt hrη
      have hT := dist_triangle (c n + r n • x) (c n) z
      rw [hDist] at hT
      linarith only [hT, hStep, hcDist]
    have hCsmall : c n ∈ ball z R₀ :=
      mem_ball.mpr (hcDist.trans_le (by linarith only [hη.le, hηR]))
    have hShiftSmall : c n + r n • x ∈ ball z R₀ := mem_ball.mpr (hShift.trans_le hηR)
    have hResidual := hRem (show (c n + r n • x, c n) ∈ U ×ˢ V from
      ⟨haU (mem_ball.mpr (hShift.trans_le hηa)),
        hbV (mem_ball.mpr (hcDist.trans_le (by linarith only [hη.le, hηb])))⟩)
    change ‖ρ (c n + r n • x) - ρ (c n) - L (c n + r n • x - c n)‖ ≤
      ε * ‖c n + r n • x - c n‖ at hResidual
    rw [hZero (c n) (hc n) hCsmall, sub_zero, add_sub_cancel_left, map_smul, smul_eq_mul,
      normal_derivative_eq_inner L ν hν hKer, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg (hr n).le] at hResidual
    have hErr : ε * (r n * ‖x‖) ≤ r n * ((-L ν) * δ / 2) := by
      have hεR : ε * R = (-L ν) * δ / 2 := by dsimp only [ε]; field_simp [hR.ne']
      calc
        ε * (r n * ‖x‖) ≤ ε * (r n * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (hr n).le) hε.le
        _ = _ := by rw [← hεR]; ring
    have hAbs := abs_le.mp (hResidual.trans hErr)
    constructor
    · intro hInner
      have hLin := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonpos_left hInner hL.le) (hr n).le
      apply (hSide _ hShiftSmall).mpr
      calc
        ρ (c n + r n • x) ≤ r n * (L ν * δ / 2) := by linarith only [hAbs.2, hLin]
        _ < 0 := mul_neg_of_pos_of_neg (hr n)
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hL hδ) (by norm_num))
    · intro hInner hx'
      have hLin := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonpos_left hInner hL.le) (hr n).le
      have hρ : 0 ≤ ρ (c n + r n • x) := by
        calc
          0 ≤ r n * ((-L ν) * δ / 2) :=
            mul_nonneg (hr n).le (div_nonneg (mul_nonneg (neg_nonneg.mpr hL.le) hδ.le)
              (by norm_num))
          _ ≤ _ := by linarith only [hAbs.1, hLin]
      exact hρ.not_gt ((hSide _ hShiftSmall).mp hx')
  refine ⟨?_, ?_⟩
  · intro A hA hInner
    obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_positive_uniform_margin A hA (fun x => inner ℝ x ν)
      (continuous_id.inner continuous_const) hInner
    filter_upwards [hBound R δ hR hδ] with n hn x hx
    exact (hn x (mem_ball_zero_iff.mp (hAR hx)).le).1 (hMargin x hx)
  · intro A hA hOuter
    obtain ⟨R, hR, hAR⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_positive_uniform_margin A hA (fun x => -inner ℝ x ν)
      (continuous_id.inner continuous_const).neg (fun x hx => neg_pos.mpr (hOuter hx))
    filter_upwards [hBound R δ hR hδ] with n hn x hx
    exact (hn x (mem_ball_zero_iff.mp (hAR hx)).le).2 (le_neg.mp (hMargin x hx))


end MathLeanDirichletHeatKernelBounds.Internal
