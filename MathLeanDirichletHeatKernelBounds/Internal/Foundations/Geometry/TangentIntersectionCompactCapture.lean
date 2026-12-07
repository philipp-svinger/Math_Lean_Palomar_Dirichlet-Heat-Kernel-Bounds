/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts

/-! Compact capture for the curved and tangent intersection and its half-space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Filter Metric Set
open scoped InnerProductSpace Topology

private theorem compact_tangent_positive_margin
    {d : ℕ} (A : Set (Space d)) (hA : IsCompact A) (f : Space d → ℝ)
    (hf : Continuous f) (hPos : ∀ x ∈ A, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, δ ≤ f x := by
  by_cases hNonempty : A.Nonempty
  · obtain ⟨x, hx, hMin⟩ := hA.exists_isMinOn hNonempty hf.continuousOn
    exact ⟨f x, hPos x hx, fun _ hy => hMin hy⟩
  · exact ⟨1, one_pos, fun x hx => (hNonempty ⟨x, hx⟩).elim⟩

/-- Compact subsets on either strict side of the limiting tangent plane
are eventually captured or excluded by the two actual domains. The
positive-side comparison uses the uniform C¹,α remainder on the curved side. -/
theorem tangent_intersections_eventual_compact_capture
    {d : ℕ} {Ω : Set (Space d)} {α R₀ C : ℝ}
    (hα : 0 < α) (hR₀ : 0 < R₀) (hC : 0 ≤ C)
    (z : ℕ → Space d) (c : ∀ n, TangentIntersectionChart Ω (z n) α R₀ C)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrLim : Tendsto r atTop (𝓝 0))
    (ν : Space d) (hνLim : Tendsto (fun n => (c n).normal) atTop (𝓝 ν)) :
    let H (n : ℕ) : Set (Space d) := {x | 0 < inner ℝ x (c n).normal}
    let D (n : ℕ) : Set (Space d) := {x | z n + r n • x ∈ Ω} ∩ H n
    (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ D n ∧ A ⊆ H n) ∧
    (∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (D n)ᶜ ∧ A ⊆ (H n)ᶜ) := by
  intro H D
  have hDot (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x : Space d, ‖x‖ ≤ R →
        |inner ℝ x (c n).normal - inner ℝ x ν| ≤ δ / 2 := by
    have hBall : ball ν (δ / (2 * R)) ∈ 𝓝 ν := ball_mem_nhds _ (by positivity)
    filter_upwards [hνLim.eventually hBall] with n hn x hx
    have hnNorm : ‖(c n).normal - ν‖ ≤ δ / (2 * R) :=
      by simpa only [mem_ball, dist_eq_norm] using
        (mem_ball.mp hn : dist (c n).normal ν < δ / (2 * R)).le
    rw [← inner_sub_right]
    calc
      |inner ℝ x ((c n).normal - ν)| ≤ ‖x‖ * ‖(c n).normal - ν‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ R * (δ / (2 * R)) := mul_le_mul hx hnNorm (norm_nonneg _) hR.le
      _ = δ / 2 := by field_simp [hR.ne']
  constructor
  · intro A hA hInside
    obtain ⟨R, hR, hA_R⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_tangent_positive_margin A hA (fun x => inner ℝ x ν)
      (continuous_id.inner continuous_const) hInside
    have hFit : ∀ᶠ n in atTop, r n * R < R₀ :=
      (hrLim.eventually_lt_const (div_pos hR₀ hR)).mono fun _ h => (lt_div_iff₀ hR).mp h
    have hError : Tendsto (fun n => C * R ^ (1 + α) * (r n) ^ α) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero hα).const_mul (C * R ^ (1 + α))
    filter_upwards [hDot R δ hR hδ, hFit,
      hError.eventually_lt_const (half_pos hδ)] with n hShift hFitN hErrN
    have hOne (x : Space d) (hx : x ∈ A) : x ∈ D n := by
      have hxNorm := (mem_ball_zero_iff.mp (hA_R hx)).le
      have hEst := (abs_le.mp (hShift x hxNorm)).1
      have hPos : δ / 2 ≤ inner ℝ x (c n).normal := by
        linarith only [hEst, hMargin x hx]
      have hH : x ∈ H n := (half_pos hδ).trans_le hPos
      have hNorm : ‖r n • x‖ = r n * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hr n).le]
      have hRnorm : ‖r n • x‖ ≤ r n * R := hNorm.trans_le
        (mul_le_mul_of_nonneg_left hxNorm (hr n).le)
      have hxR : r n • x ∈ ball (0 : Space d) R₀ :=
        mem_ball_zero_iff.mpr (hRnorm.trans_lt hFitN)
      have hRem : |(c n).graph (r n • x) - (c n).tangent (r n • x)| < r n * (δ / 2) := by
        refine ((c n).remainder_le _ hxR).trans_lt ?_
        calc
          C * ‖r n • x‖ ^ (1 + α) ≤ C * (r n * R) ^ (1 + α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hRnorm (by positivity)) hC
          _ = r n * (C * R ^ (1 + α) * (r n) ^ α) := by
            rw [Real.mul_rpow (hr n).le hR.le, Real.rpow_add (hr n), Real.rpow_one]
            ring
          _ < _ := mul_lt_mul_of_pos_left hErrN (hr n)
      have hLin : r n * (δ / 2) ≤
          inner ℝ (r n • x) (c n).chartNormal - (c n).tangent (r n • x) := by
        rw [(c n).tangent_height, real_inner_smul_left]
        calc
          _ ≤ r n * inner ℝ x (c n).normal := mul_le_mul_of_nonneg_left hPos (hr n).le
          _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (hr n).le ((half_pos hδ).le.trans hPos))
            (c n).one_le_normalScale
      have hxSmall : r n • x ∈ ball (0 : Space d) (4 * R₀) :=
        ball_subset_ball (by linarith only [hR₀]) hxR
      refine ⟨((c n).mem_iff _ hxSmall).mpr ?_, hH⟩
      have hp := (le_abs_self ((c n).graph (r n • x) - (c n).tangent (r n • x))).trans_lt hRem
      linarith only [hp, hLin]
    exact ⟨hOne, fun x hx => (hOne x hx).2⟩
  · intro A hA hOutside
    obtain ⟨R, hR, hA_R⟩ := hA.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
    obtain ⟨δ, hδ, hMargin⟩ := compact_tangent_positive_margin A hA (fun x => -inner ℝ x ν)
      (continuous_id.inner continuous_const).neg (fun x hx => neg_pos.mpr (hOutside hx))
    filter_upwards [hDot R δ hR hδ] with n hShift
    have hOne (x : Space d) (hx : x ∈ A) : x ∉ H n := by
      have hxNorm := (mem_ball_zero_iff.mp (hA_R hx)).le
      have hEst := (abs_le.mp (hShift x hxNorm)).2
      intro hPos
      have hPos' : 0 < inner ℝ x (c n).normal := hPos
      linarith only [hEst, hPos', hMargin x hx, hδ]
    exact ⟨fun x hx h => hOne x hx h.2, hOne⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
