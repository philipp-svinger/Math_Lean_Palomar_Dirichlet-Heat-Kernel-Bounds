/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RescaledReversedKernelHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.Linarith

/-! Fitted forward and reversed charts up to the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set

/-- A physical backward cap contains a relative neighborhood of the
specified point, with its entire parent time interval inside the
evolution interval. -/
theorem dirichlet_closed_chart_fits
    {d : ℕ} {s a b R : ℝ} (_hs : 0 < s) (hR : 0 < R)
    (Ω : Set (Space d)) (z : SpaceTime d) (hz : z ∈ Ioc a b ×ˢ Ω)
    (hPast : R ^ (2 * s) < z.1 - a) :
    ∃ (t₀ : ℝ) (W : Set (SpaceTime d)),
      z.1 ≤ t₀ ∧ t₀ ≤ b ∧ backwardInterval s t₀ R ⊆ Ioo a b ∧
      IsOpen W ∧ z ∈ W ∧ W ∩ (Ioc a b ×ˢ Ω) ⊆
        Ioc (t₀ - (R * (1 / 2)) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball z.2 (R * (1 / 2))) := by
  let e := (R * (1 / 2)) ^ (2 * s)
  have he : 0 < e := Real.rpow_pos_of_pos (mul_pos hR (by norm_num)) _
  let t₀ := min b (z.1 + e / 2)
  have hzt₀ : z.1 ≤ t₀ := le_min hz.1.2 (by linarith only [he])
  have ht₀ : t₀ ≤ b := min_le_left _ _
  have hTime : backwardInterval s t₀ R ⊆ Ioo a b :=
    Ioo_subset_Ioo (by linarith only [hzt₀, hPast]) ht₀
  let f := if t₀ = b then b + 1 else t₀
  have hLeft : t₀ - e < z.1 := by
    have hMin := min_le_right b (z.1 + e / 2)
    linarith only [hMin, he]
  have hRight : z.1 < f := by
    by_cases ht : t₀ = b
    · simp only [f, ht, ite_true]
      exact hz.1.2.trans_lt (lt_add_of_pos_right _ zero_lt_one)
    · have hLt : z.1 + e / 2 < b := by
        by_contra! h
        exact ht (min_eq_left h)
      rw [show f = t₀ from ite_eq_right ht, show t₀ = z.1 + e / 2 from min_eq_right hLt.le]
      linarith only [he]
  let W := Ioo (t₀ - e) f ×ˢ ball z.2 (R * (1 / 2))
  refine ⟨t₀, W, hzt₀, ht₀, hTime, isOpen_Ioo.prod isOpen_ball,
    ⟨⟨hLeft, hRight⟩, mem_ball_self (mul_pos hR (by norm_num))⟩, ?_⟩
  intro w hw
  have hTop : w.1 ≤ t₀ := by
    by_cases ht : t₀ = b
    · exact hw.2.1.2.trans_eq ht.symm
    · have hwf : w.1 < f := hw.1.1.2
      simpa only [f, ht, ite_false] using hwf.le
  exact ⟨⟨hw.1.1.1, hTop⟩, hw.2.2, hw.1.2⟩

/-- The original Hölder region supplies the same fitted relative charts
for the forward kernel and its time reflection, with a spatial and later
time buffer for the reflected shifts. -/
theorem dirichlet_fitted_reflected_kernel_charts_exists
    {d : ℕ} {s σ upper a b : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (ha : 0 ≤ a) (hb : b ≤ 1) (a₀ b₀ : ℝ)
    (hReflLower : b ≤ a₀ + b₀) (hReflUpper : a₀ + b₀ - a ≤ 1)
    (Ω Ω' : Set (Space d)) (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S := Ioc a b ×ˢ Ω
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    ∀ z : SpaceTime d, z ∈ S →
      ∃ (t₀ R : ℝ) (hR : 0 < R) (W : Set (SpaceTime d)),
        R ≤ 1 ∧ backwardInterval s t₀ R ⊆ Ioo a b ∧
        IsHolderKernelOn s σ upper (cylinder s univ 1) (rescaleKernel K s t₀ z.2 R hR O) ∧
        IsHolderKernelOn s σ upper (cylinder s univ 1)
          (rescaleKernel (reverseKernel a₀ b₀ K) s t₀ z.2 R hR O) ∧
        IsOpen W ∧ z ∈ W ∧ W ∩ S ⊆
          Ioc (t₀ - (R * (1 / 2)) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball z.2 (R * (1 / 2))) := by
  intro S O z hz
  have hs₂ : 0 < 2 * s := by positivity
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hΩ' z.2 (hSub hz.2)
  let e := min (z.1 - a) ((1 - (a₀ + b₀ - z.1)) / 2)
  have hGap : 0 < 1 - (a₀ + b₀ - z.1) := by linarith only [hz.1.1, hReflUpper]
  have he : 0 < e := lt_min (sub_pos.mpr hz.1.1) (half_pos hGap)
  let R := min (min 1 (δ / 2)) ((e / 2) ^ (2 * s)⁻¹)
  have hR : 0 < R :=
    lt_min (lt_min one_pos (half_pos hδ)) (Real.rpow_pos_of_pos (half_pos he) _)
  have hR₁ : R ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hRδ : R ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hRpow : R ^ (2 * s) < e := by
    have h := Real.rpow_le_rpow hR.le (min_le_right (min 1 (δ / 2)) ((e / 2) ^ (2 * s)⁻¹)) hs₂.le
    rw [Real.rpow_inv_rpow (half_pos he).le hs₂.ne'] at h
    exact h.trans_lt (half_lt_self he)
  have hBallBig : ball z.2 (2 * R) ⊆ Ω' :=
    (ball_subset_ball (by linarith only [hRδ])).trans hBall
  have hBallR : ball z.2 R ⊆ Ω' :=
    (ball_subset_ball (by linarith only [hR])).trans hBallBig
  obtain ⟨t₀, W, hzt₀, ht₀, hTime, hW, hzW, hCover⟩ :=
    dirichlet_closed_chart_fits hs hR Ω z hz (hRpow.trans_le (min_le_left _ _))
  have hForward : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ z.2 R) K := by
    intro t x y hx hy hxy τ hτ w hw
    have htx := hTime hx.1
    have hty := hTime hy.1
    exact hKH t x y ⟨⟨ha.trans_lt htx.1, htx.2.trans_le hb⟩, hBallR hx.2.2⟩
      ⟨⟨ha.trans_lt hty.1, hty.2.trans_le hb⟩, hBallR hy.2.2⟩ hxy τ hτ w hw
  have hNormalized : IsHolderKernelOn s σ upper (cylinder s univ 1)
      (rescaleKernel K s t₀ z.2 R hR O) := by
    have h := IsHolderKernelOn.rescale hForward hs hσ hupper t₀ z.2 R hR hR₁ O
    rw [spacetimeAffine_preimage_cylinder] at h
    simpa only [cylinder, univ_inter, Real.one_rpow] using h
  have hFuture : Ioo (a₀ + b₀ - t₀) (a₀ + b₀ - t₀ + 2 * R ^ (2 * s)) ⊆ Ioo 0 1 := by
    have hMax := hRpow.trans_le (min_le_right (z.1 - a) ((1 - (a₀ + b₀ - z.1)) / 2))
    exact Ioo_subset_Ioo (by linarith only [hReflLower, ht₀]) (by linarith only [hzt₀, hMax])
  have hReverse := rescaled_reversed_kernel_holder_on_unit_cylinder hs hσ hupper hKH
    hR hR₁ hFuture hBallBig O
  exact ⟨t₀, R, hR, W, hR₁, hTime, hNormalized, hReverse, hW, hzW, hCover⟩

/-- Fitted charts for an interval and its reflection at the same endpoints. -/
theorem dirichlet_fitted_kernel_charts_exists
    {d : ℕ} {s σ upper a b : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (ha : 0 ≤ a) (hb : b ≤ 1) (Ω Ω' : Set (Space d)) (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S := Ioc a b ×ˢ Ω
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    ∀ z : SpaceTime d, z ∈ S →
      ∃ (t₀ R : ℝ) (hR : 0 < R) (W : Set (SpaceTime d)),
        R ≤ 1 ∧ backwardInterval s t₀ R ⊆ Ioo a b ∧
        IsHolderKernelOn s σ upper (cylinder s univ 1) (rescaleKernel K s t₀ z.2 R hR O) ∧
        IsHolderKernelOn s σ upper (cylinder s univ 1)
          (rescaleKernel (reverseKernel a b K) s t₀ z.2 R hR O) ∧
        IsOpen W ∧ z ∈ W ∧ W ∩ S ⊆
          Ioc (t₀ - (R * (1 / 2)) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball z.2 (R * (1 / 2))) :=
  dirichlet_fitted_reflected_kernel_charts_exists hs hσ hupper ha hb a b
    (by linarith only [ha]) (by linarith only [hb]) Ω Ω' hΩ' hSub K hKH

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
