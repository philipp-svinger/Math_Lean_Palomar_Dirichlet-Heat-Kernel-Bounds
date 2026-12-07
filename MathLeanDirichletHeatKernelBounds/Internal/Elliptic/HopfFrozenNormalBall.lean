/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfFrozenAffineBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfStationaryNormalLower
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundedHarmonicContinuousRepresentative

/-! The sharp lower bound on an interior ball for the actual frozen barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational DomainClosing
open scoped ENNReal

/-- The frozen parabolic solution with the exact indicator exterior and
initial data dominates the normal depth power throughout a small interior
ball on the later half-radius time interval. The same parabolic lift and
closed trace are available for the freezing comparison. -/
theorem hopf_frozen_indicator_lower_on_normal_ball_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (t₀ : ℝ) (z : Space d) {A C R : ℝ},
        0 < A → 0 < R → R ≤ A → C * R ^ α ≤ 1 →
      ∀ (chart : TangentIntersectionChart Ω z α A C),
      let D := Ω ∩ ball z R
      let B := ball (z + (4 * R) • chart.normal) R
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let J := backwardInterval s t₀ (R / 2)
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y b, K (x + b) (y + b) = K x y) →
      ∃ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
        IsWeakSolution s (fun _ => K) I D φ 0 ∧
        (∀ t x, x ∉ D → φ (t, x) = B.indicator (fun _ => (1 : ℝ)) x) ∧
        (∀ x, φ (a, x) = B.indicator (fun _ => (1 : ℝ)) x) ∧
        (∀ w : SpaceTime d, 0 ≤ φ w ∧ φ w ≤ 1) ∧
        (∀ t x, x ∈ ball z (2 * R) \ D → φ (t, x) = 0) ∧
        ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
        (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) ∧
        (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
        ∀ m : ℝ, 0 < m → m ≤ R / 2 →
        let X := ball (z + m • chart.normal) (η * m)
        X ⊆ D ∧ (∀ᵐ w ∂volume.restrict (J ×ˢ X), c * R ^ (-s) * m ^ s ≤ φ w) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  obtain ⟨c₃, η, hc₃, hη, hηBound, hStationary⟩ :=
    hopf_stationary_indicator_near_normal_lower_exists hs hs₁ hds hlower hupper hα hαs
  obtain ⟨c₄, hc₄, _, hAffine⟩ :=
    hopf_frozen_affine_barrier_comparison_with_lift_exists hd hs hs₁ hlower
  let θ := c₄ * (1 - (1 / 2 : ℝ) ^ (2 * s))
  have hθ : 0 < θ := mul_pos hc₄ (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (show 0 < 2 * s by positivity)))
  refine ⟨θ * c₃, η, mul_pos hθ hc₃, hη, hηBound, ?_⟩
  intro Ω hΩ t₀ z A C R hA hR hRA hCR chart D B a I J K hK hTrans
  let y := z + (4 * R) • chart.normal
  have hy : dist y z = 4 * R := by
    rw [show y = z + (4 * R) • chart.normal from rfl, dist_eq_norm, add_sub_cancel_left,
      norm_smul, chart.normal_unit, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨Ψ, φ, H, _, hψExt, hψ₀, hψ₁, hψForm, _, hWeak, hExt, hInit,
    hRange, hZero, hH, hH₀, hTrace, hEnergy, _, _, _, _, _, _, _, hLower⟩ :=
    hAffine hupper Ω hΩ t₀ z y hR hy K hK
  have hψRange : ∀ᵐ x ∂volume, 0 ≤ Ψ x ∧ Ψ x ≤ 1 := hψ₀.and hψ₁
  obtain ⟨V, hVEq, hVC, _, _, hVForm⟩ :=
    exists_bounded_harmonic_continuous_interactionLift hd hs hs₁ hlower hupper K hK hTrans
      D (hΩ.inter isOpen_ball) Ψ hψRange hψForm
  have hVExt : (V : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] B.indicator (fun _ => (1 : ℝ)) :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Dᶜ) hVEq) hψExt
  have hV₀ : (0 : Space d → ℝ) ≤ᵐ[volume] (V : Space d → ℝ) := by
    filter_upwards [hψ₀, hVEq] with x hx he
    change 0 ≤ V x
    exact hx.trans_eq he.symm
  have hStat := hStationary Ω hΩ z hA hR hRA hCR chart K hK hTrans V hVC hVExt hV₀ hVForm
  refine ⟨φ, H, hWeak, hExt, hInit, hRange, hZero, hH, hH₀, hTrace, hEnergy, ?_⟩
  intro m hm hmHalf X
  have hXD : X ⊆ D := fun x hx => (hStat m hm hmHalf x hx).1
  have hVLower : ∀ᵐ x ∂volume.restrict X, c₃ * R ^ (-s) * m ^ s ≤ Ψ x := by
    filter_upwards [ae_restrict_of_ae (s := X) hVEq, ae_restrict_mem measurableSet_ball]
      with x hx hxX
    exact ((hStat m hm hmHalf x hxX).2).trans_eq hx
  have hSpatial : ∀ᵐ w : SpaceTime d ∂volume.restrict (J ×ˢ X),
      c₃ * R ^ (-s) * m ^ s ≤ Ψ w.2 := by
    rw [spacetime_restrict_eq_prod J X]
    exact Measure.quasiMeasurePreserving_snd.ae hVLower
  refine ⟨hXD, ?_⟩
  filter_upwards [hSpatial, ae_restrict_of_ae_restrict_of_subset
    (prod_mono (Subset.rfl : J ⊆ J) hXD) hLower] with w h₁ h₂
  calc
    _ = θ * (c₃ * R ^ (-s) * m ^ s) := by ring
    _ ≤ θ * Ψ w.2 := mul_le_mul_of_nonneg_left h₁ hθ.le
    _ ≤ φ w := h₂

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
