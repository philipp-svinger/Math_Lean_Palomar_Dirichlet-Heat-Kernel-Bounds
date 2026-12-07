/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicScalarProjection
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.NormNum

/-! Comparison of scalar projections on nested parabolic cylinders. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set

/-- A larger-cylinder residual bound controls the difference of the two projections when the
smaller cylinder contains a positive profile mass set. -/
theorem parabolic_scalar_projection_two_scale_bound
    {d : ℕ} {s r R : ℝ} (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (u : SpaceTime d → ℝ)
    (huR : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo (-(R ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) R)))
    (ψ : Space d → ℝ)
    (hψR : MemLp ψ 2
      ((volume : Measure (Space d)).restrict (Metric.ball (0 : Space d) R)))
    (A : Set (Space d)) (hAmeas : MeasurableSet A)
    (hAr : A ⊆ Metric.ball (0 : Space d) r)
    (hApos : 0 < (volume : Measure (Space d)) A)
    (m : ℝ) (hm : 0 < m)
    (hψlower : ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m ≤ ψ x) :
    let qSmall : ℝ :=
      (∫ t in Ioo (-(r ^ (2 * s))) 0,
        ∫ x in Metric.ball (0 : Space d) r, u (t, x) * ψ x) /
        (r ^ (2 * s) * ∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2)
    let qLarge : ℝ :=
      (∫ t in Ioo (-(R ^ (2 * s))) 0,
        ∫ x in Metric.ball (0 : Space d) R, u (t, x) * ψ x) /
        (R ^ (2 * s) * ∫ x in Metric.ball (0 : Space d) R, ψ x ^ 2)
    0 < r ^ (2 * s) *
        (∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2) ∧
      0 < R ^ (2 * s) *
        (∫ x in Metric.ball (0 : Space d) R, ψ x ^ 2) ∧
      (∀ E : ℝ, 0 ≤ E →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(R ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) R)),
          |u z - qLarge * ψ z.2| ≤ E) →
        |qSmall - qLarge| ≤ E *
          (∫ x in Metric.ball (0 : Space d) r, |ψ x|) /
          (∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2)) := by
  dsimp only
  let ISmall : Set ℝ := Ioo (-(r ^ (2 * s))) 0
  let ILarge : Set ℝ := Ioo (-(R ^ (2 * s))) 0
  let BSmall : Set (Space d) := Metric.ball (0 : Space d) r
  let BLarge : Set (Space d) := Metric.ball (0 : Space d) R
  let QSmall : Set (SpaceTime d) := ISmall ×ˢ BSmall
  let QLarge : Set (SpaceTime d) := ILarge ×ˢ BLarge
  let qSmall : ℝ :=
    (∫ t in ISmall, ∫ x in BSmall, u (t, x) * ψ x) /
      (r ^ (2 * s) * ∫ x in BSmall, ψ x ^ 2)
  let qLarge : ℝ :=
    (∫ t in ILarge, ∫ x in BLarge, u (t, x) * ψ x) /
      (R ^ (2 * s) * ∫ x in BLarge, ψ x ^ 2)
  have hpow : r ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hr.le hrR (by positivity)
  have hI : ISmall ⊆ ILarge := by
    intro t ht
    exact ⟨lt_of_le_of_lt (neg_le_neg hpow) ht.1, ht.2⟩
  have hB : BSmall ⊆ BLarge := Metric.ball_subset_ball hrR
  have hQ : QSmall ⊆ QLarge := Set.prod_mono hI hB
  have hRpos : 0 < R := lt_of_lt_of_le hr hrR
  have huLarge : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict QLarge) := by
    simpa only [QLarge, ILarge, BLarge] using huR
  have hψLarge : MemLp ψ 2
      ((volume : Measure (Space d)).restrict BLarge) := by
    simpa only [BLarge] using hψR
  have huSmall : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict QSmall) :=
    huLarge.mono_measure (Measure.restrict_mono_set _ hQ)
  have hψSmall : MemLp ψ 2
      ((volume : Measure (Space d)).restrict BSmall) :=
    hψLarge.mono_measure (Measure.restrict_mono_set _ hB)
  have hALarge : A ⊆ BLarge := hAr.trans hB
  have hsmall := parabolic_scalar_projection_properties
    hs hr u huSmall ψ hψSmall A hAmeas hAr hApos m hm hψlower
  dsimp only at hsmall
  rcases hsmall with ⟨hdenSmall, _hproductSmall, _hprofileSqSmall,
    _horthSmall, _hcrossSmall, hboundSmall⟩
  have hlarge := parabolic_scalar_projection_properties
    hs hRpos u huLarge ψ hψLarge A hAmeas hALarge hApos m hm hψlower
  dsimp only at hlarge
  rcases hlarge with ⟨hdenLarge, _hproductLarge, _hprofileSqLarge,
    _horthLarge, _hcrossLarge, _hboundLarge⟩
  refine ⟨hdenSmall, hdenLarge, ?_⟩
  intro E hE hresLarge
  have hresSmall : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict QSmall),
      |u z - qLarge * ψ z.2| ≤ E :=
    ae_restrict_of_ae_restrict_of_subset hQ hresLarge
  have hbound := hboundSmall qLarge E hE hresSmall
  simpa only [qSmall, qLarge, QSmall, QLarge, ISmall, ILarge,
    BSmall, BLarge] using hbound

end MathLeanDirichletHeatKernelBounds.Internal
