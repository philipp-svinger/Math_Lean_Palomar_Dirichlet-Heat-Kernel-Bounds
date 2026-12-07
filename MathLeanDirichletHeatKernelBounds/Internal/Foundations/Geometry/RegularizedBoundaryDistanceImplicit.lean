/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceFixedPoint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radius fixed point is smooth wherever the averaged distance is smooth. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem real_continuousLinearMap_isInvertible_of_apply_one_ne_zero
    (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  let c := L 1
  have hc : c ≠ 0 := h
  have hL (t : ℝ) : L t = t * c := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul t (1 : ℝ)
  let K : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hK (t : ℝ) : K t = c⁻¹ * t := rfl
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := K) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL, hK]
    calc
      c⁻¹ * t * c = (c⁻¹ * c) * t := by ring
      _ = t := by rw [inv_mul_cancel₀ hc, one_mul]
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hK, hL]
    calc
      c⁻¹ * (t * c) = (c⁻¹ * c) * t := by ring
      _ = t := by rw [inv_mul_cancel₀ hc, one_mul]

/-- The derivative in the scalar trial radius stays below one in norm.
Consequently, joint smoothness of the average at every positive radius
gives smoothness of its actual fixed point in the open domain. -/
theorem contDiffOn_of_averaged_boundaryDistance_fixedPoint
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hExterior : Ωᶜ.Nonempty)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1)
    (δ : Space d → ℝ) (hδ : LipschitzWith 2 δ)
    (hFixed : ∀ x, δ x = averagedBoundaryDistance Ω μ x (δ x))
    (hBelow : ∀ x, (2 / 3) * boundaryDistance Ω x ≤ δ x)
    (hSmooth : ContDiffOn ℝ ∞
      (fun p : Space d × ℝ => averagedBoundaryDistance Ω μ p.1 p.2) (univ ×ˢ Ioi 0)) :
    ContDiffOn ℝ ∞ δ Ω := by
  intro x hx
  let A (p : Space d × ℝ) := averagedBoundaryDistance Ω μ p.1 p.2
  let G (p : Space d × ℝ) := p.2 - A p
  let p := (x, δ x)
  have hPos : 0 < δ x :=
    (mul_pos (by norm_num) (boundaryDistance_pos hΩ hExterior hx)).trans_le (hBelow x)
  have hAU : ContDiffAt ℝ ∞ A p :=
    hSmooth.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hPos⟩)
  have hGU : ContDiffAt ℝ ∞ G p := contDiffAt_snd.sub hAU
  have hOrder : (∞ : ℕ∞ω) ≠ 0 := by simp
  let inr := ContinuousLinearMap.inr ℝ (Space d) ℝ
  have hAffine : HasFDerivAt (fun t : ℝ => (x, t)) inr (δ x) :=
    hasFDerivAt_prodMk_right x (δ x)
  have hAS : HasDerivAt (fun t : ℝ => A (x, t)) ((fderiv ℝ A p ∘L inr) 1) (δ x) :=
    ((hAU.differentiableAt hOrder).hasFDerivAt.comp (δ x) hAffine).hasDerivAt
  have hASNorm : |(fderiv ℝ A p ∘L inr) 1| ≤ 1 / 2 := by
    have hLip : ∀ᶠ t : ℝ in 𝓝 (δ x), ‖A (x, t) - A (x, δ x)‖ ≤
        (1 / 2 : ℝ) * ‖t - δ x‖ := Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h := averagedBoundaryDistance_abs_sub_le Ω μ hμ x x t (δ x)
      simp only [dist_self, zero_add] at h
      exact h.trans_eq (by ring)
    have hB := norm_deriv_le_of_lip' (by norm_num : (0 : ℝ) ≤ 1 / 2) hLip
    rwa [hAS.deriv, Real.norm_eq_abs] at hB
  have hGS : HasDerivAt (fun t : ℝ => G (x, t)) ((fderiv ℝ G p ∘L inr) 1) (δ x) :=
    ((hGU.differentiableAt hOrder).hasFDerivAt.comp (δ x) hAffine).hasDerivAt
  have hGO : HasDerivAt (fun t : ℝ => G (x, t)) (1 - (fderiv ℝ A p ∘L inr) 1) (δ x) :=
    (hasDerivAt_id (δ x)).sub hAS
  have hInv : (fderiv ℝ G p ∘L inr).IsInvertible := by
    apply real_continuousLinearMap_isInvertible_of_apply_one_ne_zero
    have hValue := hGS.deriv.symm.trans hGO.deriv
    rw [hValue]
    exact (show 0 < 1 - (fderiv ℝ A p ∘L inr) 1 by
      linarith only [(le_abs_self _).trans hASNorm]).ne'
  have hGraph : Continuous (fun y : Space d => (y, δ y)) :=
    continuous_id.prodMk hδ.continuous
  have hZeros (y : Space d) : G (y, δ y) = 0 := sub_eq_zero.mpr (hFixed y)
  have hEq : δ =ᶠ[𝓝 x] hGU.implicitFunction hOrder hInv := by
    have hCriterion := hGU.eventually_apply_eq_iff_implicitFunction hOrder hInv
    filter_upwards [(hGraph.tendsto x).eventually hCriterion] with y hy
    exact (hy.mp ((hZeros y).trans (hZeros x).symm)).symm
  exact ((hGU.contDiffAt_implicitFunction hOrder hInv).congr_of_eventuallyEq hEq).contDiffWithinAt

end MathLeanDirichletHeatKernelBounds.Internal
