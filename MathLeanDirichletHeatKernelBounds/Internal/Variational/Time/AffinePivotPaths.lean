/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ContinuousData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple

/-! Concrete temporal pivot paths for an affine solution and represented spatial sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped ENNReal

/-- Construct the three L² paths used by the public-test adapter. Their source
is the actual sum of the time derivative and represented spatial action. -/
theorem finite_interval_affine_pivot_paths
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g fψ fg : H) :
    ∃ U : Lp H 2 (volume.restrict (Ioo a b)),
    ∃ B F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂volume.restrict (Ioo a b), U t = finiteIntervalAffinePath χ β ψ g t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        B t = T.pivot (finiteIntervalAffinePath χ β fψ fg t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), F₀ t = T.pivot
        (finiteIntervalAffineDerivativePath χ β ψ g t +
          finiteIntervalAffinePath χ β fψ fg t)) ∧
      (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t in Ioo a b, deriv η t * T.pivot (U t) v) =
          ∫ t in Ioo a b, η t * (F₀ - B) t v) := by
  let u := finiteIntervalAffinePath χ β ψ g
  let d := finiteIntervalAffineDerivativePath χ β ψ g
  let f := finiteIntervalAffinePath χ β fψ fg
  have hu : MemLp u 2 (volume.restrict (Ioo a b)) :=
    finite_interval_affine_path_memLp_two χ β ψ g
  have hd : ContinuousOn d (Icc a b) := finite_interval_affine_derivative_continuousOn χ β ψ g
  have hf : ContinuousOn f (Icc a b) := finite_interval_affine_path_continuousOn χ β fψ fg
  have hB : MemLp (fun t => T.pivot (f t)) 2 (volume.restrict (Ioo a b)) :=
    continuousOn_Icc_memLp_Ioo (T.pivotCLM.continuous.comp_continuousOn hf) 2
  have hF : MemLp (fun t => T.pivot (d t + f t)) 2 (volume.restrict (Ioo a b)) :=
    continuousOn_Icc_memLp_Ioo (T.pivotCLM.continuous.comp_continuousOn (hd.add hf)) 2
  let U := hu.toLp u
  let B := hB.toLp (fun t => T.pivot (f t))
  let F₀ := hF.toLp (fun t => T.pivot (d t + f t))
  have hUae : ∀ᵐ t ∂volume.restrict (Ioo a b), U t = u t := hu.coeFn_toLp
  have hBae : ∀ᵐ t ∂volume.restrict (Ioo a b), B t = T.pivot (f t) := hB.coeFn_toLp
  have hFae : ∀ᵐ t ∂volume.restrict (Ioo a b),
      F₀ t = T.pivot (d t + f t) := hF.coeFn_toLp
  refine ⟨U, B, F₀, hUae, hBae, hFae, ?_⟩
  intro η hη hc hηI v
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hparts := finite_interval_affine_product_rule hab χ β ψ g L η hη hc hηI
  have hleft : (∫ t in Ioo a b, deriv η t * T.pivot (U t) v) =
      ∫ t in Ioo a b, deriv η t * L (u t) := by
    apply integral_congr_ae
    filter_upwards [hUae] with t ht
    exact congrArg (fun x : H => deriv η t * T.pivot x v) ht
  have hright : (∫ t in Ioo a b, η t * (F₀ - B) t v) =
      ∫ t in Ioo a b, η t * L (d t) := by
    apply integral_congr_ae
    filter_upwards [hBae, hFae, Lp.coeFn_sub F₀ B] with t hbt hft hsub
    have he : (F₀ - B) t = T.pivot (d t) := by
      calc
        _ = F₀ t - B t := hsub
        _ = T.pivot (d t + f t) - T.pivot (f t) := congrArg₂ (· - ·) hft hbt
        _ = T.pivot (d t) := by
          change T.pivotCLM (d t + f t) - T.pivotCLM (f t) = T.pivotCLM (d t)
          rw [map_add, add_sub_cancel_right]
    exact congrArg (fun A : V →L[ℝ] ℝ => η t * A v) he
  exact (congrArg Neg.neg hleft).trans (hparts.trans hright.symm)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
