/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Inverse affine transport for the complete public weak equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds

open Internal Set
open scoped ENNReal

/-- The inverse parabolic affine map returns a solution of the original
kernel with the exact inverse scaling of the source. -/
theorem IsWeakSolution.inverse_affine
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (K : Kernel d) (I : Set ℝ) (D : Set (Space d)) (v g : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (h : IsWeakSolution s (energyFormScaledKernel K s t₀ x₀ R hR O)
      (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' D) v g) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    IsWeakSolution s K I D (fun z => v (P.symm z)) (fun z => (R ^ (2 * s))⁻¹ * g (P.symm z)) := by
  intro P
  let T := timeAffine t₀ R s hR
  let A := spatialAffine x₀ R hR O
  let t₁ := T.symm 0
  let x₁ := A.symm 0
  have hr : 0 < R⁻¹ := inv_pos.mpr hR
  let T₁ := timeAffine t₁ R⁻¹ s hr
  let A₁ := spatialAffine x₁ R⁻¹ hr O.symm
  let P₁ := spacetimeAffine t₁ x₁ R⁻¹ s hr O.symm
  let K₁ := energyFormScaledKernel K s t₀ x₀ R hR O
  have hClock (t : ℝ) : T (T₁ t) = t := by
    change timeAffine t₀ R s hR (timeAffine t₁ R⁻¹ s hr t) = t
    rw [timeAffine_comp, timeAffine_apply,
      show timeAffine t₀ R s hR t₁ = 0 from T.apply_symm_apply 0]
    simp only [mul_inv_cancel₀ hR.ne', Real.one_rpow, one_mul, zero_add]
  have hSpace (x : Space d) : A (A₁ x) = x := by
    change spatialAffine x₀ R hR O (spatialAffine x₁ R⁻¹ hr O.symm x) = x
    rw [spatialAffine_comp, spatialAffine_apply,
      show spatialAffine x₀ R hR O x₁ = 0 from A.apply_symm_apply 0]
    simp only [mul_inv_cancel₀ hR.ne', LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, one_smul, zero_add]
  have hP (z : SpaceTime d) : P₁ z = P.symm z := by
    apply P.injective
    apply Prod.ext
    · change T (T₁ z.1) = (P (P.symm z)).1
      rw [hClock, P.apply_symm_apply]
    · change A (A₁ z.2) = (P (P.symm z)).2
      rw [hSpace, P.apply_symm_apply]
  have hI : T₁ ⁻¹' (T ⁻¹' I) = I := Set.ext fun t => by
    change T (T₁ t) ∈ I ↔ t ∈ I
    rw [hClock]
  have hD : A₁ ⁻¹' (A ⁻¹' D) = D := Set.ext fun x => by
    change A (A₁ x) ∈ D ↔ x ∈ D
    rw [hSpace]
  have hK : energyFormScaledKernel K₁ s t₁ x₁ R⁻¹ hr O.symm = K := by
    funext t x y
    change ENNReal.ofReal ((R⁻¹) ^ ((d : ℝ) + 2 * s)) *
      (ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (T (T₁ t)) (A (A₁ x)) (A (A₁ y))) = K t x y
    rw [hClock, hSpace, hSpace, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.mul_rpow hr.le hR.le,
      inv_mul_cancel₀ hR.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]
  have hScaled := IsWeakSolution.rescale hd s hs K₁ (T ⁻¹' I) (A ⁻¹' D) v g h
    t₁ x₁ R⁻¹ 1 hr one_pos O.symm
  change IsWeakSolution s (energyFormScaledKernel K₁ s t₁ x₁ R⁻¹ hr O.symm)
    (T₁ ⁻¹' (T ⁻¹' I)) (A₁ ⁻¹' (A ⁻¹' D)) (fun z => (1 : ℝ)⁻¹ * v (P₁ z))
    (fun z => ((R⁻¹) ^ (2 * s) / 1) * g (P₁ z)) at hScaled
  simpa only [hK, hI, hD, hP, inv_one, one_mul, div_one, Real.inv_rpow hR.le] using hScaled

end MathLeanDirichletHeatKernelBounds

end
