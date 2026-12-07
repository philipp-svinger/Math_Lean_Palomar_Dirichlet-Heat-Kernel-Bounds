/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineSpatialAction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTimeData

/-! Dual-valued weak residuals of affine-time combinations of interaction lifts. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem affine_pivot_product_rule {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b) (v : V) :
    (Integrable (fun t => deriv η t * T.pivot (finiteIntervalAffinePath χ β ψ g t) v)
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * T.pivot
        (finiteIntervalAffineDerivativePath χ β ψ g t) v) (volume.restrict (Ioo a b))) ∧
    -(∫ t in Ioo a b, deriv η t * T.pivot (finiteIntervalAffinePath χ β ψ g t) v) =
      ∫ t in Ioo a b, η t * T.pivot (finiteIntervalAffineDerivativePath χ β ψ g t) v := by
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hi := finite_interval_affine_product_rule_integrable hab χ β ψ g L η hη
  have he := finite_interval_affine_product_rule hab χ β ψ g L η hη hc hηI
  simpa only [L, ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply,
    ContinuousLinearMap.apply_apply] using And.intro hi he

private theorem affine_integral_mul_add (μ : Measure ℝ) (η f g : ℝ → ℝ)
    (hf : Integrable (fun t => η t * f t) μ) (hg : Integrable (fun t => η t * g t) μ) :
    (∫ t, η t * f t ∂μ) + (∫ t, η t * g t ∂μ) =
      ∫ t, η t * (f t + g t) ∂μ := by
  rw [← integral_add hf hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (mul_add (η t) (f t) (g t)).symm

/-- The tensor weak residual of an affine combination of two interaction lifts.
The time-independent kernel lets both fixed interaction actions be evaluated at
time zero. The displayed integrability facts follow from the C¹ coefficient
paths, the fixed dual actions, and the scalarized pivot product rule. -/
theorem affineTime_weak_residual
    {d : ℕ} {s «λ» Λ a b : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ : ℝ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b)
    (ψ g : InteractionLift d s D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hηc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b)
    (v : HsZero d s D) :
    let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
      energyTriple hd s hs hs1 D hD
    let ψH : Lp ℝ 2 (volume.restrict D) := ψ.localEnergy.2.1.toLp ψ
    let gH : Lp ℝ 2 (volume.restrict D) := g.localEnergy.2.1.toLp g
    let Aψ : HsZero d s D →L[ℝ] ℝ :=
      interactionLiftFunctional hd hK hlambda hΛ 0 ψ
    let Ag : HsZero d s D →L[ℝ] ℝ :=
      interactionLiftFunctional hd hK hlambda hΛ 0 g
    (Integrable (fun t => deriv η t *
        T.pivot (finiteIntervalAffinePath χ β ψH gH t) v)
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * energyForm (fun _ => K0) t
        (fun x => χ.value t * ψ x + β.value t * g x)
        (Hs.toL2 s (v : Hs d s)))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * T.pivot
        (finiteIntervalAffineDerivativePath χ β ψH gH t) v)
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * (χ.value t * Aψ v))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * (β.value t * Ag v))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          χ.value t * Aψ v + β.value t * Ag v))
        (volume.restrict (Ioo a b))) ∧
    (-(∫ t in Ioo a b, deriv η t *
          T.pivot (finiteIntervalAffinePath χ β ψH gH t) v) +
      ∫ t in Ioo a b, η t * energyForm (fun _ => K0) t
        (fun x => χ.value t * ψ x + β.value t * g x)
        (Hs.toL2 s (v : Hs d s))) =
      ∫ t in Ioo a b, η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          χ.value t * Aψ v + β.value t * Ag v) := by
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs hs1 D hD
  let ψH : Lp ℝ 2 (volume.restrict D) := ψ.localEnergy.2.1.toLp ψ
  let gH : Lp ℝ 2 (volume.restrict D) := g.localEnergy.2.1.toLp g
  let Aψ : HsZero d s D →L[ℝ] ℝ :=
    interactionLiftFunctional hd hK hlambda hΛ 0 ψ
  let Ag : HsZero d s D →L[ℝ] ℝ :=
    interactionLiftFunctional hd hK hlambda hΛ 0 g
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hparts := affine_pivot_product_rule T hab χ β ψH gH η hη hηc hηI v
  have hfirst := hparts.1.1
  have hderiv := hparts.1.2
  have hproduct := hparts.2
  have hχ : Integrable (fun t => η t * (χ.value t * Aψ v)) μ := by
    have hcontinuous : ContinuousOn
        (fun t => η t * (χ.value t * Aψ v)) (Icc a b) :=
      hη.continuous.continuousOn.mul (χ.continuousOn_value.mul continuousOn_const)
    exact hcontinuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hβ : Integrable (fun t => η t * (β.value t * Ag v)) μ := by
    have hcontinuous : ContinuousOn
        (fun t => η t * (β.value t * Ag v)) (Icc a b) :=
      hη.continuous.continuousOn.mul (β.continuousOn_value.mul continuousOn_const)
    exact hcontinuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have haction : Integrable (fun t => η t *
      (χ.value t * Aψ v + β.value t * Ag v)) μ := by
    have hpoint : (fun t => η t *
        (χ.value t * Aψ v + β.value t * Ag v)) =
        (fun t => η t * (χ.value t * Aψ v)) +
          (fun t => η t * (β.value t * Ag v)) := by
      funext t
      simp only [Pi.add_apply]
      ring
    rw [hpoint]
    exact hχ.add hβ
  have hAψ (t : ℝ) : Aψ v = energyForm (fun _ => K0) t ψ
      (Hs.toL2 s (v : Hs d s)) := by
    dsimp only [Aψ]
    rw [interactionLiftFunctional_apply]
    rfl
  have hAg (t : ℝ) : Ag v = energyForm (fun _ => K0) t g
      (Hs.toL2 s (v : Hs d s)) := by
    dsimp only [Ag]
    rw [interactionLiftFunctional_apply]
    rfl
  have hspatial (t : ℝ) :
      energyForm (fun _ => K0) t
        (fun x => χ.value t * ψ x + β.value t * g x)
        (Hs.toL2 s (v : Hs d s)) =
        χ.value t * Aψ v + β.value t * Ag v := by
    calc
      _ = χ.value t * energyForm (fun _ => K0) t ψ
            (Hs.toL2 s (v : Hs d s)) +
          β.value t * energyForm (fun _ => K0) t g
            (Hs.toL2 s (v : Hs d s)) :=
          interactionLift_affine_energyForm hd hK hlambda hΛ t
            (χ.value t) (β.value t) ψ g v
      _ = _ := congrArg₂ (fun r q : ℝ => χ.value t * r + β.value t * q)
        (hAψ t).symm (hAg t).symm
  have henergy : Integrable (fun t => η t * energyForm (fun _ => K0) t
      (fun x => χ.value t * ψ x + β.value t * g x)
      (Hs.toL2 s (v : Hs d s))) μ := by
    apply haction.congr
    filter_upwards with t
    exact congrArg (fun r : ℝ => η t * r) (hspatial t).symm
  have hRHS : Integrable (fun t => η t *
      (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
        χ.value t * Aψ v + β.value t * Ag v)) μ := by
    have hpoint : (fun t => η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          χ.value t * Aψ v + β.value t * Ag v)) =
        (fun t => η t * T.pivot
          (finiteIntervalAffineDerivativePath χ β ψH gH t) v) +
          (fun t => η t * (χ.value t * Aψ v)) +
          (fun t => η t * (β.value t * Ag v)) := by
      funext t
      simp only [Pi.add_apply]
      ring
    rw [hpoint]
    exact (hderiv.add hχ).add hβ
  refine ⟨⟨hfirst, henergy, hderiv, hχ, hβ, hRHS⟩, ?_⟩
  calc
    _ = (∫ t in Ioo a b, η t *
          T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v) +
        ∫ t in Ioo a b, η t * energyForm (fun _ => K0) t
          (fun x => χ.value t * ψ x + β.value t * g x)
          (Hs.toL2 s (v : Hs d s)) := by
      exact congrArg (fun r : ℝ => r + ∫ t in Ioo a b, η t *
        energyForm (fun _ => K0) t (fun x => χ.value t * ψ x + β.value t * g x)
          (Hs.toL2 s (v : Hs d s))) hproduct
    _ = ∫ t in Ioo a b, η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          energyForm (fun _ => K0) t
            (fun x => χ.value t * ψ x + β.value t * g x)
            (Hs.toL2 s (v : Hs d s))) := by
      exact affine_integral_mul_add μ η _ _ hderiv henergy
    _ = ∫ t in Ioo a b, η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          χ.value t * Aψ v + β.value t * Ag v) := by
      apply integral_congr_ae
      filter_upwards with t
      exact (congrArg (fun r : ℝ => η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v + r))
          (hspatial t)).trans
            (congrArg (fun r : ℝ => η t * r) (add_assoc _ _ _).symm)

/-- The affine residual when the first lift is the actual elliptic exterior
solution. Its first fixed action is replaced internally by the prescribed
continuous-dual datum using `elliptic_exterior_solution_equation`. -/
theorem elliptic_exterior_affine_weak_residual
    {d : ℕ} {s «λ» Λ a b : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ : ℝ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (F : HsZero d s D →L[ℝ] ℝ) (g₀ g : InteractionLift d s D)
    (χ β : FiniteIntervalC1ScalarPath a b)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hηc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b)
    (v : HsZero d s D) :
    let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
      energyTriple hd s hs hs1 D hD
    let ψ : Space d → ℝ :=
      elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
    let ψLift : InteractionLift d s D :=
      elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
    let ψH : Lp ℝ 2 (volume.restrict D) := ψLift.localEnergy.2.1.toLp ψLift
    let gH : Lp ℝ 2 (volume.restrict D) := g.localEnergy.2.1.toLp g
    let Ag : HsZero d s D →L[ℝ] ℝ :=
      interactionLiftFunctional hd hK hlambda hΛ 0 g
    (-(∫ t in Ioo a b, deriv η t *
        T.pivot (finiteIntervalAffinePath χ β ψH gH t) v) +
      ∫ t in Ioo a b, η t * energyForm (fun _ => K0) t
        (fun x => χ.value t * ψ x + β.value t * g x)
        (Hs.toL2 s (v : Hs d s))) =
      ∫ t in Ioo a b, η t *
        (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
          χ.value t * F v + β.value t * Ag v) := by
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs hs1 D hD
  let ψ : Space d → ℝ :=
    elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
  let ψLift : InteractionLift d s D :=
    elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
  let ψH : Lp ℝ 2 (volume.restrict D) := ψLift.localEnergy.2.1.toLp ψLift
  let gH : Lp ℝ 2 (volume.restrict D) := g.localEnergy.2.1.toLp g
  let Ag : HsZero d s D →L[ℝ] ℝ :=
    interactionLiftFunctional hd hK hlambda hΛ 0 g
  let Aψ : HsZero d s D →L[ℝ] ℝ :=
    interactionLiftFunctional hd hK hlambda hΛ 0 ψLift
  have hψfun : (ψLift : Space d → ℝ) = ψ := by
    exact elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hbD hK
      hlambda hΛ 0 F g₀
  have hAψ : Aψ v = F v := by
    calc
      Aψ v = energyForm (fun _ => K0) 0 (ψLift : Space d → ℝ)
          (Hs.toL2 s (v : Hs d s)) :=
        interactionLiftFunctional_apply hd hK hlambda hΛ 0 ψLift v
      _ = F v := (congrArg (fun w : Space d → ℝ => energyForm (fun _ => K0) 0 w
        (Hs.toL2 s (v : Hs d s))) hψfun).trans
          (elliptic_exterior_solution_equation hd hs hs1 D hD hbD hK
            hlambda hΛ 0 F g₀ v)
  have hgeneric := affineTime_weak_residual hd hs hs1 hab D hD
    K0 hK hlambda hΛ χ β ψLift g η hη hηc hηI v
  apply hgeneric.2.trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t =>
    congrArg (fun r : ℝ => η t *
      (T.pivot (finiteIntervalAffineDerivativePath χ β ψH gH t) v +
        χ.value t * r + β.value t * Ag v)) hAψ

end MathLeanDirichletHeatKernelBounds.Internal.Variational
