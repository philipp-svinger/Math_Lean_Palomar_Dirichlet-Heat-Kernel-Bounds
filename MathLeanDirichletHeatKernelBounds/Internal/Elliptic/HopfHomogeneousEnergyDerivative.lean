/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder

/-! The energy derivative of the actual interior path of a homogeneous solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set Variational
open scoped ENNReal ContDiff

private theorem homogeneous_derivative_of_scalar_pairings
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (W : Lp V 2 (volume.restrict I)) (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (hWeak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ I → ∀ v : V,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in I, η t * G t v) = 0) :
    HasEnergyTimeDerivative T I W (-G) := by
  intro η hη hηc hηI v
  have hNeg : (∫ t in I, η t * (-G) t v) = -(∫ t in I, η t * G t v) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg G] with t ht
    have hEval := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    change (-G) t v = -(G t v) at hEval
    rw [hEval, mul_neg]
  exact (eq_neg_of_add_eq_zero_left (hWeak η hη hηc hηI v)).trans hNeg.symm

/-- The genuine interior energy path of a homogeneous solution has derivative
given by the negative of its all-test form action. -/
theorem homogeneous_energyTimeDerivative_of_form_action
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) {D : Set (Space d)} {K : Kernel d}
    (u : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hW : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (HsZero.toL2Domain s D (W t) : Space d → ℝ) =ᵐ[volume.restrict D]
        fun x => u (t, x))
    (hG : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      G t v = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (v : Hs d s))) :
    HasEnergyTimeDerivative (energyTriple hd s hs hs₁ D hu.2.1) (Ioo a b) W (-G) := by
  let I := Ioo a b
  let T := energyTriple hd s hs hs₁ D hu.2.1
  apply homogeneous_derivative_of_scalar_pairings T I W G
  intro η hη hηc hηI v
  let P : ℝ → ℝ := fun τ => ∫ x in D, u (τ, x) * energyTestRep v x
  let A : ℝ → ℝ := fun τ => energyForm K τ (fun x => u (τ, x)) (energyTestRep v)
  have hWeak : -(∫ t in I, deriv η t * P t) + (∫ t in I, η t * A t) = 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero, mul_zero] using
      publicWeak_tensor_identity hu v η hη hηc hηI
  have hPivot : (∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) =
      ∫ t in I, deriv η t * P t := by
    apply integral_congr_ae
    filter_upwards [hW] with t ht
    exact congrArg (fun q : ℝ => deriv η t * q)
      (energyTest_pivot_eq_integral_of_ae hd hs hs₁ hu.2.1
        (T.inclusion (W t)) (fun x => u (t, x)) ht v)
  have hAction : (∫ t in I, η t * G t v) = ∫ t in I, η t * A t := by
    apply integral_congr_ae
    filter_upwards [hG] with t ht
    have hForm : G t v = A t := (ht v).trans
      (energyForm_congr_ae K t EventuallyEq.rfl (energyTestRep_spec hu.2.1.measurableSet v).1.symm)
    exact congrArg (η t * ·) hForm
  exact (congrArg₂ (fun p q : ℝ => -p + q) hPivot hAction).trans hWeak

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
