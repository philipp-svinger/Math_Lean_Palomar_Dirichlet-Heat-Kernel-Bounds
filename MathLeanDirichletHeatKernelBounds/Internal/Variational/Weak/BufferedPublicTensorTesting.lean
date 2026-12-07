/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedTensorFunctional

/-! An actual buffered form and its tensor equation determine the public variational identity. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

private theorem append_zero_terms (x : ℝ) {y z : ℝ} (hy : y = 0) (hz : z = 0) :
    x = x + y + z := by
  simp only [hy, hz, add_zero]

private theorem buffered_homogeneous_tensor_pivot
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (I : Set ℝ) (D : Set (Space d)) (hD : IsOpen D)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (P : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
    (B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hP : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (P t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hB : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
      B t p = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)))
    (hNeg : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D, (-B) t p = -(B t p))
    (η ζ : ℝ → ℝ) (p : HsZero d s D)
    (hTensor :
      -(∫ t in I, ζ t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x) +
        (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) = 0) :
    -(∫ t in I, ζ t * (energyTriple hd s hs hs₁ D hD).pivot (P t) p) =
      ∫ t in I, η t * (-B) t p := by
  have hTime : (∫ t in I, ζ t * (energyTriple hd s hs hs₁ D hD).pivot (P t) p) =
      ∫ t in I, ζ t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x := by
    apply integral_congr_ae
    filter_upwards [hP] with t ht
    exact congrArg (ζ t * ·)
      (pivot_eq_raw_spatial_pairing hd hs hs₁ hD (P t) (fun x => u (t, x)) ht p)
  have hForm : (∫ t in I, η t * (-B) t p) =
      -(∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) := by
    have h₁ : (fun t => η t * (-B) t p) =ᵐ[(volume : Measure ℝ).restrict I]
        (fun t => -(η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)))) := by
      filter_upwards [hNeg, hB] with t ht ht'
      exact (congrArg (η t * ·) (ht p)).trans
        ((congrArg (fun x : ℝ => η t * -x) (ht' p)).trans (mul_neg _ _))
    exact (integral_congr_ae h₁).trans (integral_neg _)
  exact (congrArg Neg.neg hTime).trans ((add_eq_zero_iff_eq_neg.mp hTensor).trans hForm.symm)

private theorem pivotTensor_homogeneous_test_pairing
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    let I := Ioo a b
    let T := energyTriple hd s hs hs₁ D hD
    ∀ (P : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ p : HsZero d s D,
        -(∫ t in I, deriv η t * T.pivot (P t) p) = ∫ t in I, η t * F₀ t p) →
    ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s I D φ φt →
      ∃ (v : Lp (HsZero d s D) 2 (volume.restrict I))
        (z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I)),
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
        -(∫ t in I, ⟪P t, z t⟫_ℝ) = ∫ t in I, F₀ t (v t) := by
  intro I T P F₀ heq φ φt hφ
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := 0
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := 0
  have hFZero (w : ParabolicEnergy d s D (Ioo a b)) : F w = 0 := rfl
  have hk : Integrable k (volume.restrict I) := integrable_zero _ _ _
  have heqFull (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
      (hηI : tsupport η ⊆ I) (p : HsZero d s D) :
      -(∫ t in I, deriv η t * T.pivot (P t) p) =
        (∫ t in I, η t * F₀ t p) + (∫ t in I, η t * T.pivot (k t) p) +
          F (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc p) := by
    have hkZero : (∫ t in I, η t * T.pivot (k t) p) = 0 := by
      simp only [k, Pi.zero_apply, HilbertTriple.pivot_apply, inner_zero_left, mul_zero,
        integral_zero]
    have hSmoothZero : F (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc p) = 0 := rfl
    exact (heq η hη hc hηI p).trans (append_zero_terms _ hkZero hSmoothZero)
  have hPivot := pivotTensor_publicTest_variational_identity hd hs hs₁ hab hD hDb T rfl P F₀
    k hk F heqFull φ φt hφ
  let v : Lp (HsZero d s D) 2 (volume.restrict I) := Classical.choose hPivot
  have pv := Classical.choose_spec hPivot
  let z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) := Classical.choose pv
  have pz := Classical.choose_spec pv
  let W : ParabolicEnergy d s D I := Classical.choose pz
  have p := Classical.choose_spec pz
  have hWv : W.val.1 = v := p.1
  have hRep : ParabolicEnergy.Represents W φ := p.2.1
  have hz : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x)) := p.2.2.1
  have hEq : -(∫ t in I, ⟪P t, z t⟫_ℝ) =
      (∫ t in I, F₀ t (v t)) + (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W :=
    p.2.2.2.2.2.2
  have hv : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
    simpa only [hWv, parabolicEnergyInclusion, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Hs.toL2CLM_apply] using hRep.2
  have hkZero : (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) = 0 := by
    simp only [k, Pi.zero_apply, inner_zero_left, integral_zero]
  exact ⟨v, z, hv, hz, hEq.trans (append_zero_terms _ hkZero (hFZero W)).symm⟩

/-- Transfer a homogeneous buffered tensor equation to every public weak test,
using its actual time derivative and spatial representative. -/
theorem buffered_public_identity_of_tensor
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (K : Kernel d) (u : SpaceTime d → ℝ) :
    let I := Ioo a b
    ∀ (P : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
      (B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (P t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
        B t p = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) →
      (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
        ∀ p : HsZero d s D,
          -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x) +
            (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) = 0) →
      ∀ φ φt : SpaceTime d → ℝ, IsWeakTestFunction s I D φ φt →
        -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
          (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) = 0 := by
  intro I P B hP hB hTensor φ φt hφ
  let T := energyTriple hd s hs hs₁ D hD
  have hNeg : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
      (-B) t p = -(B t p) := by
    filter_upwards [Lp.coeFn_neg B] with t ht
    intro p
    exact congrArg (fun G : HsZero d s D →L[ℝ] ℝ => G p) ht
  have heq (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηI : tsupport η ⊆ I) (p : HsZero d s D) :
      -(∫ t in I, deriv η t * T.pivot (P t) p) = ∫ t in I, η t * (-B) t p := by
    exact buffered_homogeneous_tensor_pivot hd hs hs₁ I D hD K u P B hP hB hNeg
      η (deriv η) p (hTensor η hη hηc hηI p)
  obtain ⟨v, z, hv, hz, hEq⟩ :=
    pivotTensor_homogeneous_test_pairing hd hs hs₁ hab D hD hDb P (-B) heq φ φt hφ
  have hTime : (∫ t in I, ⟪P t, z t⟫_ℝ) = ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hP, hz] with t hpt hzt
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hpt, hzt] with x hpx hzx
    simp only [RCLike.inner_apply, conj_trivial, hpx, hzx, mul_comm]
  have hForm : (∫ t in I, (-B) t (v t)) =
      -(∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) := by
    have h₁ : (fun t => (-B) t (v t)) =ᵐ[(volume : Measure ℝ).restrict I]
        (fun t => -energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) := by
      filter_upwards [hNeg, hB, hv] with t hNt hBt hvt
      exact (hNt (v t)).trans (congrArg Neg.neg
        ((hBt (v t)).trans (energyForm_congr_ae K t EventuallyEq.rfl hvt)))
    exact (integral_congr_ae h₁).trans (integral_neg _)
  exact add_eq_zero_iff_eq_neg.mpr
    ((congrArg Neg.neg hTime).symm.trans (hEq.trans hForm))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
