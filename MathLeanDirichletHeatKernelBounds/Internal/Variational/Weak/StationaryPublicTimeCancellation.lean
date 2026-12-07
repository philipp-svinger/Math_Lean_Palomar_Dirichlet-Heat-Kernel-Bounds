/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarProductRule
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Time cancellation of a stationary domain-L2 function against every
actual nonsmooth public weak test. No spatial energy of the stationary
function or full spacetime energy-pair integrability is required. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

private theorem stationaryPublicTime_scalar_zero {a b c : ℝ} (hab : a < b)
    (h : ℝ → ℝ) (he : h =ᵐ[volume.restrict (Ioo a b)] (fun _ => c))
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * h t) = 0 := by
  have hp := finite_interval_scalar_product_rule hab (fun _ => c) (fun _ => 0) η
    (fun t _ => hasDerivAt_const t c) continuousOn_const hη hc hηI
  have hi : (∫ t in Ioo a b, deriv η t * h t) = ∫ t in Ioo a b, deriv η t * c := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (fun r : ℝ => deriv η t * r) ht
  exact (congrArg Neg.neg hi).trans (by simpa only [mul_zero, integral_zero] using hp)

private theorem stationaryPublicTime_add_three_zeros (x y z : ℝ)
    (hx : x = 0) (hy : y = 0) (hz : z = 0) : 0 = x + y + z := by
  rw [hx, hy, hz, add_zero, add_zero]

/-- A stationary function with only actual domain L2 membership has zero
time pairing against every public H1-time/L2-Hs compact test. The product is
genuinely integrable on the restricted spacetime measure. -/
theorem stationary_publicTest_time_pairing_eq_zero
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (u : Space d → ℝ) (hu : MemLp u 2 ((volume : Measure (Space d)).restrict D)) :
    ∀ (φ φt : SpaceTime d → ℝ), IsWeakTestFunction s (Ioo a b) D φ φt →
      Integrable (fun z : SpaceTime d => u z.2 * φt z)
          ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, ∫ x in D, u x * φt (t, x)) = 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  let uH : Lp ℝ 2 (volume.restrict D) := hu.toLp u
  have hUm : MemLp (fun _ : ℝ => uH) 2 (volume.restrict (Ioo a b)) := memLp_const uH
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
    hUm.toLp (fun _ => uH)
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := 0
  have hUconst : ∀ᵐ t ∂volume.restrict (Ioo a b), U t = uH := hUm.coeFn_toLp
  have hF₀zero : ∀ᵐ t ∂volume.restrict (Ioo a b), F₀ t = 0 :=
    Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))
  have hk : Integrable (fun _ : ℝ => (0 : Lp ℝ 2 (volume.restrict D)))
      (volume.restrict (Ioo a b)) := integrable_zero _ _ _
  have htensor : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ w : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (U t) w) =
        (∫ t in Ioo a b, η t * F₀ t w) +
        (∫ t in Ioo a b, η t * T.pivot (0 : Lp ℝ 2 (volume.restrict D)) w) +
        (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc w) := by
    intro η hη hc hηI w
    have hconst : (fun t => T.pivot (U t) w) =ᵐ[volume.restrict (Ioo a b)]
        (fun _ => T.pivot uH w) := by
      filter_upwards [hUconst] with t ht
      exact congrArg (fun z : Lp ℝ 2 (volume.restrict D) => T.pivot z w) ht
    have hleft := stationaryPublicTime_scalar_zero hab _ hconst η hη hc hηI
    have hright : (∫ t in Ioo a b, η t * F₀ t w) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hF₀zero] with t ht
          simp only [ht, zero_apply, mul_zero]
        _ = 0 := integral_zero _ _
    have hright₂ : (∫ t in Ioo a b,
        η t * T.pivot (0 : Lp ℝ 2 (volume.restrict D)) w) = 0 := by
      simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
    have hright₃ :
        (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc w) = 0 := by
      exact _root_.zero_apply _
    exact hleft.trans (stationaryPublicTime_add_three_zeros _ _ _ hright hright₂ hright₃)
  intro φ φt hφ
  have hspaceL2 : MemLp (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (Ioo a b ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hu.comp_snd (volume.restrict (Ioo a b))
  have hex := pivotTensor_publicTest_variational_identity hd hs0 hs1 hab hD hbD
    T rfl U F₀ (fun _ => 0) hk
    (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) htensor φ φt hφ
  obtain ⟨v, z, W, _hWv, _hWrep, hz, _hUz, _hFv, _hkz, he⟩ := hex
  have hdualIntegral : (∫ t in Ioo a b, F₀ t (v t)) = 0 := by
    calc
      _ = ∫ t in Ioo a b, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hF₀zero] with t ht
        simp only [ht, zero_apply]
      _ = 0 := integral_zero _ _
  have hnegativeZero : -(∫ t in Ioo a b, ⟪U t, z t⟫_ℝ) = 0 := by
    simpa only [hdualIntegral, inner_zero_left, integral_zero, zero_apply, add_zero] using he
  have hUrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] u := by
    filter_upwards [hUconst] with t ht
    rw [ht]
    exact hu.coeFn_toLp
  have htime : (∫ t in Ioo a b, ⟪U t, z t⟫_ℝ) =
      ∫ t in Ioo a b, ∫ x in D, u x * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hUrep, hz] with t hut hzt
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hut, hzt] with x hx hxt
    simp only [RCLike.inner_apply, conj_trivial, hx, hxt, mul_comm]
  refine ⟨(publicTest_l2Pair_integrable hspaceL2 hspaceL2 hφ).1, ?_⟩
  exact htime.symm.trans (neg_eq_zero.mp hnegativeZero)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
