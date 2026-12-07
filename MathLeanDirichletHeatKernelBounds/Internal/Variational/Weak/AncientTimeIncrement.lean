/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Backward time increments preserve the ancient stationary-kernel equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem ancient_time_affine_one_apply {d : ℕ} (s τ : ℝ) (z : SpaceTime d) :
    spacetimeAffine τ 0 1 s zero_lt_one (LinearIsometryEquiv.refl ℝ (Space d)) z =
      (z.1 + τ, z.2) := by
  change (timeAffine τ 1 s zero_lt_one z.1,
    spatialAffine 0 1 zero_lt_one (LinearIsometryEquiv.refl ℝ (Space d)) z.2) = _
  simp only [timeAffine_apply, Real.one_rpow, one_mul, add_comm τ, spatialAffine_apply,
    LinearIsometryEquiv.coe_refl, id_eq, one_smul, zero_add]

/-- The scale-one pullback is the literal time translate with the same
stationary kernel and zero source. -/
theorem publicWeak_translate_time_stationary_kernel
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (I J : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ)
    (hWeak : IsWeakSolution s (fun _ => K₀) I D u (fun _ => 0))
    (τ : ℝ) (hJ : IsOpen J) (hTime : ∀ t ∈ J, t + τ ∈ I) :
    IsWeakSolution s (fun _ => K₀) J D (fun z => u (z.1 + τ, z.2)) (fun _ => 0) := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let Ip := timeAffine τ 1 s zero_lt_one ⁻¹' I
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K₀) s τ 0 1 zero_lt_one O =
      (fun _ => K₀) := by
    funext t x y
    simp only [energyFormScaledKernel, Real.one_rpow, ENNReal.ofReal_one, one_mul,
      spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq, one_smul, zero_add]
  have hSpace : spatialAffine 0 1 zero_lt_one O ⁻¹' D = D := by
    ext x
    simp only [mem_preimage, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq,
      one_smul, zero_add]
  have hp := IsWeakSolution.rescale hd s hs (fun _ => K₀) I D u (fun _ => 0) hWeak
    τ 0 1 1 zero_lt_one zero_lt_one O
  have hpEq : IsWeakSolution s (fun _ => K₀) Ip D
      (fun z => u (z.1 + τ, z.2)) (fun _ => 0) := by
    rw [hKernel, hSpace] at hp
    simpa only [inv_one, one_mul, mul_zero, ancient_time_affine_one_apply, O] using hp
  have hSub : J ⊆ Ip := by
    intro t ht
    change timeAffine τ 1 s zero_lt_one t ∈ I
    simpa only [timeAffine_apply, Real.one_rpow, one_mul, add_comm τ] using hTime t ht
  exact IsWeakSolution.restrict_time s (fun _ => K₀) Ip J D _ _ hpEq hJ hSub

private theorem ancient_time_shift_cylinders {s R τ : ℝ}
    (hs : 0 < s) (hR : 1 ≤ R) (hτ : τ ∈ Ioo (-1 : ℝ) 0) :
    let L := 2 ^ (2 * s)⁻¹ * R
    1 ≤ L ∧ R ≤ L ∧
      (∀ t ∈ Ioo (-(R ^ (2 * s))) 0, t + τ ∈ Ioo (-(L ^ (2 * s))) 0) := by
  let C : ℝ := 2 ^ (2 * s)⁻¹
  let L := C * R
  have hS : 0 < 2 * s := by positivity
  have hC : 1 ≤ C := Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hS.le)
  have hLR : R ≤ L := by
    dsimp only [L]
    exact le_mul_of_one_le_left (zero_le_one.trans hR) hC
  have hLpow : L ^ (2 * s) = 2 * R ^ (2 * s) := by
    dsimp only [L, C]
    rw [Real.mul_rpow (zero_le_one.trans hC) (zero_le_one.trans hR),
      Real.rpow_inv_rpow (by norm_num) hS.ne']
  refine ⟨hR.trans hLR, hLR, ?_⟩
  intro t ht
  have hRpow : 1 ≤ R ^ (2 * s) := Real.one_le_rpow hR hS.le
  exact ⟨by rw [hLpow]; linarith only [ht.1, hτ.1, hRpow],
    add_neg (show t < 0 from ht.2) hτ.2⟩

/-- The backward time quotient solves the same equation on each ancient centered cap and vanishes
on the original exterior. -/
theorem ancient_halfspace_time_increment_weak
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (ν : Space d)
    (u : SpaceTime d → ℝ)
    (hWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u (fun _ => 0))
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0)
    (τ : ℝ) (hτ : τ ∈ Ioo (-1 : ℝ) 0) :
    let w : SpaceTime d → ℝ := fun z => (u (z.1 + τ, z.2) - u z) / |τ| ^ (1 / 2 : ℝ)
    (∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) w (fun _ => 0)) ∧
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0 := by
  constructor
  · intro R hR
    let L := 2 ^ (2 * s)⁻¹ * R
    obtain ⟨hL, hLR, hTime⟩ := ancient_time_shift_cylinders hs hR hτ
    let H : Set (Space d) := {x | 0 < inner ℝ x ν}
    let D := H ∩ ball (0 : Space d) L
    let E := H ∩ ball (0 : Space d) R
    let I := Ioo (-(L ^ (2 * s))) 0
    let J := Ioo (-(R ^ (2 * s))) 0
    have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hSub : E ⊆ D := inter_subset_inter_right H (ball_subset_ball hLR)
    have hWL := IsWeakSolution.restrict_space s (fun _ => K₀) I D E u (fun _ => 0)
      (hWeak L hL) (hH.inter isOpen_ball) hSub
    have hWS := publicWeak_translate_time_stationary_kernel hd hs K₀ I J E u hWL τ
      isOpen_Ioo hTime
    let q := (|τ| ^ (1 / 2 : ℝ))⁻¹
    have hSum := publicWeakSolution_linear_sources hWS (hWeak R hR) q (-q)
    have hQ : (fun z : SpaceTime d => q * u (z.1 + τ, z.2) + (-q) * u z) =
        (fun z => (u (z.1 + τ, z.2) - u z) / |τ| ^ (1 / 2 : ℝ)) := by
      funext z
      rw [div_eq_mul_inv]
      change q * u (z.1 + τ, z.2) + (-q) * u z = (u (z.1 + τ, z.2) - u z) * q
      ring
    simpa only [hQ, mul_zero, add_zero] using hSum
  · let E : Set (Space d) := {x | inner ℝ x ν ≤ 0}
    let A := Iio (0 : ℝ) ×ˢ E
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine τ 0 1 s zero_lt_one O
    have hP (z : SpaceTime d) : P z = (z.1 + τ, z.2) := ancient_time_affine_one_apply s τ z
    have hSub : A ⊆ P ⁻¹' A := by
      intro z hz
      change P z ∈ A
      rw [hP]
      exact ⟨add_neg (show z.1 < 0 from hz.1) hτ.2, hz.2⟩
    have hShift := spacetimeAffine_ae_pull τ 0 1 s zero_lt_one O A hZero
    filter_upwards [hZero, ae_restrict_of_ae_restrict_of_subset hSub hShift] with z hz hzShift
    change u (P z) = 0 at hzShift
    rw [hP] at hzShift
    change (u (z.1 + τ, z.2) - u z) / |τ| ^ (1 / 2 : ℝ) = 0
    rw [hzShift, show u z = 0 from hz, sub_self, zero_div]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
