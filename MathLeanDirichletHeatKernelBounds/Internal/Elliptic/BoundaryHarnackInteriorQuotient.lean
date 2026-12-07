/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The quotient on the portion of the half patch with fixed positive depth. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem parabolicHolderNorm_le_of_exponent_le_on_small_set
    {d : ℕ} {s β γ : ℝ} (hs : 0 < s) (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≤ γ)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hSmall : ∀ z ∈ A, ∀ w ∈ A, |z.1 - w.1| ≤ 1 ∧ ‖z.2 - w.2‖ ≤ 1) :
    parabolicHolderNorm s β A u ≤ parabolicHolderNorm s γ A u := by
  unfold parabolicHolderNorm
  apply add_le_add le_rfl
  apply iSup_le
  intro z
  apply iSup_le
  intro w
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup_of_le z (le_iSup_of_le w le_rfl))
  by_cases h : z.val = w.val
  · simp only [h, sub_self, abs_zero, zero_div, le_rfl]
  · obtain ⟨ht, hx⟩ := hSmall z.val z.property w.val w.property
    have hD := parabolicHolderDenom_pos s γ hs hγ h
    have hT := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (z.val.1 - w.val.1)) ht
      (div_nonneg hβ.le (by positivity : 0 ≤ 2 * s))
      (div_le_div_of_nonneg_right hβγ (by positivity : 0 ≤ 2 * s))
    have hX := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (z.val.2 - w.val.2)) hx hβ.le hβγ
    exact div_le_div_of_nonneg_left (abs_nonneg _) hD (add_le_add hT hX)

/-- On the positive-depth portion, the order-`s` estimates of both original
representatives and the quantitative denominator give the requested
order-`β` quotient through the closure of that portion. -/
theorem boundary_harnack_inside_holder_exists
    {d : ℕ} {s β depth A B : ℝ} (hs : 0 < s) (hβ : 0 < β) (hβs : β ≤ s)
    (hDepth : 0 < depth) (hA : 0 < A) (hB : 0 < B)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let Q := cylinder s Ω (1 / 2)
    let D := Q ∩ {z : SpaceTime d | depth < boundaryDistance Ω z.2}
    ∃ C : ℝ, 0 < C ∧
    ∀ (u₁ u₂ U₁ U₂ : SpaceTime d → ℝ),
      IsContinuousRepresentativeOn Q u₁ U₁ → IsContinuousRepresentativeOn Q u₂ U₂ →
      parabolicHolderNorm s s (closure Q) U₁ ≤ ENNReal.ofReal A →
      parabolicHolderNorm s s (closure Q) U₂ ≤ ENNReal.ofReal A →
      (∀ z ∈ Q, B * boundaryDistance Ω z.2 ^ s ≤ U₂ z) →
      ∃ v : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn D (fun z => u₁ z / u₂ z) v ∧
        ContinuousOn v (closure D) ∧ parabolicHolderNorm s β (closure D) v ≤ ENNReal.ofReal C := by
  intro Q D
  let m := B * depth ^ s
  have hm : 0 < m := mul_pos hB (Real.rpow_pos_of_pos hDepth _)
  let C := 3 * A * (1 / m + A / (m * m))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u₁ u₂ U₁ U₂ hU₁ hU₂ hN₁ hN₂ hLower
  have hDopen : IsOpen D := (isOpen_Ioo.prod (hΩ.inter isOpen_ball)).inter
    (isOpen_lt continuous_const ((continuous_infDist_pt Ωᶜ).comp continuous_snd))
  have hSmall (z : SpaceTime d) (hz : z ∈ D) (w : SpaceTime d) (hw : w ∈ D) :
      |z.1 - w.1| ≤ 1 ∧ ‖z.2 - w.2‖ ≤ 1 := by
    have hs₂ : 0 < 2 * s := by positivity
    have hTime : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hs₂.le
    have hzt : z.1 ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := hz.1.1
    have hwt : w.1 ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := hw.1.1
    refine ⟨abs_le.mpr ⟨by linarith only [hzt.1, hwt.2, hTime],
      by linarith only [hzt.2, hwt.1, hTime]⟩, ?_⟩
    rw [← dist_eq_norm]
    have hTri := dist_triangle z.2 0 w.2
    rw [dist_comm (0 : Space d) w.2] at hTri
    linarith only [hTri, mem_ball.mp hz.1.2.2, mem_ball.mp hw.1.2.2]
  have hN (U : SpaceTime d → ℝ) (h : parabolicHolderNorm s s (closure Q) U ≤ ENNReal.ofReal A) :
      parabolicHolderNorm s β D U ≤ ENNReal.ofReal A :=
    (parabolicHolderNorm_le_of_exponent_le_on_small_set hs hβ hs hβs D U hSmall).trans
      ((parabolicHolderNorm_restrict s s (inter_subset_left.trans subset_closure) U).trans h)
  have hStrong (z : SpaceTime d) (hz : z ∈ D) : m ≤ U₂ z :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDepth.le hz.2.le hs.le) hB.le).trans
      (hLower z hz.1)
  have hPos (z : SpaceTime d) (hz : z ∈ D) : 0 < U₂ z := hm.trans_le (hStrong z hz)
  let Z (z : SpaceTime d) := U₁ z / U₂ z
  have hRep : IsContinuousRepresentativeOn D (fun z => u₁ z / u₂ z) Z := by
    refine ⟨(hU₁.1.mono inter_subset_left).div (hU₂.1.mono inter_subset_left)
      (fun z hz => (hPos z hz).ne'), ?_⟩
    have hSub : D ⊆ Q := inter_subset_left
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hU₁.2,
      ae_restrict_of_ae_restrict_of_subset hSub hU₂.2] with z h₁ h₂
    exact congrArg₂ (· / ·) h₁ h₂
  have hN₁' := hN U₁ hN₁
  have hN₂' := hN U₂ hN₂
  have hDiv := parabolicHolderNorm_div s β hs hβ D U₁ U₂
    (hN₁'.trans_lt ENNReal.ofReal_lt_top).ne (hN₂'.trans_lt ENNReal.ofReal_lt_top).ne m hm
    (fun z hz => (hStrong z hz).trans (le_abs_self _))
  let A₁ := (parabolicHolderNorm s β D U₁).toReal
  let A₂ := (parabolicHolderNorm s β D U₂).toReal
  have hA₁ : A₁ ≤ A := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN₁').trans_eq
    (ENNReal.toReal_ofReal hA.le)
  have hA₂ : A₂ ≤ A := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN₂').trans_eq
    (ENNReal.toReal_ofReal hA.le)
  let T := 1 / m + A₂ / (m * m)
  have hT : 0 ≤ T := add_nonneg (one_div_nonneg.mpr hm.le)
    (div_nonneg ENNReal.toReal_nonneg (mul_nonneg hm.le hm.le))
  have hTA : T ≤ 1 / m + A / (m * m) := add_le_add le_rfl
    (div_le_div_of_nonneg_right hA₂ (mul_nonneg hm.le hm.le))
  have hR : (ENNReal.ofReal (1 / m) + ENNReal.ofReal (A₂ / (m * m))).toReal = T := by
    rw [← ENNReal.ofReal_add (one_div_nonneg.mpr hm.le)
      (div_nonneg ENNReal.toReal_nonneg (mul_nonneg hm.le hm.le)), ENNReal.toReal_ofReal hT]
  have hZ : parabolicHolderNorm s β D Z ≤ ENNReal.ofReal C := by
    change parabolicHolderNorm s β D Z ≤ _ at hDiv
    change _ ≤ ENNReal.ofReal (A₁ * _) + ENNReal.ofReal (2 * A₁ * _) at hDiv
    rw [hR, ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hT)
      (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) hT)] at hDiv
    have hT₁ : A₁ * T ≤ A * (1 / m + A / (m * m)) :=
      mul_le_mul hA₁ hTA hT hA.le
    exact hDiv.trans (ENNReal.ofReal_le_ofReal (by
      dsimp only [C]
      linarith only [hT₁]))
  obtain ⟨v, hv, hEq, _, _, hvN, _⟩ := parabolicHolder_extend_closure s β hs hβ D Z
    (hZ.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨v, ⟨hv.mono subset_closure, hRep.2.trans (hEq.symm.aeEq_restrict hDopen.measurableSet)⟩,
    hv, hvN.trans hZ⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
