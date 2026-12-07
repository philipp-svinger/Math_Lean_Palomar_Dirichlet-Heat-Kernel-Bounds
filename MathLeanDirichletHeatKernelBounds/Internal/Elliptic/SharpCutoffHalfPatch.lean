/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryBufferedPhysicalPatch
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedKernelHolder

/-! The sharp half-patch estimate for a kernel that is Hölder only on the original unit cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem parabolicHolderNorm_add_le_ofReal
    {d : ℕ} {s β A B : ℝ} (hs : 0 < s) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (P : Set (SpaceTime d)) (u v : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β P u ≤ ENNReal.ofReal A)
    (hv : parabolicHolderNorm s β P v ≤ ENNReal.ofReal B) :
    parabolicHolderNorm s β P (fun z => u z + v z) ≤ ENNReal.ofReal (2 * (A + B)) := by
  have huf := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have hvf := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have hU : (parabolicHolderNorm s β P u).toReal ≤ A := by
    simpa only [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  have hV : (parabolicHolderNorm s β P v).toReal ≤ B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  refine (parabolicHolderNorm_add s β hs hβ P u v huf hvf).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hU, hV])

/-- The three cutoff terms yield the sharp estimate on the closed half-patch. The strict exponent
gap controls the cutoff errors involving the finite-exponent exterior tail. -/
theorem sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 2)
      let D := Ω ∩ ball (0 : Space d) 1
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ),
        let T := tailTimeNorm p J s (1 / 2) 0 u
        let F := mixedLpNorm q r J D f
        let N := eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) + T + F
        IsWeakSolution s K J D u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        T < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal C * N ∧
          ∀ z ∈ closure A, z.2 ∈ frontier Ω → v z = 0 := by
  have hs₂ : 0 < 2 * s := by positivity
  have hUpper : 0 < upper := hlower.trans_le hupper
  have hp₁ : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  have hInvLe := ENNReal.inv_le_inv.mpr hp.le
  have hInv : p⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
    lt_of_le_of_ne hInvLe (fun h => hp.not_ge (ENNReal.inv_le_inv.mp h.ge))
  have hTwo : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
  have hpInv : invExponent p < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hTwo hInvLe) hTwo).2 hInv
    simpa [invExponent] using h
  have hGapP : (d : ℝ) * invExponent ∞ + 2 * s * invExponent p < s := by
    simp only [invExponent_top, mul_zero, zero_add]
    have h := mul_lt_mul_of_pos_left hpInv hs₂
    linarith only [h]
  obtain ⟨Cpatch, hCpatch, hPatch⟩ := patchedKernel_elliptic_holder_global (d := d) hs hs₁ hσ hσs
  let Λ := max upper (Cpatch * upper)
  have hUpperΛ : upper ≤ Λ := le_max_left _ _
  have hΛ := hupper.trans hUpperΛ
  obtain ⟨Cb, hCb, hData⟩ := sharp_cutoff_bounded_data_exists
    hs hs₁ hds hlower hupper hp.le hq hr hGap Ω hΩ.1
  obtain ⟨Cf, hCf, hApplyF⟩ := sharp_boundary_holder_on_buffered_physical_patch_exists
    hs hs₁ hds hα hαs hσ hσs hlower hΛ hq hr hGap Ω hΩ 0
    (R := 5 / 9) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, hApplyP⟩ := sharp_boundary_holder_on_buffered_physical_patch_exists
    hs hs₁ hds hα hαs hσ hσs hlower hΛ hp₁ (by simp) hGapP Ω hΩ 0
    (R := 5 / 9) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let C := 2 * (2 * (Cf + Cp) + Cp) * Cb
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J A D K hK hKH u f T F N hu huZero hT hF
  let I := backwardInterval s 0 (6 / 9)
  let B := ball (0 : Space d) (6 / 9)
  let E := Ω ∩ B
  let U := ball (0 : Space d) (7 / 9)
  let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)
  let Kp := patchedKernel K s lower upper hlower hupper
  let F₁ (z : SpaceTime d) := exteriorCutoffSource K U 0 u z.1 z.2
  let F₂ (z : SpaceTime d) := u z *
    ∫ y in Uᶜ, (Kp z.1 z.2 y).toReal - (K z.1 z.2 y).toReal
  have hKH₀ : IsHolderKernelOn s σ upper (J ×ˢ ball (0 : Space d) 1) K := by
    simpa only [cylinder, univ_inter, Real.one_rpow, J] using hKH
  obtain ⟨hKp, hKpH⟩ := hPatch lower upper hlower hupper K hK hKH₀
  have hKpΛ : IsEllipticKernel s lower Λ Kp := by
    refine ⟨hKp.1, hKp.2.1, ?_⟩
    intro t x y hxy
    obtain ⟨hlo, hhi⟩ := hKp.2.2 t x y hxy
    refine ⟨hlo, hhi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact div_le_div_of_nonneg_right hUpperΛ (Real.rpow_nonneg (norm_nonneg _) _)
  have hIJ : I ⊆ J := by
    have h := Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 6 / 9)
      (by norm_num : (6 / 9 : ℝ) ≤ 1) hs₂.le
    exact Ioo_subset_Ioo (by linarith only [h]) le_rfl
  have hKpΛH : IsHolderKernelOn s σ Λ (I ×ˢ univ) Kp := by
    intro t x y hx hy hxy τ hτ h hh
    refine (hKpH t x y ⟨hIJ hx.1, mem_univ _⟩ ⟨hIJ hy.1, mem_univ _⟩ hxy τ hτ h hh).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
      (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨w₁, w₂, hw₁, hw₂, hv, hExt, hvZero, hSum, hN, hMv, hM₁, hM₂, hFI, hF₁, hF₂,
    hvData, hData₁, hData₂⟩ := hData K hK u f hu huZero hT hF
  let v (z : SpaceTime d) := U.indicator (fun x => u (z.1, x)) z.2 - w₁ z - w₂ z
  have hI₅ : backwardInterval s 0 (5 / 9) ⊆ I := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow (by norm_num) (by norm_num) hs₂.le) _) le_rfl
  have hB₅ : ball (0 : Space d) (5 / 9) ⊆ B := ball_subset_ball (by norm_num)
  have hZero (w : SpaceTime d → ℝ) (hw : ∀ t x, x ∉ E → w (t, x) = 0) :
      w =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.1.measurableSet))]
      with z hz
    exact hw z.1 z.2 (fun h => hz.2.2 h.1)
  have hZero₁ := hZero w₁ (fun t x h => (hExt t x h).1)
  have hZero₂ := hZero w₂ (fun t x h => (hExt t x h).2)
  obtain ⟨v₀, hv₀, hv₀C, hv₀N, hv₀Trace⟩ := hApplyF 0 I B hI₅ hB₅ Kp hKpΛ hKpΛH v f
    hv hvZero hMv hFI
  obtain ⟨v₁, hv₁, hv₁C, hv₁N, hv₁Trace⟩ := hApplyP 0 I B hI₅ hB₅ Kp hKpΛ hKpΛH w₁ F₁
    hw₁ hZero₁ hM₁ hF₁
  obtain ⟨v₂, hv₂, hv₂C, hv₂N, hv₂Trace⟩ := hApplyP 0 I B hI₅ hB₅ Kp hKpΛ hKpΛH w₂ F₂
    hw₂ hZero₂ hM₂ hF₂
  let P := centeredCylinder s Ω 0 0 (1 / 2)
  have hPA : P = A := centeredCylinder_zero_eq _ _ _
  let N₀ := Cb * N.toReal
  have hN₀ : 0 ≤ N₀ := mul_nonneg hCb.le ENNReal.toReal_nonneg
  have hB₀ : parabolicHolderNorm s s (closure P) v₀ ≤ ENNReal.ofReal (Cf * N₀) :=
    hv₀N.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvData hCf.le))
  have hB₁ : parabolicHolderNorm s s (closure P) v₁ ≤ ENNReal.ofReal (Cp * N₀) :=
    hv₁N.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hData₁ hCp.le))
  have hB₂ : parabolicHolderNorm s s (closure P) v₂ ≤ ENNReal.ofReal (Cp * N₀) :=
    hv₂N.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hData₂ hCp.le))
  have hN₀f : 0 ≤ Cf * N₀ := mul_nonneg hCf.le hN₀
  have hN₀p : 0 ≤ Cp * N₀ := mul_nonneg hCp.le hN₀
  have hAdd₁ := parabolicHolderNorm_add_le_ofReal hs hs hN₀f hN₀p (closure P) v₀ v₁ hB₀ hB₁
  have hAdd₂ := parabolicHolderNorm_add_le_ofReal hs hs (by positivity) hN₀p (closure P)
    (fun z => v₀ z + v₁ z) v₂ hAdd₁ hB₂
  let V (z : SpaceTime d) := v₀ z + v₁ z + v₂ z
  have hVC : ContinuousOn V (closure P) := (hv₀C.add hv₁C).add hv₂C
  have hOpen : IsOpen P := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hVAE : u =ᵐ[volume.restrict P] V := by
    filter_upwards [hv₀.2, hv₁.2, hv₂.2, ae_restrict_mem hOpen.measurableSet] with z h0 h1 h2 hz
    have hx : z.2 ∈ U := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9) hz.2.2
    change v z = v₀ z at h0
    change u z = v₀ z + v₁ z + v₂ z
    rw [← h0, ← h1, ← h2]
    exact (hSum z hx).symm
  have hBudget : 2 * (2 * (Cf * N₀ + Cp * N₀) + Cp * N₀) = C * N.toReal := by
    dsimp only [N₀, C]
    ring
  rw [hBudget, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hN.ne] at hAdd₂
  rw [← hPA]
  refine ⟨V, ⟨hVC.mono subset_closure, hVAE⟩, hVC, hAdd₂, ?_⟩
  intro z hz hzFront
  simp only [V, hv₀Trace z hz hzFront, hv₁Trace z hz hzFront, hv₂Trace z hz hzFront, add_zero]

/-- Sharp boundary regularity on the closed half-patch under a local kernel Hölder condition, with
bounds in terms of the local L², tail, and source norms. -/
theorem sharp_boundary_holder_on_closed_half_of_local_kernel_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 2)
      let D := Ω ∩ ball (0 : Space d) 1
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ),
        let T := tailTimeNorm p J s (1 / 2) 0 u
        let F := mixedLpNorm q r J D f
        let N := eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) + T + F
        IsWeakSolution s K J D u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        T < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal C * N := by
  obtain ⟨C, hC, h⟩ := sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap Ω hΩ
  refine ⟨C, hC, ?_⟩
  intro J A D K hK hKH u f T F N hu hZero hT hF
  obtain ⟨v, hv, hvC, hvN, _⟩ := h K hK hKH u f hu hZero hT hF
  exact ⟨v, hv, hvC, hvN⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
