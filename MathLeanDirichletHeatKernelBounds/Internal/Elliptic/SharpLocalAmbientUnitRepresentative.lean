/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpLocalAmbientPhysicalRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.TimeMargins
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! One original representative throughout the full ambient open cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Every point of the ambient open unit cylinder has an original
continuous representative nearby. The finite ordinary time tail at the
actual small scale comes from the original buffered weighted-tail bound.
Open-cover uniqueness then gives a single representative. -/
theorem sharp_local_kernel_ambient_unit_rep_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (cylinder s univ 1) K)
    (u f : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let D := Ω ∩ ball (0 : Space d) 1
    let A := cylinder s (univ : Set (Space d)) 1
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v := by
  classical
  intro J D A hu huZero hF hT
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨Cw, _, hWeighted⟩ := Interior.publicWeak_buffered_weightedTail_original_L2_bound
    hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  obtain ⟨hMass, hMassFin⟩ := unit_weak_l2_norm_eq_and_finite Ω hΩ.1 K u f hu huZero
  have hFullMassFin : eLpNorm u 2 (volume.restrict (J ×ˢ ball (0 : Space d) 1)) < ∞ :=
    hMass.trans_lt hMassFin
  have hOriginalFin :
      eLpNorm u 2 (volume.restrict (J ×ˢ ball (0 : Space d) 1)) +
        tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hFullMassFin, hT⟩, hF⟩
  have hLocal (z : A) : ∃ (Q : Set (SpaceTime d)) (v : SpaceTime d → ℝ),
      IsOpen Q ∧ z.val ∈ Q ∧ Q ⊆ A ∧ IsContinuousRepresentativeOn Q u v := by
    have ht : z.val.1 ∈ J := by
      have h := z.property.1
      simpa only [Real.one_rpow] using h
    have hx : ‖z.val.2‖ < 1 := by simpa only [mem_ball, dist_zero_right] using z.property.2.2
    let a := (-z.val.1) ^ (2 * s)⁻¹
    have ha₀ : 0 ≤ a := Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _
    have ha₁ : a < 1 := Real.rpow_lt_one (neg_nonneg.mpr ht.2.le)
      (by linarith only [ht.1]) (inv_pos.mpr hs₂)
    obtain ⟨τ, hτ, hτ₁⟩ := exists_between (max_lt (by norm_num : (1 / 2 : ℝ) < 1) ha₁)
    have hτhalf : 1 / 2 ≤ τ := (le_max_left _ _).trans hτ.le
    have hτpos : 0 < τ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hτhalf
    have haτ : a < τ := (le_max_right _ _).trans_lt hτ
    have haPow : a ^ (2 * s) = -z.val.1 := Real.rpow_inv_rpow (neg_nonneg.mpr ht.2.le) hs₂.ne'
    have hPast : -τ ^ (2 * s) < z.val.1 := by
      have h := Real.rpow_lt_rpow ha₀ haτ hs₂
      rw [haPow] at h
      linarith only [h]
    let Jτ := backwardInterval s 0 τ
    have hτJ : Jτ ⊆ J := by
      have hτPow := Real.rpow_lt_one hτpos.le hτ₁ hs₂
      exact Ioo_subset_Ioo (by linarith only [hτPow]) le_rfl
    have hWFin : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
        (volume.restrict Jτ) < ∞ :=
      (hWeighted τ hτhalf hτ₁ p hp.le Ω hΩ.1 K hK u f hu huZero hF hT).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOriginalFin)
    let δ := min (z.val.1 + τ ^ (2 * s)) (-z.val.1)
    have hδ : 0 < δ := lt_min (by linarith only [hPast]) (neg_pos.mpr ht.2)
    obtain ⟨R, hR, hRx, hRt⟩ := admissibleRadius_exists (2 * s) 1 δ (1 - ‖z.val.2‖)
      hs₂ one_pos hδ (sub_pos.mpr hx)
    simp only [one_mul] at hRx hRt
    have hR₁ : R ≤ 1 := by linarith only [hRx, norm_nonneg z.val.2]
    let b := (R * (1 / 2 : ℝ)) ^ (2 * s)
    have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have hbR : b ≤ R ^ (2 * s) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hR]) hs₂.le
    let t₀ := z.val.1 + b / 2
    have ht₀ : t₀ ≤ 0 := by
      have hh := hRt.trans_le (min_le_right _ _)
      dsimp only [t₀]
      linarith only [hbR, hh, ht.2]
    let I := backwardInterval s t₀ R
    let B := ball z.val.2 R
    let E := Ω ∩ B
    have hIτ : I ⊆ Jτ := by
      have hh := hRt.trans_le (min_le_left _ _)
      refine backwardInterval_subset ?_ ht₀
      dsimp only [t₀]
      linarith only [hh, hb]
    have hIJ : I ⊆ J := hIτ.trans hτJ
    have hBall : B ⊆ ball (0 : Space d) 1 := by
      apply ball_subset_of_center_distance
      simp only [sub_zero]
      linarith only [hRx]
    have hE : E ⊆ D := inter_subset_inter_right Ω hBall
    have huI := IsWeakSolution.restrict s K J I D E u f hu isOpen_Ioo hIJ
      (hΩ.1.inter isOpen_ball) hE
    have hZeroI := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIJ (sdiff_subset_sdiff_left hBall)) huZero
    have hFI := (Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hE
      hu.2.2.2.2.1).trans_lt hF
    have hMeas := hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hτJ (le_rfl : (univ : Set (Space d)) ⊆ univ)) le_rfl)
    have hTailτ := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm hd hs
      (show 0 < R * (1 / 2) by positivity)
      (show R * (1 / 2) ≤ 1 by linarith only [hR₁]) z.val.2 hx.le p Jτ u hMeas
    have hTailI : tailTimeNorm p I s (R * (1 / 2)) z.val.2 u < ∞ :=
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hIτ le_rfl)).trans hTailτ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWFin)
    have hAj : A = J ×ˢ ball (0 : Space d) 1 := by
      simp only [A, J, cylinder, Real.one_rpow, univ_inter]
    have hFit : centeredCylinder s (univ : Set (Space d)) t₀ z.val.2 R ⊆ A := by
      calc
        centeredCylinder s (univ : Set (Space d)) t₀ z.val.2 R ⊆ J ×ˢ ball 0 1 := by
          rw [centeredCylinder, univ_inter]
          exact Set.prod_mono hIJ hBall
        _ = A := hAj.symm
    have hHK : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ z.val.2 R) K := by
      intro t x y hx hy
      exact hKH t x y (hFit hx) (hFit hy)
    obtain ⟨v, hv⟩ := sharp_local_kernel_ambient_physical_half_rep_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap Ω hΩ K hK
      t₀ z.val.2 hR hR₁ hHK u f huI hZeroI hFI hTailI
    let Q := centeredCylinder s (univ : Set (Space d)) t₀ z.val.2 (R * (1 / 2))
    have hzQ : z.val ∈ Q := by
      refine ⟨⟨?_, ?_⟩, mem_univ _, mem_ball_self (by positivity)⟩ <;>
        dsimp only [t₀] <;> linarith only [hb]
    have hQFit : Q ⊆ centeredCylinder s (univ : Set (Space d)) t₀ z.val.2 R :=
      centeredCylinder_mono hs (by positivity) (by linarith only [hR])
    exact ⟨Q, v, isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball), hzQ, hQFit.trans hFit, hv⟩
  choose Q v hQ hzQ hSub hv using hLocal
  have hCover : A ⊆ ⋃ z : A, Q z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzQ ⟨z, hz⟩⟩
  obtain ⟨V, hV, _⟩ := continuousRepresentative_glue_openCover Q hQ hSub hCover u v hv
  exact ⟨V, hV⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
