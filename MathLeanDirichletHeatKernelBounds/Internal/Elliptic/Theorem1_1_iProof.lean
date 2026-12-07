/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpLocalAmbientUnitRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

/-! The proof of Theorem 1.1(i) at the frozen statement. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- The same representative is continuous on the original ambient cylinder
and has the sharp Hölder bound on the original closed domain half patch. -/
theorem theorem_1_1_i_proof
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (_hboundary : (0 : Space d) ∈ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      ∀ u f : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f < ∞ →
        eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn (cylinder s univ 1) u v ∧
          ContinuousOn v (closure (cylinder s Ω (1 / 2))) ∧
          parabolicHolderNorm s s (closure (cylinder s Ω (1 / 2))) v ≤
            ENNReal.ofReal C *
              (eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
                eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) +
                mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f) := by
  classical
  have hs₂ : 0 < 2 * s := by positivity [hs.1]
  have hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s := by
    have h := mul_lt_mul_of_pos_left hqr hs₂
    have hLeft : (2 * s) * ((q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal) =
        (d : ℝ) * invExponent r + 2 * s * invExponent q := by
      dsimp only [invExponent]
      have hD : (2 * s) * ((d : ℝ) / (2 * s)) = (d : ℝ) := by
        rw [mul_comm, div_mul_cancel₀ _ hs₂.ne']
      rw [mul_add, ← mul_assoc, hD]
      ring
    rw [hLeft] at h
    linarith only [h]
  obtain ⟨C, hC, hHalf⟩ := sharp_boundary_holder_on_closed_half_of_local_kernel_exists
    hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2 hp hq hr hGap Ω hΩ
  refine ⟨C, hC, ?_⟩
  intro K hK hKH u f hu huZero hF hT
  obtain ⟨V, hV, hVC, hNorm⟩ := hHalf K hK hKH u f hu huZero hT hF
  obtain ⟨W, hW⟩ := sharp_local_kernel_ambient_unit_rep_exists
    hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2 hp hq hr hGap
    Ω hΩ K hK hKH u f hu huZero hF hT
  let A := cylinder s Ω (1 / 2)
  let B := cylinder s (univ : Set (Space d)) 1
  let S := closure A
  have hA : IsOpen A := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hB : IsOpen B := isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
  have hAB : A ⊆ B := by
    have hTime : (1 / 2 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
    apply Set.prod_mono
    · exact Ioo_subset_Ioo (by simpa only [Real.one_rpow] using (neg_le_neg hTime.le)) le_rfl
    · exact inter_subset_inter (subset_univ _) (ball_subset_ball (by norm_num))
  have hEqA : EqOn V W A :=
    continuousRepresentative_unique hA hV (continuousRepresentative_restrict hAB hW)
  have hEq : EqOn V W (S ∩ B) :=
    hEqA.of_subset_closure (hVC.mono inter_subset_left) (hW.1.mono inter_subset_right)
      (subset_inter subset_closure hAB) inter_subset_left
  let v (z : SpaceTime d) := if z ∈ S then V z else W z
  have hvS : EqOn v V S := fun z hz => ite_eq_left hz
  have hvB : EqOn v W B := by
    intro z hz
    by_cases h : z ∈ S
    · exact (hvS h).trans (hEq ⟨h, hz⟩)
    · exact ite_eq_right h
  have hNormEq : parabolicHolderNorm s s S v = parabolicHolderNorm s s S V := by
    unfold parabolicHolderNorm
    congr 1
    · exact iSup_congr (fun z : S => by rw [hvS z.property])
    · exact iSup_congr (fun z : S =>
        iSup_congr (fun w : S => by rw [hvS z.property, hvS w.property]))
  refine ⟨v, ⟨hW.1.congr hvB, hW.2.trans (hvB.symm.aeEq_restrict hB.measurableSet)⟩,
    hVC.congr hvS, ?_⟩
  change parabolicHolderNorm s s S v ≤ _
  rw [hNormEq]
  exact hNorm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
