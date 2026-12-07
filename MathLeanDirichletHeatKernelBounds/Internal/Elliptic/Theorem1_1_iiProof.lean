/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.Theorem1_1_iProof
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfPhysicalNearBoundary
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfAwayFromBoundary

/-! The proof at the frozen statement of Theorem 1.1(ii). -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The original continuous representative satisfies the sharp Hopf bound
on the entire half cylinder whenever the earlier positive value exists. -/
theorem theorem_1_1_ii_proof
    {d : ℕ} (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω)
    (u f : SpaceTime d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K →
      IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f < ∞ →
      eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) < ∞ →
      (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), 0 ≤ u z) →
      ∃ v : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn (cylinder s univ 1) u v ∧
        ((∃ x₀ ∈ Ω ∩ ball 0 (1 / 2),
            0 < v (-((3 / 4 : ℝ) ^ (2 * s)), x₀)) →
          ∀ z ∈ cylinder s Ω (1 / 2),
            C * boundaryDistance Ω z.2 ^ s ≤ v z) := by
  classical
  let J := Ioo (-1 : ℝ) 0
  let D := Ω ∩ ball (0 : Space d) 1
  let admissible (K : Kernel d) : Prop :=
    IsEllipticKernel s «λ» Λ K ∧
      IsHolderKernelOn s σ Λ (cylinder s univ 1) K ∧
      IsWeakSolution s K J D u f ∧
      u =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ Ω))] 0 ∧
      mixedLpNorm q r J D f < ∞ ∧
      tailTimeNorm p J s (1 / 2) 0 u < ∞ ∧
      (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f z) ∧
      (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z)
  by_cases h : ∃ K, admissible K
  · obtain ⟨K, hK, hHolder, hWeak, hZero, hF, hTail, hf₀, hu₀⟩ := h
    obtain ⟨_, _, hRep⟩ := theorem_1_1_i_proof s α σ «λ» Λ p q r Ω
      hs hd hα hσ hellipticity hp hq hr hqr hΩ hboundary
    obtain ⟨U, hU, _, _⟩ := hRep K hK hHolder u f hWeak hZero hF hTail
    by_cases hEarlier : ∃ x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2),
        0 < U (-((3 / 4 : ℝ) ^ (2 * s)), x₀)
    · have hs₂ : 0 < 2 * s := by positivity [hs.1]
      have hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s := by
        have hScaled := mul_lt_mul_of_pos_left hqr hs₂
        have hEq : (2 * s) * ((q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal) =
            (d : ℝ) * invExponent r + 2 * s * invExponent q := by
          dsimp only [invExponent]
          have hd' : (2 * s) * ((d : ℝ) / (2 * s)) = (d : ℝ) := by
            rw [mul_comm, div_mul_cancel₀ _ hs₂.ne']
          rw [mul_add, ← mul_assoc, hd']
          ring
        rw [hEq] at hScaled
        linarith only [hScaled]
      have hf : ∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z := by
        simpa only [J, D, cylinder, Real.one_rpow] using hf₀
      obtain ⟨c₁, δ, hc₁, hδ, hNear⟩ := hopf_positive_depth_near_boundary_exists
        hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2 hp.le hq hr hGap
        Ω hΩ hboundary K hK hHolder u f U hWeak hZero hF hTail hf hu₀ hU hEarlier
      obtain ⟨c₂, hc₂, hFar⟩ := hopf_positive_depth_away_from_boundary_exists
        hs.1 hs.2 hd hellipticity.1 hellipticity.2 hp.le hq hr hGap Ω hΩ.1 hboundary K hK
        u f U hδ hWeak hZero hF hTail hf hu₀ hU hEarlier
      refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun _ _ _ _ _ _ _ _ _ => ⟨U, hU, ?_⟩⟩
      intro _ z hz
      have hDepth : 0 ≤ boundaryDistance Ω z.2 ^ s :=
        Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _
      by_cases hz₀ : boundaryDistance Ω z.2 ≤ δ
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hDepth).trans
          (hNear z hz hz₀)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hDepth).trans
          (hFar z hz (le_of_not_ge hz₀))
    · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ => ⟨U, hU, fun hrise => (hEarlier hrise).elim⟩⟩
  · refine ⟨1, one_pos, ?_⟩
    intro K hK hKH hW hZ hF hT hf hu
    exact (h ⟨K, hK, hKH, hW, hZ, hF, hT, hf, hu⟩).elim

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
