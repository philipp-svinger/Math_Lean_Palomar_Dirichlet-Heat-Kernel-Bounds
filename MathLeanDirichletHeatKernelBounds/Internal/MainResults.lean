/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders

/-!
# Internal proofs of the main theorems

The results here supply the interface statements of Theorems 1.1(i), 1.1(ii), 1.2, and 1.3.
-/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Theorem 1.1(i). A continuous representative on the ambient unit cylinder satisfies the
parabolic `C^s` estimate on the closed domain half-cylinder. -/
theorem theorem_1_1_i
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω) :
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
  exact MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders.theorem_1_1_i

/-- Theorem 1.1(ii). Positivity of the continuous representative at the earlier reference time
implies a lower bound by a positive multiple of `d_Ω(x)^s` on the domain half-cylinder. -/
theorem theorem_1_1_ii
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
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
  exact MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders.theorem_1_1_ii

/-- Theorem 1.2. The quotient of normalized weak solutions has a parabolic `C^β` bound on the
closed domain half-cylinder. -/
theorem theorem_1_2
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω)
    (β c₀ δ : ℝ) (hβ : 0 < β ∧ β ≤ σ)
    (hβqrp : β ≤ min (s - 2 * s * (q⁻¹).toReal - (d : ℝ) * (r⁻¹).toReal)
      (s - 2 * s * (p⁻¹).toReal)) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      ∀ u₁ u₂ f₁ f₂ v₂ : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₁ f₁ →
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₂ f₂ →
        u₁ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        u₂ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        eLpNorm u₁ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₁) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₁ ≤ 1 →
        eLpNorm u₂ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₂) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₂ ≤ 1 →
        (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f₂ z) →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), 0 ≤ u₂ z) →
        IsContinuousRepresentativeOn (cylinder s Ω 1) u₂ v₂ →
        ∀ x₀ ∈ Ω ∩ ball 0 (1 / 2), boundaryDistance Ω x₀ = δ →
          c₀ ≤ v₂ (-((3 / 4 : ℝ) ^ (2 * s)), x₀) →
          ∃ v : SpaceTime d → ℝ,
            IsContinuousRepresentativeOn (cylinder s Ω (1 / 2)) (fun z ↦ u₁ z / u₂ z) v ∧
            ContinuousOn v (closure (cylinder s Ω (1 / 2))) ∧
            parabolicHolderNorm s β (closure (cylinder s Ω (1 / 2))) v ≤ ENNReal.ofReal C := by
  exact MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders.theorem_1_2

/-- Theorem 1.3. A jointly continuous Dirichlet heat kernel satisfies two-sided bounds by the
comparison profile, including on the diagonal. -/
theorem theorem_1_3
    (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s) (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo 0 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn
          (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω t x y / C ≤ p t x y ∧
          p t x y ≤ C * heatKernelProfile s Ω t x y := by
  exact MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders.theorem_1_3

end MathLeanDirichletHeatKernelBounds.Internal
