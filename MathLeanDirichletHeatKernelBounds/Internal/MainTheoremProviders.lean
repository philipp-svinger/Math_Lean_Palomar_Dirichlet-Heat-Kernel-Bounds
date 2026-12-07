/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.Theorem1_1_iProof
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.Theorem1_1_iiProof
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.Theorem1_2Proof
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.Theorem1_3Proof

/-! The proof providers use automatic parameters to pick up the binders in the surrounding
theorem, so the proof can invoke each provider by name. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Boundary `C^s` estimate for Theorem 1.1(i). -/
theorem theorem_1_1_i
    (s : ℝ := by exact s)
    (α : ℝ := by exact α)
    (σ : ℝ := by exact σ)
    («λ» : ℝ := by exact «λ»)
    (Λ : ℝ := by exact Λ)
    (p : ℝ≥0∞ := by exact p)
    (q : ℝ≥0∞ := by exact q)
    (r : ℝ≥0∞ := by exact r)
    (Ω : Set (Space d) := by exact Ω)
    (hs : 0 < s ∧ s < 1 := by exact hs)
    (hd : 2 * s < (d : ℝ) := by exact hd)
    (hα : 0 < α ∧ α < s := by exact hα)
    (hσ : 0 < σ ∧ σ < s := by exact hσ)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ := by exact hellipticity)
    (hp : 2 < p := by exact hp)
    (hq : 1 ≤ q := by exact hq)
    (hr : 1 ≤ r := by exact hr)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2 := by exact hqr)
    (hΩ : IsC1AlphaDomain α Ω := by exact hΩ)
    (hboundary : (0 : Space d) ∈ frontier Ω := by exact hboundary) :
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
  exact Elliptic.theorem_1_1_i_proof (d := d) s α σ «λ» Λ p q r Ω hs hd hα hσ hellipticity hp hq
    hr hqr hΩ hboundary

/-- Parabolic Hopf lower bound for Theorem 1.1(ii). -/
theorem theorem_1_1_ii
    (s : ℝ := by exact s)
    (α : ℝ := by exact α)
    (σ : ℝ := by exact σ)
    («λ» : ℝ := by exact «λ»)
    (Λ : ℝ := by exact Λ)
    (p : ℝ≥0∞ := by exact p)
    (q : ℝ≥0∞ := by exact q)
    (r : ℝ≥0∞ := by exact r)
    (Ω : Set (Space d) := by exact Ω)
    (hs : 0 < s ∧ s < 1 := by exact hs)
    (hd : 2 * s < (d : ℝ) := by exact hd)
    (hα : 0 < α ∧ α < s := by exact hα)
    (hσ : 0 < σ ∧ σ < s := by exact hσ)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ := by exact hellipticity)
    (hp : 2 < p := by exact hp)
    (hq : 1 ≤ q := by exact hq)
    (hr : 1 ≤ r := by exact hr)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2 := by exact hqr)
    (hΩ : IsC1AlphaDomain α Ω := by exact hΩ)
    (hboundary : (0 : Space d) ∈ frontier Ω := by exact hboundary)
    (u : SpaceTime d → ℝ := by exact u)
    (f : SpaceTime d → ℝ := by exact f) :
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
  exact Elliptic.theorem_1_1_ii_proof (d := d) s α σ «λ» Λ p q r Ω hs hd hα hσ hellipticity hp hq
    hr hqr hΩ hboundary u f

/-- Boundary Harnack estimate for Theorem 1.2. -/
theorem theorem_1_2
    (s : ℝ := by exact s)
    (α : ℝ := by exact α)
    (σ : ℝ := by exact σ)
    («λ» : ℝ := by exact «λ»)
    (Λ : ℝ := by exact Λ)
    (p : ℝ≥0∞ := by exact p)
    (q : ℝ≥0∞ := by exact q)
    (r : ℝ≥0∞ := by exact r)
    (Ω : Set (Space d) := by exact Ω)
    (hs : 0 < s ∧ s < 1 := by exact hs)
    (hd : 2 * s < (d : ℝ) := by exact hd)
    (hα : 0 < α ∧ α < s := by exact hα)
    (hσ : 0 < σ ∧ σ < s := by exact hσ)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ := by exact hellipticity)
    (hp : 2 < p := by exact hp)
    (hq : 1 ≤ q := by exact hq)
    (hr : 1 ≤ r := by exact hr)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2 := by exact hqr)
    (hΩ : IsC1AlphaDomain α Ω := by exact hΩ)
    (hboundary : (0 : Space d) ∈ frontier Ω := by exact hboundary)
    (β : ℝ := by exact β)
    (c₀ : ℝ := by exact c₀)
    (δ : ℝ := by exact δ)
    (hβ : 0 < β ∧ β ≤ σ := by exact hβ)
    (hβqrp : β ≤ min (s - 2 * s * (q⁻¹).toReal - (d : ℝ) * (r⁻¹).toReal)
      (s - 2 * s * (p⁻¹).toReal) := by exact hβqrp)
    (hc₀ : 0 < c₀ := by exact hc₀)
    (hδ : 0 < δ := by exact hδ) :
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
  exact Elliptic.theorem_1_2_proof (d := d) s α σ «λ» Λ p q r Ω hs hd hα hσ hellipticity hp hq hr
    hqr hΩ hboundary β c₀ δ hβ hβqrp hc₀ hδ

/-- Two-sided Dirichlet heat-kernel bounds for Theorem 1.3. -/
theorem theorem_1_3
    (s : ℝ := by exact s)
    (α : ℝ := by exact α)
    (σ : ℝ := by exact σ)
    («λ» : ℝ := by exact «λ»)
    (Λ : ℝ := by exact Λ)
    (Ω : Set (Space d) := by exact Ω)
    (Ω' : Set (Space d) := by exact Ω')
    (hs : 0 < s ∧ s < 1 := by exact hs)
    (hd : 2 * s < (d : ℝ) := by exact hd)
    (hα : 0 < α ∧ α < s := by exact hα)
    (hσ : 0 < σ ∧ σ < s := by exact hσ)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ := by exact hellipticity)
    (hΩ : IsC1AlphaDomain α Ω := by exact hΩ)
    (hbounded : Bornology.IsBounded Ω := by exact hbounded)
    (hΩ' : IsOpen Ω' := by exact hΩ')
    (hcompact : closure Ω ⊆ Ω' := by exact hcompact) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo 0 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn
          (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω t x y / C ≤ p t x y ∧
          p t x y ≤ C * heatKernelProfile s Ω t x y := by
  exact HeatKernel.theorem_1_3_proof (d := d) s α σ «λ» Λ Ω Ω' hs hd hα hσ hellipticity hΩ
    hbounded hΩ' hcompact

end MathLeanDirichletHeatKernelBounds.Internal.MainTheoremProviders

end
