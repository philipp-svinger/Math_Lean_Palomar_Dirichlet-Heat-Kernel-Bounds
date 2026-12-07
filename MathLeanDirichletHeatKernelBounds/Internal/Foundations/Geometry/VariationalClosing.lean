/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators

/-! Variational consequences of the public domain hypotheses. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.VariationalClosing

open Set Metric
open scoped NNReal
set_option maxHeartbeats 1600000 in
-- The proof assembles the domain geometry and the variational structure.
/-- Public domain and compact-patch hypotheses construct the comparison domain
and its quantitative defining atlas. The constructed domain immediately gives
the dense variational embedding and coercivity for every elliptic kernel. -/
theorem public_domain_variational_closing {d : ℕ}
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    {α : ℝ} {Ω K : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hα1 : α ≤ 1)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    ∃ C A B : ℝ≥0, ∃ R₀ > 0,
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ D : Set (Space (d + 1)), ∃ ρ : Space (d + 1) → ℝ,
          IsOpen D ∧ Bornology.IsBounded D ∧
          closure D ⊆ closedBall x (31 / 16 * R) ∧
          Ω ∩ ball x R ⊆ D ∧ D ⊆ Ω ∩ ball x (2 * R) ∧
          Ω ∩ ball x R = D ∩ ball x R ∧
          (∀ w ∈ ball x (R / 2), boundaryDistance Ω w = boundaryDistance D w) ∧
          DenseRange (HsZero.toL2DomainCLM (d := d + 1) s D) ∧
          (∀ («λ» Λ : ℝ) (K : Kernel (d + 1))
            (hK : IsEllipticKernel s «λ» Λ K)
            (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ),
            @IsCoercive (HsZero (d + 1) s D) inferInstance inferInstance
              (kernelBilin (Nat.succ_pos d) hK hlambda hΛ D t)) ∧
          ∀ w ∈ frontier D,
            ContDiffOn ℝ 1 ρ (ball w (R / 16)) ∧
            ρ w = 0 ∧ fderiv ℝ ρ w ≠ 0 ∧
            HolderOnWith
              (((A : ℝ) + (B : ℝ) * ((C : ℝ) * R ^ α)) *
                R⁻¹ * (R⁻¹)^α).toNNReal α.toNNReal
              (fderiv ℝ ρ) (ball w (R / 16)) ∧
            ∀ v ∈ ball w (R / 16), v ∈ D ↔ ρ v < 0 := by
  obtain ⟨C, A, B, R₀, hR₀, hcap⟩ := exists_localClosedDomain hΩ hα hα1 hK hKfront
  refine ⟨C, A, B, R₀, hR₀, ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist, hAtlas⟩ :=
    hcap x hx R hR hRsmall
  refine ⟨D, ρ, hOpen, hBdd, hCl, hIn, hOut, hAg, hDist,
    HsZero_toL2_denseRange (Nat.succ_pos d) s hs hs1 D hOpen, ?_, hAtlas⟩
  intro «λ» Λ kernel hkernel hlambda hΛ t
  exact kernelBilin_isCoercive (Nat.succ_pos d) hs hkernel hlambda hΛ D
    hOpen.measurableSet x (by positivity : 0 < 2 * R)
    (hOut.trans inter_subset_right) t

end MathLeanDirichletHeatKernelBounds.Internal.VariationalClosing
