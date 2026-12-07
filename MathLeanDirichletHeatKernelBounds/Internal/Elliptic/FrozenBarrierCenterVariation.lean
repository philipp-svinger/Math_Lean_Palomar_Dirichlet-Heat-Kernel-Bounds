/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenBarrierKernelCloseness
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorProfileCloseness

/-! The actual stationary barrier varies with its frozen space-time center. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- Near frozen centers have close barriers for the same separated exterior
datum. Anchoring the spatial seminorm at a nearest exterior point yields
the exact distance power in the pointwise difference. -/
theorem frozen_barrier_center_variation_exists
    {d : ℕ} {s α σ η lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hη : 0 < η) (hηs : η < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hD : IsC1AlphaDomain α D) (hOut : D ⊆ Ω ∩ ball 0 2)
    (g : Space d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hComp : HasCompactSupport g)
    (hSupp : tsupport g ⊆ (ball (0 : Space d) 3)ᶜ) (hRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (Ioo (-1 : ℝ) 0 ×ˢ univ) K →
      ∀ (t₀ t₁ : ℝ) (x₀ x₁ : Space d),
        t₀ ∈ Ioo (-1 : ℝ) 0 → t₁ ∈ Ioo (-1 : ℝ) 0 → dist x₁ x₀ < 1 →
      ∀ (ψ₀ ψ₁ : Space d → ℝ),
        MemHs s ψ₀ → MemHs s ψ₁ → Continuous ψ₀ → Continuous ψ₁ →
        (∀ x ∉ D, ψ₀ x = g x) → (∀ x ∉ D, ψ₁ x = g x) →
        (∀ w : HsZero d s D,
          energyForm (frozenKernel K t₀ x₀) 0 ψ₀ (Hs.toL2 s (w : Hs d s)) = 0) →
        (∀ w : HsZero d s D,
          energyForm (frozenKernel K t₁ x₁) 0 ψ₁ (Hs.toL2 s (w : Hs d s)) = 0) →
        let A := ‖x₁ - x₀‖ ^ σ + |t₁ - t₀| ^ (σ / (2 * s))
        (∀ x y, |(ψ₀ x - ψ₁ x) - (ψ₀ y - ψ₁ y)| ≤ C * A * ‖x - y‖ ^ (s - η)) ∧
        ∀ x ∈ Ω, |ψ₀ x - ψ₁ x| ≤ C * A * boundaryDistance Ω x ^ (s - η) := by
  obtain ⟨B, hB, hClose⟩ := separated_exterior_harmonic_profile_closeness_exists
    hs hs₁ hds hlower hupper hα hαs hη hηs D hD (hOut.trans inter_subset_right)
    g hg hComp hSupp hRange
  have hU : 0 < upper := hlower.trans_le hupper
  refine ⟨B * upper, mul_pos hB hU, ?_⟩
  intro K hK hHolder t₀ t₁ x₀ x₁ ht₀ ht₁ hx ψ₀ ψ₁ hHs₀ hHs₁ hψ₀ hψ₁ hExt₀ hExt₁
    hForm₀ hForm₁ A
  let K₀ := frozenKernel K t₀ x₀ 0
  let K₁ := frozenKernel K t₁ x₁ 0
  have hAE₀ : ψ₀ =ᵐ[volume.restrict Dᶜ] g :=
    ae_restrict_of_forall_mem hD.1.measurableSet.compl hExt₀
  have hAE₁ : ψ₁ =ᵐ[volume.restrict Dᶜ] g :=
    ae_restrict_of_forall_mem hD.1.measurableSet.compl hExt₁
  have hA : 0 ≤ A :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨w₀, w₁, hEq₀, hEq₁, hw₀, hw₁, _, hDiff⟩ :=
    hClose K₀ K₁ (frozenKernel_isElliptic hK t₀ x₀) (frozenKernel_isElliptic hK t₁ x₁)
      (fun x y a => frozenKernel_translation_invariant K t₀ x₀ 0 a x y)
      (fun x y a => frozenKernel_translation_invariant K t₁ x₁ 0 a x y)
      (upper * A) (mul_nonneg hU.le hA)
      (frozen_kernel_pair_difference_le_global K hK hHolder t₀ t₁ x₀ x₁ ht₀ ht₁ hx)
      ψ₀ ψ₁ hHs₀ hHs₁ hAE₀ hAE₁ hForm₀ hForm₁
  have h₀ : EqOn ψ₀ w₀ univ := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEq₀)
    isOpen_univ hψ₀.continuousOn hw₀.continuousOn
  have h₁ : EqOn ψ₁ w₁ univ := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEq₁)
    isOpen_univ hψ₁.continuousOn hw₁.continuousOn
  have hOsc (x y : Space d) :
      |(ψ₀ x - ψ₁ x) - (ψ₀ y - ψ₁ y)| ≤ (B * upper) * A * ‖x - y‖ ^ (s - η) := by
    rw [h₀ (mem_univ x), h₁ (mem_univ x), h₀ (mem_univ y), h₁ (mem_univ y)]
    exact (hDiff x y).trans_eq (by ring)
  refine ⟨hOsc, ?_⟩
  intro x hx'
  obtain ⟨y, hy, he⟩ := exists_nearest_compl_frontier hΩ hx' hΩc
  have hyD : y ∉ D := fun h => hy.2 (hOut h).1
  have h := hOsc x y
  rw [hExt₀ y hyD, hExt₁ y hyD, sub_self, sub_zero, ← dist_eq_norm, ← he] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
