/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.TimeMargins

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.KernelScaling

open Set Metric
open MathLeanDirichletHeatKernelBounds.Internal

/-- The reversed shift is used only where its later original base is buffered. -/
theorem reversed_buffered_kernel {d : ℕ} {K : Kernel d}
    {c : Space d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (hH : IsHolderKernelOn s σ Λ (Ioo a b ×ˢ ball c B) K)
    (t τ : ℝ) (x y h : Space d) (r δ : ℝ)
    (ht : t ∈ Ioo (a + δ) (b - δ))
    (hτbuffer : -δ < τ)
    (hx : x ∈ ball c r) (hy : y ∈ ball c r)
    (hspace : r + ‖h‖ < B)
    (hxy : x ≠ y) (hτ : τ ∈ Ioc (-1 : ℝ) 0)
    (hh : h ∈ ball (0 : Space d) 1) :
    IsEllipticKernel s «λ» Λ (reverseKernel a b K) ∧
    |(reverseKernel a b K (t + τ) (x + h) (y + h)).toReal -
      (reverseKernel a b K t x y).toReal| ≤
      Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have htime : a + b - (t + τ) ∈ Ioo a b := by
    constructor <;> dsimp at * <;> linarith [ht.1, ht.2, hτbuffer, hτ.2]
  exact ⟨IsEllipticKernel.reverse hK a b,
    reverseKernel_holder_buffered hH t τ x y h r htime hx hy hspace hxy hτ hh⟩

end MathLeanDirichletHeatKernelBounds.Internal.KernelScaling
