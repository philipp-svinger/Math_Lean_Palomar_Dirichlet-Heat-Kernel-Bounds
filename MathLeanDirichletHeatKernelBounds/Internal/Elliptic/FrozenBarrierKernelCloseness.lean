/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference

/-! Compare the two literal kernels frozen at different space-time centers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set
open Variational.Applications

private theorem frozen_kernel_pair_difference_le_of_ordered_time
    {d : ℕ} {s σ lower upper : ℝ} (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hHolder : IsHolderKernelOn s σ upper (Ioo (-1 : ℝ) 0 ×ˢ univ) K)
    (t₀ t₁ : ℝ) (x₀ x₁ : Space d) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0) (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 0)
    (ht : t₁ ≤ t₀) (hx : dist x₁ x₀ < 1) (x y : Space d) (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ 0 x y).toReal - (frozenKernel K t₁ x₁ 0 x y).toReal| ≤
      upper * (‖x₁ - x₀‖ ^ σ + |t₁ - t₀| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  let z := x - y
  let a := x₁ - x₀
  let P := upper * (‖a‖ ^ σ + |t₁ - t₀| ^ (σ / (2 * s))) /
    ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have hTime : t₁ - t₀ ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith only [ht₁.1, ht₀.2], sub_nonpos.mpr ht⟩
  have hShift : a ∈ ball (0 : Space d) 1 := by
    simpa only [a, mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
  have hz : z ≠ 0 := sub_ne_zero.mpr hxy
  have hPlusNe : x₀ + z ≠ x₀ := by
    intro hz'
    have := congrArg (fun w => w - x₀) hz'
    exact hz (by simpa only [add_sub_cancel_left, sub_self] using this)
  have hMinusNe : x₀ - z ≠ x₀ := by
    intro hz'
    have hh := congrArg (fun w => w - x₀) hz'
    exact hz (neg_eq_zero.mp (by simpa only [sub_sub_cancel_left, sub_self] using hh))
  have hPlus := hHolder t₀ (x₀ + z) x₀ ⟨ht₀, mem_univ _⟩ ⟨ht₀, mem_univ _⟩ hPlusNe
    (t₁ - t₀) hTime a hShift
  have hMinus := hHolder t₀ (x₀ - z) x₀ ⟨ht₀, mem_univ _⟩ ⟨ht₀, mem_univ _⟩ hMinusNe
    (t₁ - t₀) hTime a hShift
  have he : x₀ + a = x₁ := by dsimp only [a]; abel
  have hp : x₀ + z + a = x₁ + z := by dsimp only [a]; abel
  have hm : x₀ - z + a = x₁ - z := by dsimp only [a]; abel
  rw [add_sub_cancel, he, hp, add_sub_cancel_left] at hPlus
  rw [add_sub_cancel, he, hm, sub_sub_cancel_left, norm_neg] at hMinus
  rw [abs_sub_comm] at hPlus hMinus
  rw [frozenKernel_toReal_eq hK t₀ 0 x₀ x y hxy, frozenKernel_toReal_eq hK t₁ 0 x₁ x y hxy]
  change |(1 / 2 : ℝ) * ((K t₀ (x₀ + z) x₀).toReal + (K t₀ (x₀ - z) x₀).toReal) -
      (1 / 2 : ℝ) * ((K t₁ (x₁ + z) x₁).toReal + (K t₁ (x₁ - z) x₁).toReal)| ≤ P
  calc
    _ = |(1 / 2 : ℝ) *
          (((K t₀ (x₀ + z) x₀).toReal - (K t₁ (x₁ + z) x₁).toReal) +
            ((K t₀ (x₀ - z) x₀).toReal - (K t₁ (x₁ - z) x₁).toReal))| :=
      congrArg abs (by ring)
    _ = (1 / 2 : ℝ) *
          |((K t₀ (x₀ + z) x₀).toReal - (K t₁ (x₁ + z) x₁).toReal) +
            ((K t₀ (x₀ - z) x₀).toReal - (K t₁ (x₁ - z) x₁).toReal)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (P + P) := mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add hPlus hMinus)) (by norm_num)
    _ = _ := by ring

/-- The globally Hölder source kernel gives the exact two-center bound on
the symmetrized frozen kernels, for every off-diagonal spatial pair. -/
theorem frozen_kernel_pair_difference_le_global
    {d : ℕ} {s σ lower upper : ℝ} (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hHolder : IsHolderKernelOn s σ upper (Ioo (-1 : ℝ) 0 ×ˢ univ) K)
    (t₀ t₁ : ℝ) (x₀ x₁ : Space d) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0) (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 0)
    (hx : dist x₁ x₀ < 1) (x y : Space d) (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ 0 x y).toReal - (frozenKernel K t₁ x₁ 0 x y).toReal| ≤
      upper * (‖x₁ - x₀‖ ^ σ + |t₁ - t₀| ^ (σ / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  rcases le_total t₁ t₀ with ht | ht
  · exact frozen_kernel_pair_difference_le_of_ordered_time K hK hHolder t₀ t₁ x₀ x₁
      ht₀ ht₁ ht hx x y hxy
  · have hx' : dist x₀ x₁ < 1 := (dist_comm x₀ x₁).trans_lt hx
    have h := frozen_kernel_pair_difference_le_of_ordered_time K hK hHolder t₁ t₀ x₁ x₀
      ht₁ ht₀ ht hx' x y hxy
    rwa [abs_sub_comm (frozenKernel K t₁ x₁ 0 x y).toReal, norm_sub_rev x₀ x₁,
      abs_sub_comm t₀ t₁] at h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
