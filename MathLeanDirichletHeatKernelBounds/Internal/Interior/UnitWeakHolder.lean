/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHolderPair
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicHolderRepresentative
import Mathlib.Tactic.NormNum

/-! Baseline parabolic Hölder representatives for actual bounded unforced
public weak solutions with the original finite infinity-tail datum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual bounded unforced weak solution has an AE equal continuous
representative on the proper quarter-cylinder, with data-only parabolic
Hölder exponent and coefficient. -/
theorem publicWeak_unit_bounded_parabolic_holder_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ beta C : ℝ, 0 < beta ∧ beta < min 1 (2 * s) ∧ 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (ball (0 : Space d) 1) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2) (0 : Space d) u < ∞ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ A) →
        ∃ v : {z : SpaceTime d // z ∈
            Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → ℝ,
          Continuous v ∧
          HolderWith (Real.toNNReal (2 * C *
              (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2) (0 : Space d) u).toReal)))
            (Real.toNNReal (min beta (beta / (2 * s)))) v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈
              Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → SpaceTime d),
            u z.val = v z) ∧
          ∀ z w : {z : SpaceTime d // z ∈
            Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
            |v z - v w| ≤ C *
              (‖z.val.2 - w.val.2‖ ^ beta +
                |z.val.1 - w.val.1| ^ (beta / (2 * s))) *
              (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
                (0 : Space d) u).toReal) := by
  obtain ⟨beta, C, hbeta, hbetaCap, hC, hPair⟩ :=
    publicWeak_unit_parabolic_holder_pair_bound_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨beta, C, hbeta, hbetaCap, hC, ?_⟩
  intro K hK u hWeak hTail A hA hLocal
  let M : ℝ := A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
    (0 : Space d) u).toReal
  have hM : 0 ≤ M := add_nonneg hA ENNReal.toReal_nonneg
  obtain ⟨v, hv, hAE, hParabolic⟩ :=
    exists_holderWith_ae_eq_of_ae_parabolic_pair_bound_on_quarterCylinder
      hs0 hbeta hbetaCap hC.le hM u (hPair K hK u hWeak hTail A hA hLocal)
  refine ⟨v, ?_, hv, hAE, hParabolic⟩
  apply hv.continuous
  exact Real.toNNReal_pos.mpr
    (lt_min hbeta (div_pos hbeta (mul_pos (by norm_num) hs0)))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
