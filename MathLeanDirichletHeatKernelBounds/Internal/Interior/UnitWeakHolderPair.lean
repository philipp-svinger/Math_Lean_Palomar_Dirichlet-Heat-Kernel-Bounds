/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UniformLocalOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicOscillationPairBound

/-! The actual unforced public weak solution supplies every local oscillation
input of the parabolic AE pair estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A bounded actual unforced weak solution with a finite original infinity
tail has a data-only parabolic Hölder estimate for almost every pair in the
quarter-cylinder. Every local oscillation and tail input is produced internally. -/
theorem publicWeak_unit_parabolic_holder_pair_bound_exists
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
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
        ∀ᵐ w ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
          |u z - u w| ≤ C *
            (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))) *
            (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
              (0 : Space d) u).toReal) := by
  obtain ⟨beta, Cosc, r0, hbeta, hbetaCap, hCosc, hr0, _, _, hUniform⟩ :=
    publicWeak_uniform_local_power_oscillation_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨C, _, hC, hPair⟩ :=
    uniform_local_ae_oscillation_parabolic_pair_bound
      (d := d) hs0 hbeta hCosc.le hr0
  refine ⟨beta, C, hbeta, hbetaCap, hC, ?_⟩
  intro K hK u hWeak hTail A hA hLocal
  let M : ℝ := A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
    (0 : Space d) u).toReal
  have hM : 0 ≤ M := add_nonneg hA ENNReal.toReal_nonneg
  have hLocalM : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M :=
    hLocal.mono fun _ hz => hz.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  exact hPair M hM u hLocalM (hUniform K hK u hWeak hTail A hA hLocal)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
