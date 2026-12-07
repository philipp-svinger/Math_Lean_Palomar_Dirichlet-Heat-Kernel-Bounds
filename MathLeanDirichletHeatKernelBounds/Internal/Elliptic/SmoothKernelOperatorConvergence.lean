/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EllipticKernelWeakCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelReferenceTest

/-! One kernel subsequence gives pointwise convergence of the actual symmetric
operator integrals for every smooth compactly supported test. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- One subsequence and one elliptic limit kernel give convergence of the operator for every
smooth compactly supported test and every evaluation point. The operator uses the full symmetric
second difference. -/
theorem exists_ellipticKernel_smooth_operator_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ x : Space d,
          (∀ n, Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn n 0 h).toReal) volume) ∧
          Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal) volume ∧
          Tendsto (fun n => ∫ h,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)
            atTop (𝓝 (∫ h,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hweak⟩ :=
    exists_ellipticKernel_weak_subsequence hd hs0 hs1 hlower hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro φ hφ hcompact x
  have hq := smooth_compact_symmetric_second_difference_quotient_memLp
    hd hs0 hs1 φ hφ hcompact x
  obtain ⟨_, _, hconv⟩ := hweak _ hq
  have hpair (n : ℕ) := actual_smooth_symmetric_kernel_pairing hd hs0 hs1
    (Kn n) (hK n) hlower hlowerupper φ hφ hcompact x
  have hpairInf := actual_smooth_symmetric_kernel_pairing hd hs0 hs1
    Kinf hKinf hlower hlowerupper φ hφ hcompact x
  refine ⟨fun n => (hpair n).1, hpairInf.1, ?_⟩
  have hconv' := hconv.congr' (Filter.Eventually.of_forall fun n =>
    (hpair (σ n)).2.2.symm)
  rw [← hpairInf.2.2] at hconv'
  exact hconv'

end MathLeanDirichletHeatKernelBounds.Internal
