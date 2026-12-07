/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionMomentLowerBound

/-! A quantitative initial persistence interval for the cutoff moment of the
actual homogeneous energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set Variational
open scoped InnerProductSpace

/-- A scale-invariant lower bound for a fixed initial moment persists for
time of order (R^{2s}). The constants come from an initial L² budget, a
cutoff energy budget, and the initial moment. -/
theorem homogeneous_evolution_scaled_initial_moment_ge
    (d : ℕ) (s : ℝ) {m M B : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (T : HilbertTriple V H) (A : MeasurableEnergyForm T),
      (∀ r x y, A.form r x y = A.form r y x) → (∀ r x, 0 ≤ A.form r x x) →
      ∀ {a b : ℝ} (hab : a < b) {R : ℝ}, 0 < R → b - a ≤ δ * R ^ (2 * s) →
      ∀ (v : V) (f : H),
      (∀ r ∈ Ioo a b, A.form r v v ≤ B * R ^ ((d : ℝ) - 2 * s)) →
      ‖f‖ ^ 2 ≤ M * R ^ d → m * R ^ d ≤ ⟪f, T.inclusion v⟫_ℝ →
      (m / 2) * R ^ d ≤ ⟪evolution T A a b hab.le f, T.inclusion v⟫_ℝ := by
  let θ := m / (M + 1)
  let δ := min (1 / 2 : ℝ) (m * θ / (2 * (B + 1)))
  have hM1 : 0 < M + 1 := by linarith
  have hB1 : 0 < B + 1 := by linarith
  have hθ : 0 < θ := div_pos hm hM1
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro V H _ _ _ _ T A hSymm hNonneg a b hab R hR hTime v f hDiag hf hInit
  have hMom := homogeneous_evolution_moment_lower_bound T A hab hSymm hNonneg
    v (B * R ^ ((d : ℝ) - 2 * s)) hDiag θ hθ f
  have hθM : θ * M ≤ m := by
    calc
      θ * M ≤ θ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
      _ = m := div_mul_cancel₀ _ hM1.ne'
  have hδB : δ * B ≤ m * θ / 2 := by
    calc
      δ * B ≤ δ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ ≤ (m * θ / (2 * (B + 1))) * (B + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hB1.le
      _ = m * θ / 2 := by field_simp
  have hScale : R ^ (2 * s) * R ^ ((d : ℝ) - 2 * s) = R ^ d := by
    rw [← Real.rpow_add hR, show 2 * s + ((d : ℝ) - 2 * s) = d by ring,
      Real.rpow_natCast]
  have hSpacePow : 0 ≤ R ^ d := pow_nonneg hR.le _
  have hLossNorm : (θ / 4) * ‖f‖ ^ 2 ≤ (m / 4) * R ^ d := by
    calc
      (θ / 4) * ‖f‖ ^ 2 ≤ (θ / 4) * (M * R ^ d) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (θ * M / 4) * R ^ d := by ring
      _ ≤ (m / 4) * R ^ d :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθM (by norm_num))
          hSpacePow
  have hDiag0 : 0 ≤ B * R ^ ((d : ℝ) - 2 * s) := by positivity
  have hLossTime :
      (b - a) * (B * R ^ ((d : ℝ) - 2 * s)) / (2 * θ) ≤ (m / 4) * R ^ d := by
    have hCoef : δ * B / (2 * θ) ≤ m / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * θ)).mpr
      calc
        δ * B ≤ m * θ / 2 := hδB
        _ = (m / 4) * (2 * θ) := by ring
    calc
      _ ≤ (δ * R ^ (2 * s)) * (B * R ^ ((d : ℝ) - 2 * s)) / (2 * θ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hTime hDiag0) (by positivity)
      _ = (δ * B / (2 * θ)) * R ^ d := by rw [← hScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoef hSpacePow
  linarith only [hMom, hInit, hLossNorm, hLossTime]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
