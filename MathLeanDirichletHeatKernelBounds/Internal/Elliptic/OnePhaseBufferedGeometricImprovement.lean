/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMovingZeroApproximateMaximum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Buffered geometric improvement for bounded finite-interaction minima.
The domain buffer is part of the configurations chosen in the contradiction. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- Fixed structural data and a positive phase penalty give a genuine improved
point near an eligible positive tangent ball. The constants precede the domain,
kernel, minimum and points. This is an internal bounded-minimum result. -/
theorem onePhase_bounded_buffered_geometric_improvement_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ B : ℝ, 2 ≤ B ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D →
            ∀ y x : Space d, y ∈ ball (0 : Space d) (1 / 8 : ℝ) →
              u y = 0 → 0 < dist x y →
              ball x (dist x y) ⊆ D →
              (∀ q ∈ ball x (dist x y), 0 < u q) →
              B * dist x y < 1 / 8 →
              ∃ q ∈ ball y (B * dist x y), (1 + ε) * u x ≤ u q := by
  classical
  by_contra! hbad
  have hcounter (n : ℕ) :=
    hbad ((n : ℝ) + 2) (by have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)); linarith only [hn])
      (1 / ((n : ℝ) + 1)) (by positivity)
  choose K hK htrans D hDopen hDbounded hDunit u hminimum hrange hcontinuous
    y x hy hzero hr hball hpositive hbuffer hfailure using hcounter
  let r : ℕ → ℝ := fun n => dist (x n) (y n)
  let z : ℕ → Space d := fun n => (r n)⁻¹ • (x n - y n)
  have hz (n : ℕ) : ‖z n‖ = 1 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr n)),
      ← dist_eq_norm]
    exact inv_mul_cancel₀ (hr n).ne'
  have hx (n : ℕ) : y n + r n • z n = x n := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
    abel
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hN, hNn]
  have hrzero : Tendsto r atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * ((n : ℝ) + 2)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hR).const_mul (1 / 8 : ℝ)
    apply squeeze_zero (fun n => (hr n).le) _ hlim
    intro n
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    simpa only [r, mul_comm] using (hbuffer n).le
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hball' (n : ℕ) : ball (y n + r n • z n) (r n) ⊆ D n := by
    rw [hx n]
    exact hball n
  have hpositive' (n : ℕ) : ∀ q ∈ ball (y n + r n • z n) (r n), 0 < u n q := by
    rw [hx n]
    exact hpositive n
  have happrox (n : ℕ) (q : Space d) (hq : ‖q‖ < (n : ℝ) + 2) :
      u n (y n + r n • q) ≤
        (1 + 1 / ((n : ℝ) + 1)) * u n (y n + r n • z n) := by
    rw [hx n]
    apply (hfailure n (y n + r n • q) _).le
    change dist (y n + r n • q) (y n) < ((n : ℝ) + 2) * r n
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr n)]
    simpa only [mul_comm] using mul_lt_mul_of_pos_left hq (hr n)
  exact onePhase_moving_zero_approximate_maximum_sequence_impossible
    hd hs hs1 hlower hupper M hM K hK htrans D hDopen hDbounded hDunit
    u hminimum hrange hcontinuous y z hy hzero hz r hr hrzero hball' hpositive'
    (fun n : ℕ => (n : ℝ) + 2) (fun n : ℕ => 1 / ((n : ℝ) + 1))
    hR hε happrox

end MathLeanDirichletHeatKernelBounds.Internal
