/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicClosedCapCompactness
import Mathlib.Tactic.Ring

/-! One locally uniform subsequence for the residual and the literal dilated barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter Metric Set
open scoped Topology

private theorem barrier_dilation_preserves_holder
    {d : ℕ} {s M r : ℝ} (hr : 0 < r) (ψ : Space d → ℝ)
    (h : ∀ x y : Space d, |ψ x - ψ y| ≤ M * ‖x - y‖ ^ s)
    (x y : Space d) :
    |ψ (r • x) / r ^ s - ψ (r • y) / r ^ s| ≤ M * ‖x - y‖ ^ s := by
  have hP := Real.rpow_pos_of_pos hr s
  have hNorm : ‖r • x - r • y‖ ^ s = r ^ s * ‖x - y‖ ^ s := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      Real.mul_rpow hr.le (norm_nonneg _)]
  rw [← sub_div, abs_div, abs_of_pos hP]
  calc
    _ ≤ (M * ‖r • x - r • y‖ ^ s) / r ^ s :=
      div_le_div_of_nonneg_right (h (r • x) (r • y)) hP.le
    _ = (M * ‖x - y‖ ^ s) * r ^ s / r ^ s := by rw [hNorm]; ring
    _ = _ := mul_div_cancel_right₀ _ hP.ne'

/-- A common subsequence gives convergence of the rescaled elliptic barrier and the residual on
caps that include the terminal time. -/
theorem exists_parabolic_expansion_common_profile_subsequence_of_exponents
    {d : ℕ} {s M κ μ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hμ : 0 < μ) (hM : 0 ≤ M)
    (v : ℕ → SpaceTime d → ℝ)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ψ : ℕ → Space d → ℝ)
    (hψ₀ : ∀ n, ψ n 0 = 0)
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ M * ‖x - y‖ ^ s) :
    ∃ (σ : ℕ → ℕ) (vinf : SpaceTime d → ℝ) (φinf : Space d → ℝ),
      StrictMono σ ∧ Continuous vinf ∧ Continuous φinf ∧
      (∀ K : Set (SpaceTime d), IsCompact K → K ⊆ Iic (0 : ℝ) ×ˢ univ →
        TendstoUniformlyOn (fun n => v (σ n)) vinf atTop K) ∧
      (∀ K : Set (Space d), IsCompact K →
        TendstoUniformlyOn (fun n x => ψ (σ n) (r (σ n) • x) / r (σ n) ^ s) φinf atTop K) := by
  obtain ⟨vinf, τ, hv, hτ, hV⟩ := exists_parabolic_closed_cap_uniform_subsequence_of_exponents hs
    hκ hμ v hLocal
  let φ (n : ℕ) (x : Space d) := ψ (τ n) (r (τ n) • x) / r (τ n) ^ s
  have hΦ (n : ℕ) (x y : Space d) : |φ n x - φ n y| ≤ M * ‖x - y‖ ^ s :=
    barrier_dilation_preserves_holder (hr (τ n)) (ψ (τ n)) (hψ (τ n)) x y
  have hΦ₀ (n : ℕ) : φ n 0 = 0 := by simp [φ, hψ₀]
  have hBounds (R : ℝ) (hR : 0 < R) : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |φ n x| ≤ L) ∧
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |φ n x - φ n y| ≤ L * ‖x - y‖ ^ s := by
    let L := M * (1 + R ^ s)
    have hPow : 0 ≤ R ^ s := Real.rpow_nonneg hR.le _
    have hL : M ≤ L := le_mul_of_one_le_right hM (le_add_of_nonneg_right hPow)
    refine ⟨L, hM.trans hL, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · intro x hx
      have hNorm : ‖x‖ ≤ R := by simpa only [dist_zero_right] using mem_closedBall.mp hx
      have hX := hΦ n x 0
      rw [hΦ₀, sub_zero, sub_zero] at hX
      exact hX.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hNorm hs.le) hM).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM))
    · intro x _ y _
      exact (hΦ n x y).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨φinf, hφ, σ, hσ, _, hΦLimit⟩ :=
    exists_locally_uniformly_convergent_subsequence_of_eventual_local_holder_bounds hs φ hBounds
  refine ⟨τ ∘ σ, vinf, φinf, hτ.comp hσ, hv, hφ, ?_, ?_⟩
  · intro K hK hNeg
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hV K hK hNeg) ε hε)
  · exact hΦLimit

/-- The common profile subsequence at the standard residual exponents. -/
theorem exists_parabolic_expansion_common_profile_subsequence
    {d : ℕ} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (v : ℕ → SpaceTime d → ℝ)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ψ : ℕ → Space d → ℝ)
    (hψ₀ : ∀ n, ψ n 0 = 0)
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ M * ‖x - y‖ ^ s) :
    ∃ (σ : ℕ → ℕ) (vinf : SpaceTime d → ℝ) (φinf : Space d → ℝ),
      StrictMono σ ∧ Continuous vinf ∧ Continuous φinf ∧
      (∀ K : Set (SpaceTime d), IsCompact K → K ⊆ Iic (0 : ℝ) ×ˢ univ →
        TendstoUniformlyOn (fun n => v (σ n)) vinf atTop K) ∧
      (∀ K : Set (Space d), IsCompact K →
        TendstoUniformlyOn (fun n x => ψ (σ n) (r (σ n) • x) / r (σ n) ^ s) φinf atTop K) := by
  exact exists_parabolic_expansion_common_profile_subsequence_of_exponents hs hs
    (by norm_num : (0 : ℝ) < 1 / 2) hM v hLocal r hr ψ hψ₀ hψ

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
