/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentProjectionSequence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionEnvelope

/-! Uniform actual stationary projection bounds on the fixed curved cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing
open scoped ENNReal InnerProductSpace Topology

/-- A family in one fixed curved domain with common quantitative tangent
charts has uniformly bounded stationary projection residual scores. -/
theorem stationary_tangent_projection_residual_bound_exists
    {ι : Type*} {d : ℕ} {s lower upper α β ε R₀ C A P c₀ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ : 0 < β) (hβs : β ≤ s)
    (hε : 0 < ε) (hεs : ε < s) (hExp : s + ε < (1 + α) * β)
    (hR₀ : 0 < R₀) (hC : 0 < C) (hA : 0 ≤ A) (hP : 0 < P) (hc₀ : 0 < c₀)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (z : ι → Space d) (c : ∀ n, TangentIntersectionChart Ω (z n) α R₀ C)
    (K : ι → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (hTrans : ∀ n x y a, K n (x + a) (y + a) = K n x y)
    (u b : ι → Space d → ℝ)
    (hu : ∀ n, Continuous (u n)) (hb : ∀ n, Continuous (b n))
    (hU : ∀ n x, |u n x| ≤ 1)
    (hHeight : ∀ n x, x ∈ ball (0 : Space d) R₀ →
      |u n x| ≤ A * boundaryDistance Ω (z n + x) ^ β)
    (hZero : ∀ n x, x ∈ ball (0 : Space d) R₀ → z n + x ∉ Ω → u n x = 0)
    (hBLow : ∀ n x, 0 < inner ℝ x (c n).normal → c₀ * (inner ℝ x (c n).normal) ^ s ≤ b n x)
    (hBUp : ∀ n x, 0 < inner ℝ x (c n).normal → |b n x| ≤ P * (inner ℝ x (c n).normal) ^ s)
    (hBZero : ∀ n x, inner ℝ x (c n).normal ≤ 0 → b n x = 0)
    (hBH : ∀ n x y, |b n x - b n y| ≤ P * ‖x - y‖ ^ s)
    (huEnergy : ∀ n L, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (u n))
    (hbEnergy : ∀ n L, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (b n))
    (huWeak : ∀ n a b', a < b' →
      IsWeakSolution s (fun _ => K n) (Ioo a b') ({x | z n + x ∈ Ω} ∩ ball 0 1)
        (fun p => u n p.2) 0)
    (hbWeak : ∀ n L, 0 < L → ∀ a b', a < b' →
      IsWeakSolution s (fun _ => K n) (Ioo a b') ({x | 0 < inner ℝ x (c n).normal} ∩ ball 0 L)
        (fun p => b n p.2) 0)
    :
    ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 →
      parabolicProjectionResidualScore s (s + ε) ρ
        (fun p : SpaceTime d => u i p.2) (b i) ≤ M := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨m, a, hm, ha, hMass⟩ := exists_tangent_barrier_projection_mass (d := d) hd hs hc₀
  obtain ⟨N, G, Q, hN, hG, hQ, hProjection⟩ :=
    stationary_tangent_projection_invariants_exists hd hs hε hP hm ha
  let score (i : ι) (ρ : ℝ) := parabolicProjectionResidualScore s (s + ε) ρ
    (fun p : SpaceTime d => u i p.2) (b i)
  have hNorm (i : ι) (x : Space d) : |b i x| ≤ P * ‖x‖ ^ s := by
    by_cases hi : 0 < inner ℝ x (c i).normal
    · have hn := real_inner_le_norm x (c i).normal
      rw [(c i).normal_unit, mul_one] at hn
      exact (hBUp i x hi).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hi.le hn hs.le) hP.le)
    · rw [hBZero i x (le_of_not_gt hi), abs_zero]
      positivity
  have hScore (i : ι) := (hProjection (u i) (b i) (hu i) (hb i) (hU i) (hNorm i)
    (hMass (c i).normal (c i).normal_unit (b i) (hBLow i))).1
  by_contra! hUnbounded
  have hAbove (ρ : ℝ) (hρ : 0 < ρ) : BddAbove (parabolicProjectionScoresAbove score ρ) := by
    refine ⟨N / ρ ^ (s + ε), ?_⟩
    rintro _ ⟨i, r, hr, hr₁, rfl⟩
    exact (hScore i r (hρ.trans hr) hr₁).trans
      ((div_le_div_iff_of_pos_left hN (Real.rpow_pos_of_pos (hρ.trans hr) _)
        (Real.rpow_pos_of_pos hρ _)).mpr
        (Real.rpow_le_rpow hρ.le hr.le (add_nonneg hs.le hε.le)))
  have hBad (L : ℝ) : ∃ i ρ, 0 < ρ ∧ ρ < 1 ∧ L < score i ρ := by
    obtain ⟨i, ρ, hρ, hρ₁, hLarge⟩ := hUnbounded (max L 1)
      (zero_lt_one.trans_le (le_max_right _ _))
    exact ⟨i, ρ, hρ, hρ₁, (le_max_left _ _).trans_lt hLarge⟩
  obtain ⟨j, r, hr, hr₈, hrLim, hT, _, hLower, hUpper⟩ :=
    exists_parabolic_projection_envelope_sequence score hAbove hBad
  let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
  exact stationary_tangent_projection_sequence_false hs hs₁ hds hlower hupper hα hβ hβs
    hε hεs hExp hR₀ hC hA hP hc₀ Ω hΩ (z ∘ j) (fun n => c (j n))
    (K ∘ j) (fun n => hK (j n)) (fun n => hTrans (j n))
    (u ∘ j) (b ∘ j) (fun n => hu (j n)) (fun n => hb (j n))
    (fun n => hU (j n)) (fun n => hHeight (j n)) (fun n => hZero (j n))
    (fun n => hBLow (j n)) (fun n => hBUp (j n)) (fun n => hBZero (j n))
    (fun n => hBH (j n)) (fun n => huEnergy (j n)) (fun n => hbEnergy (j n))
    (fun n => huWeak (j n)) (fun n => hbWeak (j n)) r T hr hr₈ hrLim hT
    (fun n ρ => hUpper n (j n) ρ) hLower

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
