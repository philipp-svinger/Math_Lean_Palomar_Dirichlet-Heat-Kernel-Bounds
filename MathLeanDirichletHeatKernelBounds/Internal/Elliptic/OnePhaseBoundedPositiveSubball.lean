/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFreeBoundaryNondegeneracy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderPositiveSubball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded actual one-phase minimum has a positive subball at every small
scale, with one radius fixed before the data and the scale. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Actual bounded one-phase minima with a free-boundary point contain a
positive subball at every small scale. The subball radius is fixed before the
kernel, domain, minimum, and scale. -/
theorem onePhase_bounded_positive_subball_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ (1 / 4 : ℝ) ∧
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
            ContinuousOn (u : Space d → ℝ) D → u 0 = 0 →
            (0 : Space d) ∈ closure {q | 0 < (u : Space d → ℝ) q} →
            ∀ r : ℝ, 0 < r → r ≤ (1 / 4 : ℝ) →
              ∃ x ∈ ball (0 : Space d) (r / 16),
                ball x (ρ * r) ⊆
                  ball (0 : Space d) r ∩ {y | 0 < (u : Space d → ℝ) y} := by
  obtain ⟨C, hC, hnondegeneracy⟩ :=
    onePhase_bounded_freeBoundary_nondegeneracy_exists
      hd hs hs1 hlower hupper M hM
  obtain ⟨H, hH, hrawCs⟩ :=
    onePhase_bounded_minimizer_raw_cs_exists
      hd hs hs1 hlower hupper M (le_of_lt hM)
  let cHeight : ℝ := C * (1 / 16 : ℝ) ^ s
  have hcHeight : 0 < cHeight := by
    dsimp [cHeight]
    exact mul_pos hC (Real.rpow_pos_of_pos (by norm_num) s)
  obtain ⟨ρ, hρ, hρsmall, hpositiveSubball⟩ :=
    exists_positive_subball_of_holder_height (d := d) s cHeight H hs hcHeight hH
  refine ⟨ρ, hρ, hρsmall, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure r hr hrquarter
  have hrdiv : r / 16 ≤ 1 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    linarith
  obtain ⟨x, hxball, hxheight⟩ := hnondegeneracy
    K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure (r / 16)
    (div_pos hr (by norm_num : (0 : ℝ) < 16)) hrdiv
  have hholder :
      ∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ),
        ∀ y ∈ ball (0 : Space d) (1 / 2 : ℝ),
          |(u : Space d → ℝ) x - (u : Space d → ℝ) y| ≤
            H * ‖x - y‖ ^ s :=
    hrawCs K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange hcontinuous
  have hheightScale : C * (r / 16) ^ s = cHeight * r ^ s := by
    have hscale : (r / 16 : ℝ) = (1 / 16 : ℝ) * r := by ring
    rw [hscale, Real.mul_rpow (by norm_num) hr.le]
    dsimp only [cHeight]
    ring
  have hxheightScaled : cHeight * r ^ s ≤ (u : Space d → ℝ) x := by
    rw [← hheightScale]
    exact hxheight
  exact ⟨x, hxball,
    hpositiveSubball r hr hrquarter (u : Space d → ℝ)
      (fun x y hx hy => hholder x hx y hy)
      x hxball hxheightScaled⟩

end MathLeanDirichletHeatKernelBounds.Internal
