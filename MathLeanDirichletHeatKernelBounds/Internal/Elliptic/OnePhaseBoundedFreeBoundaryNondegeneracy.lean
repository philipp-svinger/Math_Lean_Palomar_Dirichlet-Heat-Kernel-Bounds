/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveGeometricStep
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.PositiveGeometricEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A positive-start stopping argument gives nondegeneracy for actual bounded
finite-interaction minima at an interior free-boundary point. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Every small interior ball contains a point with the natural order-s lower
height. The constant is fixed before the original kernel, domain and minimum. -/
theorem onePhase_bounded_freeBoundary_nondegeneracy_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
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
            (0 : Space d) ∈ closure {q | 0 < u q} →
            ∀ r : ℝ, 0 < r → r ≤ 1 →
              ∃ q ∈ ball (0 : Space d) r, C * r ^ s ≤ u q := by
  obtain ⟨B, hB, ε, hε, c, hc, hstep⟩ :=
    onePhase_positive_geometric_step_exists hd hs hs1 hlower hupper M hM
  let C : ℝ := c * (1 / (32 * (B + 2))) ^ s
  have hBpos : 0 < B + 2 := by linarith only [hB]
  have hC : 0 < C := mul_pos hc (Real.rpow_pos_of_pos (by positivity) s)
  refine ⟨C, hC, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure r hr hr1
  let a : ℝ := r / (16 * (B + 2))
  have ha : 0 < a := div_pos hr (mul_pos (by norm_num) hBpos)
  have hab : a ≤ r / 16 := by
    dsimp only [a]
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hBpos) (by norm_num)).2
    nlinarith only [hB, hr.le]
  obtain ⟨x, hxpos, hxnear⟩ := Metric.mem_closure_iff.mp hclosure (a / 2) (by positivity)
  have hxball : x ∈ ball (0 : Space d) (a / 2) := by
    simpa only [mem_ball, dist_comm] using hxnear
  have hsuccessor (p : Space d) (hp : p ∈ ball (0 : Space d) a) (hpos : 0 < u p) :
      ∃ q ∈ ball (0 : Space d) (r / 16),
        (1 + ε) * u p ≤ u q ∧ c * (dist p q) ^ s ≤ u q - u p := by
    exact hstep K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
      hcontinuous hzero r hr hr1 p
      (by simpa only [mem_ball, dist_zero_right, a] using hp) hpos
  obtain ⟨q, hqball, hqoutside, hqheight⟩ := exists_positive_geometric_escape
    (0 : Space d) hs hs1.le ha hab hε hc.le
    (fun p _ => (hrange p).2) x hxball hxpos hsuccessor
  refine ⟨q, (ball_subset_ball ?_) hqball, ?_⟩
  · exact (div_le_self hr.le (by norm_num : (1 : ℝ) ≤ 16))
  · have heq : C * r ^ s = c * (a / 2) ^ s := by
      have hscale : a / 2 = (1 / (32 * (B + 2))) * r := by
        dsimp only [a]
        field_simp [ne_of_gt hBpos]; ring
      rw [hscale, Real.mul_rpow (by positivity) hr.le]
      dsimp only [C]
      ring
    rw [heq]
    exact hqheight

end MathLeanDirichletHeatKernelBounds.Internal
