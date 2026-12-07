/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceBoundarySupersolution
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySupersolutionCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource

/-! The bounded stationary barrier with full interaction energy for the flat
parabolic comparison. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The same-kernel flat barrier can be cut off outside the lateral shell.
It retains the shell lower bound, boundary power, and strict forcing. -/
theorem flat_halfspace_compact_supersolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let D := H ∩ ball (0 : Space d) (1 / 4)
      ∃ W : Space d → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧ MemLocalEnergy s D univ W ∧
        weightedTailNorm s W < ∞ ∧
        (∀ x ∉ ball (0 : Space d) (3 / 4), W x = 0) ∧
        (∀ x ∈ ball (0 : Space d) (3 / 4), x ∉ ball (0 : Space d) (1 / 4) → A ≤ W x) ∧
        (∀ x ∈ ball (0 : Space d) (1 / 8), x ∈ H → W x ≤ C * (inner ℝ x ν) ^ s) ∧
        ∀ p : HsZero d s D,
          (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
          B * (∫ x in D, energyTestRep p x) ≤
            energyForm (fun _ : ℝ => K₀) 0 W (energyTestRep p) := by
    refine Exists.elim
      (halfspace_stationary_boundary_supersolution_exists hd hs hs₁ hlower hupper) ?_
    intro A hAData
    rcases hAData with ⟨B, C, hA, hB, hC, hSuper⟩
    refine ⟨A, B, C, hA, hB, hC, ?_⟩
    intro K₀ hK htrans ν hν H D
    refine Exists.elim (hSuper K₀ hK htrans ν hν) ?_
    intro w hw
    rcases hw with ⟨hwCont, hwNonneg, hwLocal, hwTail, hwShell, hwPower, hwForm⟩
    let U := ball (0 : Space d) (3 / 4)
    have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hD : IsOpen D := hH.inter isOpen_ball
    have hDU : closure D ⊆ U := by
      apply (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
        (isClosed_closedBall : IsClosed (closedBall (0 : Space d) (1 / 4)))).trans
      exact closedBall_subset_ball (by norm_num)
    have hDswap : D = ball (0 : Space d) (1 / 4) ∩ H := inter_comm _ _
    have hWBase : ∀ p : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
          B * (∫ x in D, Hs.toL2 s (p : Hs d s) x) ≤
            energyForm (fun _ : ℝ => K₀) 0 w (Hs.toL2 s (p : Hs d s)) := by
      rw [hDswap]
      exact hwForm
    let W := U.indicator w
    have hCut := stationary_nonnegative_ball_cutoff_supersolution hd hs hlower hupper D hD hDU
      K₀ hK w hwCont hwNonneg (hwLocal (3 / 4) (by norm_num)) hwTail hWBase
    rcases hCut with ⟨hW, hWNonneg, hWLocal, hWTail, hWForm⟩
    refine ⟨W, hW, hWNonneg, hWLocal, hWTail, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact indicator_of_notMem hx _
    · intro x hx hy
      rw [show W x = w x from indicator_of_mem hx _]
      exact hwShell x hx hy
    · intro x hx hpos
      have hxU : x ∈ U := ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 3 / 4) hx
      rw [show W x = w x from indicator_of_mem hxU _]
      exact hwPower x hx hpos
    · intro p hp
      have hPOnD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
          0 ≤ Hs.toL2 s (p : Hs d s) x := by
        filter_upwards [hp, LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (p : Hs d s))] with x hx he
        exact he ▸ hx
      have hPGlobal : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
        apply ae_of_ae_restrict_of_ae_restrict_compl D
        · exact hPOnD
        · filter_upwards [HsZero.exterior_ae_zero s D p] with x hx
          exact hx.ge
      have hpRep := (energyTestRep_spec hD.measurableSet p).1
      have hMass : (∫ x in D, energyTestRep p x) = ∫ x in D, Hs.toL2 s (p : Hs d s) x :=
        integral_congr_ae (ae_restrict_of_ae hpRep)
      have hPair := energyForm_congr_ae (fun _ : ℝ => K₀) 0 (EventuallyEq.rfl : W =ᵐ[volume] W)
        hpRep
      rw [hMass, hPair]
      exact hWForm p hPGlobal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
