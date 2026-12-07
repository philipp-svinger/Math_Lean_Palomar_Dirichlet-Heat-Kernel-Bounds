/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactLocalEnergyComposition
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A compactly supported truncation is an actual positive-ball `HsZero` test. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

private theorem space1_eq_single (x : Space 1) :
    x = PiLp.single 2 (0 : Fin 1) (x (0 : Fin 1)) := by
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  simp

private theorem space1_norm_eq_abs_coord (x : Space 1) :
    ‖x‖ = |x (0 : Fin 1)| := by
  calc
    ‖x‖ = ‖PiLp.single 2 (0 : Fin 1) (x (0 : Fin 1))‖ :=
      congrArg norm (space1_eq_single x)
    _ = |x (0 : Fin 1)| := by rw [PiLp.norm_single, Real.norm_eq_abs]

private theorem space1_dist_eq_abs_coord_sub (x y : Space 1) :
    dist x y = |x (0 : Fin 1) - y (0 : Fin 1)| := by
  rw [dist_eq_norm, space1_norm_eq_abs_coord]
  simp only [PiLp.sub_apply]

private theorem space1_coord_abs_le_norm (x : Space 1) :
    |x (0 : Fin 1)| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le x (0 : Fin 1))

private theorem space1_positive_ball_single_half_iff (R : ℝ) (x : Space 1) :
    x ∈ Metric.ball
        (PiLp.single 2 (0 : Fin 1) (R / 2) : Space 1) (R / 2) ↔
      0 < x (0 : Fin 1) ∧ x (0 : Fin 1) < R := by
  change dist x (PiLp.single 2 (0 : Fin 1) (R / 2) : Space 1) < R / 2 ↔ _
  rw [space1_dist_eq_abs_coord_sub]
  rw [PiLp.single_eq_same, abs_lt]
  constructor
  · rintro ⟨hleft, hright⟩
    constructor <;> linarith
  · rintro ⟨hleft, hright⟩
    constructor <;> linarith

/-- A smooth compactly supported truncation of a continuous locally finite-
energy function is represented by a genuine zero-exterior test on a positive
ball. The ball is allowed to have its closure meet the boundary point `0`. -/
theorem exists_halfline_kato_cutoff_hsZero
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : Space 1 → ℝ) (hu : Continuous u)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball (0 : Space 1) R)
        (Metric.ball (0 : Space 1) R) u)
    (hzero : ∀ x : Space 1, x (0 : Fin 1) ≤ 0 → u x = 0)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon)
    (φ : Space 1 → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφcompact : HasCompactSupport φ) :
    ∃ (a : Space 1) (r : ℝ), 0 < r ∧
      (∀ x ∈ Metric.ball a r, 0 < x (0 : Fin 1)) ∧
      ∃ p : HsZero 1 s (Metric.ball a r),
        (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume]
          (fun x => φ x * min (u x / epsilon) 1) := by
  let F : ℝ → ℝ := fun t => min (t / epsilon) 1
  have hFscale : LipschitzWith ‖epsilon⁻¹‖₊ (fun t : ℝ => t / epsilon) := by
    simpa [div_eq_mul_inv, smul_eq_mul, mul_comm] using
      (lipschitzWith_smul (β := ℝ) (epsilon⁻¹ : ℝ))
  have hF : LipschitzWith ‖epsilon⁻¹‖₊ F := by
    simpa only [F] using hFscale.min_const 1
  have hF0 : F 0 = 0 := by simp [F]
  obtain ⟨R, hRlarge, hφsupport⟩ :=
    hφcompact.isBounded.subset_ball_lt 1 (0 : Space 1)
  have hR : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1) hRlarge
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; exact div_pos hR (by norm_num)
  let a : Space 1 := PiLp.single 2 (0 : Fin 1) r
  have hballpos (x : Space 1) (hx : x ∈ Metric.ball a r) :
      0 < x (0 : Fin 1) := by
    have hcoord := (space1_positive_ball_single_half_iff R x).mp (by
      simpa [a, r] using hx)
    exact hcoord.1
  have hzeroExterior :
      (fun x => φ x * F (u x)) =ᵐ[
        (volume : Measure (Space 1)).restrict (Metric.ball a r)ᶜ] 0 := by
    have hD : MeasurableSet (Metric.ball a r) := Metric.isOpen_ball.measurableSet
    apply ae_restrict_of_forall_mem hD.compl
    intro x hx
    change φ x * F (u x) = 0
    change x ∉ Metric.ball a r at hx
    by_cases hleft : x (0 : Fin 1) ≤ 0
    · rw [hzero x hleft]
      simp [F]
    · have hxpositive : 0 < x (0 : Fin 1) := lt_of_not_ge hleft
      have hxright : R ≤ x (0 : Fin 1) := by
        apply le_of_not_gt
        intro hxlt
        have hxinside := (space1_positive_ball_single_half_iff R x).mpr
          ⟨hxpositive, hxlt⟩
        exact hx (by simpa only [a, r] using hxinside)
      have hφx : φ x = 0 := by
        by_contra hφne
        have hxφsupport : x ∈ Metric.ball (0 : Space 1) R :=
          hφsupport (subset_tsupport φ (by
            change φ x ≠ 0
            exact hφne))
        have hxball := Metric.mem_ball.mp hxφsupport
        have hxnorm : ‖x‖ < R := by
          simpa only [dist_zero_right] using hxball
        have hxcoord := space1_coord_abs_le_norm x
        have hxle : x (0 : Fin 1) ≤ |x (0 : Fin 1)| := le_abs_self _
        linarith
      simp [F, hφx]
  have hd : 0 < (1 : ℕ) := by norm_num
  obtain ⟨p, hp⟩ :=
    exists_compact_local_energy_lipschitz_comp_mul_hsZero
      hd hs0 hs1 u hu hlocal hF hF0 φ hφ hφcompact
      (Metric.ball a r) hzeroExterior
  refine ⟨a, r, hr, ?_⟩
  constructor
  · exact hballpos
  · refine ⟨p, ?_⟩
    simpa only [F] using hp

end MathLeanDirichletHeatKernelBounds.Internal
