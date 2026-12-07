/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughLocalContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughNearBoundaryHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughAnnularHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughStationaryL1Height
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp boundary Hölder control on a fixed interval for raw regional solutions. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Filter Set
open scoped ENNReal

private theorem patch_halfline_holder_estimates
    (s ρ Ch Cn Ca Q : ℝ) (hs : 0 < s) (hρ : 0 < ρ) (hQ : 0 ≤ Q)
    (W : Space 1 → ℝ)
    (height : ∀ x ∈ ball (0 : Space 1) (3 / 4), |W x| ≤ Ch * Q)
    (near : ∀ x ∈ ball (0 : Space 1) (3 / 20), ∀ y ∈ ball (0 : Space 1) (3 / 20),
      |W x - W y| ≤ Cn * Q * ‖x - y‖ ^ s)
    (outer : ∀ z : Space 1, 1 / 10 ≤ z 0 → z 0 ≤ 2 / 3 →
      ∀ x ∈ ball z (ρ * (1 / 64)), ∀ y ∈ ball z (ρ * (1 / 64)),
        |W x - W y| ≤ Ca * Q * (‖x - y‖ / (1 / 64 : ℝ)) ^ s) :
    let R : ℝ := 1 / 64
    let C := max Cn (max (Ca / R ^ s) (2 * Ch / (ρ * R) ^ s))
    ∀ x y : Space 1, x 0 ∈ Icc (0 : ℝ) (2 / 3) → y 0 ∈ Icc (0 : ℝ) (2 / 3) →
      |W x - W y| ≤ C * Q * ‖x - y‖ ^ s := by
  intro R C
  have hR : 0 < R := by norm_num [R]
  have hδ := mul_pos hρ hR
  have hlarge {c : ℝ} (hc : c ≤ C) (x y : Space 1) :
      c * Q * ‖x - y‖ ^ s ≤ C * Q * ‖x - y‖ ^ s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hQ) (Real.rpow_nonneg (norm_nonneg
      _) _)
  have in_ball (x : Space 1) {r : ℝ} (hx : 0 ≤ x 0) (hr : x 0 < r) :
      x ∈ ball (0 : Space 1) r := by
    simpa only [mem_ball, dist_zero_right, one_dimensional_norm_eq_abs_coordinate,
      abs_of_nonneg hx] using hr
  have ordered (x y : Space 1) (hx : x 0 ∈ Icc (0 : ℝ) (2 / 3))
      (hy : y 0 ∈ Icc (0 : ℝ) (2 / 3)) (hxy : x 0 ≤ y 0) :
      |W x - W y| ≤ C * Q * ‖x - y‖ ^ s := by
    by_cases hn : y 0 < 3 / 20
    · exact (near x (in_ball x hx.1 (hxy.trans_lt hn)) y (in_ball y hy.1 hn)).trans
        (hlarge (le_max_left _ _) x y)
    by_cases hclose : ‖x - y‖ < ρ * R
    · have hyc : 1 / 10 ≤ y 0 := by linarith only [le_of_not_gt hn]
      have hxBall : x ∈ ball y (ρ * R) := by simpa only [mem_ball, dist_eq_norm] using hclose
      have h := outer y hyc hy.2 x hxBall y (mem_ball_self hδ)
      change |W x - W y| ≤ Ca * Q * (‖x - y‖ / R) ^ s at h
      rw [Real.div_rpow (norm_nonneg _) hR.le] at h
      calc
        _ ≤ _ := h
        _ = (Ca / R ^ s) * Q * ‖x - y‖ ^ s := by ring
        _ ≤ _ := hlarge ((le_max_left _ _).trans (le_max_right _ _)) x y
    · have hxB := in_ball x hx.1 (hx.2.trans_lt (by norm_num : (2 / 3 : ℝ) < 3 / 4))
      have hyB := in_ball y hy.1 (hy.2.trans_lt (by norm_num : (2 / 3 : ℝ) < 3 / 4))
      have hpow : (ρ * R) ^ s ≤ ‖x - y‖ ^ s :=
        Real.rpow_le_rpow hδ.le (le_of_not_gt hclose) hs.le
      have hdpos : 0 < (ρ * R) ^ s := Real.rpow_pos_of_pos hδ s
      have hM : 0 ≤ Ch * Q := (abs_nonneg _).trans (height x hxB)
      have hratio : 1 ≤ ‖x - y‖ ^ s / (ρ * R) ^ s := (one_le_div hdpos).mpr hpow
      calc
        |W x - W y| ≤ |W x| + |W y| := abs_sub _ _
        _ ≤ Ch * Q + Ch * Q := add_le_add (height x hxB) (height y hyB)
        _ ≤ (Ch * Q + Ch * Q) * (‖x - y‖ ^ s / (ρ * R) ^ s) :=
          le_mul_of_one_le_right (add_nonneg hM hM) hratio
        _ = (2 * Ch / (ρ * R) ^ s) * Q * ‖x - y‖ ^ s := by ring
        _ ≤ _ := hlarge ((le_max_right _ _).trans (le_max_right _ _)) x y
  intro x y hx hy
  rcases le_total (x 0) (y 0) with hxy | hyx
  · exact ordered x y hx hy hxy
  · simpa only [abs_sub_comm (W y) (W x), norm_sub_rev y x] using ordered y x hy hx hyx

/-- A raw forced half-line solution has a continuous representative whose
order-`s` seminorm on the closed two-thirds interval depends on its weighted
mass and forcing. The estimate includes the boundary point zero. -/
theorem rough_unit_halfline_holder_representative_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
    ∀ (u : Space 1 → ℝ), AEMeasurable u volume →
      MemLocalEnergy s (ball (0 : Space 1) (4 / 3))
        (ball (0 : Space 1) (4 / 3)) u →
      weightedTailNorm s u < ⊤ →
      u =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 →
      ∀ (f : Space 1 → ℝ),
        MemLp f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
        (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
            ∫ y in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1), f y *
              (Hs.toL2 s (p : Hs 1 s)) y) →
        ∃ W : Space 1 → ℝ,
          ContinuousOn W (ball (0 : Space 1) 1) ∧
          u =ᵐ[volume.restrict (ball (0 : Space 1) 1)] W ∧
          (∀ x, x 0 ≤ 0 → W x = 0) ∧
          ∀ x y : Space 1, x 0 ∈ Icc (0 : ℝ) (2 / 3) → y 0 ∈ Icc (0 : ℝ) (2 / 3) →
            |W x - W y| ≤ C * ((weightedTailNorm s u).toReal +
              (eLpNorm f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball 0 1))).toReal) *
              ‖x - y‖ ^ s := by
  obtain ⟨Ch, hCh, height⟩ := stationary_forced_dirichlet_ae_weighted_height_exists
    Nat.zero_lt_one hs hs₁ hlower hupper
  obtain ⟨Cn, hCn, near⟩ := rough_halfline_near_origin_holder_exists hs hs₁ hlower hupper
  obtain ⟨ρ, Ca, hρ, _, _, outer⟩ := raw_unit_halfline_local_holder_exists hs hs₁ hlower hupper
  let R : ℝ := 1 / 64
  let C := max (Cn * (Ch + 1)) (max (Ca / R ^ s) (2 * Ch / (ρ * R) ^ s))
  have hC : 0 < C := (mul_pos hCn (show 0 < Ch + 1 by linarith)).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro K₀ hK ht u hu henergy htail hzero f hf hform
  let H := {x : Space 1 | 0 < x 0}
  let E := H ∩ ball (0 : Space 1) 1
  let T := (weightedTailNorm s u).toReal
  let F := (eLpNorm f ⊤ (volume.restrict E)).toReal
  let Q := T + F
  let M := Ch * Q
  have hQ : 0 ≤ Q := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM : 0 ≤ M := mul_nonneg hCh.le hQ
  have hH : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hsub : ball (0 : Space 1) 1 \ H ⊆ {x : Space 1 | x 0 ≤ 0} :=
    fun x hx => le_of_not_gt (show ¬ 0 < x 0 from hx.2)
  have hexterior := ae_restrict_of_ae_restrict_of_subset hsub hzero
  have hb : ∀ᵐ x ∂volume.restrict (closedBall (0 : Space 1) (3 / 4)), |u x| ≤ M :=
    height H hH K₀ hK u hu henergy htail f hf hform hexterior
  have hpos : H ∩ ball (0 : Space 1) (3 / 4) ⊆ closedBall 0 (3 / 4) :=
    inter_subset_right.trans ball_subset_closedBall
  obtain ⟨W, hW, heq, hneg⟩ := raw_forced_halfline_continuous_representative_exists
    hs hs₁ hlower hupper K₀ hK ht u hu henergy htail hzero f hf hform
  refine ⟨W, hW, heq, hneg, ?_⟩
  have hN := near K₀ hK ht u hu henergy htail hzero M hM
    (ae_restrict_of_ae_restrict_of_subset hpos hb) f hf hform W hW heq
  have hN' (x : Space 1) (hx : x ∈ ball 0 (3 / 20)) (y : Space 1) (hy : y ∈ ball 0 (3 / 20)) :
      |W x - W y| ≤ (Cn * (Ch + 1)) * Q * ‖x - y‖ ^ s := by
    have h := hN x hx y hy
    change |W x - W y| ≤ Cn * (M + T + F) * ‖x - y‖ ^ s at h
    exact h.trans_eq (by dsimp only [M, Q]; ring)
  have hB : ball (0 : Space 1) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hwB := hW.mono hB
  have hbound : (fun z => max |W z| M) =ᵐ[volume.restrict (ball (0 : Space 1) (3 / 4))]
      fun _ => M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB heq,
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hb] with z hz hz'
    exact max_eq_right ((congrArg abs hz).symm.le.trans hz')
  have hmax := Measure.eqOn_open_of_ae_eq hbound isOpen_ball
    (hwB.abs.sup continuousOn_const) continuousOn_const
  have hheight (x : Space 1) (hx : x ∈ ball 0 (3 / 4)) : |W x| ≤ Ch * Q :=
    (le_max_left _ _).trans_eq (hmax hx)
  exact patch_halfline_holder_estimates s ρ Ch (Cn * (Ch + 1)) Ca Q hs hρ hQ W hheight hN'
    (outer K₀ hK ht u f hu henergy htail hf hform hexterior W hW heq)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
