/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBlowupGeometry
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBlowupNormalization
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryInteriorHarnackChain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.Ring

/-! A stationary interior Harnack chain gives a positive lower bound at the affine reference
point. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal Topology
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- The Ros-Oton--Weidner point selection admits an actual Harnack lower
value and hence a bounded normalized profile. The minimizer is the literal
same-exterior interaction minimum; its positive-phase equation is derived
from that minimum on the selected positivity ball. The raw continuous,
pointwise nonnegative representative and finite InteractionLift carrier are
explicit conditional inputs. -/
theorem exists_onePhase_harnack_normalized_profile
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (Space d)) (_hDopen : IsOpen D)
        (_hDbounded : Bornology.IsBounded D)
        (_hunit : Metric.closedBall (0 : Space d) 1 ⊆ D)
        (M : ℝ) (_hM : 0 ≤ M)
        (K0 : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
        (u : Variational.InteractionLift d s D)
        (_hminimum : ∀ v : Variational.InteractionLift d s D,
          (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K0) 0
              (u : Space d → ℝ) (u : Space d → ℝ) z) +
              M * (volume (D ∩
                {x | 0 < (u : Space d → ℝ) x})).toReal ≤
            (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (v : Space d → ℝ) (v : Space d → ℝ) z) +
              M * (volume (D ∩
                {x | 0 < (v : Space d → ℝ) x})).toReal)
        (_hu_cont : ContinuousOn (u : Space d → ℝ)
          (Metric.closedBall (0 : Space d) 1))
        (_hu_nonneg : ∀ q : Space d, 0 ≤ (u : Space d → ℝ) q)
        (_hu_zero : (u : Space d → ℝ) 0 = 0)
        (p : Space d) (_hp : p ∈ Metric.ball 0 (1 / 8 : ℝ))
        (_hp_pos : 0 < (u : Space d → ℝ) p),
        ∃ x y : Space d, ∃ r : ℝ,
          x ∈ Metric.ball 0 1 ∧
          y ∈ Metric.ball 0 1 ∧
          r = dist x y ∧
          0 < r ∧
          3 * r ≤ 1 - ‖x‖ ∧
          (u : Space d → ℝ) y = 0 ∧
          y ∈ frontier {q | 0 < (u : Space d → ℝ) q} ∧
          (u : Space d → ℝ) p ≤ (u : Space d → ℝ) x ∧
          0 < (u : Space d → ℝ) x ∧
          (∀ q ∈ Metric.ball y (r / 2),
            (u : Space d → ℝ) q ≤ (u : Space d → ℝ) x) ∧
          Metric.ball x r ⊆
            {q : Space d | q ∈ Metric.ball 0 1 ∧
              0 < (u : Space d → ℝ) q} ∧
          let rho : ℝ := r / 4
          let z : Space d := (1 / 8 : ℝ) • x + (7 / 8 : ℝ) • y
          let zeta : Space d := rho⁻¹ • (z - y)
          let v : Space d → ℝ := fun q =>
            ((u : Space d → ℝ) z)⁻¹ *
              (u : Space d → ℝ) (y + rho • q)
          0 < rho ∧
          dist z y = r / 8 ∧
          dist z x = 7 * r / 8 ∧
          y + rho • zeta = z ∧
          0 < (u : Space d → ℝ) z ∧
          (u : Space d → ℝ) x ≤ C * (u : Space d → ℝ) z ∧
          (u : Space d → ℝ) p ≤ C * (u : Space d → ℝ) z ∧
          ‖zeta‖ = 1 / 2 ∧
          v 0 = 0 ∧
          v zeta = 1 ∧
          ∀ q ∈ Metric.ball (0 : Space d) 2,
            0 ≤ v q ∧ v q ≤ C := by
  obtain ⟨C, hC, hcompare⟩ :=
    elliptic_stationary_interior_harnack_chain_exists
      hd hs hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro D hDopen hDbounded hunit M hM K0 hK u hminimum hu_cont
    hu_nonneg hu_zero p hp hp_pos
  have hu_nonneg_closed :
      ∀ q ∈ Metric.closedBall (0 : Space d) 1,
        0 ≤ (u : Space d → ℝ) q := by
    intro q _
    exact hu_nonneg q
  obtain ⟨x, y, r, hx, hy, hrEq, hr, h3r, hy_zero, hy_frontier,
    hp_le, hx_pos, hball_y_max, hball_x_pos⟩ :=
    onePhase_blowup_select_point (u : Space d → ℝ) hu_cont hu_nonneg_closed
      hu_zero p hp hp_pos
  have hxy : x ≠ y := by
    apply dist_pos.mp
    rw [← hrEq]
    exact hr
  let rho : ℝ := r / 4
  let z : Space d := (1 / 8 : ℝ) • x + (7 / 8 : ℝ) • y
  let zeta : Space d := rho⁻¹ • (z - y)
  have hgeometry0 := onePhase_blowup_point_geometry x y hxy
  dsimp only at hgeometry0
  rw [← hrEq] at hgeometry0
  have hgeometry :
      0 < rho ∧
      dist z y = r / 8 ∧
      dist z x = 7 * r / 8 ∧
      ‖zeta‖ = 1 / 2 ∧
      y + rho • zeta = z := by
    simpa only [zeta, z, rho] using hgeometry0
  rcases hgeometry with ⟨hrho, hdist_zy, hdist_zx, hzeta_norm, hzeta_affine⟩
  have hball_unit : Metric.ball x r ⊆
      Metric.closedBall (0 : Space d) 1 := by
    intro q hq
    exact Metric.ball_subset_closedBall (hball_x_pos hq).1
  have hball_domain : Metric.ball x r ⊆ D := by
    intro q hq
    exact hunit (hball_unit hq)
  have hpositive :
      ∀ᵐ q ∂(volume : Measure (Space d)).restrict (Metric.ball x r),
        0 < (u : Space d → ℝ) q := by
    filter_upwards
      [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with q hq
    exact (hball_x_pos hq).2
  have hform_global :=
    onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
      hd hs hs1 hK hlambda hLambda 0 D hDopen hDbounded M hM u hminimum
      (Metric.ball x r) Metric.isOpen_ball hball_domain hpositive
  let uBall : Variational.InteractionLift d s (Metric.ball x r) :=
    ⟨(u : Space d → ℝ),
      u.localEnergy.mono hball_domain (Subset.rfl),
      u.tail⟩
  have hform_ball :
      ∀ q : HsZero d s (Metric.ball x r),
        energyForm (fun _ : ℝ => K0) 0 uBall
          (Hs.toL2 s (q : Hs d s)) = 0 := by
    intro q
    change energyForm (fun _ : ℝ => K0) 0
      (u : Space d → ℝ) (Hs.toL2 s (q : Hs d s)) = 0
    exact hform_global q
  have hu_nonneg_ae :
      ∀ᵐ q ∂(volume : Measure (Space d)),
        0 ≤ (u : Space d → ℝ) q :=
    ae_of_all _ hu_nonneg
  have hu_cont_ball : ContinuousOn (u : Space d → ℝ) (Metric.ball x r) :=
    hu_cont.mono hball_unit
  have hz_closed : z ∈ Metric.closedBall x (7 * r / 8) := by
    apply Metric.mem_closedBall.mpr
    rw [hdist_zx]
  have hx_le_Cz :=
    hcompare x r hr K0 hK uBall hform_ball
      hu_nonneg_ae hu_cont_ball z hz_closed
  have huz_pos : 0 < (u : Space d → ℝ) z := by
    by_contra hn
    have huz_nonpos : (u : Space d → ℝ) z ≤ 0 := le_of_not_gt hn
    have hCuz_nonpos : C * (u : Space d → ℝ) z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC.le huz_nonpos
    exact (not_lt_of_ge hCuz_nonpos)
      (lt_of_lt_of_le hx_pos hx_le_Cz)
  have hCinv_pos : 0 < C⁻¹ := inv_pos.mpr hC
  have hlower : C⁻¹ * (u : Space d → ℝ) x ≤ (u : Space d → ℝ) z := by
    calc
      C⁻¹ * (u : Space d → ℝ) x ≤
          C⁻¹ * (C * (u : Space d → ℝ) z) :=
        mul_le_mul_of_nonneg_left hx_le_Cz (inv_nonneg.mpr hC.le)
      _ = (u : Space d → ℝ) z := by
        rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  have hradius : 2 * rho = r / 2 := by
    dsimp [rho]
    ring
  have hlocal :
      ∀ q ∈ Metric.ball y (2 * rho),
        0 ≤ (u : Space d → ℝ) q ∧
          (u : Space d → ℝ) q ≤ (u : Space d → ℝ) x := by
    intro q hq
    rw [hradius] at hq
    exact ⟨hu_nonneg q, hball_y_max q hq⟩
  have hprofile := onePhase_blowup_normalized_profile_bounds
    (u : Space d → ℝ) y z rho ((u : Space d → ℝ) x) C⁻¹
    hy_zero hrho hCinv_pos hx_pos hlocal hlower
  rcases hprofile with ⟨hv_zero, hv_zeta, hv_bounds⟩
  have hv_bounds_C :
      ∀ q ∈ Metric.ball (0 : Space d) 2,
        0 ≤ ((u : Space d → ℝ) z)⁻¹ *
            (u : Space d → ℝ) (y + rho • q) ∧
        ((u : Space d → ℝ) z)⁻¹ *
            (u : Space d → ℝ) (y + rho • q) ≤ C := by
    intro q hq
    obtain ⟨hq_nonneg, hq_bound⟩ := hv_bounds q hq
    exact ⟨hq_nonneg, by simpa only [inv_inv] using hq_bound⟩
  refine ⟨x, y, r, hx, hy, hrEq, hr, h3r, hy_zero, hy_frontier,
    hp_le, hx_pos, hball_y_max, hball_x_pos, ?_⟩
  dsimp only [rho, z, zeta]
  exact ⟨hrho, hdist_zy, hdist_zx, hzeta_affine, huz_pos,
    hx_le_Cz, le_trans hp_le hx_le_Cz, hzeta_norm, hv_zero,
    hv_zeta, hv_bounds_C⟩

end MathLeanDirichletHeatKernelBounds.Internal
