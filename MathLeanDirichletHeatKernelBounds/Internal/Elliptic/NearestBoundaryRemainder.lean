/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Quantitative use of the physical boundary expansion on the bounded cutoff. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The expansion weight on a child cylinder within one radius of its boundary center. -/
theorem boundary_expansion_weight_le
    {d : ℕ} {s γ a ρ t₀ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (ha : 0 < a) (hρ : 0 < ρ) (x₀ c : Space d) (hc : dist x₀ c ≤ ρ)
    (z : SpaceTime d) (ht : z.1 ∈ backwardInterval s t₀ ρ) (hx : z.2 ∈ ball x₀ ρ) :
    (‖z.2 - c‖ / a) ^ γ + (|z.1 - t₀| / a ^ (2 * s)) ^ (γ / (2 * s)) ≤
      ((2 : ℝ) ^ γ + 1) * (ρ / a) ^ γ := by
  have h2s : 0 < 2 * s := by positivity
  have hDist : ‖z.2 - c‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]
    exact (dist_triangle z.2 x₀ c).trans (by linarith only [mem_ball.mp hx, hc])
  have hAbs : |z.1 - t₀| ≤ ρ ^ (2 * s) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith only [ht.1]
  have hSpace := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) ha.le)
    (div_le_div_of_nonneg_right hDist ha.le) hγ.le
  rw [mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hρ.le ha.le)]
    at hSpace
  have hTime := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (Real.rpow_nonneg ha.le (2 * s)))
    (div_le_div_of_nonneg_right hAbs (Real.rpow_nonneg ha.le (2 * s)))
    (div_nonneg hγ.le h2s.le)
  rw [← Real.div_rpow hρ.le ha.le, ← Real.rpow_mul (div_nonneg hρ.le ha.le),
    mul_div_cancel₀ γ h2s.ne'] at hTime
  exact (add_le_add hSpace hTime).trans_eq (by ring)

/-- The physical expansion on the bounded boundary patch used for the
quotient estimate. Its budget is the actual height and scaled source. -/
def HasPhysicalBoundaryExpansionOnPatch
    {d : ℕ} (s ε a₀ C : ℝ) (Ω : Set (Space d)) (K : Kernel d) (ψ : Space d → ℝ) : Prop :=
  ∀ c ∈ frontier Ω ∩ closedBall (0 : Space d) (3 / 16),
    ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ (t₀ : ℝ) (u f : SpaceTime d → ℝ),
      let I := backwardInterval s t₀ a
      let B := ball c a
      IsWeakSolution s K I (Ω ∩ B) u f →
      u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
      let μu : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
      let μf : Measure (SpaceTime d) := volume.restrict (I ×ˢ (Ω ∩ B))
      let N := (eLpNorm u ∞ μu).toReal + a ^ (2 * s) * (eLpNorm f ∞ μf).toReal
      eLpNorm u ∞ μu < ∞ → eLpNorm f ∞ μf < ∞ →
      ∃ (U : SpaceTime d → ℝ) (q : ℝ), u =ᵐ[μu] U ∧ |q| ≤ C * N / a ^ s ∧
        ∀ z ∈ centeredCylinder s univ t₀ c a,
          |U z - q * ψ z.2| ≤ C * N *
            ((‖z.2 - c‖ / a) ^ (s + ε) +
              (|z.1 - t₀| / a ^ (2 * s)) ^ ((s + ε) / (2 * s)))

/-- Restrict the bounded cutoff to a fitted boundary-centered cylinder and
apply the actual expansion with the physical source budget. -/
theorem cutoff_boundary_expansion_at_center
    {d : ℕ} {s ε a₀ C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (ψ : Space d → ℝ)
    (hExpand : HasPhysicalBoundaryExpansionOnPatch s ε a₀ C Ω K ψ)
    (t₀ : ℝ) (x₀ c : Space d) (hc : c ∈ frontier Ω ∩ closedBall (0 : Space d) (3 / 16))
    (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (ha₀' : a ≤ a₀) (haHalf : a ≤ R / 2)
    (hBa : ball c a ⊆ ball x₀ (R / 4))
    (w f : SpaceTime d → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    let J := backwardInterval s t₀ (R / 2)
    let D := Ω ∩ ball x₀ (R / 4)
    IsWeakSolution s K J D w f →
    w =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ M) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) →
    ∃ q : ℝ, |q| ≤ (2 * C * M) / a ^ s ∧
      ∀ᵐ z ∂volume.restrict (centeredCylinder s univ t₀ c a),
        |w z - q * ψ z.2| ≤ 2 * C * M *
          ((‖z.2 - c‖ / a) ^ (s + ε) + (|z.1 - t₀| / a ^ (2 * s)) ^ ((s + ε) / (2 * s))) := by
  intro J D hw hwZero hwB hfB
  let I := backwardInterval s t₀ a
  let B := ball c a
  let μw : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let μf : Measure (SpaceTime d) := volume.restrict (I ×ˢ (Ω ∩ B))
  let N := (eLpNorm w ∞ μw).toReal + a ^ (2 * s) * (eLpNorm f ∞ μf).toReal
  have hIJ : I ⊆ J := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow ha.le haHalf (by positivity)) _) le_rfl
  have hD : Ω ∩ B ⊆ D := inter_subset_inter_right _ hBa
  have hwWeak := IsWeakSolution.restrict s K J I D (Ω ∩ B) w f hw isOpen_Ioo hIJ
    (hΩ.inter isOpen_ball) hD
  have hwZ : w =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ (sdiff_subset_sdiff_left
      (hBa.trans (ball_subset_ball (by linarith only [hR]))))) hwZero
  have hBoundW := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIJ) hwB
  have hBoundF := ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ hD) hfB
  have hWNorm : eLpNorm w ∞ μw ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hwWeak.2.2.2.1]
    exact eLpNormEssSup_le_of_ae_bound
      (by simpa only [Real.norm_eq_abs] using hBoundW)
  have hfNonneg : 0 ≤ R ^ (-(2 * s)) * M := by positivity
  have hFNorm : eLpNorm f ∞ μf ≤ ENNReal.ofReal (R ^ (-(2 * s)) * M) := by
    rw [eLpNorm_exponent_top hwWeak.2.2.2.2.1]
    exact eLpNormEssSup_le_of_ae_bound
      (by simpa only [Real.norm_eq_abs] using hBoundF)
  have hN : N ≤ 2 * M := by
    have hW := ENNReal.toReal_mono ENNReal.ofReal_ne_top hWNorm
    have hF := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFNorm
    rw [ENNReal.toReal_ofReal hM] at hW
    rw [ENNReal.toReal_ofReal hfNonneg] at hF
    have hPower : a ^ (2 * s) ≤ R ^ (2 * s) :=
      Real.rpow_le_rpow ha.le (haHalf.trans (by linarith only [hR])) (by positivity)
    have hSrc : a ^ (2 * s) * (eLpNorm f ∞ μf).toReal ≤ M := by
      calc
        _ ≤ R ^ (2 * s) * (R ^ (-(2 * s)) * M) :=
          mul_le_mul hPower hF ENNReal.toReal_nonneg (by positivity)
        _ = M := by
          rw [← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
    exact (add_le_add hW hSrc).trans_eq (by ring)
  obtain ⟨V, q, hEq, hq, hRem⟩ := hExpand c hc a ha ha₀' t₀ w f hwWeak hwZ
    (hWNorm.trans_lt ENNReal.ofReal_lt_top) (hFNorm.trans_lt ENNReal.ofReal_lt_top)
  have hCN : C * N ≤ 2 * C * M := (mul_le_mul_of_nonneg_left hN hC.le).trans_eq (by ring)
  refine ⟨q, hq.trans (div_le_div_of_nonneg_right hCN (Real.rpow_nonneg ha.le _)), ?_⟩
  have hQ : centeredCylinder s univ t₀ c a = I ×ˢ B := by
    simp only [centeredCylinder, univ_inter, I, B]
  have hMeas : MeasurableSet (centeredCylinder s univ t₀ c a) := by
    rw [hQ]
    exact measurableSet_Ioo.prod measurableSet_ball
  have hEq' : w =ᵐ[volume.restrict (centeredCylinder s univ t₀ c a)] V := by
    rw [hQ]
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ B)) hEq
  filter_upwards [hEq', ae_restrict_mem hMeas] with z hz hzQ
  change w z = V z at hz
  rw [hz]
  exact (hRem z hzQ).trans (mul_le_mul_of_nonneg_right hCN (by positivity))

/-- Apply the uniform compact-patch expansion at the nearest frontier
point. On child scales comparable to the fixed expansion radius, the
original bounded cutoff already pays for the same power. -/
theorem nearest_boundary_cutoff_remainder_exists_of_mem_closure
    {d : ℕ} {s ε a₀ C : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha₀ : 0 < a₀) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Kernel d) (ψ : Space d → ℝ),
      HasPhysicalBoundaryExpansionOnPatch s ε a₀ C Ω K ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ closure Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (w f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        IsWeakSolution s K J D w f →
        w =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ M) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
        ∃ q : ℝ, ∀ᵐ z ∂volume.restrict (backwardInterval s t₀ ρ ×ˢ (Ω ∩ ball x₀ ρ)),
          |w z - q * ψ z.2| ≤ A * M * (ρ / R) ^ (s + ε) := by
  let γ := s + ε
  let κ := min a₀ (1 / 8)
  have hκ : 0 < κ := lt_min ha₀ (by norm_num)
  have hκ₈ : κ ≤ 1 / 8 := min_le_right _ _
  have hγ : 0 < γ := add_pos hs hε
  let A₀ := (4 / κ) ^ γ
  let A₁ := (2 * C) * ((2 : ℝ) ^ γ + 1) * (κ⁻¹) ^ γ
  let A := A₀ + A₁
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) γ
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  refine ⟨A, add_pos hA₀ hA₁, ?_⟩
  intro Ω hΩ hΩc K ψ hExpand t₀ x₀ hx₀ R hR hR₈ w f M hM J D hw hwZero hwB hfB ρ hρ hρR hDepth
  let a := κ * R
  have ha : 0 < a := mul_pos hκ hR
  have ha₀' : a ≤ a₀ := (mul_le_of_le_one_right hκ.le (hR₈.trans (by norm_num))).trans
    (min_le_left _ _)
  have haR : a ≤ R / 8 := by
    calc
      _ ≤ (1 / 8 : ℝ) * R := mul_le_mul_of_nonneg_right hκ₈ hR.le
      _ = _ := by ring
  have hTimeMono {r R' : ℝ} (hr : 0 < r) (hR' : r ≤ R') :
      backwardInterval s t₀ r ⊆ backwardInterval s t₀ R' :=
    backwardInterval_subset (sub_le_sub_left (Real.rpow_le_rpow hr.le hR' (by positivity)) _) le_rfl
  have hρJ : backwardInterval s t₀ ρ ⊆ J := hTimeMono hρ (hρR.trans (by linarith only [hR]))
  have hP : 0 ≤ (ρ / R) ^ γ := by positivity
  by_cases hSmall : ρ ≤ a / 4
  · obtain ⟨c, hc, he⟩ :
        ∃ c ∈ frontier Ω, boundaryDistance Ω x₀ = dist x₀ c := by
      rcases (closure_eq_self_union_frontier Ω ▸ hx₀.1) with hxΩ | hxFront
      · exact exists_nearest_frontier hxΩ hΩc
      · exact ⟨x₀, hxFront, by rw [boundaryDistance_zero_of_frontier hxFront, dist_self]⟩
    have hDist : dist x₀ c ≤ ρ := he ▸ hDepth
    have hCenter : c ∈ frontier Ω ∩ closedBall (0 : Space d) (3 / 16) := by
      refine ⟨hc, mem_closedBall.mpr ((dist_triangle c x₀ 0).trans ?_)⟩
      rw [dist_comm c x₀]
      have hNorm := mem_ball.mp hx₀.2
      linarith only [hNorm, hDist, hρR, hR₈]
    have hBa : ball c a ⊆ ball x₀ (R / 4) := by
      apply ball_subset_of_center_distance
      rw [← dist_eq_norm, dist_comm c x₀]
      linarith only [hDist, hSmall, haR, hR]
    have hBρ : ball x₀ ρ ⊆ ball c a := by
      apply ball_subset_of_center_distance
      rw [← dist_eq_norm]
      linarith only [hDist, hSmall, ha]
    obtain ⟨q, _, hExpansion⟩ := cutoff_boundary_expansion_at_center hs hC Ω hΩ K ψ hExpand
      t₀ x₀ c hCenter R a hR ha ha₀' (haR.trans (by linarith only [hR])) hBa
      w f M hM hw hwZero hwB hfB
    let I := backwardInterval s t₀ a
    let B := ball c a
    let Q := backwardInterval s t₀ ρ ×ˢ (Ω ∩ ball x₀ ρ)
    have hρI : backwardInterval s t₀ ρ ⊆ I := hTimeMono hρ (by linarith only [hSmall, ha])
    have hQ : Q ⊆ centeredCylinder s univ t₀ c a := by
      simpa only [centeredCylinder, univ_inter] using
        (prod_mono hρI (inter_subset_right.trans hBρ) : Q ⊆ I ×ˢ B)
    have hRatio : (ρ / a) ^ γ = (κ⁻¹) ^ γ * (ρ / R) ^ γ := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hκ.le) (div_nonneg hρ.le hR.le)]
      congr 1
      dsimp only [a]
      field_simp [hκ.ne', hR.ne']
    refine ⟨q, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ hExpansion,
      ae_restrict_mem (measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball) :
        MeasurableSet Q)] with z hz hzQ
    have hBound := boundary_expansion_weight_le hs hγ ha hρ x₀ c hDist z hzQ.1 hzQ.2.2
    calc
      _ ≤ (2 * C * M) * (((2 : ℝ) ^ γ + 1) * (ρ / a) ^ γ) :=
        hz.trans (mul_le_mul_of_nonneg_left hBound (by positivity))
      _ = A₁ * M * (ρ / R) ^ γ := by rw [hRatio]; dsimp only [A₁]; ring
      _ ≤ A * M * (ρ / R) ^ γ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₀.le) hM) hP
  · have hLarge : κ / 4 ≤ ρ / R := (le_div_iff₀ hR).mpr (by
      have he : (κ / 4) * R = a / 4 := by dsimp only [a]; ring
      exact he.trans_le (lt_of_not_ge hSmall).le)
    have hLower : 1 ≤ (4 / κ) * (ρ / R) := by
      have he : (4 / κ) * (κ / 4) = 1 := by field_simp [hκ.ne']
      exact he.symm.trans_le (mul_le_mul_of_nonneg_left hLarge (by positivity))
    have hPow := Real.one_le_rpow hLower hγ.le
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 / κ) (div_nonneg hρ.le hR.le)] at hPow
    refine ⟨0, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono hρJ (subset_univ _)) hwB]
      with z hz
    rw [zero_mul, sub_zero]
    calc
      _ ≤ M := hz
      _ ≤ (A₀ * (ρ / R) ^ γ) * M := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hPow hM)
      _ = A₀ * M * (ρ / R) ^ γ := by ring
      _ ≤ A * M * (ρ / R) ^ γ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₁.le) hM) hP

/-- The interior-center export is a specialization of the reusable
closure-center cutoff remainder. -/
theorem nearest_boundary_cutoff_remainder_exists
    {d : ℕ} {s ε a₀ C : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha₀ : 0 < a₀) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Kernel d) (ψ : Space d → ℝ),
      HasPhysicalBoundaryExpansionOnPatch s ε a₀ C Ω K ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (w f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        IsWeakSolution s K J D w f →
        w =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ M) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
        ∃ q : ℝ, ∀ᵐ z ∂volume.restrict (backwardInterval s t₀ ρ ×ˢ (Ω ∩ ball x₀ ρ)),
          |w z - q * ψ z.2| ≤ A * M * (ρ / R) ^ (s + ε) := by
  obtain ⟨A, hA, hRem⟩ := nearest_boundary_cutoff_remainder_exists_of_mem_closure hs hε ha₀ hC
  refine ⟨A, hA, ?_⟩
  intro Ω hΩ hΩc K ψ hExpand t₀ x₀ hx₀ R hR hR₈ w f M hM J D hw hwZero hwB hfB ρ hρ hρR hDepth
  exact hRem Ω hΩ hΩc K ψ hExpand t₀ x₀ ⟨subset_closure hx₀.1, hx₀.2⟩ R hR hR₈
    w f M hM hw hwZero hwB hfB ρ hρ hρR hDepth

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
