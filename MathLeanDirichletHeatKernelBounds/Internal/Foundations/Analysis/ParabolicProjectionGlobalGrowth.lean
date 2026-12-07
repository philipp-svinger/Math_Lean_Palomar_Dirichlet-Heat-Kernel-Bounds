/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionOldTimeGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growth of the literal normalized projection residual at all spatial
radii on its actual original time horizon. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set

theorem parabolic_cylinder_intersection_growth_full_space
    {d : ℕ} {s γ C : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (J : Set ℝ) (v : SpaceTime d → ℝ)
    (hGrowth : ∀ R : ℝ, 1 ≤ R →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        ((Ioo (-(R ^ (2 * s))) 0 ∩ J) ×ˢ ball (0 : Space d) R)), |v z| ≤ C * R ^ γ)
    (S : ℝ) (hS : 1 ≤ S) :
    ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      ((Ioo (-(S ^ (2 * s))) 0 ∩ J) ×ˢ univ)),
      |v z| ≤ (C * (2 * S) ^ γ) * (1 + ‖z.2‖ ^ γ) := by
  let I := Ioo (-(S ^ (2 * s))) 0 ∩ J
  let R (n : ℕ) := S * ((n : ℝ) + 1)
  let B (n : ℕ) := ball (0 : Space d) (R n)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hR (n : ℕ) : S ≤ R n :=
    le_mul_of_one_le_right hSpos.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hOn (n : ℕ) : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ B n)),
      |v z| ≤ C * (R n) ^ γ := by
    have hTime := Real.rpow_le_rpow hSpos.le (hR n) (by positivity : 0 ≤ 2 * s)
    have hSub : I ×ˢ B n ⊆ (Ioo (-((R n) ^ (2 * s))) 0 ∩ J) ×ˢ B n :=
      prod_mono_left (inter_subset_inter_left _ (Ioo_subset_Ioo_left (neg_le_neg hTime)))
    exact ae_restrict_of_ae_restrict_of_subset hSub (hGrowth (R n) (hS.trans (hR n)))
  have hAll : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)),
      ∀ n : ℕ, z.2 ∈ B n → |v z| ≤ C * (R n) ^ γ := by
    apply ae_all_iff.mpr
    intro n
    let E := (univ : Set ℝ) ×ˢ B n
    have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_ball
    have h := hOn n
    have hInt : E ∩ (I ×ˢ (univ : Set (Space d))) = I ×ˢ B n := by
      rw [prod_inter_prod, univ_inter, inter_univ]
    have hThis : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)),
        z ∈ E → |v z| ≤ C * (R n) ^ γ := by
      apply (ae_restrict_iff' hE).mp
      rwa [Measure.restrict_restrict hE, hInt]
    exact hThis.mono fun z hz hzB => hz ⟨mem_univ _, hzB⟩
  filter_upwards [hAll] with z hz
  let n := ⌊‖z.2‖⌋₊
  have hn : ‖z.2‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnR := hn.trans_le (le_mul_of_one_le_left (by positivity : 0 ≤ (n : ℝ) + 1) hS)
  have hzR : z.2 ∈ B n := mem_ball.mpr (by simpa only [dist_zero_right] using hnR)
  let M := max 1 ‖z.2‖
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM₂ : ‖z.2‖ ≤ M := le_max_right _ _
  have hR' : R n ≤ (2 * S) * M := by
    have hFloor : (n : ℝ) ≤ ‖z.2‖ := Nat.floor_le (norm_nonneg _)
    have h := mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 ≤ 2 * M by linarith only [hFloor, hM₁, hM₂]) hSpos.le
    calc
      _ ≤ S * (2 * M) := h
      _ = _ := by ring
  have hMass : M ^ γ ≤ 1 + ‖z.2‖ ^ γ := by
    change (max 1 ‖z.2‖) ^ γ ≤ _
    rcases le_total ‖z.2‖ 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  have hRadiusPow := Real.rpow_le_rpow (hSpos.le.trans (hR n)) hR' hγ
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * S) (zero_le_one.trans hM₁)] at hRadiusPow
  calc
    |v z| ≤ C * (R n) ^ γ := hz n hzR
    _ ≤ C * ((2 * S) ^ γ * M ^ γ) := mul_le_mul_of_nonneg_left hRadiusPow hC
    _ = (C * (2 * S) ^ γ) * M ^ γ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by positivity)

theorem parabolic_old_time_growth_affine_pull
    {d : ℕ} {s γ r R C T : ℝ} (hr : 0 < r) (hR : 0 < R) (hT : 0 < T)
    (v : SpaceTime d → ℝ)
    (hPhysical : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      ((Ioo (-((r * R) ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ ball (0 : Space d) (r * R))),
      |v z| ≤ C * T * (r * R) ^ γ) :
    ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      ((Ioo (-(R ^ (2 * s))) 0 ∩ Ioo (-(r ^ (2 * s))⁻¹) 0) ×ˢ ball (0 : Space d) R)),
      |v (r ^ (2 * s) * z.1, r • z.2) / (r ^ γ * T)| ≤ C * R ^ γ := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine 0 (0 : Space d) r s hr O
  let J := Ioo (-(r ^ (2 * s))⁻¹) (0 : ℝ)
  let U := (Ioo (-(R ^ (2 * s))) 0 ∩ J) ×ˢ ball (0 : Space d) R
  let W := (Ioo (-((r * R) ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ ball (0 : Space d) (r * R)
  have hP (z : SpaceTime d) : P z = (r ^ (2 * s) * z.1, r • z.2) := by
    change (timeAffine 0 r s hr z.1, spatialAffine 0 r hr O z.2) = _
    simp [timeAffine_apply, spatialAffine_apply, O]
  have hp : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hSub : U ⊆ P ⁻¹' W := by
    intro z hz
    change P z ∈ W
    rw [hP]
    have hLower : -(R ^ (2 * s)) < z.1 := hz.1.1.1
    have hOld : -(r ^ (2 * s))⁻¹ < z.1 := hz.1.2.1
    have hUp : r ^ (2 * s) * z.1 < 0 := mul_neg_of_pos_of_neg hp hz.1.1.2
    have hNewLower := mul_lt_mul_of_pos_left hLower hp
    rw [mul_neg, ← Real.mul_rpow hr.le hR.le] at hNewLower
    have hOldLower := mul_lt_mul_of_pos_left hOld hp
    rw [mul_neg, mul_inv_cancel₀ hp.ne'] at hOldLower
    refine ⟨⟨⟨hNewLower, hUp⟩, ⟨hOldLower, hUp⟩⟩, mem_ball.mpr ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2) hr
  have hPull := ae_restrict_of_ae_restrict_of_subset hSub
    (spacetimeAffine_ae_pull 0 (0 : Space d) r s hr O W hPhysical)
  have hDen : 0 < r ^ γ * T := mul_pos (Real.rpow_pos_of_pos hr _) hT
  filter_upwards [hPull] with z hz
  have h : |v (P z)| ≤ C * T * (r * R) ^ γ := hz
  rw [hP] at h
  rw [abs_div, abs_of_pos hDen]
  apply (div_le_iff₀ hDen).mpr
  calc
    _ ≤ C * T * (r * R) ^ γ := h
    _ = (C * R ^ γ) * (r ^ γ * T) := by rw [Real.mul_rpow hr.le hR.le]; ring

/-- The original normalized residual retains the polynomial bound at all
spatial radii on every fixed strip inside its old time horizon. The strict
larger-scale projection envelope and polynomial barrier growth supply this
bound, including past the expanding physical spatial cutoff. -/
theorem parabolic_projection_normalized_full_space_growth_of_barrier_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a B : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ univ)), |u z| ≤ 1) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 (volume.restrict (ball (0 : Space d) 1)) →
        (∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ B * (1 + ‖x‖ ^ s)) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)), |ψ x| ≤ P * ρ ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
          a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ x)) →
      let q (ρ : ℝ) :=
        (∫ t in Ioo (-(ρ ^ (2 * s))) 0, ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
          (ρ ^ (2 * s) * ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)
      ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z - q ρ * ψ z.2| ≤ T * ρ ^ (s + ε)) →
      let J := Ioo (-(r ^ (2 * s))⁻¹) (0 : ℝ)
      let v (z : SpaceTime d) :=
        (u (r ^ (2 * s) * z.1, r • z.2) - q r * ψ (r • z.2)) / (r ^ (s + ε) * T)
      (∀ R : ℝ, 1 ≤ R →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-(R ^ (2 * s))) 0 ∩ J) ×ˢ ball (0 : Space d) R)),
          |v z| ≤ C * R ^ (s + ε)) ∧
      ∀ S : ℝ, 1 ≤ S →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-(S ^ (2 * s))) 0 ∩ J) ×ˢ univ)),
          |v z| ≤ (C * (2 * S) ^ (s + ε)) * (1 + ‖z.2‖ ^ (s + ε)) := by
  obtain ⟨C, hC, hOld⟩ :=
    parabolic_projection_old_time_growth_of_barrier_growth_exists hd hs hε hP hm ha hB
  refine ⟨C, hC, ?_⟩
  intro u hu hU ψ hψ hΨ hGeom q r hr hre T hT hResidual J v
  have hRadii (R : ℝ) (hR : 1 ≤ R) :
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        ((Ioo (-(R ^ (2 * s))) 0 ∩ J) ×ˢ ball (0 : Space d) R)), |v z| ≤ C * R ^ (s + ε) := by
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    exact parabolic_old_time_growth_affine_pull hr hRpos hTpos (fun z => u z - q r * ψ z.2)
      (hOld u hu hU ψ hψ hΨ hGeom hr hre T hT hResidual R hR)
  exact ⟨hRadii, parabolic_cylinder_intersection_growth_full_space hs
    (add_nonneg hs.le hε.le) hC.le J v hRadii⟩

/-- Full spatial growth on the original strip for a globally bounded barrier. -/
theorem parabolic_projection_normalized_full_space_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ univ)), |u z| ≤ 1) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 (volume.restrict (ball (0 : Space d) 1)) →
        (∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ 1) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)), |ψ x| ≤ P * ρ ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
          a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ x)) →
      let q (ρ : ℝ) :=
        (∫ t in Ioo (-(ρ ^ (2 * s))) 0, ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
          (ρ ^ (2 * s) * ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)
      ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z - q ρ * ψ z.2| ≤ T * ρ ^ (s + ε)) →
      let J := Ioo (-(r ^ (2 * s))⁻¹) (0 : ℝ)
      let v (z : SpaceTime d) :=
        (u (r ^ (2 * s) * z.1, r • z.2) - q r * ψ (r • z.2)) / (r ^ (s + ε) * T)
      (∀ R : ℝ, 1 ≤ R →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-(R ^ (2 * s))) 0 ∩ J) ×ˢ ball (0 : Space d) R)),
          |v z| ≤ C * R ^ (s + ε)) ∧
      ∀ S : ℝ, 1 ≤ S →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-(S ^ (2 * s))) 0 ∩ J) ×ˢ univ)),
          |v z| ≤ (C * (2 * S) ^ (s + ε)) * (1 + ‖z.2‖ ^ (s + ε)) := by
  obtain ⟨C, hC, hGrowth⟩ :=
    parabolic_projection_normalized_full_space_growth_of_barrier_growth_exists
      hd hs hε hP hm ha (B := 1) zero_le_one
  refine ⟨C, hC, ?_⟩
  intro u hu hU ψ hψ hΨ
  exact hGrowth u hu hU ψ hψ (hΨ.mono fun x hx => hx.trans (by
    rw [one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) s)))

end MathLeanDirichletHeatKernelBounds.Internal
