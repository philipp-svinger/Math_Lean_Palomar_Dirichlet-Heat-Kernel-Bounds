/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! The subcritical boundary growth from weighted mass and a Hölder representative. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set

/-- At a point with small positive depth, the half-depth cylinder gives a
weighted bound on its representative. At larger depths the same estimate
follows from the already available supremum on the compact patch. -/
theorem subcritical_boundary_distance_growth_exists
    {d : ℕ} (hd : 0 < d) {s η R b A H : ℝ}
    (hs : 0 < s) (hηs : η < s) (hR : 0 < R)
    (hb : 0 < b) (hA : 0 < A) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω →
      ∀ (P : Set (SpaceTime d)), (t₀, x₀) ∈ P →
      ∀ (u v : SpaceTime d → ℝ) (N : ℝ), 0 ≤ N →
        let p := (d : ℝ) + 2 * s
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        u =ᵐ[volume.restrict P] v →
        |v (t₀, x₀)| ≤ H * N →
        (∀ z ∈ P, |v (t₀, x₀) - v z| ≤ H * N *
          (|t₀ - z.1| ^ ((s - η) / (2 * s)) + ‖x₀ - z.2‖ ^ (s - η))) →
        (∀ r : ℝ, 0 < r → r ≤ R → Q r ⊆ P ∧
          b * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r) ∧
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (Q r) volume ∧
          (∫ z in Q r, |u z| / boundaryDistance Ω z.2 ^ s) ≤ A * N * r ^ (p - η)) →
        |v (t₀, x₀)| ≤ C * N * boundaryDistance Ω x₀ ^ (s - η) := by
  let γ := s - η
  let C₁ := (2 : ℝ) ^ s * (2 : ℝ) ^ η * A * b⁻¹ + 2 * H
  let C₂ := H * (2 * R) ^ (-γ)
  let C := C₁ + C₂
  have hγ : 0 < γ := sub_pos.mpr hηs
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C, add_pos hC₁ hC₂, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ hx P _ u v N hN p Q hRep hSup hHold hData
  let δ := boundaryDistance Ω x₀
  have hδ : 0 < δ := boundaryDistance_pos hΩ hΩc hx
  rcases le_total δ (2 * R) with hNear | hDeep
  · let r := δ / 2
    have hr : 0 < r := by dsimp only [r]; positivity
    have hrR : r ≤ R := by dsimp only [r]; linarith only [hNear]
    have hrδ : r ≤ δ := by dsimp only [r]; linarith only [hδ]
    obtain ⟨hQP, hVolume, hWeight, hMass⟩ := hData r hr hrR
    let μ := (volume : Measure (SpaceTime d)).restrict (Q r)
    let W (z : SpaceTime d) := |u z| / boundaryDistance Ω z.2 ^ s
    let B := (2 * δ) ^ s
    let E := 2 * H * N * r ^ γ
    let M := B * A * b⁻¹ * r ^ (-η) * N
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (centeredCylinder_volume_ne_top hd s t₀ r x₀ hr Ω)
    have hV : b * r ^ p ≤ μ.real univ := by
      simpa only [μ, measureReal_restrict_apply_univ] using hVolume
    have hVpos : 0 < μ.real univ := (mul_pos hb (Real.rpow_pos_of_pos hr _)).trans_le hV
    have hQ : MeasurableSet (Q r) :=
      measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
    have hDom : ∀ᵐ z ∂μ, |v (t₀, x₀)| ≤ B * W z + E := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQP hRep, ae_restrict_mem hQ]
        with z hz hzQ
      have hzT : z.1 ∈ backwardInterval s t₀ r := hzQ.1
      have hT : |t₀ - z.1| ≤ r ^ (2 * s) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hzT.2.le)]
        have h := hzT.1
        change t₀ - r ^ (2 * s) < z.1 at h
        linarith only [h]
      have hxR : ‖x₀ - z.2‖ ≤ r := by
        rw [← dist_eq_norm, dist_comm]
        exact (mem_ball.mp hzQ.2.2).le
      have hTpow := Real.rpow_le_rpow (abs_nonneg _) hT
        (div_nonneg hγ.le (by positivity : 0 ≤ 2 * s))
      rw [← Real.rpow_mul hr.le, show 2 * s * (γ / (2 * s)) = γ by field_simp] at hTpow
      have hHpow := (hHold z (hQP hzQ)).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add hTpow (Real.rpow_le_rpow (norm_nonneg _) hxR hγ.le)) (mul_nonneg hH.le hN))
      have hHold' : |v (t₀, x₀) - v z| ≤ E := hHpow.trans_eq (by dsimp only [E]; ring)
      have hD := boundaryDistance_le_add_dist Ω z.2 x₀
      have hLoc := mem_ball.mp hzQ.2.2
      have hDepth : boundaryDistance Ω z.2 ≤ 2 * δ := by
        change boundaryDistance Ω z.2 ≤ δ + dist z.2 x₀ at hD
        linarith only [hD, hLoc, hrδ]
      have hDepthPos := boundaryDistance_pos hΩ hΩc hzQ.2.1
      have hExact : |u z| = boundaryDistance Ω z.2 ^ s * W z := by
        dsimp only [W]
        field_simp [(Real.rpow_pos_of_pos hDepthPos s).ne']
      have hU : |u z| ≤ B * W z := by
        rw [hExact]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hDepthPos.le hDepth hs.le)
          (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hDepthPos.le _))
      calc
        _ = |(v (t₀, x₀) - v z) + v z| := congrArg abs (sub_add_cancel _ _).symm
        _ ≤ |v (t₀, x₀) - v z| + |v z| := abs_add_le _ _
        _ ≤ E + B * W z := add_le_add hHold' (hz ▸ hU)
        _ = _ := add_comm _ _
    have hJ := integral_mono_ae (integrable_const |v (t₀, x₀)|)
      ((hWeight.const_mul B).add (integrable_const E)) hDom
    change (∫ _z, |v (t₀, x₀)| ∂μ) ≤ ∫ z, B * W z + E ∂μ at hJ
    rw [integral_add (hWeight.const_mul B) (integrable_const E), integral_const_mul,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hJ
    have hTerm : B * (∫ z, W z ∂μ) ≤ μ.real univ * M := by
      calc
        _ ≤ B * (A * N * r ^ (p - η)) := mul_le_mul_of_nonneg_left hMass hB
        _ = (b * r ^ p) * M := by
          have he : r ^ (p - η) = r ^ p * r ^ (-η) := by rw [sub_eq_add_neg, Real.rpow_add hr]
          dsimp only [M]
          rw [he]
          field_simp [hb.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hV hM
    have hNearBound : |v (t₀, x₀)| ≤ M + E := by
      apply le_of_mul_le_mul_left _ hVpos
      rw [mul_add]
      exact hJ.trans (add_le_add hTerm le_rfl)
    have hPow : M = ((2 : ℝ) ^ s * (2 : ℝ) ^ η * A * b⁻¹) * N * δ ^ γ := by
      have hrpow : r ^ (-η) = (2 : ℝ) ^ η * δ ^ (-η) := by
        dsimp only [r]
        rw [Real.div_rpow hδ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) η,
          div_inv_eq_mul, mul_comm]
      have he : δ ^ s * δ ^ (-η) = δ ^ γ := by
        rw [← Real.rpow_add hδ, show s + -η = γ by rfl]
      dsimp only [M, B]
      rw [hrpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
      calc
        _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ η * A * b⁻¹) * N * (δ ^ s * δ ^ (-η)) := by ring
        _ = _ := by rw [he]
    have hE : E ≤ 2 * H * N * δ ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrδ hγ.le) (by positivity)
    calc
      _ ≤ M + E := hNearBound
      _ ≤ ((2 : ℝ) ^ s * (2 : ℝ) ^ η * A * b⁻¹) * N * δ ^ γ + 2 * H * N * δ ^ γ :=
        add_le_add hPow.le hE
      _ = C₁ * N * δ ^ γ := by dsimp only [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) hN) (by positivity)
  · have hLower := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * R) hDeep hγ.le
    have hCancel : (2 * R) ^ (-γ) * (2 * R) ^ γ = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * R), neg_add_cancel, Real.rpow_zero]
    calc
      _ ≤ H * N := hSup
      _ = C₂ * N * (2 * R) ^ γ := by
        dsimp only [C₂]
        calc
          _ = H * N * ((2 * R) ^ (-γ) * (2 * R) ^ γ) := by rw [hCancel, mul_one]
          _ = _ := by ring
      _ ≤ C₂ * N * δ ^ γ := mul_le_mul_of_nonneg_left hLower (mul_nonneg hC₂.le hN)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hN) (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
