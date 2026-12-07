/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryAffineMassTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.IntersectionDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail

/-! A boundary height bound yields decay of the local mass and ordinary
tail. Both terms use the same exact stationary profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Split the actual ordinary tail at the cutoff radius, using the boundary
height for the part inside the cutoff. -/
theorem stationary_tail_le_local_power_add_far_exists
    {d : ℕ} (hd : 0 < d) {s β : ℝ} (_hs : 0 < s) (hβ : β < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : Space d → ℝ) (x₀ : Space d) (r R A : ℝ),
        0 < r → r ≤ R → 0 ≤ A →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)), |v x| ≤ A * ‖x - x₀‖ ^ β) →
        tail s r x₀ (fun z : SpaceTime d => v z.2) 0 ≤
          ENNReal.ofReal (C * A * r ^ β) +
            ENNReal.ofReal ((r / R) ^ (2 * s)) *
              tail s R x₀ (fun z : SpaceTime d => v z.2) 0 := by
  obtain ⟨C, hC, hPower⟩ := tail_le_of_exterior_power_exists hd hβ
  refine ⟨C, hC, ?_⟩
  intro v x₀ r R A hr hrR hA hHeight
  have hR : 0 < R := hr.trans_le hrR
  let E := (ball x₀ r)ᶜ
  let B := ball x₀ R
  let F (x : Space d) := ENNReal.ofReal (|v x| / ‖x - x₀‖ ^ ((d : ℝ) + 2 * s))
  let g (x : Space d) := A * ‖x - x₀‖ ^ β
  let G (x : Space d) := ENNReal.ofReal (|g x| / ‖x - x₀‖ ^ ((d : ℝ) + 2 * s))
  have hG (x : Space d) : 0 ≤ g x := mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)
  have hNear : (∫⁻ x in E ∩ B, F x) ≤ ∫⁻ x in E, G x := by
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set inter_subset_left)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_right : E ∩ B ⊆ B) hHeight]
      with x hx
    change ENNReal.ofReal (|v x| / _) ≤ ENNReal.ofReal (|g x| / _)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by rwa [abs_of_nonneg (hG x)]) (Real.rpow_nonneg (norm_nonneg _) _))
  have hTailG : tail s r x₀ (fun z : SpaceTime d => g z.2) 0 ≤ ENNReal.ofReal (C * A * r ^ β) :=
    hPower g x₀ r A hr hA (fun x _ => by rw [abs_of_nonneg (hG x)])
  have hFar : E \ B = Bᶜ := by
    ext x
    simp only [E, B, Set.mem_sdiff, mem_compl_iff]
    exact ⟨fun hx => hx.2, fun hx => ⟨fun hy => hx (ball_subset_ball hrR hy), hx⟩⟩
  have hSplit := lintegral_inter_add_sdiff (μ := (volume : Measure (Space d))) F E
    (measurableSet_ball : MeasurableSet B)
  rw [hFar] at hSplit
  have hScale : ENNReal.ofReal (r ^ (2 * s)) =
      ENNReal.ofReal ((r / R) ^ (2 * s)) * ENNReal.ofReal (R ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hR.le) _),
      Real.div_rpow hr.le hR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ x in E, F x) ≤ _
  rw [← hSplit, mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul' le_rfl hNear).trans hTailG
  · change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ x in Bᶜ, F x) ≤
      ENNReal.ofReal ((r / R) ^ (2 * s)) *
        (ENNReal.ofReal (R ^ (2 * s)) * ∫⁻ x in Bᶜ, F x)
    exact le_of_eq (by rw [hScale, mul_assoc])

/-- Local height of order below 2s gives the same order of decay for the
unit-centered mass and tail. The datum apart from the local height
coefficient is the actual ordinary tail at the cutoff radius. -/
theorem stationary_unit_mass_tail_decay_of_local_power_exists
    {d : ℕ} (hd : 0 < d) {s β δ : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hβ₂ : β < 2 * s)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : Space d → ℝ), AEMeasurable v volume → weightedTailNorm s v < ∞ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ x ∂volume.restrict (ball (0 : Space d) δ), |v x| ≤ A * ‖x‖ ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ δ →
        (∫ x in ball (0 : Space d) r, |v x|) +
          r ^ d * (tail s r 0 (fun z : SpaceTime d => v z.2) 0).toReal ≤
          C * (A + (tail s δ 0 (fun z : SpaceTime d => v z.2) 0).toReal) *
            r ^ ((d : ℝ) + β) := by
  obtain ⟨C₀, hC₀, hTail⟩ := stationary_tail_le_local_power_add_far_exists hd hs hβ₂
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let H := V + C₀ + (δ ^ (2 * s))⁻¹
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hInv : 0 ≤ (δ ^ (2 * s))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hδ.le _)
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro v hv hvTail A hA hHeight r hr hrδ
  let T := (tail s δ 0 (fun z : SpaceTime d => v z.2) 0).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hvTail (0 : Space d) δ hδ
  have hTailRFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hvTail (0 : Space d) r hr
  have hTailR := hTail v 0 r δ A hr hrδ hA (by
    simpa only [sub_zero] using hHeight)
  have hRatio : 0 ≤ (r / δ) ^ (2 * s) := Real.rpow_nonneg (div_nonneg hr.le hδ.le) _
  have hProd : ENNReal.ofReal ((r / δ) ^ (2 * s)) * tail s δ 0 (fun z : SpaceTime d => v z.2) 0 =
      ENNReal.ofReal ((r / δ) ^ (2 * s) * T) := by
    rw [show tail s δ 0 (fun z : SpaceTime d => v z.2) 0 = ENNReal.ofReal T from
      (ENNReal.ofReal_toReal hTFin.ne).symm, ENNReal.ofReal_mul hRatio]
  have hPowerA : 0 ≤ C₀ * A * r ^ β := by positivity
  have hPowerT : 0 ≤ (r / δ) ^ (2 * s) * T := mul_nonneg hRatio hT
  rw [hProd, ← ENNReal.ofReal_add hPowerA hPowerT] at hTailR
  have hReal := (ENNReal.toReal_le_toReal hTailRFin.ne ENNReal.ofReal_ne_top).mpr hTailR
  rw [ENNReal.toReal_ofReal (add_nonneg hPowerA hPowerT)] at hReal
  have hLoss : (r / δ) ^ (2 * s) ≤ (δ ^ (2 * s))⁻¹ * r ^ β := by
    rw [Real.div_rpow hr.le hδ.le, div_eq_mul_inv, mul_comm (r ^ (2 * s))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr
      (hrδ.trans hδ₁) hβ₂.le) hInv
  have hTailOut : (tail s r 0 (fun z : SpaceTime d => v z.2) 0).toReal ≤
      (C₀ * A + (δ ^ (2 * s))⁻¹ * T) * r ^ β := by
    calc
      _ ≤ C₀ * A * r ^ β + ((δ ^ (2 * s))⁻¹ * r ^ β) * T :=
        hReal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLoss hT))
      _ = _ := by ring
  let B := ball (0 : Space d) r
  have hInt : IntegrableOn (fun x => |v x|) B volume :=
    (weightedTailNorm_integrableOn_ball hd s hs hv hvTail 0 r hr).abs
  have hBV : (volume : Measure (Space d)).real B = r ^ d * V := by
    dsimp only [B, Measure.real, V]
    rw [ball_volume_eq_radius_pow hd 0 hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hLocal : (∫ x in B, |v x|) ≤ A * r ^ β * (r ^ d * V) := by
    have hAE : ∀ᵐ x ∂volume.restrict B, |v x| ≤ A * r ^ β := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrδ) hHeight,
        ae_restrict_mem (measurableSet_ball : MeasurableSet B)] with x hx hb
      exact hx.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hb).le hβ) hA)
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hLe := integral_mono_ae hInt (integrable_const (A * r ^ β)) hAE
    rwa [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ← Measure.real_def, hBV, smul_eq_mul, mul_comm] at hLe
  have hRad : r ^ d * r ^ β = r ^ ((d : ℝ) + β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
  have hC : (V + C₀) * A + (δ ^ (2 * s))⁻¹ * T ≤ H * (A + T) := by
    dsimp only [H]
    nlinarith only [mul_nonneg hInv hA, mul_nonneg (add_nonneg hV hC₀.le) hT]
  calc
    _ ≤ A * r ^ β * (r ^ d * V) + r ^ d * ((C₀ * A + (δ ^ (2 * s))⁻¹ * T) * r ^ β) :=
      add_le_add hLocal (mul_le_mul_of_nonneg_left hTailOut (pow_nonneg hr.le _))
    _ = ((V + C₀) * A + (δ ^ (2 * s))⁻¹ * T) * r ^ ((d : ℝ) + β) := by
      rw [← hRad]
      ring
    _ ≤ H * (A + T) * r ^ ((d : ℝ) + β) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
