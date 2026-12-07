/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.ModifiedTailTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! Tail and error estimates for an actual frozen-barrier comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- Rescale the modified-tail bound from the parent to the cutoff radius
used by the frozen weighted replacement. -/
theorem frozen_quotient_modified_tail_bound
    {d : ℕ} (hd : 0 < d) {s σ R M : ℝ} (hσ : σ < 2 * s) (hR : 0 < R) (hM : 0 ≤ M)
    (I : Set ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) :
    let P := modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u
    let W := (64 : ℝ) ^ (2 * s - σ) * P.toReal
    0 ≤ W ∧ ∀ᵐ t ∂volume.restrict I,
      modifiedTail s σ (ball 0 1) (4 * (R / 8)) x₀ u t ≤ ENNReal.ofReal W := by
  intro P W
  have hPFin : P < ∞ :=
    (modifiedTailTimeNorm_top_le_of_local_height hd hσ (by positivity) hM
      I (ball 0 1) measurableSet_ball x₀ u hu hBound).trans_lt ENNReal.ofReal_lt_top
  have hP := (modifiedTailTimeNorm_top_le_iff_ae s σ (R / 128) I (ball 0 1)
    x₀ u hu (ENNReal.ofReal P.toReal)).1 (by rw [ENNReal.ofReal_toReal hPFin.ne])
  refine ⟨by dsimp only [W]; positivity, ?_⟩
  filter_upwards [hP] with t ht
  have hRatio : 4 * (R / 8) / (R / 128) = 64 := by field_simp; norm_num
  have hTail := modifiedTail_le_smaller_radius (s := s) (σ := σ)
    (show 0 < R / 128 by positivity) (show 0 < 4 * (R / 8) by positivity)
    (show R / 128 ≤ 4 * (R / 8) by linarith only [hR]) (ball 0 1) x₀ u t
  rw [hRatio] at hTail
  exact (hTail.trans (mul_le_mul' le_rfl ht)).trans_eq
    (ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) _)).symm

/-- Subtracting the mean quotient times a bounded barrier preserves a finite
ordinary tail on the parent interval. -/
theorem bounded_barrier_quotient_tail_finite
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) {R r M : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hM : 0 ≤ M)
    (ψ : Space d → ℝ) (hψ : Continuous ψ) (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t₀ R ×ˢ univ)))
    (hBound : ∀ᵐ z ∂volume.restrict (backwardInterval s t₀ R ×ˢ univ), |u z| ≤ M) :
    barrierQuotientTailNorm s Ω t₀ x₀ ψ u R r < ∞ := by
  let c := cylinderAverage s Ω t₀ x₀ R (fun z => u z / ψ z.2)
  let U := barrierQuotientShift s Ω t₀ x₀ ψ u R
  let I := backwardInterval s t₀ R
  have hShiftMeas : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hShiftHeight : ∀ᵐ z ∂volume.restrict (I ×ˢ univ), |U z| ≤ M + |c| := by
    filter_upwards [hBound] with z hz
    change |u z - c * ψ z.2| ≤ M + |c|
    refine (abs_sub _ _).trans (add_le_add hz ?_)
    rw [abs_mul, abs_of_nonneg (hRange _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hRange _).2
  obtain ⟨Cb, _, hTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  have hTime := sub_lt_self t₀ (Real.rpow_pos_of_pos hR (2 * s))
  have hShiftTail := (hTail _ _ hTime x₀ r (M + |c|) hr
    (add_nonneg hM (abs_nonneg _)) ∞ U hShiftMeas hShiftHeight).1
  exact (ordinaryTailTimeNorm_top_le_of_ae s r I x₀ U
    hShiftMeas _ hShiftTail).trans_lt ENNReal.ofReal_lt_top

/-- Subtracting a correction supported in the smaller cap preserves the
zero trace on the cap exterior. -/
theorem frozen_quotient_correction_zero_exterior
    {d : ℕ} {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) {I J : Set ℝ}
    (hJ : MeasurableSet J) (hJI : J ⊆ I)
    {B B' : Set (Space d)} (hB' : MeasurableSet B') (hB'B : B' ⊆ B)
    {u w : SpaceTime d → ℝ}
    (hu : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0)
    (hw : ∀ t x, x ∉ Ω ∩ B' → w (t, x) = 0) :
    (fun z => u z - w z) =ᵐ[volume.restrict (J ×ˢ (B' \ Ω))] 0 := by
  have hSub := prod_mono hJI (sdiff_subset_sdiff_left (t := Ω) hB'B)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hu,
    ae_restrict_mem (hJ.prod (hB'.diff hΩ))] with z hzu hz
  change u z - w z = 0
  rw [show u z = 0 from hzu, hw z.1 z.2 (fun h => hz.2.2 h.1), sub_zero]

/-- Use one coefficient for the two nonnegative contributions to the
frozen-replacement error. -/
theorem frozen_quotient_error_le
    {Cf G Cb Y Z E : ℝ} (hCf : 0 ≤ Cf) (hG : 0 ≤ G) (hCb : 0 ≤ Cb)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hE : E ≤ Cf * (G * Y + (1 + Cb) * Z)) :
    E ≤ (1 + Cf * (G + (1 + Cb))) * (Y + Z) := by
  let B := 1 + Cf * (G + (1 + Cb))
  have hG' : Cf * G ≤ B := by
    dsimp only [B]
    rw [mul_add]
    linarith only [mul_nonneg hCf (by positivity : 0 ≤ 1 + Cb)]
  have hC' : Cf * (1 + Cb) ≤ B := by
    dsimp only [B]
    rw [mul_add]
    linarith only [mul_nonneg hCf hG]
  calc
    _ ≤ Cf * (G * Y + (1 + Cb) * Z) := hE
    _ = (Cf * G) * Y + (Cf * (1 + Cb)) * Z := by ring
    _ ≤ B * Y + B * Z :=
      add_le_add (mul_le_mul_of_nonneg_right hG' hY) (mul_le_mul_of_nonneg_right hC' hZ)
    _ = _ := by rw [mul_add]

theorem frozen_barrier_quotient_geometric_recurrence
    {p ε R C₁ B₀ Y Z E : ℝ}
    (hR : 0 < R) (hC₁ : 0 < C₁) (hB₀ : 1 ≤ B₀)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (X : ℝ → ℝ) (T : ℝ → ℝ≥0∞)
    (hXR : 0 ≤ X R) (hTR : T R < ∞)
    (hE : E ≤ B₀ * (Y + Z))
    (hSplit : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 128 →
      T ρ < ∞ ∧ X ρ ≤ C₁ * ((ρ / R) ^ (p + ε) * X R + E)) :
    ∀ m : ℕ, let ρ := ((128 : ℝ)⁻¹) ^ m * R
      T ρ < ∞ ∧ X ρ ≤ (1 + C₁ * B₀) *
        ((((128 : ℝ)⁻¹) ^ m) ^ (p + ε) * X R + Y + Z) := by
  have hB₀0 : 0 ≤ B₀ := le_trans zero_le_one hB₀
  have hCOne : 1 ≤ 1 + C₁ * B₀ :=
    le_add_of_nonneg_right (mul_nonneg hC₁.le hB₀0)
  intro m ρ
  cases m with
  | zero =>
      change T (((128 : ℝ)⁻¹) ^ (0 : ℕ) * R) < ∞ ∧
        X (((128 : ℝ)⁻¹) ^ (0 : ℕ) * R) ≤
          (1 + C₁ * B₀) * ((((128 : ℝ)⁻¹) ^ (0 : ℕ)) ^ (p + ε) * X R + Y + Z)
      rw [pow_zero, one_mul, Real.one_rpow, one_mul]
      exact ⟨hTR, (le_mul_of_one_le_left hXR hCOne).trans
        (mul_le_mul_of_nonneg_left
          (le_trans (le_add_of_nonneg_right hY) (le_add_of_nonneg_right hZ))
          (by positivity))⟩
  | succ m =>
      have hρ : 0 < ρ := by dsimp only [ρ]; positivity
      have hρR : ρ ≤ R / 128 := by
        have hPower : ((128 : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [ρ]
        rw [pow_succ]
        calc
          _ = ((128 : ℝ)⁻¹) ^ m * (R / 128) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hPower
      obtain ⟨hTρ, hXρ⟩ := hSplit ρ hρ hρR
      refine ⟨hTρ, ?_⟩
      have hRatio : ρ / R = ((128 : ℝ)⁻¹) ^ m.succ := by dsimp only [ρ]; field_simp
      let X₀ := (((128 : ℝ)⁻¹) ^ m.succ) ^ (p + ε) * X R
      have hX₀ : 0 ≤ X₀ := by dsimp only [X₀]; positivity
      have hCombined := hXρ.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) hC₁.le)
      rw [hRatio] at hCombined
      change X ρ ≤ (1 + C₁ * B₀) * (X₀ + Y + Z)
      refine hCombined.trans ?_
      calc
        _ ≤ C₁ * (B₀ * X₀ + B₀ * (Y + Z)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (le_mul_of_one_le_left hX₀ hB₀) le_rfl) hC₁.le
        _ = (C₁ * B₀) * (X₀ + Y + Z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (add_nonneg (add_nonneg hX₀ hY) hZ)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
