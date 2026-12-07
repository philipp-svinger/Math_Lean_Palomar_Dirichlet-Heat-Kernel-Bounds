/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! Initialize the quotient excess from the true inverse-distance mass and ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The starting quotient excess is controlled by the real inverse-distance
mass and an ordinary-tail bound at the same cutoff. The actual cylindrical
mean contributes an additional stationary tail with the same mass cost. -/
theorem barrier_quotient_initial_excess_with_scale_le_exists
    {d : ℕ} (hd : 0 < d) {s b H b₀ : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R, b * boundaryDistance Ω x ^ s ≤ ψ x) →
        |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s →
      ∀ (u : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        let I := backwardInterval s t₀ R
        let Q := centeredCylinder s Ω t₀ x₀ R
        let W := ∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) Q volume →
        b₀ * R ^ ((d : ℝ) + 2 * s) ≤ (volume : Measure (SpaceTime d)).real Q →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 128) x₀ u t ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z => u z / ψ z.2) Q volume ∧
        barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128) < ∞ ∧
        barrierQuotientExcess s Ω t₀ x₀ ψ u R (R / 128) ≤ C *
          (W + (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ ((d : ℝ) + 2 * s) * L) := by
  obtain ⟨K, hK, hBarrier⟩ := tail_le_of_holder_barrier_value_exists (d := d) hd hs
  let D := 2 * b⁻¹ + K * H * (b₀ * b)⁻¹
  let C := 1 + D
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C, add_pos one_pos hD, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ R hR hR₁ ψ hψ hHold hLower hAt u L hL I Q W hu hWeight hDensity hTail
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let ℓ := max R (boundaryDistance Ω x₀)
  let p := (d : ℝ) + 2 * s
  let q (z : SpaceTime d) := u z / ψ z.2
  let m := cylinderAverage s Ω t₀ x₀ R q
  let U := barrierQuotientShift s Ω t₀ x₀ ψ u R
  have hℓ : 0 < ℓ := hR.trans_le (le_max_left _ _)
  have hW : 0 ≤ W := integral_nonneg fun _ => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)
  have hQu : Q ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono le_rfl (subset_univ _)
  obtain ⟨hq, hMass⟩ := barrier_quotient_integrable_and_mass_le hb Ω hΩ hΩc t₀ x₀ R ψ
    hψ.measurable u hLower (hu.mono_measure (Measure.restrict_mono hQu le_rfl)) hWeight
  refine ⟨hq, ?_⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hm : (b₀ * R ^ p) * |m| ≤ b⁻¹ * W := by
    have hVol : b₀ * R ^ p ≤ μ.real univ := by
      simpa only [μ, measureReal_restrict_apply_univ] using hDensity
    have hMean : μ.real univ * m = ∫ z, q z ∂μ := by
      simpa only [m, μ, cylinderAverage, smul_eq_mul] using measure_smul_average μ q
    have hAbs := congrArg abs hMean
    rw [abs_mul, abs_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)] at hAbs
    exact (mul_le_mul_of_nonneg_right hVol (abs_nonneg _)).trans
      (hAbs.le.trans (abs_integral_le_integral_abs.trans hMass))
  have hOsc : barrierQuotientMass s Ω t₀ x₀ ψ u R ≤ 2 * b⁻¹ * W := by
    have h := integral_abs_sub_average_le_twice_abs_sub_const μ q hq 0
    simp only [sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hMass (by norm_num)).trans_eq (by ring))
  have hU : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hAt' : |ψ x₀| ≤ H * ℓ ^ s := hAt.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) (le_max_right _ _) hs.le) hH.le)
  let P := K * H * ℓ ^ s
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hShift : ∀ᵐ t ∂volume.restrict I,
      tail s (R / 128) x₀ U t ≤ ENNReal.ofReal (L + |m| * P) := by
    filter_upwards [hTail] with t ht
    have hψTail := hBarrier ψ H hH.le hHold x₀ ℓ (R / 128) (by positivity)
      ((by linarith only [hR] : R / 128 ≤ R).trans (le_max_left _ _)) hAt' t
    exact tail_sub_stationary_le_of_real_bounds s (R / 128) t x₀ u ψ hψ.measurable m L P |m|
      hL hP ht hψTail le_rfl
  have hNorm : barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128) ≤ ENNReal.ofReal (L + |m| * P) :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s (R / 128) I x₀ U hU _ hShift
  refine ⟨hNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hL (mul_nonneg (abs_nonneg _) hP)))
  let Y := ℓ ^ (-s) * R ^ p
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hWeighted : Y * (|m| * P) ≤ K * H * (b₀ * b)⁻¹ * W := by
    have he : ℓ ^ (-s) * ℓ ^ s = 1 := by
      rw [← Real.rpow_add hℓ, neg_add_cancel, Real.rpow_zero]
    calc
      _ = (K * H * b₀⁻¹) * ((b₀ * R ^ p) * |m|) := by
        dsimp only [Y, P]
        calc
          _ = (ℓ ^ (-s) * ℓ ^ s) * (K * H * R ^ p * |m|) := by ring
          _ = _ := by rw [he, one_mul]; field_simp [hb₀.ne']
      _ ≤ (K * H * b₀⁻¹) * (b⁻¹ * W) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [mul_inv_rev]; ring
  change barrierQuotientMass s Ω t₀ x₀ ψ u R +
      Y * (barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128)).toReal ≤ C * (W + Y * L)
  refine (add_le_add hOsc (mul_le_mul_of_nonneg_left hReal hY)).trans ?_
  rw [mul_add Y]
  calc
    _ ≤ 2 * b⁻¹ * W + (Y * L + K * H * (b₀ * b)⁻¹ * W) :=
      add_le_add le_rfl (add_le_add le_rfl hWeighted)
    _ = D * W + 1 * (Y * L) := by dsimp only [D]; ring
    _ ≤ C * W + C * (Y * L) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hW)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (mul_nonneg hY hL))
    _ = _ := (mul_add C W (Y * L)).symm

/-- The initial quotient excess estimate with the radius restricted by one. -/
theorem barrier_quotient_initial_excess_le_exists
    {d : ℕ} (hd : 0 < d) {s b H b₀ : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R, b * boundaryDistance Ω x ^ s ≤ ψ x) →
        |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s →
      ∀ (u : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        let I := backwardInterval s t₀ R
        let Q := centeredCylinder s Ω t₀ x₀ R
        let W := ∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) Q volume →
        b₀ * R ^ ((d : ℝ) + 2 * s) ≤ (volume : Measure (SpaceTime d)).real Q →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 128) x₀ u t ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z => u z / ψ z.2) Q volume ∧
        barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128) < ∞ ∧
        barrierQuotientExcess s Ω t₀ x₀ ψ u R (R / 128) ≤ C * (W + L) := by
  obtain ⟨C, hC, hBound⟩ := barrier_quotient_initial_excess_with_scale_le_exists hd hs hb hH hb₀
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ R hR hR₁ ψ hψ hHold hLower hAt u L hL I Q W
    hu hWeight hDensity hTail
  obtain ⟨hQ, hT, hX⟩ := hBound Ω hΩ hΩc t₀ x₀ R hR hR₁ ψ hψ hHold hLower hAt
    u L hL hu hWeight hDensity hTail
  let ℓ := max R (boundaryDistance Ω x₀)
  let p := (d : ℝ) + 2 * s
  let Y := ℓ ^ (-s) * R ^ p
  have hY₁ : Y ≤ 1 := by
    have hDepth : ℓ ^ (-s) ≤ R ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hR (le_max_left R (boundaryDistance Ω x₀)) (neg_nonpos.mpr hs.le)
    have hExp : 0 ≤ -s + p := by dsimp only [p]; linarith only [hs, Nat.cast_nonneg (α := ℝ) d]
    calc
      _ ≤ R ^ (-s) * R ^ p := mul_le_mul_of_nonneg_right hDepth (Real.rpow_nonneg hR.le _)
      _ = R ^ (-s + p) := (Real.rpow_add hR _ _).symm
      _ ≤ 1 := Real.rpow_le_one hR.le hR₁ hExp
  exact ⟨hQ, hT, hX.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_left hL hY₁)) hC.le)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
