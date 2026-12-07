/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! Change the parent cylinder and its actual quotient mean before freezing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Reducing the physical parent radius by eight and moving from the
unbarred to the barred cutoff costs a uniform multiple of the original
unbarred excess. Both cylinder means are actual integral averages. -/
theorem barrier_quotient_smaller_parent_excess_le_exists
    {d : ℕ} (hd : 0 < d) {s H b₀ : ℝ} (hs : 0 < s) (hH : 0 < H) (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s →
      ∀ (u : SpaceTime d → ℝ),
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let a := R / 8
        AEStronglyMeasurable u (volume.restrict (I R ×ˢ univ)) →
        IntegrableOn (fun z => u z / ψ z.2) (Q R) volume →
        b₀ * a ^ ((d : ℝ) + 2 * s) ≤ (volume : Measure (SpaceTime d)).real (Q a) →
        barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128) < ∞ →
        barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 4) < ∞ ∧
        barrierQuotientExcess s Ω t₀ x₀ ψ u a (a / 4) ≤
          C * barrierQuotientExcess s Ω t₀ x₀ ψ u R (R / 128) := by
  obtain ⟨K, hK, hBarrier⟩ := tail_le_of_holder_barrier_value_exists (d := d) hd hs
  let B := (4 : ℝ) ^ (2 * s)
  let D := 2 + K * H * b₀⁻¹
  let C := B + D
  have hB : 0 < B := by dsimp only [B]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C, add_pos hB hD, ?_⟩
  intro Ω t₀ x₀ R hR ψ hψ hHold hAt u I Q a hu hq hDensity hT
  let p := (d : ℝ) + 2 * s
  let depth := boundaryDistance Ω x₀
  let ℓ (l : ℝ) := max l depth
  let q (z : SpaceTime d) := u z / ψ z.2
  let m (l : ℝ) := cylinderAverage s Ω t₀ x₀ l q
  let U (l : ℝ) := barrierQuotientShift s Ω t₀ x₀ ψ u l
  let M := barrierQuotientMass s Ω t₀ x₀ ψ u R
  let T := (barrierQuotientTailNorm s Ω t₀ x₀ ψ u R (R / 128)).toReal
  let Y (l : ℝ) := (ℓ l) ^ (-s) * l ^ p
  let μ := (volume : Measure (SpaceTime d)).restrict (Q a)
  have ha : 0 < a := by dsimp only [a]; positivity
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have hℓa : 0 < ℓ a := ha.trans_le (le_max_left _ _)
  have hℓR : 0 < ℓ R := hR.trans_le (le_max_left _ _)
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hSub : Q a ⊆ Q R := centeredCylinder_mono hs ha haR
  have hqSmall : Integrable q μ := hq.mono_set hSub
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ a x₀ ha Ω)
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Q R)) :=
    isFiniteMeasure_restrict.mpr (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hMal : (∫ z, |q z - m R| ∂μ) ≤ M := by
    exact setIntegral_mono_set ((hq.sub (integrable_const (m R))).abs)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hx => hSub hx)
  have hOsc (l : ℝ) : barrierQuotientMass s Ω t₀ x₀ ψ u l = ∫ z in Q l, |q z - m l| := rfl
  have hSmall : barrierQuotientMass s Ω t₀ x₀ ψ u a ≤ 2 * M := by
    rw [hOsc]
    exact (integral_abs_sub_average_le_twice_abs_sub_const μ q hqSmall (m R)).trans
      (mul_le_mul_of_nonneg_left hMal (by norm_num))
  have hMean : (b₀ * a ^ p) * |m a - m R| ≤ M := by
    have hVolume : b₀ * a ^ p ≤ μ.real univ := by
      simpa only [μ, measureReal_restrict_apply_univ] using hDensity
    have hEq : μ.real univ * (m a - m R) = ∫ z, q z - m R ∂μ := by
      rw [mul_sub, integral_sub hqSmall (integrable_const _), integral_const, smul_eq_mul]
      rw [show μ.real univ * m a = ∫ z, q z ∂μ by
        simpa only [m, cylinderAverage, μ, smul_eq_mul] using measure_smul_average μ q]
    have hAbs := congrArg abs hEq
    rw [abs_mul, abs_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)] at hAbs
    exact (mul_le_mul_of_nonneg_right hVolume (abs_nonneg _)).trans
      (hAbs.le.trans (abs_integral_le_integral_abs.trans hMal))
  have hI : I a ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs ha haR) _) le_rfl
  have hUR : AEStronglyMeasurable (U R) (volume.restrict (I R ×ˢ univ)) :=
    hu.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hUa : AEStronglyMeasurable (U a) (volume.restrict (I a ×ˢ univ)) :=
    (hu.mono_measure (Measure.restrict_mono (prod_mono hI le_rfl) le_rfl)).sub
      ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hParentTail : ∀ᵐ t ∂volume.restrict (I R),
      tail s (R / 128) x₀ (U R) t ≤ ENNReal.ofReal T :=
    (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
      (I R) s (R / 128) x₀ (U R) hUR hT).2
  have hSmallTail := ae_mono (Measure.restrict_mono hI le_rfl) hParentTail
  let P := K * H * (ℓ a) ^ s
  let F := B * T + |m a - m R| * P
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hF : 0 ≤ F := add_nonneg (mul_nonneg hB.le hT0) (mul_nonneg (abs_nonneg _) hP)
  have hAt' : |ψ x₀| ≤ H * (ℓ a) ^ s :=
    hAt.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) (le_max_right _ _) hs.le) hH.le)
  have hTail : ∀ᵐ t ∂volume.restrict (I a), tail s (a / 4) x₀ (U a) t ≤ ENNReal.ofReal F := by
    filter_upwards [hSmallTail] with t ht
    have hr : 0 < R / 128 := by positivity
    have hRad : R / 128 ≤ a / 4 := by dsimp only [a]; linarith only [hR]
    have hRatio : (a / 4) / (R / 128) = 4 := by dsimp only [a]; field_simp; ring
    have hRaw := tail_le_scaled_tail_of_radius_le s (R / 128) (a / 4) hr hRad x₀ (U R) t
    rw [hRatio] at hRaw
    have hRaw' : tail s (a / 4) x₀ (U R) t ≤ ENNReal.ofReal (B * T) :=
      (hRaw.trans (mul_le_mul' le_rfl ht)).trans_eq (ENNReal.ofReal_mul hB.le).symm
    have hBarrier' := hBarrier ψ H hH.le hHold x₀ (ℓ a) (a / 4) (by positivity)
      ((by linarith only [ha] : a / 4 ≤ a).trans (le_max_left _ _)) hAt' t
    have hShift := tail_sub_stationary_le_of_real_bounds s (a / 4) t x₀ (U R) ψ hψ.measurable
      (m a - m R) (B * T) P |m a - m R| (mul_nonneg hB.le hT0) hP hRaw' hBarrier' le_rfl
    have he : (fun z => U R z - (m a - m R) * ψ z.2) = U a := by
      funext z
      dsimp only [U, barrierQuotientShift, m]
      ring
    rwa [he] at hShift
  have hTailNorm : barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 4) ≤ ENNReal.ofReal F :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s (a / 4) (I a) x₀ (U a)
      hUa _ hTail
  refine ⟨hTailNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hTailReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTailNorm).trans_eq
    (ENNReal.toReal_ofReal hF)
  have hYa : 0 ≤ Y a := by dsimp only [Y]; positivity
  have hYR : 0 ≤ Y R := by dsimp only [Y]; positivity
  have hY : Y a ≤ Y R := by
    have h := mul_le_mul
      (depth_weighted_time_length_mono hs ha haR (boundaryDistance_nonneg Ω x₀))
      (Real.rpow_le_rpow ha.le haR (Nat.cast_nonneg d)) (by positivity) (by positivity)
    have hEq (r : ℝ) (hr : 0 < r) : Y r = ((ℓ r) ^ (-s) * r ^ (2 * s)) * r ^ (d : ℝ) := by
      dsimp only [Y, p]
      rw [Real.rpow_add hr]
      ring
    rwa [hEq a ha, hEq R hR]
  have hWeighted : Y a * (|m a - m R| * P) ≤ K * H * b₀⁻¹ * M := by
    have he : (ℓ a) ^ (-s) * (ℓ a) ^ s = 1 := by
      rw [← Real.rpow_add hℓa, neg_add_cancel, Real.rpow_zero]
    calc
      _ = (K * H * b₀⁻¹) * ((b₀ * a ^ p) * |m a - m R|) := by
        dsimp only [Y, P]
        calc
          _ = ((ℓ a) ^ (-s) * (ℓ a) ^ s) * (K * H * a ^ p * |m a - m R|) := by ring
          _ = _ := by rw [he, one_mul]; field_simp [hb₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hMean (by positivity)
  change barrierQuotientMass s Ω t₀ x₀ ψ u a +
    Y a * (barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 4)).toReal ≤ C * (M + Y R * T)
  refine (add_le_add hSmall (mul_le_mul_of_nonneg_left hTailReal hYa)).trans ?_
  dsimp only [F]
  rw [mul_add]
  calc
    _ ≤ 2 * M + (Y R * (B * T) + K * H * b₀⁻¹ * M) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hY (by positivity)) hWeighted)
    _ = D * M + B * (Y R * T) := by dsimp only [D]; ring
    _ ≤ C * M + C * (Y R * T) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hM)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (mul_nonneg hYR hT0))
    _ = _ := by rw [mul_add]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
