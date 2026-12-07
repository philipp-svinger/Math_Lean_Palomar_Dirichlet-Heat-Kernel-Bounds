/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CompactCorrectionTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! The quotient excess of the supported correction in the frozen comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The literal quotient shift of the supported correction satisfies the
error budget at all smaller cylinders, including the cutoff `ρ/128`.
The weighted L² term uses the full support radius, and the same weighted
L¹ mass controls both the quotient oscillation and the change of mean. -/
theorem frozen_correction_barrier_quotient_excess_le_exists
    {d : ℕ} (hd : 0 < d) {s b H b₀ : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R, b * boundaryDistance Ω x ^ s ≤ ψ x) →
        |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s →
      ∀ (w : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let ℓ (r : ℝ) := max r (boundaryDistance Ω x₀)
        let E := (∫ z in Q R, |w z| / boundaryDistance Ω z.2 ^ s) +
          (ℓ R) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * L
        AEStronglyMeasurable w (volume.restrict (I R ×ˢ univ)) →
        (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) →
        (∀ᵐ t ∂volume.restrict (I R),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z : SpaceTime d => |w z| / boundaryDistance Ω z.2 ^ s) (Q R) volume →
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ R → b₀ * ρ ^ p ≤ (volume : Measure (SpaceTime d)).real (Q ρ)) →
        IntegrableOn (fun z : SpaceTime d => w z / ψ z.2) (Q R) volume ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → ∀ r : ℝ, ρ / 128 ≤ r → r ≤ ρ →
          barrierQuotientTailNorm s Ω t₀ x₀ ψ w ρ r < ∞ ∧
          barrierQuotientExcess s Ω t₀ x₀ ψ w ρ r ≤ C * E := by
  obtain ⟨K, hK, hBarrier⟩ := tail_le_of_holder_barrier_value_exists (d := d) hd hs
  let V := ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ)
  have hV : 0 < V := Real.rpow_pos_of_pos (unit_ball_volume_real_pos hd) _
  let B := (128 : ℝ) ^ (d : ℝ) * V
  let D := 2 * b⁻¹ + K * H * (b₀ * b)⁻¹
  let C := B + D
  have hB : 0 < B := by dsimp only [B]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C, add_pos hB hD, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ R hR ψ hψ hHold hLower hAt w L hL I Q p ℓ E
    hw hSupport hL2 hWeight hDensity
  let q (z : SpaceTime d) := w z / ψ z.2
  let W := ∫ z in Q R, |w z| / boundaryDistance Ω z.2 ^ s
  have hW : 0 ≤ W := integral_nonneg fun _ => div_nonneg (abs_nonneg _) (Real.rpow_nonneg
    (boundaryDistance_nonneg _ _) _)
  have hQR : Q R ⊆ I R ×ˢ (univ : Set (Space d)) := prod_mono le_rfl (subset_univ _)
  obtain ⟨hq, hMass⟩ := barrier_quotient_integrable_and_mass_le hb Ω hΩ hΩc t₀ x₀ R
    ψ hψ.measurable w hLower (hw.mono_measure (Measure.restrict_mono hQR le_rfl)) hWeight
  refine ⟨hq, ?_⟩
  intro ρ hρ hρR r hrρ hrSmall
  let μ := (volume : Measure (SpaceTime d)).restrict (Q ρ)
  let m := cylinderAverage s Ω t₀ x₀ ρ q
  let U := barrierQuotientShift s Ω t₀ x₀ ψ w ρ
  have hρℓ : 0 < ℓ ρ := hρ.trans_le (le_max_left _ _)
  have hRℓ : 0 < ℓ R := hR.trans_le (le_max_left _ _)
  have hr := (by positivity : 0 < ρ / 128).trans_le hrρ
  have hSub : Q ρ ⊆ Q R := centeredCylinder_mono hs hρ hρR
  have hqρ : Integrable q μ := hq.mono_set hSub
  have hMassρ : (∫ z, |q z| ∂μ) ≤ b⁻¹ * W :=
    (setIntegral_mono_set hq.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => hSub hx)).trans hMass
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ Ω)
  have hVolume : b₀ * ρ ^ p ≤ μ.real univ := by
    simpa only [μ, measureReal_restrict_apply_univ] using hDensity ρ hρ hρR
  have hM : (b₀ * ρ ^ p) * |m| ≤ b⁻¹ * W := by
    have hMean : μ.real univ * m = ∫ z, q z ∂μ := by
      simpa only [m, cylinderAverage, μ, smul_eq_mul] using measure_smul_average μ q
    have hAbs := congrArg abs hMean
    rw [abs_mul, abs_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)] at hAbs
    exact (mul_le_mul_of_nonneg_right hVolume (abs_nonneg _)).trans
      (hAbs.le.trans ((abs_integral_le_integral_abs (f := q)).trans hMassρ))
  have hOsc : barrierQuotientMass s Ω t₀ x₀ ψ w ρ ≤ 2 * b⁻¹ * W := by
    have h := integral_abs_sub_average_le_twice_abs_sub_const μ q hqρ 0
    simp only [sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hMassρ (by norm_num)).trans_eq (by ring))
  have hIR : I ρ ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hρ hρR) _) le_rfl
  have hwρ : AEStronglyMeasurable w (volume.restrict (I ρ ×ˢ univ)) :=
    hw.mono_measure (Measure.restrict_mono (prod_mono hIR le_rfl) le_rfl)
  have hU : AEStronglyMeasurable U (volume.restrict (I ρ ×ˢ univ)) :=
    hwρ.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hL2ρ := ae_mono (Measure.restrict_mono hIR le_rfl) hL2
  have hψValue : |ψ x₀| ≤ H * (ℓ ρ) ^ s := hAt.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) (le_max_right _ _) hs.le) hH.le)
  let F₁ := r ^ (-(d : ℝ)) * (V * R ^ ((d : ℝ) / 2)) * L
  let F₂ := K * H * (ℓ ρ) ^ s
  let F := F₁ + |m| * F₂
  have hF₁ : 0 ≤ F₁ := by dsimp only [F₁]; positivity
  have hF₂ : 0 ≤ F₂ := by dsimp only [F₂]; positivity
  have hF : 0 ≤ F := add_nonneg hF₁ (mul_nonneg (abs_nonneg _) hF₂)
  have hTail : ∀ᵐ t ∂volume.restrict (I ρ), tail s r x₀ U t ≤ ENNReal.ofReal F := by
    filter_upwards [hL2ρ] with t hNorm
    have hZero : (fun x => w (t, x)) =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      exact hSupport t x hx
    have hRaw : tail s r x₀ w t ≤ ENNReal.ofReal F₁ :=
      compact_support_tail_le_radius_l2 hd hs hr hR x₀ w t L hZero hNorm
    exact tail_sub_stationary_le_of_real_bounds s r t x₀ w ψ hψ.measurable m F₁ F₂ |m|
      hF₁ hF₂ hRaw (hBarrier ψ H hH.le hHold x₀ (ℓ ρ) r hr
        (hrSmall.trans (le_max_left _ _)) hψValue t) le_rfl
  have hNorm : barrierQuotientTailNorm s Ω t₀ x₀ ψ w ρ r ≤ ENNReal.ofReal F :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s r (I ρ) x₀ U hU _ hTail
  refine ⟨hNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hTReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal hF)
  have hWeightNonneg : 0 ≤ (ℓ ρ) ^ (-s) * ρ ^ p := by positivity
  have hFactor : ρ ^ p * r ^ (-(d : ℝ)) ≤ (128 : ℝ) ^ (d : ℝ) * ρ ^ (2 * s) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ρ / 128)
      hrρ (neg_nonpos.mpr (Nat.cast_nonneg d))) (by positivity)).trans_eq ?_
    have hCancel : ρ ^ p * ρ ^ (-(d : ℝ)) = ρ ^ (2 * s) := by
      rw [← Real.rpow_add hρ, show p + -(d : ℝ) = 2 * s by dsimp only [p]; ring]
    rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128) (d : ℝ),
      div_inv_eq_mul]
    calc
      _ = (ρ ^ p * ρ ^ (-(d : ℝ))) * (128 : ℝ) ^ (d : ℝ) := by ring
      _ = _ := by rw [hCancel, mul_comm]
  let E₂ := (ℓ R) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * L
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hScaled : (ℓ ρ) ^ (-s) * ρ ^ p * F₁ ≤ B * E₂ := by
    have hWeight := depth_weighted_time_length_mono hs hρ hρR (boundaryDistance_nonneg Ω x₀)
    have h₁ := mul_le_mul_of_nonneg_left hFactor (Real.rpow_nonneg hρℓ.le (-s))
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ V * R ^ ((d : ℝ) / 2) * L by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hWeight
      (show 0 ≤ B * R ^ ((d : ℝ) / 2) * L by positivity)
    calc
      _ = ((ℓ ρ) ^ (-s) * (ρ ^ p * r ^ (-(d : ℝ)))) *
          (V * R ^ ((d : ℝ) / 2) * L) := by dsimp only [F₁]; ring
      _ ≤ ((ℓ ρ) ^ (-s) * ((128 : ℝ) ^ (d : ℝ) * ρ ^ (2 * s))) *
          (V * R ^ ((d : ℝ) / 2) * L) := h₂
      _ = ((ℓ ρ) ^ (-s) * ρ ^ (2 * s)) * (B * R ^ ((d : ℝ) / 2) * L) := by
        dsimp only [B]
        ring
      _ ≤ ((ℓ R) ^ (-s) * R ^ (2 * s)) * (B * R ^ ((d : ℝ) / 2) * L) := h₃
      _ = _ := by dsimp only [E₂]; rw [Real.rpow_add hR]; ring
  have hMeanBound : (ℓ ρ) ^ (-s) * ρ ^ p * (|m| * F₂) ≤ K * H * (b₀ * b)⁻¹ * W := by
    have hCancel : (ℓ ρ) ^ (-s) * (ℓ ρ) ^ s = 1 := by
      rw [← Real.rpow_add hρℓ, neg_add_cancel, Real.rpow_zero]
    have hM' := mul_le_mul_of_nonneg_left hM (show 0 ≤ K * H * b₀⁻¹ by positivity)
    calc
      _ = (K * H * b₀⁻¹) * ((b₀ * ρ ^ p) * |m|) := by
        dsimp only [F₂]
        calc
          _ = ((ℓ ρ) ^ (-s) * (ℓ ρ) ^ s) * (K * H * ρ ^ p * |m|) := by ring
          _ = _ := by
            rw [hCancel, one_mul]
            field_simp [hb₀.ne']
      _ ≤ (K * H * b₀⁻¹) * (b⁻¹ * W) := hM'
      _ = _ := by rw [mul_inv_rev]; ring
  change barrierQuotientMass s Ω t₀ x₀ ψ w ρ +
    (ℓ ρ) ^ (-s) * ρ ^ p * (barrierQuotientTailNorm s Ω t₀ x₀ ψ w ρ r).toReal ≤ _
  refine (add_le_add hOsc (mul_le_mul_of_nonneg_left hTReal hWeightNonneg)).trans ?_
  dsimp only [F]
  rw [mul_add]
  have hE : E = W + E₂ := rfl
  rw [hE]
  calc
    _ ≤ 2 * b⁻¹ * W + (B * E₂ + K * H * (b₀ * b)⁻¹ * W) :=
      add_le_add le_rfl (add_le_add hScaled hMeanBound)
    _ = D * W + B * E₂ := by dsimp only [D]; ring
    _ ≤ C * W + C * E₂ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hW)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hE₂)
    _ = _ := by rw [mul_add]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
