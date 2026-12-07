/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An actual parabolic Holder representative on a measurable set gives the
actual raw quadratic mean oscillation on every contained physical cylinder.
This is a generic conditional analytic lemma, not a PDE regularity theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

private theorem quadratic_mean_oscillation_of_ae_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] {u : α → ℝ} {c B : ℝ}
    (hu : AEStronglyMeasurable u μ) (h : ∀ᵐ x ∂μ, |u x - c| ≤ B) :
    MemLp u (ENNReal.ofReal (2 : ℝ)) μ ∧
      eLpNorm (fun x => u x - (⨍ y, u y ∂μ)) (ENNReal.ofReal (2 : ℝ)) μ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * B) ^ 2) * μ univ := by
  have huMem : MemLp u (ENNReal.ofReal (2 : ℝ)) μ := by
    apply MemLp.of_bound hu (B + |c|)
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, ← sub_add_cancel (u x) c]
    exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
  have huIntegrable : Integrable u μ := MemLp.integrable (by norm_num) huMem
  have hAbs := (huIntegrable.sub (integrable_const c)).abs
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top μ _)
  have hMeanAbs : (⨍ x, |u x - c| ∂μ) ≤ B := by
    have hInt := integral_mono_ae hAbs (integrable_const B) h
    rw [integral_const, smul_eq_mul] at hInt
    rw [average_eq, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hμ.le)).trans_eq
      (inv_mul_cancel_left₀ hμ.ne' B)
  let m := ⨍ y, u y ∂μ
  have hMeanError : |m - c| ≤ B :=
    (abs_average_sub_le_average_abs μ u huIntegrable c).trans hMeanAbs
  have hPoint : ∀ᵐ x ∂μ, |u x - m| ≤ 2 * B := by
    filter_upwards [h] with x hx
    rw [← sub_sub_sub_cancel_right (u x) m c]
    exact (abs_sub _ _).trans ((add_le_add hx hMeanError).trans_eq (by ring))
  refine ⟨huMem, ?_⟩
  have hf : AEStronglyMeasurable (fun x => u x - m) μ :=
    (huIntegrable.sub (integrable_const m)).aestronglyMeasurable
  change eLpNorm (fun x => u x - m) (ENNReal.ofReal (2 : ℝ)) μ ^ (2 : ℝ) ≤ _
  rw [eLpNorm_real_rpow_eq_lintegral μ 2 (by norm_num) _ hf, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hPoint] with x hx
  rw [Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hx 2)

private theorem parabolic_quadratic_oscillation_factor
    {p γ R r V H : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (2 * (2 * H * (r / R) ^ γ)) ^ 2 * (r ^ p * V) =
      (16 * V) * H ^ 2 * R ^ (-2 * γ) * r ^ (p + 2 * γ) := by
  have hrho : 0 ≤ r / R := by positivity
  have hSquare : ((r / R) ^ γ) ^ 2 = (r / R) ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrho]
    congr 1
    ring
  calc
    _ = (16 * V) * H ^ 2 * (r ^ p * ((r / R) ^ γ) ^ 2) := by ring
    _ = _ := by
      rw [hSquare, Real.div_rpow hr.le hR.le,
        show -2 * γ = -(2 * γ) by ring, Real.rpow_neg hR.le, Real.rpow_add hr, div_eq_mul_inv]
      ring

/-- An actual parabolic Holder representative controls the raw quadratic
mean oscillation on any actual backward cylinder contained in its measurable
carrier. The dimension-only constant is fixed before the cylinder and function
data. The only representative input is its actual subtype AE identity and its
pointwise physical-scale Holder bound. -/
theorem holder_representative_actual_quadratic_mean_oscillation
    (hd : 0 < d) :
    ∃ C : ℝ,
      C = 16 * (volume : Measure (Space d)).real (ball (0 : Space d) 1) ∧
      0 < C ∧
      ∀ (s gamma R : ℝ),
        0 < s → 0 < gamma → 0 < R →
      ∀ (t0 : ℝ) (x0 : Space d) (r : ℝ),
        0 < r →
      ∀ (E : Set (SpaceTime d)),
        MeasurableSet E →
        centeredCylinder s (Set.univ : Set (Space d)) t0 x0 r ⊆ E →
        (t0, x0) ∈ E →
      ∀ (u : SpaceTime d → ℝ)
        (v : {z : SpaceTime d // z ∈ E} → ℝ) (H : ℝ),
        AEStronglyMeasurable u
          ((volume : Measure (SpaceTime d)).restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t0 x0 r)) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).comap
          (Subtype.val : {z : SpaceTime d // z ∈ E} → SpaceTime d),
          u z.val = v z) →
        0 ≤ H →
        (∀ z p : {z : SpaceTime d // z ∈ E},
          |v z - v p| ≤ H *
            ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
              (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s)))) →
        MemLp u (ENNReal.ofReal (2 : ℝ))
          ((volume : Measure (SpaceTime d)).restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t0 x0 r)) ∧
        eLpNorm
          (fun z => u z - cylinderAverage s (Set.univ : Set (Space d))
            t0 x0 r u)
          (ENNReal.ofReal (2 : ℝ))
          ((volume : Measure (SpaceTime d)).restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t0 x0 r)) ^ (2 : ℝ) ≤
          ENNReal.ofReal
            (C * H ^ 2 * R ^ (-2 * gamma) *
              r ^ ((d : ℝ) + 2 * s + 2 * gamma)) := by
  have hBallPos : 0 < (volume : Measure (Space d)) (ball (0 : Space d) 1) :=
    measure_ball_pos (volume : Measure (Space d)) 0 (by norm_num)
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos hBallPos.ne' measure_ball_lt_top.ne
  let C : ℝ := 16 * V
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, rfl, hC, ?_⟩
  intro s gamma R hs hgamma hR t0 x0 r hr E hEmeas hQsubsetE hcenterMem
    u v H huAESM hAE hH hPointwise
  let Q : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) t0 x0 r
  let nu : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict Q
  have hQform : Q =
      Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r := by
    simp [Q, centeredCylinder, backwardInterval]
  have hQmeas : MeasurableSet Q := by
    rw [hQform]
    exact measurableSet_Ioo.prod measurableSet_ball
  have hQfinite : (volume : Measure (SpaceTime d)) Q ≠ ∞ := by
    simpa only [Q] using
      (centeredCylinder_volume_ne_top hd s t0 r x0 hr
        (Set.univ : Set (Space d)))
  have hVolume : (volume : Measure (SpaceTime d)) Q =
      ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) *
        (volume : Measure (Space d)) (ball (0 : Space d) 1) := by
    simpa only [Q] using centeredCylinder_volume hd t0 x0 r s hr
  have hQpos : 0 < (volume : Measure (SpaceTime d)) Q := by
    rw [hVolume]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne' hBallPos.ne'
  have : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr hQfinite
  have : NeZero nu := ⟨by
    intro hzero
    have hzero' : nu Set.univ = 0 := by rw [hzero]; simp
    exact hQpos.ne' (by simpa only [nu, Measure.restrict_apply_univ] using hzero')⟩
  let rho : ℝ := r / R
  have hRho : 0 < rho := by
    dsimp [rho]
    exact div_pos hr hR
  let center : {z : SpaceTime d // z ∈ E} := ⟨(t0, x0), hcenterMem⟩
  let c : ℝ := v center
  let B : ℝ := 2 * H * rho ^ gamma
  have hPointV : ∀ z : SpaceTime d, ∀ hzQ : z ∈ Q,
      |v ⟨z, hQsubsetE hzQ⟩ - c| ≤ B := by
    intro z hzQ
    have hzform : z ∈ Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r := by
      simpa only [hQform] using hzQ
    let zE : {z : SpaceTime d // z ∈ E} := ⟨z, hQsubsetE hzQ⟩
    have hspace : ‖z.2 - x0‖ ≤ r := by
      have hball := hzform.2
      rw [mem_ball, dist_eq_norm] at hball
      exact hball.le
    have htimeAbs : |z.1 - t0| ≤ r ^ (2 * s) := by
      rw [abs_le]
      constructor
      · linarith only [hzform.1.1]
      · have hrpowNonneg : 0 ≤ r ^ (2 * s) := Real.rpow_nonneg hr.le _
        linarith only [hzform.1.2, hrpowNonneg]
    have hspaceDiv : ‖z.2 - x0‖ / R ≤ rho := by
      dsimp [rho]
      exact div_le_div_of_nonneg_right hspace hR.le
    have hspacePow : (‖z.2 - x0‖ / R) ^ gamma ≤ rho ^ gamma :=
      Real.rpow_le_rpow
        (div_nonneg (norm_nonneg _) hR.le) hspaceDiv hgamma.le
    have htimeDenPos : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    have htimeDiv : |z.1 - t0| / R ^ (2 * s) ≤
        r ^ (2 * s) / R ^ (2 * s) :=
      div_le_div_of_nonneg_right htimeAbs htimeDenPos.le
    have hgammaTime : 0 < gamma / (2 * s) := div_pos hgamma (by positivity)
    have htimeIdentity :
        (r ^ (2 * s) / R ^ (2 * s)) ^ (gamma / (2 * s)) = rho ^ gamma := by
      rw [← Real.div_rpow hr.le hR.le (2 * s)]
      rw [← Real.rpow_mul hRho.le]
      have hexp : (2 * s) * (gamma / (2 * s)) = gamma := by field_simp
      rw [hexp]
    have htimePow :
        (|z.1 - t0| / R ^ (2 * s)) ^ (gamma / (2 * s)) ≤ rho ^ gamma := by
      calc
        _ ≤ (r ^ (2 * s) / R ^ (2 * s)) ^ (gamma / (2 * s)) :=
          Real.rpow_le_rpow
            (div_nonneg (abs_nonneg _) htimeDenPos.le)
            htimeDiv hgammaTime.le
        _ = rho ^ gamma := htimeIdentity
    have hrep := hPointwise zE center
    have hrep' : |v zE - c| ≤ H *
        ((‖z.2 - x0‖ / R) ^ gamma +
          (|z.1 - t0| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
      simpa [zE, center, c] using hrep
    calc
      |v ⟨z, hQsubsetE hzQ⟩ - c| = |v zE - c| := by rfl
      _ ≤ H * ((‖z.2 - x0‖ / R) ^ gamma +
          (|z.1 - t0| / R ^ (2 * s)) ^ (gamma / (2 * s))) := hrep'
      _ ≤ H * (rho ^ gamma + rho ^ gamma) :=
        mul_le_mul_of_nonneg_left (add_le_add hspacePow htimePow) hH
      _ = B := by dsimp [B]; ring
  have hAmbientE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = v ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hEmeas).mpr
    filter_upwards [hAE] with z hz
    intro hmem
    exact hz
  have hAmbientQ :=
    ae_mono (Measure.restrict_mono hQsubsetE le_rfl) hAmbientE
  have hQmem : ∀ᵐ z ∂nu, z ∈ Q := ae_restrict_mem hQmeas
  have hBoundRaw : ∀ᵐ z ∂nu, |u z - c| ≤ B := by
    filter_upwards [hAmbientQ, hQmem] with z hEq hzQ
    rw [hEq (hQsubsetE hzQ)]
    exact hPointV z hzQ
  have hRawMeas : AEStronglyMeasurable u nu := by
    simpa only [nu, Q] using huAESM
  obtain ⟨huMem, hOsc⟩ := quadratic_mean_oscillation_of_ae_bound nu hRawMeas hBoundRaw
  have hBallENN : ENNReal.ofReal V = (volume : Measure (Space d)) (ball (0 : Space d) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hNuVolume : nu Set.univ =
      ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * ENNReal.ofReal V := by
    rw [show nu Set.univ = (volume : Measure (SpaceTime d)) Q by simp [nu], hVolume, hBallENN]
  refine ⟨huMem, hOsc.trans_eq ?_⟩
  rw [hNuVolume, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_mul (sq_nonneg (2 * B))]
  exact congrArg ENNReal.ofReal (parabolic_quadratic_oscillation_factor hR hr)

end MathLeanDirichletHeatKernelBounds.Internal
