/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailCenterBound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! Temporal infinity-tail bounds at buffered centers, for the actual extended
tail norm. Joint AE strong measurability supplies actual tail measurability;
the time set is arbitrary. These are analytic estimates only. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An AE bound controls the actual temporal infinity norm, after deriving
measurability of the actual tail from a measurable spacetime representative. -/
theorem ordinaryTailTimeNorm_top_le_of_ae_bound
    {d : ℕ} (I : Set ℝ) (s R : ℝ) (x0 : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (M : ℝ) (_hM : 0 ≤ M)
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 u t ≤ ENNReal.ofReal M) :
    tailTimeNorm ∞ I s R x0 u ≤ ENNReal.ofReal M := by
  have hUae := hu.aemeasurable
  let U : SpaceTime d → ℝ := hUae.mk u
  have hU : Measurable U := hUae.measurable_mk
  have hSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => U (t, y)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := Set.univ) hUae.ae_eq_mk)
  have htailEq : (fun t => tail s R x0 u t) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun t => tail s R x0 U t) := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s R x0 t ht
  have htailMeas : AEMeasurable (fun t => tail s R x0 u t)
      ((volume : Measure ℝ).restrict I) :=
    ((aemeasurable_tail_time s R x0 hU.aemeasurable).mono_measure
      Measure.restrict_le_self).congr htailEq.symm
  change eLpNorm (fun t => tail s R x0 u t) ∞
    ((volume : Measure ℝ).restrict I) ≤ ENNReal.ofReal M
  rw [eLpNorm_exponent_top htailMeas.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [hBound] with t ht
  simpa only [eNorm_eq_self] using ht

/-- Local boundedness and the original finite infinity-tail norm yield finite
infinity-tail norms at all buffered centers, with the exact radial coefficient. -/
theorem ordinaryTailTimeNorm_top_buffered_center_bound
    {d : ℕ} (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x0 y0 : Space d) (hcenter : dist y0 x0 ≤ R / 4)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2)
    (I : Set ℝ) (A : ℝ) (hA : 0 ≤ A) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R),
      |u z| ≤ A)
    (hfinite : tailTimeNorm ∞ I s (R / 2) x0 u < ∞) :
    tailTimeNorm ∞ I s r y0 u < ∞ ∧
      (tailTimeNorm ∞ I s r y0 u).toReal ≤
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * A +
          (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
            (tailTimeNorm ∞ I s (R / 2) x0 u).toReal := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let K : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let S : ℝ := (tailTimeNorm ∞ I s (R / 2) x0 u).toReal
  have hC : 0 ≤ C := (tail_radial_coefficient_pos hd hs).le
  have hKpos : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 ≤ K := hKpos.le
  obtain ⟨hS, hbase⟩ :=
    ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s (R / 2) x0 u hu hfinite
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  have hKS : 0 ≤ K * S := mul_nonneg hK hS
  have hM : 0 ≤ C * A + K * S := add_nonneg hCA hKS
  obtain ⟨C', _, hCeq, htime⟩ := ordinaryTail_buffered_center_le_ae_time_exists hd hs
  have hcenterTime := htime R hR x0 A hA I u hlocal
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s r y0 u t ≤ ENNReal.ofReal (C * A + K * S) := by
    filter_upwards [hcenterTime, hbase] with t ht hb
    have ht' := ht y0 hcenter r hr hrR
    rw [hCeq] at ht'
    calc
      tail s r y0 u t ≤ ENNReal.ofReal (C * A) +
          ENNReal.ofReal K * tail s (R / 2) x0 u t := ht'
      _ ≤ ENNReal.ofReal (C * A) + ENNReal.ofReal K * ENNReal.ofReal S :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb bot_le)
      _ = ENNReal.ofReal (C * A + K * S) := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add hCA hKS]
  have hnorm := ordinaryTailTimeNorm_top_le_of_ae_bound I s r y0 u hu
    (C * A + K * S) hM hbound
  have hnewfinite : tailTimeNorm ∞ I s r y0 u < ∞ :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hnewfinite, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  rw [ENNReal.toReal_ofReal hM] at hreal
  exact hreal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
