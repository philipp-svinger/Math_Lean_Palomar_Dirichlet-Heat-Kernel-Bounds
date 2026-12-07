/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import Mathlib.Analysis.SpecificLimits.Basic

/-! Control of the terminal value by the initial mean and the dyadic oscillations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- At a continuous terminal point, summing geometric-cylinder oscillations
controls the difference from the parent average. Only cylinders centered
at that same point are needed. -/
theorem abs_terminal_le_of_geometric_cylinder_oscillation
    {d : ℕ} (hd : 0 < d) {s θ β R b A : ℝ} (hs : 0 < s)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hβ : 0 < β)
    (hR : 0 < R) (hb : 0 < b) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ : Space d) (f : SpaceTime d → ℝ)
    (hc : ContinuousWithinAt f (Ioc (t₀ - R ^ (2 * s)) t₀ ×ˢ Ω) (t₀, x₀))
    (hInt : IntegrableOn f (centeredCylinder s Ω t₀ x₀ R) volume) :
    let p := (d : ℝ) + 2 * s
    let r (n : ℕ) := θ ^ n * R
    (∀ n : ℕ, b * (r n) ^ p ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t₀ x₀ (r n))) →
    (∀ n : ℕ, (∫ z in centeredCylinder s Ω t₀ x₀ (r n),
      |f z - cylinderAverage s Ω t₀ x₀ (r n) f|) ≤ A * (r n) ^ (p + β)) →
    |f (t₀, x₀)| ≤ |cylinderAverage s Ω t₀ x₀ R f| +
      (A / (b * θ ^ p * (1 - θ ^ β))) * R ^ β := by
  intro p r hVolume hOsc
  let Q (n : ℕ) := centeredCylinder s Ω t₀ x₀ (r n)
  let μ (n : ℕ) : Measure (SpaceTime d) := volume.restrict (Q n)
  let m (n : ℕ) : ℝ := cylinderAverage s Ω t₀ x₀ (r n) f
  let C := A / (b * θ ^ p)
  let q := θ ^ β
  have hp : 0 < p := add_pos (Nat.cast_pos.mpr hd) (mul_pos zero_lt_two hs)
  have hr (n : ℕ) : 0 < r n := mul_pos (pow_pos hθ n) hR
  have hrR (n : ℕ) : r n ≤ R :=
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ₁.le)
  have hrStep (n : ℕ) : r (n + 1) = θ * r n := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hMono (n : ℕ) : Q (n + 1) ⊆ Q n := by
    apply centeredCylinder_mono hs (hr (n + 1))
    rw [hrStep]
    exact mul_le_of_le_one_left (hr n).le hθ₁.le
  have hParent (n : ℕ) : Q n ⊆ centeredCylinder s Ω t₀ x₀ R :=
    centeredCylinder_mono hs (hr n) (hrR n)
  have hMeas (n : ℕ) : MeasurableSet (Q n) :=
    measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hVolume' (n : ℕ) : b * (r n) ^ p ≤ (μ n).real univ := by
    simpa only [μ, measureReal_restrict_apply_univ] using hVolume n
  have hVolPos (n : ℕ) : 0 < (μ n).real univ :=
    (mul_pos hb (Real.rpow_pos_of_pos (hr n) _)).trans_le (hVolume' n)
  have hFinite (n : ℕ) : IsFiniteMeasure (μ n) :=
    isFiniteMeasure_restrict.mpr (centeredCylinder_volume_ne_top hd s t₀ (r n) x₀ (hr n) Ω)
  have hNonzero (n : ℕ) : NeZero (μ n) := ⟨fun h => by
    have hpos := hVolPos n
    simp [h] at hpos⟩
  have hI (n : ℕ) : Integrable f (μ n) := by
    have hBase : Integrable f (volume.restrict (centeredCylinder s Ω t₀ x₀ R)) := hInt
    exact hBase.mono_measure (Measure.restrict_mono_set _ (hParent n))
  have hDen : 0 < b * θ ^ p := mul_pos hb (Real.rpow_pos_of_pos hθ _)
  have hC : 0 ≤ C := div_nonneg hA hDen.le
  have hDiff (n : ℕ) : |m (n + 1) - m n| ≤ C * (r n) ^ β := by
    let := hFinite n
    let := hFinite (n + 1)
    let := hNonzero (n + 1)
    have hAvg := abs_average_sub_le_average_abs (μ (n + 1)) f (hI (n + 1)) (m n)
    have hIntAbs : Integrable (fun z => |f z - m n|) (μ n) :=
      ((hI n).sub (integrable_const (m n))).abs
    have hIntMono : (∫ z, |f z - m n| ∂μ (n + 1)) ≤ ∫ z, |f z - m n| ∂μ n :=
      integral_mono_measure (Measure.restrict_mono_set _ (hMono n))
        (ae_of_all _ fun z => abs_nonneg _) hIntAbs
    have hScaled : (b * (r (n + 1)) ^ p) * |m (n + 1) - m n| ≤ A * (r n) ^ (p + β) := by
      calc
        _ ≤ (μ (n + 1)).real univ * |m (n + 1) - m n| :=
          mul_le_mul_of_nonneg_right (hVolume' (n + 1)) (abs_nonneg _)
        _ ≤ (μ (n + 1)).real univ * (⨍ z, |f z - m n| ∂μ (n + 1)) :=
          mul_le_mul_of_nonneg_left hAvg (hVolPos (n + 1)).le
        _ = ∫ z, |f z - m n| ∂μ (n + 1) := by
          simpa only [smul_eq_mul] using
            (measure_smul_average (μ := μ (n + 1)) (f := fun z => |f z - m n|))
        _ ≤ ∫ z, |f z - m n| ∂μ n := hIntMono
        _ ≤ _ := hOsc n
    apply (mul_le_mul_iff_of_pos_left (mul_pos hb (Real.rpow_pos_of_pos (hr (n + 1)) p))).mp
    refine hScaled.trans_eq ?_
    rw [hrStep, Real.mul_rpow hθ.le (hr n).le, Real.rpow_add (hr n)]
    dsimp only [C]
    field_simp [hDen.ne', hb.ne', (Real.rpow_pos_of_pos hθ p).ne']
  have hq : 0 < q := Real.rpow_pos_of_pos hθ _
  have hq₁ : q < 1 := Real.rpow_lt_one hθ.le hθ₁ hβ
  let B := C * R ^ β / (1 - q)
  have hB : 0 ≤ B :=
    div_nonneg (mul_nonneg hC (Real.rpow_nonneg hR.le _)) (sub_pos.mpr hq₁).le
  have hBmul : B * (1 - q) = C * R ^ β := div_mul_cancel₀ _ (sub_pos.mpr hq₁).ne'
  have hrPower (n : ℕ) : (r n) ^ β = q ^ n * R ^ β := by
    dsimp only [r, q]
    rw [Real.mul_rpow (pow_nonneg hθ.le n) hR.le, ← Real.rpow_natCast_mul hθ.le,
      ← Real.rpow_mul_natCast hθ.le, mul_comm (n : ℝ) β]
  have hInd (n : ℕ) : |m n| ≤ |m 0| + B * (1 - q ^ n) := by
    induction n with
    | zero => simp only [pow_zero, sub_self, mul_zero, add_zero, le_refl]
    | succ n ihn =>
        have hAdd : |m (n + 1)| ≤ |m n| + |m (n + 1) - m n| := by
          calc
            _ = |m n + (m (n + 1) - m n)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        calc
          _ ≤ (|m 0| + B * (1 - q ^ n)) + C * (r n) ^ β := hAdd.trans (add_le_add ihn (hDiff n))
          _ = _ := by
            rw [hrPower, pow_succ]
            calc
              _ = (|m 0| + B * (1 - q ^ n)) + (C * R ^ β) * q ^ n := by ring
              _ = _ := by rw [← hBmul]; ring
  have hUniform (n : ℕ) : |m n| ≤ |m 0| + B :=
    (hInd n).trans (add_le_add le_rfl
      (mul_le_of_le_one_right hB (sub_le_self _ (pow_nonneg hq.le n))))
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const R
  have htimeLim : Tendsto (fun n => (r n) ^ (2 * s)) atTop (𝓝 0) := by
    have ht : Continuous (fun w : ℝ => w ^ (2 * s)) :=
      continuous_id.rpow_const (fun _ => Or.inr (mul_pos zero_lt_two hs).le)
    simpa only [Function.comp_def, Real.zero_rpow (mul_pos zero_lt_two hs).ne'] using
      ht.continuousAt.tendsto.comp hrLim
  have hmLim : Tendsto m atTop (𝓝 (f (t₀, x₀))) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hAt⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (half_pos hε)
    have hBoth := (Metric.tendsto_nhds.mp hrLim δ hδ).and
      (Metric.tendsto_nhds.mp htimeLim δ hδ)
    filter_upwards [hBoth] with n hn
    have hSpace : r n < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hr n).le] using hn.1
    have ht : (r n) ^ (2 * s) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hr n).le _)] using hn.2
    have hPoint : ∀ z ∈ Q n, |f z - f (t₀, x₀)| ≤ ε / 2 := by
      rintro ⟨t, x⟩ hz
      have hParentZ := hParent n hz
      have hIn : (t, x) ∈ Ioc (t₀ - R ^ (2 * s)) t₀ ×ˢ Ω :=
        ⟨⟨hParentZ.1.1, hParentZ.1.2.le⟩, hParentZ.2.1⟩
      have hDist : dist (t, x) (t₀, x₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_of_neg (sub_neg.mpr hz.1.2)]
        exact ⟨by linarith only [hz.1.1, ht], (mem_ball.mp hz.2.2).trans hSpace⟩
      exact le_of_lt (by simpa only [Real.dist_eq] using hAt (x := (t, x)) hIn hDist)
    let := hFinite n
    let := hNonzero n
    have hAvg := abs_average_sub_le_average_abs (μ n) f (hI n) (f (t₀, x₀))
    have hIntAbs : Integrable (fun z => |f z - f (t₀, x₀)|) (μ n) :=
      ((hI n).sub (integrable_const (f (t₀, x₀)))).abs
    have hIntegral : (∫ z, |f z - f (t₀, x₀)| ∂μ n) ≤ (μ n).real univ * (ε / 2) := by
      calc
        _ ≤ ∫ _, ε / 2 ∂μ n := integral_mono_ae hIntAbs (integrable_const _) (by
          filter_upwards [ae_restrict_mem (hMeas n)] with z hz
          exact hPoint z hz)
        _ = _ := by rw [integral_const, smul_eq_mul]
    have hAverage : (⨍ z, |f z - f (t₀, x₀)| ∂μ n) ≤ ε / 2 := by
      rw [average_eq, smul_eq_mul]
      calc
        _ ≤ ((μ n).real univ)⁻¹ * ((μ n).real univ * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr (hVolPos n).le)
        _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (hVolPos n).ne', one_mul]
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hAvg.trans hAverage) (half_lt_self hε)
  have hAbsLimit : Tendsto (fun n => |m n|) atTop (𝓝 |f (t₀, x₀)|) := hmLim.abs
  have hClosed : |f (t₀, x₀)| ≤ |m 0| + B :=
    le_of_tendsto hAbsLimit (Filter.Eventually.of_forall hUniform)
  refine hClosed.trans_eq ?_
  have hm0 : m 0 = cylinderAverage s Ω t₀ x₀ R f := by simp only [m, r, pow_zero, one_mul]
  rw [hm0]
  dsimp only [B, C, q]
  field_simp [hDen.ne', (sub_pos.mpr hq₁).ne']

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
