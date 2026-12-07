/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceFixedPoint
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smoothness of the regularized boundary-distance average. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped Convolution ContDiff ENNReal

/-- The bump density at half the trial radius, including the Haar Jacobian. -/
def regularizedBoundaryDistanceKernel {d : ℕ} (φ : Space d → ℝ)
    (t : ℝ) (w : Space d) : ℝ :=
  ((t / 2) ^ d)⁻¹ * φ ((t / 2)⁻¹ • w)

private theorem averagedBoundaryDistance_eq_regularizedKernel_convolution
    {d : ℕ} (Ω : Set (Space d)) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ_nonneg : ∀ z, 0 ≤ φ z)
    (x : Space d) (t : ℝ) (ht : 0 < t) :
    averagedBoundaryDistance Ω
        (volume.withDensity (fun z => ENNReal.ofReal (φ z))) x t =
      (regularizedBoundaryDistanceKernel φ t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        boundaryDistance Ω) x := by
  let a : ℝ := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hdensity_measurable :
      Measurable (fun z : Space d => ENNReal.ofReal (φ z)) :=
    ENNReal.measurable_ofReal.comp hφ.continuous.measurable
  have hdensity_integral :
      ∫ z, boundaryDistance Ω (x - a • z)
          ∂volume.withDensity (fun z : Space d => ENNReal.ofReal (φ z)) =
        ∫ z, φ z * boundaryDistance Ω (x - a • z) ∂(volume : Measure (Space d)) := by
    rw [integral_withDensity_eq_integral_toReal_smul hdensity_measurable
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) _]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [ENNReal.toReal_ofReal, hφ_nonneg z, smul_eq_mul]
  let H : Space d → ℝ := fun w => φ (a⁻¹ • w) * boundaryDistance Ω (x - w)
  have hchange := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Space d)) H a (hR := le_of_lt ha)
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hscaled :
      (∫ z, φ z * boundaryDistance Ω (x - a • z) ∂(volume : Measure (Space d))) =
        (a ^ d)⁻¹ * ∫ w, φ (a⁻¹ • w) * boundaryDistance Ω (x - w)
          ∂(volume : Measure (Space d)) := by
    calc
      _ = ∫ z, H (a • z) ∂(volume : Measure (Space d)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [H, smul_smul, inv_mul_cancel₀ ha.ne']
      _ = _ := by
        simpa [H, hdim, smul_eq_mul] using hchange
  change
    (∫ z, boundaryDistance Ω (x - (t / 2) • z)
      ∂volume.withDensity (fun z : Space d => ENNReal.ofReal (φ z))) = _
  rw [hdensity_integral]
  calc
    _ = (a ^ d)⁻¹ *
        ∫ w, φ (a⁻¹ • w) * boundaryDistance Ω (x - w)
          ∂(volume : Measure (Space d)) := hscaled
    _ = ∫ w, ((a ^ d)⁻¹ * φ (a⁻¹ • w)) * boundaryDistance Ω (x - w)
          ∂(volume : Measure (Space d)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with w
        ring
    _ = (regularizedBoundaryDistanceKernel φ t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          boundaryDistance Ω) x := by
        rfl

/-- The scaled bump is jointly smooth on positive trial radii. -/
theorem regularizedBoundaryDistanceKernel_contDiffOn
    {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (t₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space d =>
      regularizedBoundaryDistanceKernel φ q.1 q.2)
      (Ioo 0 (2 * t₀) ×ˢ (univ : Set (Space d))) := by
  let s : Set ℝ := Ioo 0 (2 * t₀)
  have hscale : ContDiffOn ℝ ∞ (fun t : ℝ => t / 2) s :=
    (contDiff_id.div_const (2 : ℝ)).contDiffOn
  have hscaleInv : ContDiffOn ℝ ∞ (fun t : ℝ => (t / 2)⁻¹) s :=
    hscale.inv (fun _ ht => div_ne_zero ht.1.ne' (by norm_num))
  have hpow : ContDiffOn ℝ ∞ (fun t : ℝ => (t / 2) ^ d) s := hscale.pow d
  have hpowInv : ContDiffOn ℝ ∞ (fun t : ℝ => ((t / 2) ^ d)⁻¹) s :=
    hpow.inv (fun _ ht => pow_ne_zero d (div_ne_zero ht.1.ne' (by norm_num)))
  have hfst : ContDiffOn ℝ ∞ (fun q : ℝ × Space d => q.1) (s ×ˢ univ) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × Space d => q.2) (s ×ˢ univ) :=
    contDiff_snd.contDiffOn
  have hscaleInv' : ContDiffOn ℝ ∞ (fun q : ℝ × Space d => (q.1 / 2)⁻¹)
      (s ×ˢ univ) := by
    simpa [Function.comp_def] using hscaleInv.comp hfst (fun q hq => hq.1)
  have hpowInv' : ContDiffOn ℝ ∞
      (fun q : ℝ × Space d => ((q.1 / 2) ^ d)⁻¹) (s ×ˢ univ) := by
    simpa [Function.comp_def] using hpowInv.comp hfst (fun q hq => hq.1)
  have harg : ContDiffOn ℝ ∞
      (fun q : ℝ × Space d => (q.1 / 2)⁻¹ • q.2) (s ×ˢ univ) :=
    hscaleInv'.smul hsnd
  have hφ' : ContDiffOn ℝ ∞ φ univ := hφ.contDiffOn
  have hφcomp : ContDiffOn ℝ ∞
      (fun q : ℝ × Space d => φ ((q.1 / 2)⁻¹ • q.2)) (s ×ˢ univ) := by
    exact hφ'.comp harg (fun _ _ => mem_univ _)
  have hkernel := hpowInv'.mul hφcomp
  simpa [regularizedBoundaryDistanceKernel] using hkernel

/-- The scaled bump vanishes beyond half the positive trial radius. -/
theorem regularizedBoundaryDistanceKernel_eq_zero_of_half_lt_norm
    {d : ℕ} (φ : Space d → ℝ)
    (hφ_support : Function.support φ ⊆ closedBall (0 : Space d) 1)
    {t : ℝ} (ht : 0 < t) (w : Space d) (hw : t / 2 < ‖w‖) :
    regularizedBoundaryDistanceKernel φ t w = 0 := by
  have ht₂ : 0 < t / 2 := half_pos ht
  have hNorm : 1 < ‖(t / 2)⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₂), ← div_eq_inv_mul]
    exact (lt_div_iff₀ ht₂).mpr (by rwa [one_mul])
  have hZero : φ ((t / 2)⁻¹ • w) = 0 := by
    by_contra hne
    exact hNorm.not_ge (mem_closedBall_zero_iff.mp (hφ_support hne))
  rw [regularizedBoundaryDistanceKernel, hZero, mul_zero]

private theorem space_volume_isNegInvariant (d : ℕ) :
    (volume : Measure (Space d)).IsNegInvariant := ⟨by
  change Measure.map Neg.neg (volume : Measure (Space d)) = volume
  simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow,
    inv_one, ENNReal.ofReal_one, one_smul] using
    Measure.map_addHaar_smul (volume : Measure (Space d)) (by norm_num : (-1 : ℝ) ≠ 0)⟩

/-- Write the average as an integral against the scaled bump centered at
the spatial point. This is the convolution in the order used for
finite differences of the smooth factor. -/
theorem averagedBoundaryDistance_eq_integral_regularizedKernel
    {d : ℕ} (Ω : Set (Space d)) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ_nonneg : ∀ z, 0 ≤ φ z)
    (x : Space d) (t : ℝ) (ht : 0 < t) :
    averagedBoundaryDistance Ω (volume.withDensity (fun z => ENNReal.ofReal (φ z))) x t =
      ∫ y, boundaryDistance Ω y * regularizedBoundaryDistanceKernel φ t (x - y) := by
  have := space_volume_isNegInvariant d
  rw [averagedBoundaryDistance_eq_regularizedKernel_convolution Ω φ hφ hφ_nonneg x t ht,
    ← MeasureTheory.convolution_flip]
  simp only [MeasureTheory.convolution, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', mul_comm]

private theorem averagedBoundaryDistance_contDiffOn_positiveInterval
    {d : ℕ} (Ω : Set (Space d)) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ_nonneg : ∀ z, 0 ≤ φ z)
    (hφ_support : Function.support φ ⊆ closedBall (0 : Space d) 1)
    (t₀ : ℝ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × Space d => averagedBoundaryDistance Ω
        (volume.withDensity (fun z => ENNReal.ofReal (φ z))) q.2 q.1)
      (Ioo 0 (2 * t₀) ×ˢ (univ : Set (Space d))) := by
  let s : Set ℝ := Ioo 0 (2 * t₀)
  let k : Set (Space d) := closedBall 0 t₀
  have hs : IsOpen s := isOpen_Ioo
  have hk : IsCompact k := isCompact_closedBall (0 : Space d) t₀
  have hzero : ∀ t w, t ∈ s → w ∉ k →
      regularizedBoundaryDistanceKernel φ t w = 0 := by
    intro t w ht hw
    have ht2 : 0 < t / 2 := half_pos ht.1
    have hupper : t / 2 < t₀ := by linarith only [ht.2]
    have hzeroφ : φ ((t / 2)⁻¹ • w) = 0 := by
      by_contra hnot
      have hsupp : (t / 2)⁻¹ • w ∈ Function.support φ := by
        simpa [Function.mem_support] using hnot
      have hball := hφ_support hsupp
      have hnormArg : ‖(t / 2)⁻¹ • w‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      have hwvec : w = (t / 2) • ((t / 2)⁻¹ • w) := by
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht2), one_smul]
      have hnormW : ‖w‖ = (t / 2) * ‖(t / 2)⁻¹ • w‖ := by
        calc
          ‖w‖ = ‖(t / 2) • ((t / 2)⁻¹ • w)‖ := congrArg norm hwvec
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht2]
      have hwle : ‖w‖ ≤ t₀ := by
        rw [hnormW]
        exact (mul_le_of_le_one_right ht2.le hnormArg).trans hupper.le
      apply hw
      exact mem_closedBall_zero_iff.mpr hwle
    rw [regularizedBoundaryDistanceKernel, hzeroφ, mul_zero]
  have hf : LocallyIntegrable (boundaryDistance Ω) (volume : Measure (Space d)) :=
    (continuous_infDist_pt Ωᶜ).locallyIntegrable
  have := space_volume_isNegInvariant d
  have hkernel := regularizedBoundaryDistanceKernel_contDiffOn φ hφ t₀
  have hconv := MeasureTheory.contDiffOn_convolution_left_with_param
    (ContinuousLinearMap.mul ℝ ℝ) hs hk hzero hf hkernel
  apply hconv.congr
  intro q hq
  exact (averagedBoundaryDistance_eq_regularizedKernel_convolution
    Ω φ hφ hφ_nonneg q.2 q.1 hq.1.1)

/-- The boundary-distance average against a smooth unit-ball density is jointly smooth
in its center and every positive trial radius. The density is represented as a measure by
`volume.withDensity (fun z => ENNReal.ofReal (φ z))`. -/
theorem averagedBoundaryDistance_contDiffOn
    {d : ℕ} (Ω : Set (Space d)) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ_nonneg : ∀ z, 0 ≤ φ z)
    (hφ_support : Function.support φ ⊆ closedBall (0 : Space d) 1) :
    ContDiffOn ℝ ∞
      (fun q : Space d × ℝ => averagedBoundaryDistance Ω
        (volume.withDensity (fun z => ENNReal.ofReal (φ z))) q.1 q.2)
      ((univ : Set (Space d)) ×ˢ Ioi 0) := by
  have htx : ContDiffOn ℝ ∞
      (fun q : ℝ × Space d => averagedBoundaryDistance Ω
        (volume.withDensity (fun z => ENNReal.ofReal (φ z))) q.2 q.1)
      (Ioi 0 ×ˢ (univ : Set (Space d))) := by
    apply (isOpen_Ioi.prod isOpen_univ).contDiffOn_iff.mpr
    rintro ⟨t, x⟩ ht
    have hlocal := averagedBoundaryDistance_contDiffOn_positiveInterval
      Ω φ hφ hφ_nonneg hφ_support t
    have htpos : 0 < t := ht.1
    have hmem : (t, x) ∈ Ioo 0 (2 * t) ×ˢ (univ : Set (Space d)) := by
      exact ⟨⟨htpos, by change t < 2 * t; linarith only [htpos]⟩, mem_univ _⟩
    exact (isOpen_Ioo.prod isOpen_univ).contDiffOn_iff.mp hlocal hmem
  have hswap : ContDiff ℝ ∞ (fun q : Space d × ℝ => (q.2, q.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hmaps : MapsTo (fun q : Space d × ℝ => (q.2, q.1))
      ((univ : Set (Space d)) ×ˢ Ioi 0) (Ioi 0 ×ˢ (univ : Set (Space d))) := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact ⟨ht, mem_univ _⟩
  have hswapOn : ContDiffOn ℝ ∞ (fun q : Space d × ℝ => (q.2, q.1))
      ((univ : Set (Space d)) ×ˢ Ioi 0) := hswap.contDiffOn
  have hcomp := htx.comp hswapOn hmaps
  simpa [Function.comp_def] using hcomp

end MathLeanDirichletHeatKernelBounds.Internal
