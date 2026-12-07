/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallOperator

/-! The signed scalar source generated in the interior by a separated exterior
indicator. The source is the literal kernel integral, with the sign inherited
from the half-normalized energy form. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- At fixed time, the signed kernel mass of a bounded measurable exterior set
is a measurable function of the interior point. -/
theorem exteriorIndicator_signedKernelSource_measurable
    {s «λ» Λ : ℝ} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    {B : Set (Space d)} (_hBmeas : MeasurableSet B) (t : ℝ) :
    Measurable (fun x : Space d => -(∫ y in B, (K t x y).toReal)) := by
  exact ((kernel_toReal_measurable_fixedTime hK t).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict B)).measurable.neg

/-- The signed source is bounded on `D` by the ellipticity upper constant,
the separation, and the volume of `B`. -/
theorem exteriorIndicator_signedKernelSource_abs_bound
    (hd : 0 < d) {s «λ» Λ : ℝ} {K : Kernel d}
    (hs : 0 < s) {D B : Set (Space d)}
    (_hBmeas : MeasurableSet B) (hBbounded : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ) :
    ∀ x ∈ D,
      |-(∫ y in B, (K t x y).toReal)| ≤
        (Λ / δ ^ ((d : ℝ) + 2 * s)) * (volume B).toReal := by
  intro x hx
  have hp : 0 < (d : ℝ) + 2 * s :=
    add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hpoint : ∀ y ∈ B,
      ‖(K t x y).toReal‖ ≤ Λ / δ ^ ((d : ℝ) + 2 * s) := by
    intro y hy
    have hxy : x ≠ y := by
      intro h
      subst y
      have hzero : δ ≤ (0 : ℝ) := by simpa using hsep x hx x hy
      exact (not_le_of_gt hδ) hzero
    have hpow : δ ^ ((d : ℝ) + 2 * s) ≤
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_le_rpow hδ.le (hsep x hx y hy) hp.le
    rw [Real.norm_eq_abs,
      abs_of_nonneg (kernel_toReal_nonneg (K := K) t x y)]
    exact (kernel_toReal_bounds hK hlambda hΛ t hxy).2.trans
      (div_le_div_of_nonneg_left (hlambda.le.trans hΛ)
        (Real.rpow_pos_of_pos hδ _) hpow)
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure (Space d))) hBbounded.measure_lt_top hpoint
  simpa [Real.norm_eq_abs, abs_neg, Measure.real] using hnorm

/-- The actual signed kernel source belongs to `L²(D)` for bounded `D`.
No full-space Sobolev membership of the exterior indicator is used. -/
theorem exteriorIndicator_signedKernelSource_memLp_two
    (hd : 0 < d) {s «λ» Λ : ℝ} {K : Kernel d}
    (hs : 0 < s) {D B : Set (Space d)}
    (hDmeas : MeasurableSet D) (hBmeas : MeasurableSet B)
    (hDbounded : Bornology.IsBounded D) (hBbounded : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ) :
    MemLp (fun x : Space d => -(∫ y in B, (K t x y).toReal)) 2
      (volume.restrict D) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (hDbounded.measure_lt_top : volume D < ∞)⟩
  have hsourceMeas : AEStronglyMeasurable
      (fun x : Space d => -(∫ y in B, (K t x y).toReal))
      (volume.restrict D) := by
    have hm := exteriorIndicator_signedKernelSource_measurable hK hBmeas t
    exact hm.aestronglyMeasurable.restrict
  apply MemLp.of_bound hsourceMeas
    ((Λ / δ ^ ((d : ℝ) + 2 * s)) * (volume B).toReal)
  filter_upwards [ae_restrict_mem hDmeas] with x hx
  simpa only [Real.norm_eq_abs] using
    exteriorIndicator_signedKernelSource_abs_bound hd hs hBmeas hBbounded
      δ hδ hsep hK hlambda hΛ t x hx

/-- The full half-normalized energy form of a separated exterior indicator is
represented by its actual signed kernel source on `D`. -/
theorem exteriorIndicator_signedKernelSource_energyForm_identity
    (hd : 0 < d) {s «λ» Λ : ℝ} {K : Kernel d}
    (hs : 0 < s ∧ s < 1) (D B : Set (Space d))
    (hDmeas : MeasurableSet D) (hBmeas : MeasurableSet B)
    (hDbounded : Bornology.IsBounded D) (hBbounded : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    (v : HsZero d s D) :
    energyForm K t (B.indicator (fun _ => 1))
        (Hs.toL2 s (v : Hs d s)) =
      ∫ x in D,
        (-(∫ y in B, (K t x y).toReal)) *
          (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x := by
  have hform := exteriorIndicator_energyForm_identity hd hs D B hDmeas hBmeas
    hDbounded hBbounded δ hδ hsep hK hlambda hΛ t v
  let w : Space d → ℝ := Hs.toL2 s (v : Hs d s)
  calc
    energyForm K t (B.indicator (fun _ => 1)) (Hs.toL2 s (v : Hs d s)) =
        -(∫ x in D, w x * (∫ y in B, (K t x y).toReal)) := hform.2.2
    _ = ∫ x in D, -(w x * (∫ y in B, (K t x y).toReal)) := by
      rw [integral_neg]
    _ = ∫ x in D,
        (-(∫ y in B, (K t x y).toReal)) *
          (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x := by
      apply setIntegral_congr_fun hDmeas
      intro x hx
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
