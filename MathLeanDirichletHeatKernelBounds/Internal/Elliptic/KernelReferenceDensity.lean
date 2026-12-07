/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialKernelReferenceMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FunProp

/-! Measurability, comparability, symmetry, and radial-reference-measure L²
facts for the normalized density of an actual static elliptic kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The normalized density of a static elliptic kernel is measurable. The
kernel slice is obtained by composing the actual joint measurability field in
`IsEllipticKernel` with the map `h ↦ (0, 0, h)`. -/
theorem measurable_normalizedKernelDensity
    {d : ℕ} {s lower upper : ℝ} (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0)) :
    Measurable (fun h : Space d =>
      (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
  have hslice : Measurable (fun h : Space d => K0 0 h) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    have hcomp := hK.1.comp hmap
    change Measurable (fun h : Space d => K0 0 h) at hcomp
    exact hcomp
  have hpower : Measurable (fun h : Space d =>
      ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
    fun_prop
  exact hslice.ennreal_toReal.mul hpower

/-- Off the origin, the actual normalized density lies between the
ellipticity constants. The upper kernel bound first supplies finiteness, so
`ENNReal.toReal` is used only after that fact is established. -/
theorem normalizedKernelDensity_bounds_of_ne_zero
    {d : ℕ} {s lower upper : ℝ} (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hlower : 0 < lower) (hlower_upper : lower ≤ upper)
    {h : Space d} (hh : h ≠ 0) :
    lower ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ∧
      (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ upper := by
  have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hden : 0 < ‖h‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hnorm _
  have hkernel := hK.2.2 0 0 h (Ne.symm hh)
  have hkernel_lower :
      ENNReal.ofReal (lower / ‖h‖ ^ ((d : ℝ) + 2 * s)) ≤ K0 0 h := by
    simpa only [zero_sub, norm_neg] using hkernel.1
  have hkernel_upper :
      K0 0 h ≤ ENNReal.ofReal (upper / ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
    simpa only [zero_sub, norm_neg] using hkernel.2
  have hK_ne_top : K0 0 h ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkernel_upper
  have hlower_ratio_nonneg :
      0 ≤ lower / ‖h‖ ^ ((d : ℝ) + 2 * s) :=
    div_nonneg hlower.le hden.le
  have hupper_pos : 0 < upper := lt_of_lt_of_le hlower hlower_upper
  have hupper_ratio_nonneg :
      0 ≤ upper / ‖h‖ ^ ((d : ℝ) + 2 * s) :=
    div_nonneg hupper_pos.le hden.le
  have hreal_lower :
      lower / ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ (K0 0 h).toReal := by
    calc
      lower / ‖h‖ ^ ((d : ℝ) + 2 * s) =
          (ENNReal.ofReal (lower / ‖h‖ ^ ((d : ℝ) + 2 * s))).toReal :=
            (ENNReal.toReal_ofReal hlower_ratio_nonneg).symm
      _ ≤ (K0 0 h).toReal := ENNReal.toReal_mono hK_ne_top hkernel_lower
  have hreal_upper :
      (K0 0 h).toReal ≤ upper / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
    calc
      (K0 0 h).toReal ≤
          (ENNReal.ofReal (upper / ‖h‖ ^ ((d : ℝ) + 2 * s))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hkernel_upper
      _ = upper / ‖h‖ ^ ((d : ℝ) + 2 * s) :=
            ENNReal.toReal_ofReal hupper_ratio_nonneg
  constructor
  · calc
      lower = (lower / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
          ‖h‖ ^ ((d : ℝ) + 2 * s) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hden)]
      _ ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) :=
            mul_le_mul_of_nonneg_right hreal_lower hden.le
  · calc
      (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤
          (upper / ‖h‖ ^ ((d : ℝ) + 2 * s)) *
            ‖h‖ ^ ((d : ℝ) + 2 * s) :=
              mul_le_mul_of_nonneg_right hreal_upper hden.le
      _ = upper := div_mul_cancel₀ _ (ne_of_gt hden)

/-- Simultaneous translation invariance together with the actual symmetry field
of `IsEllipticKernel` makes the normalized density even. -/
theorem normalizedKernelDensity_neg
    {d : ℕ} {s lower upper : ℝ} (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (h : Space d) :
    (K0 0 (-h)).toReal * ‖-h‖ ^ ((d : ℝ) + 2 * s) =
      (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) := by
  have hkernel : K0 0 (-h) = K0 0 h := by
    calc
      K0 0 (-h) = K0 (-h) 0 := hK.2.1 0 0 (-h)
      _ = K0 0 h := by
        simpa using htrans (0 : Space d) h (-h)
  rw [hkernel, norm_neg]

/-- The pointwise off-origin comparability bounds hold almost everywhere for
the literal unit radial-reference measure, in every positive dimension and
for every `0 < s < 1`. -/
theorem normalizedKernelDensity_ae_bounds
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hlower : 0 < lower) (hlower_upper : lower ≤ upper) :
    (∀ᵐ h ∂((volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))),
        lower ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∧
      (∀ᵐ h ∂((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))),
        (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ upper) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nontrivial (Space d) := inferInstance
  have hvolume : ∀ᵐ h ∂(volume : Measure (Space d)),
      lower ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ∧
        (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ upper := by
    filter_upwards [Measure.ae_ne (volume : Measure (Space d)) (0 : Space d)]
      with h hh
    exact normalizedKernelDensity_bounds_of_ne_zero K0 hK hlower hlower_upper hh
  have hreference : ∀ᵐ h ∂((volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))),
      lower ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ∧
        (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ upper :=
    (radialKernelReferenceMeasure_ae_iff (d := d) hd hs0 hs1
      (p := fun h : Space d =>
        lower ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ∧
          (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) ≤ upper)).2 hvolume
  exact ⟨hreference.mono fun _ hh => hh.1,
    hreference.mono fun _ hh => hh.2⟩

/-- The actual normalized density belongs to `L²` for the literal unit radial
reference measure. Its integrability follows from the proved upper bound and
the finite-measure producer. -/
theorem normalizedKernelDensity_memLp
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hlower : 0 < lower) (hlower_upper : lower ≤ upper) :
    MemLp (fun h : Space d =>
      (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) 2
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  let : IsFiniteMeasure
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))) :=
    isFiniteMeasure_radialKernelReferenceMeasure (d := d) hd hs0 hs1
  have hbounds := normalizedKernelDensity_ae_bounds hd hs0 hs1 K0 hK hlower hlower_upper
  have hnorm : ∀ᵐ h ∂((volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))),
      ‖(K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)‖ ≤ upper := by
    filter_upwards [hbounds.1, hbounds.2] with h hlo hhi
    have hnonneg : 0 ≤ (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s) :=
      le_trans hlower.le hlo
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hhi
  exact MemLp.of_bound (measurable_normalizedKernelDensity K0 hK).aestronglyMeasurable
    upper hnorm

end MathLeanDirichletHeatKernelBounds.Internal
