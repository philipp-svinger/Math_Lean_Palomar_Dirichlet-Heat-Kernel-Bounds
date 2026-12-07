/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardy

/-! Retain weighted integrability from the space-time Hardy estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The space-time Hardy inequality gives actual weighted L² membership
on the open domain, with the ambient boundary distance. -/
theorem hardy_zeroExterior_time_weighted_memLp_two
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D Ω : Set (Space d)} {c : ℝ} (hD : IsOpen D)
    (hne : Dᶜ.Nonempty) (hΩne : Ωᶜ.Nonempty) (hDΩ : D ⊆ Ω)
    (hden : ExteriorMeasureDensityAllScales D c) (I : Set ℝ)
    (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hL2 : eLpNorm w 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) < ∞)
    (hE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞)
    (hZero : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    MemLp (fun z => |w z| / boundaryDistance Ω z.2 ^ s) 2 (volume.restrict (I ×ˢ D)) := by
  let q (z : SpaceTime d) := |w z| / boundaryDistance Ω z.2 ^ s
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ D)
  let C := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
    (volume : Measure (Space d)).real (ball 0 1)
  have hC : 0 < C := mul_pos
    (mul_pos (pow_pos hden.1 _) (Real.rpow_pos_of_pos (by norm_num) _))
    (unit_ball_volume_real_pos hd)
  have hq : Measurable q := by
    have hDist := (continuous_infDist_pt Ωᶜ).measurable.comp
      (measurable_snd : Measurable (Prod.snd : SpaceTime d → Space d))
    have hNum : Measurable (fun z => |w z|) := by
      simpa only [Real.norm_eq_abs] using hw.norm
    exact hNum.div (hDist.pow_const s)
  have hSq (t : ℝ) (x : Space d) :
      (q (t, x)) ^ 2 = (w (t, x)) ^ 2 / boundaryDistance Ω x ^ (2 * s) := by
    dsimp only [q]
    rw [div_pow, sq_abs, ← Real.rpow_natCast (boundaryDistance Ω x ^ s) 2,
      ← Real.rpow_mul (boundaryDistance_nonneg Ω x)]
    congr 2
    ring
  have hProd : (∫⁻ z, ENNReal.ofReal (q z ^ 2) ∂μ) =
      ∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal ((w (t, x)) ^ 2 / boundaryDistance Ω x ^ (2 * s)) := by
    have hM : Measurable (fun z : SpaceTime d => ENNReal.ofReal (q z ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hq.pow_const (2 : ℕ))
    dsimp only [μ]
    rw [spacetime_restrict_eq_prod, lintegral_prod _ hM.aemeasurable]
    simp only [hSq]
  have hHardy := hardy_zeroExterior_time_lintegral hd hs hD hne hΩne hDΩ hden I w hw hL2 hE hZero
  change ENNReal.ofReal C *
    (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal ((w (t, x)) ^ 2 / boundaryDistance Ω x ^ (2 * s))) ≤
    ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x)) at hHardy
  rw [← hProd] at hHardy
  have hFin : (∫⁻ z, ENNReal.ofReal (q z ^ 2) ∂μ) ≠ ∞ := by
    intro he
    have h := hHardy.trans_lt hE
    rw [he, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hC).ne')] at h
    exact (lt_irrefl _) h
  have hInt := (lintegral_ofReal_ne_top_iff_integrable (hq.pow_const (2 : ℕ)).aestronglyMeasurable
    (Eventually.of_forall fun z => sq_nonneg (q z))).1 hFin
  exact (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).2 hInt

end MathLeanDirichletHeatKernelBounds.Internal
