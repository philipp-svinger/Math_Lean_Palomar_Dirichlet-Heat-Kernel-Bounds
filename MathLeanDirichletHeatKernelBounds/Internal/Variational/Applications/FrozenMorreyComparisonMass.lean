/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DepthWeightedMassSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Transfer the actual comparison section bounds to the original solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The weighted space-time mass of the original solution is paid for by
the comparison sections and the actual correction mass. -/
theorem depthWeighted_mass_le_comparison_sections
    {d : ℕ} {s t₀ ρ H : ℝ} (hρ : 0 < ρ)
    (Ω : Set (Space d)) (x₀ : Space d) (u v w : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ ρ
    let D := Ω ∩ ball x₀ ρ
    let Q := I ×ˢ D
    let V (z : SpaceTime d) := |v z| / boundaryDistance Ω z.2 ^ s
    let U (z : SpaceTime d) := |u z| / boundaryDistance Ω z.2 ^ s
    let W (z : SpaceTime d) := |w z| / boundaryDistance Ω z.2 ^ s
    IntegrableOn U Q volume → IntegrableOn W Q volume →
    AEStronglyMeasurable u (volume.restrict Q) → AEStronglyMeasurable w (volume.restrict Q) →
    (fun z => u z - w z) =ᵐ[volume.restrict Q] v →
    (∀ t ∈ I, (∫ x in D, V (t, x)) ≤ H) →
      (∫ z in Q, U z) ≤ ρ ^ (2 * s) * H + ∫ z in Q, W z := by
  intro I D Q V U W hu hw huM hwM hEq hSection
  have hIntDiff := (depthWeighted_abs_sub_integrable_and_le s Ω Q u w hu hw huM hwM).1
  have hV : IntegrableOn V Q volume := hIntDiff.congr
    (hEq.mono fun z hz => congrArg (fun a : ℝ => |a| / boundaryDistance Ω z.2 ^ s) hz)
  have hLe : ∀ᵐ z ∂volume.restrict Q, U z ≤ V z + W z := by
    filter_upwards [hEq] with z hz
    have he : u z = v z + w z := by linarith only [hz]
    have hAbs : |u z| ≤ |v z| + |w z| := by rw [he]; exact abs_add_le _ _
    exact (div_le_div_of_nonneg_right hAbs
      (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) s)).trans_eq (add_div _ _ _)
  have hIntV : (∫ z in Q, V z) ≤ ρ ^ (2 * s) * H := by
    rw [integral_spacetime_restrict_eq_iterated_of_integrable I D V hV]
    have hI : MeasurableSet I := measurableSet_Ioo
    let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hT : Integrable (fun t => ∫ x in D, V (t, x)) (volume.restrict I) := by
      have he : Integrable V (volume.restrict (I ×ˢ D)) := hV
      rw [spacetime_restrict_eq_prod] at he
      exact he.integral_prod_left
    calc
      _ ≤ ∫ _ : ℝ in I, H := integral_mono_ae hT (integrable_const _) (by
        filter_upwards [ae_restrict_mem hI] with t ht
        exact hSection t ht)
      _ = _ := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
          show I = Ioo (t₀ - ρ ^ (2 * s)) t₀ from rfl, Real.volume_Ioo, sub_sub_cancel,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.le _)]
  refine (integral_mono_ae hu (hV.add hw) hLe).trans ?_
  change (∫ z in Q, V z + W z) ≤ _
  rw [integral_add hV hw]
  exact add_le_add hIntV le_rfl

/-- On a child ball inside the correction support radius, the original
unweighted sections are bounded by the depth-weighted comparison sections
and the actual L² norm on the correction ball. -/
theorem original_ball_abs_mass_le_comparison_section
    {d : ℕ} (hd : 0 < d) {s R ρ A H : ℝ} (hs : 0 < s)
    (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (I : Set ℝ) (hI : MeasurableSet I) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) (x₀ : Space d) (u v w : SpaceTime d → ℝ) :
    let B := ball x₀ ρ
    let D := Ω ∩ B
    let L := max ρ (boundaryDistance Ω x₀)
    let V := (volume : Measure (Space d)).real (ball 0 1)
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    (fun z => u z - w z) =ᵐ[volume.restrict (I ×ˢ D)] v →
    (∀ t ∈ I, IntegrableOn (fun x => |v (t, x)| / boundaryDistance Ω x ^ s) D volume ∧
      (∫ x in D, |v (t, x)| / boundaryDistance Ω x ^ s) ≤ H) →
    (∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) →
    ∀ᵐ t ∂volume.restrict I, (∫⁻ x in B, ENNReal.ofReal |u (t, x)|) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s * L ^ s * H + V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) := by
  intro B D L V huZero hEq hSec hw
  have hL : 0 < L := hρ.trans_le (le_max_left _ _)
  have hVm : 0 ≤ V := ENNReal.toReal_nonneg
  let C := (2 : ℝ) ^ s * L ^ s
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDmeas : MeasurableSet D := hΩ.measurableSet.inter measurableSet_ball
  filter_upwards [ae_slices_of_ae_spacetime_restrict huZero, ae_slices_of_ae_spacetime_restrict hEq,
    hw, ae_restrict_mem hI] with t hZero he hTwo ht
  obtain ⟨hInt, hBound⟩ := hSec t ht
  let F (x : Space d) := |v (t, x)| / boundaryDistance Ω x ^ s
  have hPos (x : Space d) : 0 ≤ F x :=
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω x) _)
  have hVbound (x : Space d) (hx : x ∈ D) : |v (t, x)| ≤ C * F x := by
    have hδ := boundaryDistance_pos hΩ hΩc hx.1
    have hdist : dist x x₀ < ρ := hx.2
    have hlip := boundaryDistance_le_add_dist Ω x x₀
    have hδL : boundaryDistance Ω x ≤ 2 * L := by
      linarith only [hlip, hdist, show ρ ≤ L from le_max_left _ _,
        show boundaryDistance Ω x₀ ≤ L from le_max_right _ _]
    have hc : (2 * L) ^ s = C := Real.mul_rpow (by norm_num) hL.le
    change |v (t, x)| ≤ C * (|v (t, x)| / boundaryDistance Ω x ^ s)
    rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
    rw [mul_comm C, ← hc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδL hs.le) (abs_nonneg _)
  let G (x : Space d) := ENNReal.ofReal (C * F x)
  let U (x : Space d) := ENNReal.ofReal |u (t, x)|
  let W (x : Space d) := ENNReal.ofReal |w (t, x)|
  have hG : AEMeasurable G (volume.restrict D) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hInt.const_mul C).aemeasurable
  have hBsplit : (∫⁻ x in B, U x) = ∫⁻ x in D, U x := by
    have he' := lintegral_inter_add_sdiff (μ := (volume : Measure (Space d))) U B hΩ.measurableSet
    have hUZ : (∫⁻ x in B \ Ω, U x) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hZero] with x hx
      simp only [U, hx, Pi.zero_apply, abs_zero, ENNReal.ofReal_zero]
    rw [hUZ, add_zero, inter_comm] at he'
    exact he'.symm
  rw [hBsplit]
  have hPoint : ∀ᵐ x ∂volume.restrict D, U x ≤ G x + W x := by
    filter_upwards [he, ae_restrict_mem hDmeas] with x hx hxD
    have heq : u (t, x) = v (t, x) + w (t, x) := by linarith only [hx]
    calc
      U x ≤ ENNReal.ofReal (|v (t, x)| + |w (t, x)|) := by
        apply ENNReal.ofReal_le_ofReal
        rw [heq]
        exact abs_add_le _ _
      _ = ENNReal.ofReal |v (t, x)| + W x := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ G x + W x := add_le_add (ENNReal.ofReal_le_ofReal (hVbound x hxD)) le_rfl
  have hMassW := spatial_abs_mass_le_section_two hd hR hA x₀ (fun x => w (t, x)) hTwo
  have hMassV : (∫⁻ x in D, G x) ≤ ENNReal.ofReal (C * H) := by
    have hnon : 0 ≤ᵐ[volume.restrict D] (fun x => C * F x) :=
      Eventually.of_forall fun x => mul_nonneg hC (hPos x)
    dsimp only [G]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul C) hnon, integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBound hC)
  calc
    _ ≤ ∫⁻ x in D, G x + W x := lintegral_mono_ae hPoint
    _ = (∫⁻ x in D, G x) + ∫⁻ x in D, W x := lintegral_add_left' hG _
    _ ≤ ENNReal.ofReal (C * H) + ENNReal.ofReal (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) :=
      add_le_add hMassV ((lintegral_mono_set
        (show D ⊆ ball x₀ R from inter_subset_right.trans (ball_subset_ball hρR))).trans hMassW)
    _ = _ := (ENNReal.ofReal_add (mul_nonneg hC hH) (by positivity)).symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
