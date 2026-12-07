/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoMeans
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! From section oscillations to exact spacetime mass and a common mean limit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The exact physical time length turns any uniform section integral bound
into the corresponding unnormalized spacetime bound. -/
theorem cylinder_integral_abs_sub_le_of_section_bound
    {d : ℕ} {s t r : ℝ} (hr : 0 < r) (Ω : Set (Space d)) (x : Space d)
    (u : SpaceTime d → ℝ) (q H : ℝ)
    (hu : IntegrableOn u (centeredCylinder s Ω t x r) volume)
    (h : ∀ᵐ τ ∂volume.restrict (backwardInterval s t r),
      (∫ y in Ω ∩ ball x r, |u (τ, y) - q|) ≤ H) :
    (∫ z in centeredCylinder s Ω t x r, |u z - q|) ≤ r ^ (2 * s) * H := by
  let I := backwardInterval s t r
  let D := Ω ∩ ball x r
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  have hProd : (volume : Measure (SpaceTime d)).restrict (centeredCylinder s Ω t x r) =
      μ.prod ν := spacetime_restrict_eq_prod I D
  have hDf : (volume : Measure (Space d)) D ≠ ∞ :=
    ((measure_mono (show D ⊆ ball x r from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hDf
  have hu' : Integrable u (μ.prod ν) := hProd ▸ hu
  have hAbs : Integrable (fun z => |u z - q|) (μ.prod ν) := (hu'.sub (integrable_const q)).abs
  have hI : μ.real univ = r ^ (2 * s) := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    change ((volume : Measure ℝ) (Ioo (t - r ^ (2 * s)) t)).toReal = _
    rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  calc
    (∫ z in centeredCylinder s Ω t x r, |u z - q|) =
      ∫ τ, (∫ y, |u (τ, y) - q| ∂ν) ∂μ := by rw [hProd]; exact integral_prod _ hAbs
    _ ≤ ∫ _τ, H ∂μ := integral_mono_ae hAbs.integral_prod_left (integrable_const H) h
    _ = _ := by rw [integral_const, smul_eq_mul, hI]

/-- At a single physical center the geometric mean limit approximates
every smaller radius. The constant depends only on the density and the
homogeneous powers. -/
theorem campanato_single_center_mean_limit_exists
    {d : ℕ} (hd : 0 < d) {s β b : ℝ} (hs : 0 < s) (hβ : 0 < β) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        IntegrableOn u (centeredCylinder s Ω t₀ x₀ R) volume →
        (∀ r : ℝ, 0 < r → r ≤ R →
          b * r ^ ((d : ℝ) + 2 * s) ≤
            (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t₀ x₀ r)) →
        (∀ r : ℝ, 0 < r → r ≤ R →
          (∫ z in centeredCylinder s Ω t₀ x₀ r,
            |u z - cylinderAverage s Ω t₀ x₀ r u|) ≤ M * r ^ ((d : ℝ) + 2 * s + β)) →
        ∃ l : ℝ, ∀ r : ℝ, 0 < r → r ≤ R →
          |l - cylinderAverage s Ω t₀ x₀ r u| ≤ C * M * r ^ β := by
  let θ : ℝ := 1 / 2
  let p : ℝ := (d : ℝ) + 2 * s
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 := by dsimp [θ]; norm_num
  have hgap : 0 < 1 - θ ^ β := sub_pos.mpr (Real.rpow_lt_one hθ.le hθ₁ hβ)
  let D := b * θ ^ p
  have hD : 0 < D := mul_pos hb (Real.rpow_pos_of_pos hθ _)
  let C := ((1 / D) / (1 - θ ^ β) + 1 / D) * θ⁻¹ ^ β
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω t₀ x₀ R hR u M hM hu hDensity hOsc
  let A := ({(t₀, x₀)} : Set (SpaceTime d))
  let z₀ : A := ⟨(t₀, x₀), mem_singleton _⟩
  have hz (z : A) : z.val = (t₀, x₀) := mem_singleton_iff.mp z.property
  have huA (z : A) : IntegrableOn u (centeredCylinder s Ω z.val.1 z.val.2 R) volume := by
    simpa only [hz z] using hu
  have hDensityA (z : A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      b * r ^ p ≤
        (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω z.val.1 z.val.2 r) := by
    simpa only [hz z] using hDensity r hr hrR
  have hOscA (z : A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      (∫ w in centeredCylinder s Ω z.val.1 z.val.2 r,
        |u w - cylinderAverage s Ω z.val.1 z.val.2 r u|) ≤ M * r ^ (p + β) := by
    simpa only [hz z] using hOsc r hr hrR
  obtain ⟨f, _, hRate⟩ := campanato_geometric_means_limit hd s hs Ω A u θ R b M β
    hθ hθ₁ hR hb hM hβ huA hDensityA hOscA
  have hAll := campanato_geometric_limit_all_radii hd s hs Ω A u θ R b M β
    hθ hθ₁ hR hb hM hβ huA hDensityA hOscA f hRate
  refine ⟨f z₀, ?_⟩
  intro r hr hrR
  calc
    _ ≤ (M / D / (1 - θ ^ β) + M / D) * (r / θ) ^ β := hAll z₀ r hr hrR
    _ = C * M * r ^ β := by
      dsimp only [C]
      rw [Real.div_rpow hr.le hθ.le, Real.inv_rpow hθ.le]
      ring

end MathLeanDirichletHeatKernelBounds.Internal

end
