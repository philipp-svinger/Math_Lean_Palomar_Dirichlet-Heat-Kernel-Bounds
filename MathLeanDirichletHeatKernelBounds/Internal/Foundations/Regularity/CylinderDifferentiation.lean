/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Differentiation of backward domain-cylinder means. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- The anisotropic radius controls the ordinary product distance. -/
theorem centeredCylinder_dist_lt_anisotropic_radius
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d) (r : ℝ)
    (hr : 0 < r)
    {w : SpaceTime d} (hw : w ∈ centeredCylinder s D t x r) :
    dist w (t, x) < max (r ^ (2 * s)) r := by
  have hpow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have ht : dist w.1 t < r ^ (2 * s) := by
    have hlt : t - r ^ (2 * s) < w.1 := hw.1.1
    have hut : w.1 < t := hw.1.2
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr hut.le)]
    linarith
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨lt_of_lt_of_le ht (le_max_left _ _),
    lt_of_lt_of_le hw.2.2 (le_max_right _ _)⟩

/-- The ordinary diameter of a backward cylinder vanishes with its
anisotropic radius. -/
theorem tendsto_anisotropic_radius_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun r : ℝ => max (r ^ (2 * s)) r) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := hr.rpow_const_nhds_zero (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  simpa using hp.max hr

/-- An integrable function whose oscillation is bounded on a cylinder has
an average within the same bound of its value at the center. -/
theorem cylinderAverage_error_le
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d) (r : ℝ)
    (u : SpaceTime d → ℝ) (c ε : ℝ)
    (hD : MeasurableSet D)
    (hpos : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x r) ≠ 0)
    (hfin : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x r) ≠ ∞)
    (hu : IntegrableOn u (centeredCylinder s D t x r) volume)
    (hbound : ∀ w ∈ centeredCylinder s D t x r, |u w - c| ≤ ε) :
    |cylinderAverage s D t x r u - c| ≤ ε := by
  let Q := centeredCylinder s D t x r
  let μ : Measure (SpaceTime d) := volume.restrict Q
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have : NeZero μ := ⟨by
    intro hzero
    have : μ Set.univ = 0 := by rw [hzero]; simp
    exact hpos (by simpa [μ, Q] using this)⟩
  have havg := abs_average_sub_le_average_abs μ u hu c
  change |cylinderAverage s D t x r u - c| ≤ ε
  calc
    _ ≤ ⨍ w, |u w - c| ∂μ := havg
    _ ≤ ⨍ _w : SpaceTime d, ε ∂μ := by
      rw [average_eq μ (fun w => |u w - c|), average_eq μ (fun _w : SpaceTime d => ε)]
      simp only [smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
      exact integral_mono_ae ((hu.sub (integrable_const c)).abs) (integrable_const ε)
        ((ae_restrict_mem (measurableSet_centeredCylinder s hD t x r)).mono hbound)
    _ = ε := average_const μ ε

/-- Means of a globally uniformly continuous integrable function converge
uniformly over every family of positive finite-volume domain cylinders. -/
theorem cylinderAverage_tendstoUniformly_of_uniformContinuous
    (s : ℝ) (hs : 0 < s) (D : Set (Space d)) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Integrable u volume)
    (huc : UniformContinuous u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z : SpaceTime d,
        (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r) ≠ 0 →
        (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r) ≠ ∞ →
        |cylinderAverage s D z.1 z.2 r u - u z| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff_le.mp huc ε hε
  have hnear := (tendsto_anisotropic_radius_zero s hs).eventually
    (Iio_mem_nhds hδ)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hnear, hpos] with r hrδ hr z hQpos hQfin
  apply cylinderAverage_error_le s D z.1 z.2 r u (u z) ε hD hQpos hQfin
    (hu.integrableOn) _
  intro w hw
  have hdist : dist w z ≤ δ :=
    (centeredCylinder_dist_lt_anisotropic_radius s D z.1 z.2 r hr hw).le.trans hrδ.le
  simpa [Real.dist_eq] using hmod hdist

/-- For a fixed input point, the possible centers of cylinders containing it
fit in a forward cylinder with the same homogeneous volume. -/
theorem cylinder_incidence_centers_subset
    (s : ℝ) (D : Set (Space d)) (w : SpaceTime d) (r : ℝ) :
    {z : SpaceTime d | w ∈ centeredCylinder s D z.1 z.2 r} ⊆
      centeredCylinder s Set.univ (w.1 + r ^ (2 * s)) w.2 r := by
  intro z hz
  change z.1 ∈ Ioo ((w.1 + r ^ (2 * s)) - r ^ (2 * s))
      (w.1 + r ^ (2 * s)) ∧
    z.2 ∈ Set.univ ∩ ball w.2 r
  constructor
  · constructor
    · simpa only [add_sub_cancel_right] using hz.1.2
    · linarith [hz.1.1]
  · exact ⟨Set.mem_univ _, by simpa only [mem_ball, dist_comm] using hz.2.2⟩

/-- The number of possible centers for one point is at most one full-cylinder
volume; this is the geometric input to the L¹ operator estimate. -/
theorem cylinder_incidence_centers_volume_le
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (w : SpaceTime d) (r : ℝ) (hr : 0 < r) :
    (volume : Measure (SpaceTime d))
      {z : SpaceTime d | w ∈ centeredCylinder s D z.1 z.2 r} ≤
      ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1) := by
  exact (measure_mono (cylinder_incidence_centers_subset s D w r)).trans
    (centeredCylinder_volume_upper hd s (w.1 + r ^ (2 * s)) r w.2 hr Set.univ)

/-- Tonelli and the center-incidence bound control the unnormalized
averaging kernel in global L¹. -/
theorem cylinder_incidence_lintegral_le
    (hd : 0 < d) (s r : ℝ) (hr : 0 < r) (D : Set (Space d))
    (hD : MeasurableSet D) (f : SpaceTime d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : SpaceTime d, ∫⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume ∂volume) ≤
      (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) *
        ∫⁻ w : SpaceTime d, f w ∂volume := by
  let I : Set (SpaceTime d × SpaceTime d) :=
    {p | p.2 ∈ centeredCylinder s D p.1.1 p.1.2 r}
  let F : SpaceTime d × SpaceTime d → ℝ≥0∞ :=
    I.indicator (fun p => f p.2)
  have hI : MeasurableSet I := measurableSet_centeredCylinder_incidence s r hD
  have hF : Measurable F := (hf.comp measurable_snd).indicator hI
  have hswap :
      (∫⁻ z : SpaceTime d, ∫⁻ w : SpaceTime d, F (z, w) ∂volume ∂volume) =
      ∫⁻ w : SpaceTime d, ∫⁻ z : SpaceTime d, F (z, w) ∂volume ∂volume :=
    lintegral_lintegral_swap hF.aemeasurable
  calc
    _ = ∫⁻ z : SpaceTime d, ∫⁻ w : SpaceTime d, F (z, w) ∂volume ∂volume := by
      congr 1
      ext z
      rw [← lintegral_indicator (measurableSet_centeredCylinder s hD z.1 z.2 r) f]
      rfl
    _ = ∫⁻ w : SpaceTime d, ∫⁻ z : SpaceTime d, F (z, w) ∂volume ∂volume := hswap
    _ = ∫⁻ w : SpaceTime d,
          f w * (volume : Measure (SpaceTime d))
            {z : SpaceTime d | w ∈ centeredCylinder s D z.1 z.2 r} ∂volume := by
      congr 1
      ext w
      have hcent : MeasurableSet
          {z : SpaceTime d | w ∈ centeredCylinder s D z.1 z.2 r} :=
        hI.preimage (by fun_prop : Measurable (fun z : SpaceTime d => (z, w)))
      rw [← lintegral_indicator_const hcent (f w)]
      rfl
    _ ≤ ∫⁻ w : SpaceTime d,
          f w * (ENNReal.ofReal (r ^ (d + 2 * s)) *
            (volume : Measure (Space d)) (ball 0 1)) ∂volume := by
      apply lintegral_mono
      intro w
      exact mul_le_mul_of_nonneg_left
        (cylinder_incidence_centers_volume_le hd s D w r hr) (by positivity)
    _ = _ := by rw [lintegral_mul_const _ hf, mul_comm]

/-- A uniform cylinder-density lower bound turns the geometric incidence
estimate into a uniform L¹ bound for the positive averaging operators. -/
theorem cylinder_laverage_lintegral_le
    (hd : 0 < d) (s r : ℝ) (hr : 0 < r) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (L : ℝ≥0∞) (hL : L ≠ 0)
    (hden : ∀ z ∈ K, L ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r))
    (f : SpaceTime d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in K, ⨍⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume ∂volume) ≤
      L⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) *
        ∫⁻ w : SpaceTime d, f w ∂volume := by
  have hpt : ∀ z ∈ K,
      (⨍⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume) ≤
        L⁻¹ * ∫⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume := by
    intro z hz
    rw [laverage_eq, Measure.restrict_apply_univ, ENNReal.div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (hden z hz)) (by positivity)
  calc
    _ ≤ ∫⁻ z in K,
          L⁻¹ * ∫⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume ∂volume := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem hK).mono hpt
    _ ≤ L⁻¹ * (∫⁻ z in K,
          ∫⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume ∂volume) := by
      exact le_of_eq (lintegral_const_mul' L⁻¹ _ (ENNReal.inv_ne_top.mpr hL))
    _ ≤ L⁻¹ * (∫⁻ z : SpaceTime d,
          ∫⁻ w in centeredCylinder s D z.1 z.2 r, f w ∂volume ∂volume) := by
      exact mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self le_rfl)
        (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cylinder_incidence_lintegral_le hd s r hr D hD f hf)
        (by positivity)

/-- The absolute value of a real cylinder mean is bounded by the positive
Lebesgue average of the absolute value. -/
theorem ofReal_abs_cylinderAverage_le_laverage
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d) (r : ℝ)
    (u : SpaceTime d → ℝ)
    (hpos : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x r) ≠ 0)
    (hfin : (volume : Measure (SpaceTime d)) (centeredCylinder s D t x r) ≠ ∞)
    (hu : IntegrableOn u (centeredCylinder s D t x r) volume) :
    ENNReal.ofReal |cylinderAverage s D t x r u| ≤
      ⨍⁻ w in centeredCylinder s D t x r, ENNReal.ofReal |u w| ∂volume := by
  let Q := centeredCylinder s D t x r
  let μ : Measure (SpaceTime d) := volume.restrict Q
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have : NeZero μ := ⟨by
    intro hzero
    have : μ Set.univ = 0 := by rw [hzero]; simp
    exact hpos (by simpa [μ, Q] using this)⟩
  have havg := abs_average_sub_le_average_abs μ u hu 0
  simp only [sub_zero] at havg
  have habs : Integrable (fun w => |u w|) μ := hu.abs
  have hnonneg : 0 ≤ᵐ[μ] (fun w => |u w|) :=
    Filter.Eventually.of_forall (fun w => abs_nonneg (u w))
  have heq := ofReal_average habs hnonneg
  change ENNReal.ofReal |⨍ w, u w ∂μ| ≤ ⨍⁻ w, ENNReal.ofReal |u w| ∂μ
  exact (ENNReal.ofReal_le_ofReal havg).trans_eq (by simpa [laverage_eq] using heq)

/-- The actual real averaging operator inherits the uniform L¹ estimate
from the positive kernel bound; the data need only be measurable and integrable. -/
theorem cylinderAverage_lintegral_abs_le
    (hd : 0 < d) (s r : ℝ) (hr : 0 < r) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (L : ℝ≥0∞) (hL : L ≠ 0)
    (hden : ∀ z ∈ K, L ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hu : Integrable u volume) (hmu : Measurable u) :
    (∫⁻ z in K, ENNReal.ofReal
      |cylinderAverage s D z.1 z.2 r u| ∂volume) ≤
      L⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) *
        ∫⁻ w : SpaceTime d, ENNReal.ofReal |u w| ∂volume := by
  calc
    _ ≤ ∫⁻ z in K,
          (⨍⁻ w in centeredCylinder s D z.1 z.2 r,
            ENNReal.ofReal |u w| ∂volume) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK] with z hz
      have hQpos : (volume : Measure (SpaceTime d))
          (centeredCylinder s D z.1 z.2 r) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hL) (hden z hz))
      exact ofReal_abs_cylinderAverage_le_laverage s D z.1 z.2 r u hQpos
        (centeredCylinder_volume_ne_top hd s z.1 r z.2 hr D) hu.integrableOn
    _ ≤ _ := cylinder_laverage_lintegral_le hd s r hr D hD K hK L hL hden
      (fun w => ENNReal.ofReal |u w|)
      ((continuous_abs.measurable.comp hmu).ennreal_ofReal)

/-- Linearity of genuine cylinder averages on locally integrable inputs. -/
theorem cylinderAverage_sub
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d) (r : ℝ)
    (u v : SpaceTime d → ℝ)
    (hu : IntegrableOn u (centeredCylinder s D t x r) volume)
    (hv : IntegrableOn v (centeredCylinder s D t x r) volume) :
    cylinderAverage s D t x r (fun w => u w - v w) =
      cylinderAverage s D t x r u - cylinderAverage s D t x r v := by
  exact average_sub hu hv

/-- The local L¹ error for arbitrary data is controlled by a continuous
approximant's error and the uniform averaging-operator norm. -/
theorem cylinderAverage_lintegral_error_le
    (hd : 0 < d) (s r : ℝ) (hr : 0 < r) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (L : ℝ≥0∞) (hL : L ≠ 0)
    (hden : ∀ z ∈ K, L ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r))
    (u g : SpaceTime d → ℝ)
    (hu : Integrable u volume) (hg : Integrable g volume)
    (hmu : Measurable u) (hmg : Measurable g) :
    (∫⁻ z in K, ENNReal.ofReal
      |cylinderAverage s D z.1 z.2 r u - u z| ∂volume) ≤
      (L⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1))) *
        (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) +
      (∫⁻ z in K, ENNReal.ofReal
        |cylinderAverage s D z.1 z.2 r g - g z| ∂volume) +
      (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) := by
  let A : SpaceTime d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal |cylinderAverage s D z.1 z.2 r (fun w => u w - g w)|
  let B : SpaceTime d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal |cylinderAverage s D z.1 z.2 r g - g z|
  let C : SpaceTime d → ℝ≥0∞ := fun z => ENNReal.ofReal |u z - g z|
  have hA : Measurable A :=
    ((continuous_abs.measurable.comp
      (measurable_cylinderAverage s r hD (fun w => u w - g w) (hmu.sub hmg))).ennreal_ofReal)
  have hB : Measurable B :=
    ((continuous_abs.measurable.comp
      ((measurable_cylinderAverage s r hD g hmg).sub hmg)).ennreal_ofReal)
  have hC : Measurable C :=
    ((continuous_abs.measurable.comp (hmu.sub hmg)).ennreal_ofReal)
  have hpoint : ∀ z : SpaceTime d,
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ≤
        A z + B z + C z := by
    intro z
    have hsub := cylinderAverage_sub s D z.1 z.2 r u g hu.integrableOn hg.integrableOn
    have htri : |cylinderAverage s D z.1 z.2 r u - u z| ≤
        |cylinderAverage s D z.1 z.2 r u - cylinderAverage s D z.1 z.2 r g| +
          |cylinderAverage s D z.1 z.2 r g - g z| + |u z - g z| := by
      have h₁ := abs_add_le
        (cylinderAverage s D z.1 z.2 r u - cylinderAverage s D z.1 z.2 r g)
        (cylinderAverage s D z.1 z.2 r g - g z)
      have h₂ := abs_add_le
        ((cylinderAverage s D z.1 z.2 r u - cylinderAverage s D z.1 z.2 r g) +
          (cylinderAverage s D z.1 z.2 r g - g z)) (g z - u z)
      calc
        _ = |(cylinderAverage s D z.1 z.2 r u -
              cylinderAverage s D z.1 z.2 r g) +
              (cylinderAverage s D z.1 z.2 r g - g z) + (g z - u z)| := by
          congr 1
          ring
        _ ≤ _ := by
          rw [abs_sub_comm (u z) (g z)]
          linarith
    have htri' := ENNReal.ofReal_le_ofReal htri
    rw [ENNReal.ofReal_add
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at htri'
    simpa only [A, B, C, ← hsub] using htri'
  calc
    _ ≤ ∫⁻ z in K, A z + B z + C z ∂volume := lintegral_mono hpoint
    _ = (∫⁻ z in K, A z ∂volume) +
          (∫⁻ z in K, B z ∂volume) +
          (∫⁻ z in K, C z ∂volume) := by
      have hAB := lintegral_add_left (μ := volume.restrict K) hA B
      have hABC := lintegral_add_left (μ := volume.restrict K) (hA.add hB) C
      simpa only [Pi.add_apply] using hABC.trans (congrArg (· + ∫⁻ z in K, C z ∂volume) hAB)
    _ ≤ (L⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) *
          (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) +
          (∫⁻ z in K, B z ∂volume) +
          (∫⁻ w : SpaceTime d, C w ∂volume) := by
      gcongr
      · exact cylinderAverage_lintegral_abs_le hd s r hr D hD K hK L hL hden
          (fun w => u w - g w) (hu.sub hg) (hmu.sub hmg)
      · exact Measure.restrict_le_self
    _ = _ := rfl

/-- Anisotropic domain-cylinder means converge in local L¹ for measurable
integrable data. The uniform density hypothesis is stated in terms of actual
cylinder volumes, and `K` has finite volume. -/
theorem cylinderAverage_tendsto_L1_global_of_density
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (L : ℝ → ℝ≥0∞)
    (hL : ∀ r : ℝ, 0 < r → r < r₀ → L r ≠ 0)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      L r ≤ (volume : Measure (SpaceTime d))
        (centeredCylinder s D z.1 z.2 r))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞)
    (hcoef : ∀ r : ℝ, 0 < r → r < r₀ →
      (L r)⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤ C)
    (u : SpaceTime d → ℝ) (hu : Integrable u volume) (hmu : Measurable u) :
    Tendsto (fun r : ℝ => ∫⁻ z in K,
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hM : C + (volume : Measure (SpaceTime d)) K + 1 ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hCfin, hKfin⟩, ENNReal.one_ne_top⟩
  obtain ⟨δ, hδ, hδM⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hε.ne'
  have hδreal : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨g, hgs, happrox, hgc, hg⟩ :=
    hu.exists_hasCompactSupport_integral_sub_le hδreal
  have huc : UniformContinuous g :=
    hgc.uniformContinuous_of_tendsto_cocompact hgs.is_zero_at_infty
  have hsmall := cylinderAverage_tendstoUniformly_of_uniformContinuous
    s hs D hD g hg huc (δ : ℝ) hδreal
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrcap : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr₀)
  have happENN :
      (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) ≤ (δ : ℝ≥0∞) := by
    have hreal : (∫ w : SpaceTime d, |u w - g w| ∂volume) ≤ (δ : ℝ) := by
      simpa only [Real.norm_eq_abs] using happrox
    have hI : Integrable (fun w : SpaceTime d => |u w - g w|) volume := by
      simpa only [Pi.sub_apply] using (hu.sub hg).abs
    have heq := ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun w => abs_nonneg (u w - g w))
    calc
      _ = ENNReal.ofReal (∫ w : SpaceTime d, |u w - g w| ∂volume) := heq.symm
      _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hreal
      _ = (δ : ℝ≥0∞) := by simp
  filter_upwards [hsmall, hrpos, hrcap] with r hgr hr hrr
  have hE := cylinderAverage_lintegral_error_le hd s r hr D hD K hK
    (L r) (hL r hr hrr) (hden r hr hrr) u g hu hg hmu hgc.measurable
  have hEg :
      (∫⁻ z in K, ENNReal.ofReal
        |cylinderAverage s D z.1 z.2 r g - g z| ∂volume) ≤
        (δ : ℝ≥0∞) * (volume : Measure (SpaceTime d)) K := by
    calc
      _ ≤ ∫⁻ _z in K, (δ : ℝ≥0∞) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK] with z hz
        have hp : (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hL r hr hrr))
            (hden r hr hrr z hz))
        have hf := centeredCylinder_volume_ne_top hd s z.1 r z.2 hr D
        exact (ENNReal.ofReal_le_ofReal (hgr z hp hf)).trans_eq (by simp)
      _ = _ := by simp [lintegral_const]
  calc
    _ ≤ ((L r)⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) *
          (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) +
          (∫⁻ z in K, ENNReal.ofReal
            |cylinderAverage s D z.1 z.2 r g - g z| ∂volume) +
          (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) := hE
    _ ≤ C * (δ : ℝ≥0∞) +
          (δ : ℝ≥0∞) * (volume : Measure (SpaceTime d)) K + (δ : ℝ≥0∞) := by
      have hmul : ((L r)⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) *
          (∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - g w| ∂volume) ≤
          C * (δ : ℝ≥0∞) :=
        (mul_le_mul_of_nonneg_right (hcoef r hr hrr) (by positivity)).trans
          (mul_le_mul_of_nonneg_left happENN (by positivity))
      exact add_le_add (add_le_add hmul hEg) happENN
    _ = (δ : ℝ≥0∞) *
          (C + (volume : Measure (SpaceTime d)) K + 1) := by ring
    _ ≤ ε := hδM.le

/-- A localized version with explicit past-time and spatial margins. The
uniform lower-volume and ratio hypotheses can be supplied by the domain
density theorems; no continuity of `u` is assumed. -/
theorem cylinderAverage_tendsto_L1_loc_buffered
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (hKtime₁ : ∀ z ∈ K, a ≤ z.1)
    (hKtime₂ : ∀ z ∈ K, z.1 ≤ b)
    (hKspace : ∀ z ∈ K, dist z.2 X ≤ ρ)
    (hKdomain : ∀ z ∈ K, z.2 ∈ D)
    (L : ℝ → ℝ≥0∞)
    (hL : ∀ r : ℝ, 0 < r → r < r₀ → L r ≠ 0)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      L r ≤ (volume : Measure (SpaceTime d))
        (centeredCylinder s D z.1 z.2 r))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞)
    (hcoef : ∀ r : ℝ, 0 < r → r < r₀ →
      (L r)⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤ C)
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo A B ×ˢ (D ∩ ball X R)) volume) :
    Tendsto (fun r : ℝ => ∫⁻ z in K,
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  let U : Set (SpaceTime d) := Ioo A B ×ˢ (D ∩ ball X R)
  have hU : MeasurableSet U := measurableSet_Ioo.prod (hD.inter measurableSet_ball)
  let v : SpaceTime d → ℝ := U.indicator u
  have hv : Integrable v volume := hu.integrable_indicator hU
  have hmv : Measurable v := hmu.indicator hU
  have hcontain : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      centeredCylinder s D z.1 z.2 r ⊆ U := by
    intro r hr hrr z hz w hw
    have hpow := radius_two_mul_s_mono hs hr hrr.le
    have hrt := Real.rpow_pos_of_pos hr₀ (2 * s)
    have htime₁ : A < w.1 := by
      have hzw := hw.1.1
      have hza := hKtime₁ z hz
      linarith
    have htime₂ : w.1 < B := lt_of_lt_of_le hw.1.2 (le_trans (hKtime₂ z hz) htfuture.le)
    have hspace' : dist w.2 X < R := by
      have htri := dist_triangle w.2 z.2 X
      have hbx := hw.2.2
      have hbx' : dist w.2 z.2 < r := by simpa only [mem_ball] using hbx
      have hzx := hKspace z hz
      linarith
    exact ⟨⟨htime₁, htime₂⟩, ⟨hw.2.1, hspace'⟩⟩
  have hKsubset : K ⊆ U := by
    intro z hz
    have hrt := Real.rpow_pos_of_pos hr₀ (2 * s)
    have hrp : A < z.1 := by linarith [hKtime₁ z hz]
    have hRf : dist z.2 X < R := by linarith [hKspace z hz]
    exact ⟨⟨hrp, lt_of_le_of_lt (hKtime₂ z hz) htfuture⟩,
      ⟨hKdomain z hz, hRf⟩⟩
  have hlim := cylinderAverage_tendsto_L1_global_of_density hd s hs D hD K hK hKfin
    r₀ hr₀ L hL hden C hCfin hcoef v hv hmv
  apply hlim.congr'
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrcap : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr₀)
  filter_upwards [hrpos, hrcap] with r hr hrr
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hK] with z hz
  have hQ : centeredCylinder s D z.1 z.2 r ⊆ U := hcontain r hr hrr z hz
  have haverage : cylinderAverage s D z.1 z.2 r v =
      cylinderAverage s D z.1 z.2 r u := by
    apply setAverage_congr_fun (measurableSet_centeredCylinder s hD z.1 z.2 r)
    exact Filter.Eventually.of_forall fun w hw => Set.indicator_of_mem (hQ hw) _
  simp only [v, Set.indicator_of_mem (hKsubset hz)] at haverage ⊢
  rw [haverage]

/-- Two local L¹ limits of the same family represent the same a.e. class.
This is the identification step once cylinder means have been shown to
converge to the original data in local L¹. -/
theorem ae_eq_of_two_L1_limits
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {l : Filter ι} [NeBot l]
    (f g : α → ℝ) (F : ι → α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hlimf : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0))
    (hlimg : Tendsto (fun i => ∫ x, |F i x - g x| ∂μ) l (𝓝 0)) :
    f =ᵐ[μ] g := by
  have hfg : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have hle : ∀ᶠ i in l,
      (∫ x, |f x - g x| ∂μ) ≤
        (∫ x, |F i x - f x| ∂μ) +
          (∫ x, |F i x - g x| ∂μ) := by
    filter_upwards [hF] with i hFi
    have hdiff₁ : Integrable (fun x => |F i x - f x|) μ := (hFi.sub hf).abs
    have hdiff₂ : Integrable (fun x => |F i x - g x|) μ := (hFi.sub hg).abs
    rw [← integral_add hdiff₁ hdiff₂]
    apply integral_mono hfg (hdiff₁.add hdiff₂)
    intro x
    have htri := abs_add_le (f x - F i x) (F i x - g x)
    simpa only [Pi.add_apply, sub_add_sub_cancel, abs_sub_comm (f x) (F i x)] using htri
  have hzero : (∫ x, |f x - g x| ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg fun x => abs_nonneg _)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [add_zero] using hlimf.add hlimg) hle
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x - g x)) hfg).mp hzero]
    with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Uniqueness of two limits in the extended-real presentation of local L¹.
No integrability of the candidate limit is needed in advance. -/
theorem ae_eq_of_two_lintegral_limits
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {l : Filter ι} [NeBot l]
    (f g : α → ℝ) (F : ι → α → ℝ)
    (hf : Measurable f) (hg : AEMeasurable g μ)
    (hF : ∀ i, Measurable (F i))
    (hlimf : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |F i x - f x| ∂μ) l (𝓝 0))
    (hlimg : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |F i x - g x| ∂μ) l (𝓝 0)) :
    f =ᵐ[μ] g := by
  have hfgm : AEMeasurable (fun x => ENNReal.ofReal |f x - g x|) μ :=
    ((continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable.sub hg)).ennreal_ofReal)
  have hfm (i : ι) : Measurable (fun x => ENNReal.ofReal |F i x - f x|) :=
    ((continuous_abs.measurable.comp ((hF i).sub hf)).ennreal_ofReal)
  have hle (i : ι) :
      (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) ≤
        (∫⁻ x, ENNReal.ofReal |F i x - f x| ∂μ) +
          (∫⁻ x, ENNReal.ofReal |F i x - g x| ∂μ) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal |F i x - f x| +
          ENNReal.ofReal |F i x - g x| ∂μ := by
        apply lintegral_mono
        intro x
        have htri : |f x - g x| ≤ |F i x - f x| + |F i x - g x| := by
          have h := abs_add_le (f x - F i x) (F i x - g x)
          simpa only [sub_add_sub_cancel, abs_sub_comm (f x) (F i x)] using h
        exact (ENNReal.ofReal_le_ofReal htri).trans ENNReal.ofReal_add_le
      _ = _ := lintegral_add_left (hfm i) _
  have hzero : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    have hsum : Tendsto (fun i =>
        (∫⁻ x, ENNReal.ofReal |F i x - f x| ∂μ) +
          (∫⁻ x, ENNReal.ofReal |F i x - g x| ∂μ)) l (𝓝 (0 : ℝ≥0∞)) := by
      simpa using hlimf.add hlimg
    have hbound : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂μ) ≤ (0 : ℝ≥0∞) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Filter.Eventually.of_forall hle)
    exact hbound
  filter_upwards [(lintegral_eq_zero_iff' hfgm).mp hzero] with x hx
  have hle0 : |f x - g x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-- An everywhere-defined locally uniform limit of the backward means is
the original a.e. class on the smaller region. Measurability of the limit
follows from the limit itself and is not an extra hypothesis. -/
theorem cylinderAverage_uniformLimit_ae_eq
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (L : ℝ → ℝ≥0∞)
    (hL : ∀ r : ℝ, 0 < r → r < r₀ → L r ≠ 0)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      L r ≤ (volume : Measure (SpaceTime d))
        (centeredCylinder s D z.1 z.2 r))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞)
    (hcoef : ∀ r : ℝ, 0 < r → r < r₀ →
      (L r)⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤ C)
    (u : SpaceTime d → ℝ) (hu : Integrable u volume) (hmu : Measurable u)
    (g : SpaceTime d → ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ K, |cylinderAverage s D z.1 z.2 r u - g z| ≤ ε) :
    u =ᵐ[volume.restrict K] g := by
  have hpt (z : SpaceTime d) (hz : z ∈ K) :
      Tendsto (fun r : ℝ => cylinderAverage s D z.1 z.2 r u)
        (𝓝[>] 0) (𝓝 (g z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [huniform (ε / 2) (half_pos hε)] with r hr
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hr z hz) (half_lt_self hε)
  have hga : AEMeasurable g (volume.restrict K) :=
    aemeasurable_of_tendsto_metrizable_ae (𝓝[>] (0 : ℝ))
      (fun r => (measurable_cylinderAverage s r hD u hmu).aemeasurable)
      ((ae_restrict_mem hK).mono hpt)
  have hlimu := cylinderAverage_tendsto_L1_global_of_density hd s hs D hD K hK hKfin
    r₀ hr₀ L hL hden C hCfin hcoef u hu hmu
  have hlimg : Tendsto (fun r : ℝ => ∫⁻ z in K,
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - g z| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδM⟩ := ENNReal.exists_nnreal_pos_mul_lt hKfin hε.ne'
    have hδreal : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    filter_upwards [huniform (δ : ℝ) hδreal] with r hr
    calc
      _ ≤ ∫⁻ _z in K, (δ : ℝ≥0∞) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK] with z hz
        exact (ENNReal.ofReal_le_ofReal (hr z hz)).trans_eq (by simp)
      _ = (δ : ℝ≥0∞) * (volume : Measure (SpaceTime d)) K := by
        simp [lintegral_const]
      _ ≤ ε := hδM.le
  exact ae_eq_of_two_lintegral_limits (volume.restrict K) u g
    (fun r z => cylinderAverage s D z.1 z.2 r u) hmu hga
    (fun r => measurable_cylinderAverage s r hD u hmu) hlimu hlimg

/-- A fixed positive fraction of the homogeneous cylinder volume gives a
radius-independent averaging norm. -/
theorem cylinder_density_normalization
    (s r : ℝ) (hr : 0 < r)
    (θ : ℝ≥0∞) (hθpos : θ ≠ 0) (hθfin : θ ≠ ∞) :
    (θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
      (volume : Measure (Space d)) (ball 0 1)))⁻¹ *
      (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) = θ⁻¹ := by
  let V : ℝ≥0∞ := ENNReal.ofReal (r ^ (d + 2 * s)) *
    (volume : Measure (Space d)) (ball 0 1)
  have hVpos : V ≠ 0 := by
    apply mul_ne_zero
    · exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr _)
    · exact (measure_ball_pos volume (0 : Space d) (by norm_num)).ne'
  have hVfin : V ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top
  change (θ * V)⁻¹ * V = θ⁻¹
  rw [ENNReal.mul_inv (Or.inl hθpos) (Or.inl hθfin), mul_assoc,
    ENNReal.inv_mul_cancel hVpos hVfin, mul_one]

/-- The chart density bound is a fixed fraction of the volume of the full parabolic cylinder. -/
theorem cylinder_chart_density_factorization
    (s t r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    (volume : Measure ℝ) (backwardInterval s t r) *
      (ENNReal.ofReal ((r / a) ^ d) *
        (volume : Measure (Space d)) (ball 0 1)) =
      ENNReal.ofReal ((1 / a) ^ d) *
        (ENNReal.ofReal (r ^ (d + 2 * s)) *
          (volume : Measure (Space d)) (ball 0 1)) := by
  have ht : (volume : Measure ℝ) (backwardInterval s t r) =
      ENNReal.ofReal (r ^ (2 * s)) := by
    simp [backwardInterval, Real.volume_Ioo]
  have hratio : (r / a) ^ d = (1 / a) ^ d * r ^ d := by
    rw [div_pow, div_pow]
    ring
  rw [ht, hratio, Real.rpow_add hr, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg (div_nonneg zero_le_one ha.le) _),
    ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  simp only [mul_left_comm, mul_comm, mul_assoc]

/-- The proved local chart density supplies one homogeneous coefficient and
one radius cap for all closure centers in a spatial localization ball. -/
theorem IsC1AlphaDomain.local_uniform_homogeneous_cylinder_density
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hne : Ωᶜ.Nonempty) (hd : 0 < d)
    (p : Space d) (T : ℝ) (hT : 0 < T) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ∞ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, x ∈ ball p T →
        ∀ s t r : ℝ, 0 < r → r / 2 ≤ δ →
          θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
            (volume : Measure (Space d)) (ball 0 1)) ≤
              (volume : Measure (SpaceTime d))
                (centeredCylinder s Ω t x r) := by
  obtain ⟨L, δ, hδ, hbound⟩ :=
    IsC1AlphaDomain.local_uniform_closure_cylinder_volume_lower hΩ hα hne hd p T hT
  let a : ℝ := 64 * (2 + (L : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  let θ : ℝ≥0∞ := ENNReal.ofReal ((1 / a) ^ d)
  have hθpos : θ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (div_pos zero_lt_one ha) _)
  refine ⟨θ, hθpos, ENNReal.ofReal_ne_top, δ, hδ, ?_⟩
  intro x hx hxp s t r hr hrδ
  have hfull := hbound x hx hxp s t r hr hrδ
  have hfactor := cylinder_chart_density_factorization (d := d) s t r a hr ha
  exact (by simpa only [θ, a] using hfactor.symm.le.trans hfull)

/-- The buffered local theorem with a fixed homogeneous density constant.
All time and space margins are explicit, and the input is only L¹ on the
larger domain-time box. -/
theorem cylinderAverage_tendsto_L1_loc
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (hKtime₁ : ∀ z ∈ K, a ≤ z.1)
    (hKtime₂ : ∀ z ∈ K, z.1 ≤ b)
    (hKspace : ∀ z ∈ K, dist z.2 X ≤ ρ)
    (hKdomain : ∀ z ∈ K, z.2 ∈ D)
    (θ : ℝ≥0∞) (hθpos : θ ≠ 0) (hθfin : θ ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo A B ×ˢ (D ∩ ball X R)) volume) :
    Tendsto (fun r : ℝ => ∫⁻ z in K,
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
  let V : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (d + 2 * s)) *
    (volume : Measure (Space d)) (ball 0 1)
  have hVpos (r : ℝ) (hr : 0 < r) : V r ≠ 0 := by
    apply mul_ne_zero
    · exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr _)
    · exact (measure_ball_pos volume (0 : Space d) (by norm_num)).ne'
  have hL (r : ℝ) (hr : 0 < r) (_ : r < r₀) : θ * V r ≠ 0 :=
    mul_ne_zero hθpos (hVpos r hr)
  have hcoef (r : ℝ) (hr : 0 < r) (_ : r < r₀) :
      (θ * V r)⁻¹ * V r ≤ θ⁻¹ := by
    exact le_of_eq (cylinder_density_normalization s r hr θ hθpos hθfin)
  exact cylinderAverage_tendsto_L1_loc_buffered hd s hs D hD
    A B a b ρ R r₀ X hr₀ htpast htfuture hspace K hK hKfin
    hKtime₁ hKtime₂ hKspace hKdomain (fun r => θ * V r) hL hden
    θ⁻¹ (ENNReal.inv_ne_top.mpr hθpos) hcoef u hmu hu

/-- A uniform limit on a finite-measure region is the same a.e. class as an
L¹ limit there. The limit's measurability is inferred from the averages. -/
theorem ae_eq_of_lintegral_and_uniform_on
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    (K : Set α) (hK : MeasurableSet K) (hKfin : μ K ≠ ∞)
    (f g : α → ℝ) (F : ι → α → ℝ)
    (hf : Measurable f) (hF : ∀ i, Measurable (F i))
    (hlimf : Tendsto (fun i => ∫⁻ x in K,
      ENNReal.ofReal |F i x - f x| ∂μ) l (𝓝 0))
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∀ x ∈ K, |F i x - g x| ≤ ε) :
    f =ᵐ[μ.restrict K] g := by
  have hpt (x : α) (hx : x ∈ K) : Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [huniform (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hi x hx) (half_lt_self hε)
  have hga : AEMeasurable g (μ.restrict K) :=
    aemeasurable_of_tendsto_metrizable_ae l
      (fun i => (hF i).aemeasurable) ((ae_restrict_mem hK).mono hpt)
  have hlimg : Tendsto (fun i => ∫⁻ x in K,
      ENNReal.ofReal |F i x - g x| ∂μ) l (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδM⟩ := ENNReal.exists_nnreal_pos_mul_lt hKfin hε.ne'
    have hδreal : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    filter_upwards [huniform (δ : ℝ) hδreal] with i hi
    calc
      _ ≤ ∫⁻ _x in K, (δ : ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK] with x hx
        exact (ENNReal.ofReal_le_ofReal (hi x hx)).trans_eq (by simp)
      _ = (δ : ℝ≥0∞) * μ K := by simp [lintegral_const]
      _ ≤ ε := hδM.le
  exact ae_eq_of_two_lintegral_limits (μ.restrict K) f g F hf hga hF hlimf hlimg

/-- On a buffered domain-time region, any everywhere-defined locally uniform
limit of backward cylinder means agrees almost everywhere with the original
locally integrable function. -/
theorem cylinderAverage_uniformLimit_ae_eq_buffered
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (hKtime₁ : ∀ z ∈ K, a ≤ z.1)
    (hKtime₂ : ∀ z ∈ K, z.1 ≤ b)
    (hKspace : ∀ z ∈ K, dist z.2 X ≤ ρ)
    (hKdomain : ∀ z ∈ K, z.2 ∈ D)
    (θ : ℝ≥0∞) (hθpos : θ ≠ 0) (hθfin : θ ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo A B ×ˢ (D ∩ ball X R)) volume)
    (g : SpaceTime d → ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ K, |cylinderAverage s D z.1 z.2 r u - g z| ≤ ε) :
    u =ᵐ[volume.restrict K] g := by
  have hlim := cylinderAverage_tendsto_L1_loc hd s hs D hD
    A B a b ρ R r₀ X hr₀ htpast htfuture hspace K hK hKfin
    hKtime₁ hKtime₂ hKspace hKdomain θ hθpos hθfin hden u hmu hu
  exact ae_eq_of_lintegral_and_uniform_on volume K hK hKfin u g
    (fun r z => cylinderAverage s D z.1 z.2 r u) hmu
    (fun r => measurable_cylinderAverage s r hD u hmu) hlim huniform

end MathLeanDirichletHeatKernelBounds.Internal
