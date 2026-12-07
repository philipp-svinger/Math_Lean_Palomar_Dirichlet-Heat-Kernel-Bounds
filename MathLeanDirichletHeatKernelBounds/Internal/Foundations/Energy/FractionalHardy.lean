/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.IntersectionDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevLevelSets
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Geometric input for the zero-exterior fractional Hardy estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory

variable {d : ℕ}

/-- Exterior density at a nearest boundary point gives exterior mass at the
distance scale around each interior point. -/
theorem exterior_mass_at_boundaryDistance
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    {x : Space d} (hx : x ∈ D) :
    (volume : Measure (Space d)) (ball 0 (c * boundaryDistance D x)) ≤
      (volume : Measure (Space d))
        (Dᶜ ∩ ball x (2 * boundaryDistance D x)) := by
  obtain ⟨z, hz, heq⟩ := exists_nearest_frontier hx hne
  have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
  have hmass := hden.2 z hz (boundaryDistance D x) hδ
  apply hmass.trans
  apply measure_mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  have hzy : dist z y < boundaryDistance D x := by
    simpa only [mem_ball, dist_comm] using hy.2
  have hxy : dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
  rw [← heq] at hxy
  apply mem_ball.mpr
  rw [dist_comm y x]
  linarith

/-- Local exterior density gives the same mass bound at points whose boundary
distance lies within the stated density radius. -/
theorem exterior_mass_at_boundaryDistance_local
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    {x : Space d} (hx : x ∈ D) (hsmall : boundaryDistance D x ≤ r₀) :
    (volume : Measure (Space d)) (ball 0 (c * boundaryDistance D x)) ≤
      (volume : Measure (Space d))
        (Dᶜ ∩ ball x (2 * boundaryDistance D x)) := by
  obtain ⟨z, hz, heq⟩ := exists_nearest_frontier hx hne
  have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
  have hmass := hden.2.2 z hz (boundaryDistance D x) hδ hsmall
  apply hmass.trans
  apply measure_mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  have hzy : dist z y < boundaryDistance D x := by
    simpa only [mem_ball, dist_comm] using hy.2
  have hxy : dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
  rw [← heq] at hxy
  apply mem_ball.mpr
  rw [dist_comm y x]
  linarith

/-- The exterior kernel seen from an interior point has the lower bound
provided by exterior density at its distance scale. -/
theorem exterior_kernel_at_boundaryDistance
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    {x : Space d} (hx : x ∈ D) :
    (volume : Measure (Space d)) (ball 0 (c * boundaryDistance D x)) *
      ENNReal.ofReal ((2 * boundaryDistance D x) ^ (-(d : ℝ) - 2 * s)) ≤
        ∫⁻ y : Space d in Dᶜ,
          ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
  have hmass := exterior_mass_at_boundaryDistance hopen hne hden hx
  have hkernel := kernel_lintegral_ge_ball_mass hd hs hopen.measurableSet x
    (by positivity : 0 < 2 * boundaryDistance D x)
  calc
    _ ≤ (volume : Measure (Space d))
        (ball x (2 * boundaryDistance D x) \ D) *
          ENNReal.ofReal ((2 * boundaryDistance D x) ^ (-(d : ℝ) - 2 * s)) := by
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Set.sdiff_eq, Set.inter_comm] using hmass) bot_le
    _ ≤ _ := hkernel

/-- The exterior-mass kernel coefficient has exactly the fractional
distance scaling, with no radius-dependent constant. -/
theorem exterior_mass_kernel_scale (hd : 0 < d) {s c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    (volume : Measure (Space d)) (ball 0 (c * δ)) *
      ENNReal.ofReal ((2 * δ) ^ (-(d : ℝ) - 2 * s)) =
    ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
      δ ^ (-2 * s)) *
      (volume : Measure (Space d)) (ball 0 1) := by
  have hreal : (c * δ) ^ d * (2 * δ) ^ (-(d : ℝ) - 2 * s) =
      (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) * δ ^ (-2 * s) := by
    rw [mul_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
    calc
      _ = (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (δ ^ d * δ ^ (-(d : ℝ) - 2 * s)) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast δ d, ← Real.rpow_add hδ]
        congr 1
        ring_nf
  rw [ball_volume_eq_radius_pow hd 0 (mul_pos hc hδ)]
  calc
    _ = (ENNReal.ofReal ((c * δ) ^ d) *
        ENNReal.ofReal ((2 * δ) ^ (-(d : ℝ) - 2 * s))) *
        (volume : Measure (Space d)) (ball 0 1) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (mul_pos hc hδ).le _), hreal]

/-- A scale-free kernel lower bound expressed with the exact Hardy weight. -/
theorem exterior_kernel_hardy_weight_lower
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    {x : Space d} (hx : x ∈ D) :
    ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
      (boundaryDistance D x) ^ (-2 * s)) *
      (volume : Measure (Space d)) (ball 0 1) ≤
        ∫⁻ y : Space d in Dᶜ,
          ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  rw [← exterior_mass_kernel_scale hd hden.1 (boundaryDistance_pos hopen hne hx)]
  exact exterior_kernel_at_boundaryDistance hd hs hopen hne hden hx

/-- Local exterior density controls the fractional kernel when the boundary
distance is no larger than its available radius. -/
theorem exterior_kernel_hardy_weight_lower_local
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    {x : Space d} (hx : x ∈ D)
    (hsmall : boundaryDistance D x ≤ r₀) :
    ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
      (boundaryDistance D x) ^ (-2 * s)) *
      (volume : Measure (Space d)) (ball 0 1) ≤
        ∫⁻ y : Space d in Dᶜ,
          ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
  rw [← exterior_mass_kernel_scale hd hden.1 hδ]
  have hmass := exterior_mass_at_boundaryDistance_local hopen hne hden hx hsmall
  have hkernel := kernel_lintegral_ge_ball_mass hd hs hopen.measurableSet x
    (by positivity : 0 < 2 * boundaryDistance D x)
  exact (mul_le_mul_of_nonneg_right
    (by simpa only [Set.sdiff_eq, Set.inter_comm] using hmass) bot_le).trans hkernel

/-- Tonelli converts the pointwise exterior-kernel estimate into a weighted
spatial estimate for concrete finite-energy data with zero exterior values. -/
theorem hardy_zeroExterior_of_density_lintegral
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    (∫⁻ x : Space d in D,
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) ≤
      fractionalEnergy s Set.univ Set.univ v := by
  let μD : Measure (Space d) := volume.restrict D
  let μO : Measure (Space d) := volume.restrict Dᶜ
  have hpoint (x : Space d) (hx : x ∈ D) :
      ENNReal.ofReal ((v x) ^ 2) *
          (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
            (boundaryDistance D x) ^ (-2 * s)) *
            (volume : Measure (Space d)) (ball 0 1)) ≤
        ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
    have hk := exterior_kernel_hardy_weight_lower hd hs hopen hne hden hx
    have hker := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ ENNReal.ofReal ((v x) ^ 2) from bot_le)
    have hident :
        ENNReal.ofReal ((v x) ^ 2) *
          (∫⁻ y : Space d in Dᶜ,
            ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s))) =
          ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hzero] with y hy
      rw [fractionalEnergyIntegrand, hy]
      simp only [Pi.zero_apply, sub_zero]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have hexp : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
      rw [hexp, Real.rpow_neg (norm_nonneg (y - x)), norm_sub_rev y x]
      simp only [div_eq_mul_inv]
    exact hker.trans_eq hident
  have hmeas : AEMeasurable (fractionalEnergyIntegrand s v)
      (((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict Dᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact (aemeasurable_fractionalEnergyIntegrand s
      hv.1.aestronglyMeasurable.aemeasurable).mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫⁻ x : Space d in D,
        ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
      exact hpoint x hx
    _ = ∫⁻ z : Space d × Space d in D ×ˢ Dᶜ,
          fractionalEnergyIntegrand s v z := by
      rw [space_pair_restrict_eq_prod]
      exact (MeasureTheory.lintegral_prod _ hmeas).symm
    _ ≤ fractionalEnergy s Set.univ Set.univ v := by
      have hset : energyInteraction (Set.univ : Set (Space d)) Set.univ = Set.univ := by
        ext z
        simp [energyInteraction]
      change (∫⁻ z : Space d × Space d in D ×ˢ Dᶜ,
          fractionalEnergyIntegrand s v z) ≤
        (∫⁻ z : Space d × Space d in energyInteraction Set.univ Set.univ,
          fractionalEnergyIntegrand s v z)
      rw [hset]
      exact lintegral_mono_set (Set.subset_univ _)

/-- Integrate a Hardy kernel lower bound on any measurable collection of
interior points; this is used when exterior density has only a local radius. -/
theorem hardy_zeroExterior_on_set_lintegral
    {s : ℝ} {D A : Set (Space d)} (hA : MeasurableSet A) (_hAD : A ⊆ D)
    {c : ℝ} (hk : ∀ x ∈ A,
      ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
        (boundaryDistance D x) ^ (-2 * s)) *
        (volume : Measure (Space d)) (ball 0 1) ≤
          ∫⁻ y : Space d in Dᶜ,
            ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)))
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    (∫⁻ x : Space d in A,
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) ≤
      fractionalEnergy s Set.univ Set.univ v := by
  have hpoint (x : Space d) (hx : x ∈ A) :
      ENNReal.ofReal ((v x) ^ 2) *
          (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
            (boundaryDistance D x) ^ (-2 * s)) *
            (volume : Measure (Space d)) (ball 0 1)) ≤
        ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
    have hker := mul_le_mul_of_nonneg_left (hk x hx)
      (show 0 ≤ ENNReal.ofReal ((v x) ^ 2) from bot_le)
    have hident :
        ENNReal.ofReal ((v x) ^ 2) *
          (∫⁻ y : Space d in Dᶜ,
            ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s))) =
          ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hzero] with y hy
      rw [fractionalEnergyIntegrand, hy]
      simp only [Pi.zero_apply, sub_zero]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have hexp : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
      rw [hexp, Real.rpow_neg (norm_nonneg (y - x)), norm_sub_rev y x]
      simp only [div_eq_mul_inv]
    exact hker.trans_eq hident
  have hmeas : AEMeasurable (fractionalEnergyIntegrand s v)
      (((volume : Measure (Space d)).restrict A).prod
        ((volume : Measure (Space d)).restrict Dᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact (aemeasurable_fractionalEnergyIntegrand s
      hv.1.aestronglyMeasurable.aemeasurable).mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫⁻ x : Space d in A,
        ∫⁻ y : Space d in Dᶜ, fractionalEnergyIntegrand s v (x, y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact hpoint x hx
    _ = ∫⁻ z : Space d × Space d in A ×ˢ Dᶜ,
          fractionalEnergyIntegrand s v z := by
      rw [space_pair_restrict_eq_prod]
      exact (MeasureTheory.lintegral_prod _ hmeas).symm
    _ ≤ fractionalEnergy s Set.univ Set.univ v := by
      change (∫⁻ z : Space d × Space d in A ×ˢ Dᶜ,
          fractionalEnergyIntegrand s v z) ≤
        (∫⁻ z : Space d × Space d in energyInteraction Set.univ Set.univ,
          fractionalEnergyIntegrand s v z)
      exact lintegral_mono_set (by intro z _; simp [energyInteraction])

/-- On the part of the domain within the density radius, the local-density
Hardy interaction has the same scale-free coefficient. -/
theorem hardy_zeroExterior_local_near_lintegral
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    (∫⁻ x : Space d in D ∩ {x | boundaryDistance D x ≤ r₀},
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) ≤
      fractionalEnergy s Set.univ Set.univ v := by
  have hA : MeasurableSet (D ∩ {x | boundaryDistance D x ≤ r₀}) := by
    apply hopen.measurableSet.inter
    exact (continuous_infDist_pt Dᶜ).measurable measurableSet_Iic
  exact hardy_zeroExterior_on_set_lintegral hA inter_subset_left
    (fun x hx => exterior_kernel_hardy_weight_lower_local hd hs hopen hne hden hx.1 hx.2)
    v hv hzero

/-- The weighted spatial estimate applies to the actual closed zero-exterior
Sobolev space, using its canonical `L²` representative. -/
theorem hardy_zeroExterior_of_density_lintegral_hsZero
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    (u : HsZero d s D) :
    (∫⁻ x : Space d in D,
      ENNReal.ofReal (((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) ≤
      fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ) :=
  hardy_zeroExterior_of_density_lintegral hd hs hopen hne hden _
    (Hs.memHs_rep s (u : Hs d s)) (HsZero.exterior_ae_zero s D u)

/-- Real-integral Hardy estimate with an explicit constant depending only on
dimension, order and the exterior density parameter. -/
theorem hardy_zeroExterior_of_density_concrete
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    IntegrableOn (fun x : Space d =>
        (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) D volume ∧
      (∫ x : Space d in D, (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ v).toReal /
          (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
            (volume : Measure (Space d)).real (ball 0 1)) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hden.1 _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) hV
  have hVe : (volume : Measure (Space d)) (ball 0 1) = ENNReal.ofReal V := by
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let w : Space d → ℝ := fun x => (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)
  have hwpoint (x : Space d) (hx : x ∈ D) :
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1)) =
        ENNReal.ofReal K * ENNReal.ofReal (w x) := by
    have hδ := boundaryDistance_pos hopen hne hx
    have hreal : (v x) ^ 2 *
        (((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) * V) = K * w x := by
      dsimp [K, w]
      rw [show -2 * s = -(2 * s) by ring,
        Real.rpow_neg hδ.le]
      simp only [div_eq_mul_inv]
      ring
    rw [hVe]
    rw [← ENNReal.ofReal_mul (show
        0 ≤ (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s) from
          mul_nonneg
            (mul_nonneg (pow_nonneg hden.1.le _)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
            (Real.rpow_nonneg hδ.le _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← ENNReal.ofReal_mul hK.le]
    exact congrArg ENNReal.ofReal hreal
  have hlin := hardy_zeroExterior_of_density_lintegral hd hs hopen hne hden v hv hzero
  have hineq : ENNReal.ofReal K *
      (∫⁻ x : Space d in D, ENNReal.ofReal (w x)) ≤
      fractionalEnergy s Set.univ Set.univ v := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
      exact (hwpoint x hx).symm)).le.trans hlin
  have hwfin : (∫⁻ x : Space d in D, ENNReal.ofReal (w x)) ≠ ⊤ := by
    intro htop
    have hKne : ENNReal.ofReal K ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hK).ne'
    have hmulfin := lt_of_le_of_lt hineq hv.2
    simp [htop, hKne] at hmulfin
  have hrealBound := ENNReal.toReal_mono hv.2.ne hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at hrealBound
  have hwmeas : AEStronglyMeasurable w ((volume : Measure (Space d)).restrict D) := by
    have hdist : Measurable (boundaryDistance D : Space d → ℝ) := by
      exact (continuous_infDist_pt Dᶜ).measurable
    exact (((hv.1.aemeasurable.pow_const 2).div
      (hdist.aemeasurable.pow_const (2 * s))).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hwnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict D] w := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (boundaryDistance_pos hopen hne hx).le _)
  have hwint : IntegrableOn w D volume :=
    (lintegral_ofReal_ne_top_iff_integrable hwmeas hwnonneg).1 hwfin
  have hint := integral_eq_lintegral_of_nonneg_ae hwnonneg hwmeas
  have hbound : (∫ x : Space d in D, w x) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal / K := by
    apply (le_div_iff₀ hK).2
    rw [hint]
    simpa only [mul_comm] using hrealBound
  simpa only [w, K, V] using (show IntegrableOn w D volume ∧
    (∫ x : Space d in D, w x) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal / K from ⟨hwint, hbound⟩)

/-- Convert a weighted ENNReal Hardy estimate on a measurable interior set
into a finite real integral with the same constant. -/
theorem hardy_on_set_real_of_lintegral
    (hd : 0 < d) {s c : ℝ} (hc : 0 < c)
    {D A : Set (Space d)} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hA : MeasurableSet A) (hAD : A ⊆ D)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hlin : (∫⁻ x : Space d in A,
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1))) ≤
      fractionalEnergy s Set.univ Set.univ v) :
    IntegrableOn (fun x : Space d =>
        (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) A volume ∧
      (∫ x : Space d in A, (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ v).toReal /
          (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
            (volume : Measure (Space d)).real (ball 0 1)) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hc _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) hV
  have hVe : (volume : Measure (Space d)) (ball 0 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let w : Space d → ℝ := fun x => (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)
  have hwpoint (x : Space d) (hx : x ∈ A) :
      ENNReal.ofReal ((v x) ^ 2) *
        (ENNReal.ofReal ((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) *
          (volume : Measure (Space d)) (ball 0 1)) =
        ENNReal.ofReal K * ENNReal.ofReal (w x) := by
    have hδ := boundaryDistance_pos hopen hne (hAD hx)
    have hreal : (v x) ^ 2 *
        (((c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s)) * V) = K * w x := by
      dsimp [K, w]
      rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hδ.le]
      simp only [div_eq_mul_inv]
      ring
    rw [hVe]
    rw [← ENNReal.ofReal_mul (show
        0 ≤ (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)) *
          (boundaryDistance D x) ^ (-2 * s) from
          mul_nonneg
            (mul_nonneg (pow_nonneg hc.le _)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
            (Real.rpow_nonneg hδ.le _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← ENNReal.ofReal_mul hK.le]
    exact congrArg ENNReal.ofReal hreal
  have hineq : ENNReal.ofReal K *
      (∫⁻ x : Space d in A, ENNReal.ofReal (w x)) ≤
      fractionalEnergy s Set.univ Set.univ v := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem hA] with x hx
      exact (hwpoint x hx).symm)).le.trans hlin
  have hwfin : (∫⁻ x : Space d in A, ENNReal.ofReal (w x)) ≠ ⊤ := by
    intro htop
    have hKne : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
    have hmulfin := lt_of_le_of_lt hineq hv.2
    simp [htop, hKne] at hmulfin
  have hrealBound := ENNReal.toReal_mono hv.2.ne hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at hrealBound
  have hwmeas : AEStronglyMeasurable w ((volume : Measure (Space d)).restrict A) := by
    have hdist : Measurable (boundaryDistance D : Space d → ℝ) :=
      (continuous_infDist_pt Dᶜ).measurable
    exact (((hv.1.aemeasurable.pow_const 2).div
      (hdist.aemeasurable.pow_const (2 * s))).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hwnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict A] w := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_pos hopen hne (hAD hx)).le _)
  have hwint : IntegrableOn w A volume :=
    (lintegral_ofReal_ne_top_iff_integrable hwmeas hwnonneg).1 hwfin
  have hint := integral_eq_lintegral_of_nonneg_ae hwnonneg hwmeas
  have hbound : (∫ x : Space d in A, w x) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal / K := by
    apply (le_div_iff₀ hK).2
    rw [hint]
    simpa only [mul_comm] using hrealBound
  simpa only [w, K, V] using (show IntegrableOn w A volume ∧
    (∫ x : Space d in A, w x) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal / K from ⟨hwint, hbound⟩)

/-- Finite real Hardy control on the boundary-distance part covered by local
exterior density. -/
theorem hardy_zeroExterior_local_near_real
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    IntegrableOn (fun x : Space d =>
        (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s))
      (D ∩ {x | boundaryDistance D x ≤ r₀}) volume ∧
      (∫ x : Space d in D ∩ {x | boundaryDistance D x ≤ r₀},
        (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ v).toReal /
          (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
            (volume : Measure (Space d)).real (ball 0 1)) := by
  have hA : MeasurableSet (D ∩ {x | boundaryDistance D x ≤ r₀}) := by
    apply hopen.measurableSet.inter
    exact (continuous_infDist_pt Dᶜ).measurable measurableSet_Iic
  exact hardy_on_set_real_of_lintegral hd hden.1 hopen hne hA inter_subset_left
    v hv (hardy_zeroExterior_local_near_lintegral hd hs hopen hne hden v hv hzero)

/-- The local-density Hardy estimate retains the unavoidable low-frequency
error from points farther than the available density radius. -/
theorem hardy_zeroExterior_of_local_density_concrete
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    ∫ x : Space d in D, (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) +
      r₀ ^ (-2 * s) * ∫ x : Space d in D, (v x) ^ 2 := by
  let A : Set (Space d) := D ∩ {x | boundaryDistance D x ≤ r₀}
  let F : Set (Space d) := D ∩ {x | r₀ < boundaryDistance D x}
  let w : Space d → ℝ := fun x => (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)
  let g : Space d → ℝ := fun x => r₀ ^ (-2 * s) * (v x) ^ 2
  have hA := hardy_zeroExterior_local_near_real hd hs hopen hne hden v hv hzero
  have hFmeas : MeasurableSet F := by
    apply hopen.measurableSet.inter
    exact (continuous_infDist_pt Dᶜ).measurable measurableSet_Ioi
  have hFsub : F ⊆ D := inter_subset_left
  have hr₀ : 0 < r₀ := hden.2.1
  have hcomp (x : Space d) (hx : x ∈ F) : w x ≤ g x := by
    have hδ : r₀ < boundaryDistance D x := hx.2
    have hpow : r₀ ^ (2 * s) ≤ (boundaryDistance D x) ^ (2 * s) :=
      Real.rpow_le_rpow hr₀.le hδ.le (by positivity)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (v x))
      (Real.rpow_pos_of_pos hr₀ _) hpow
    dsimp [w, g]
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hr₀.le]
    simpa only [div_eq_mul_inv, mul_comm] using hdiv
  have hFnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict F] w := by
    filter_upwards [ae_restrict_mem hFmeas] with x hx
    exact div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_pos hopen hne hx.1).le _)
  have hFle : w ≤ᵐ[(volume : Measure (Space d)).restrict F] g := by
    filter_upwards [ae_restrict_mem hFmeas] with x hx
    exact hcomp x hx
  have hgint : IntegrableOn g F volume := by
    exact ((hv.1.integrable_sq).const_mul (r₀ ^ (-2 * s))).integrableOn
  have hwmeas : AEStronglyMeasurable w ((volume : Measure (Space d)).restrict F) := by
    have hdist : Measurable (boundaryDistance D : Space d → ℝ) :=
      (continuous_infDist_pt Dᶜ).measurable
    exact (((hv.1.aemeasurable.pow_const 2).div
      (hdist.aemeasurable.pow_const (2 * s))).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hwFint : IntegrableOn w F volume := by
    apply Integrable.mono' hgint hwmeas
    filter_upwards [ae_restrict_mem hFmeas] with x hx
    have hw0 : 0 ≤ w x := div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_pos hopen hne hx.1).le _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hw0] using hcomp x hx
  have hFbound : (∫ x : Space d in F, w x) ≤
      r₀ ^ (-2 * s) * ∫ x : Space d in D, (v x) ^ 2 := by
    have hmono := integral_mono_of_nonneg hFnonneg hgint hFle
    have hsq : (∫ x : Space d in F, (v x) ^ 2) ≤
        ∫ x : Space d in D, (v x) ^ 2 :=
      setIntegral_mono_set (hv.1.integrable_sq.integrableOn)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun x hx => hFsub hx)
    change (∫ x : Space d in F, w x) ≤
      ∫ x : Space d in F, r₀ ^ (-2 * s) * (v x) ^ 2 at hmono
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hr₀.le _))
  have hDis : Disjoint A F := by
    apply Set.disjoint_left.mpr
    intro x hxA hxF
    have hle : boundaryDistance D x ≤ r₀ := hxA.2
    have hgt : r₀ < boundaryDistance D x := hxF.2
    exact (not_le_of_gt hgt) hle
  have hUnion : D = A ∪ F := by
    ext x
    constructor
    · intro hx
      by_cases hδ : boundaryDistance D x ≤ r₀
      · exact Or.inl ⟨hx, hδ⟩
      · exact Or.inr ⟨hx, lt_of_not_ge hδ⟩
    · rintro (hx | hx) <;> exact hx.1
  have hsplit : (∫ x : Space d in D, w x) =
      (∫ x : Space d in A, w x) + (∫ x : Space d in F, w x) := by
    rw [hUnion]
    exact setIntegral_union hDis hFmeas hA.1 hwFint
  have hmain : (∫ x : Space d in D, w x) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) +
      r₀ ^ (-2 * s) * ∫ x : Space d in D, (v x) ^ 2 := by
    rw [hsplit]
    exact add_le_add hA.2 hFbound
  simpa only [w, A] using hmain

/-- All-scale exterior density controls the fractional Hardy weight of every
zero-exterior Sobolev function. -/
theorem hardy_zeroExterior_of_density
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensityAllScales D c)
    (u : HsZero d s D) :
    ∫ x : Space d in D,
        ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 /
          (boundaryDistance D x) ^ (2 * s) ≤
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) :=
  (hardy_zeroExterior_of_density_concrete hd hs hopen hne hden _
    (Hs.memHs_rep s (u : Hs d s)) (HsZero.exterior_ae_zero s D u)).2

/-- Local-density Hardy for the zero-exterior Sobolev space, with the explicit
radius-scale L² error. -/
theorem hardy_zeroExterior_of_local_density
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    (u : HsZero d s D) :
    ∫ x : Space d in D,
        ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 /
          (boundaryDistance D x) ^ (2 * s) ≤
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) +
      r₀ ^ (-2 * s) *
        ∫ x : Space d in D,
          ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 :=
  hardy_zeroExterior_of_local_density_concrete hd hs hopen hne hden _
    (Hs.memHs_rep s (u : Hs d s)) (HsZero.exterior_ae_zero s D u)

/-- The domain square integral is exactly the squared L² norm of the
zero-exterior graph element's domain restriction. -/
theorem HsZero.integral_sq_eq_norm_toL2Domain
    (s : ℝ) (D : Set (Space d)) (u : HsZero d s D) :
    (∫ x : Space d in D,
      ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2) =
      ‖HsZero.toL2Domain s D u‖ ^ 2 := by
  let f := HsZero.toL2Domain s D u
  have hrep : (f : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict D]
      (Hs.toL2 s (u : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (u : Hs d s))
  have heq : (∫ x : Space d in D,
      ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2) =
      ∫ x : Space d, (f x) ^ 2 ∂((volume : Measure (Space d)).restrict D) := by
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    exact (congrArg (fun a : ℝ => a ^ 2) hx).symm
  rw [heq]
  change (∫ x : Space d, (f x) ^ 2 ∂((volume : Measure (Space d)).restrict D)) =
    ‖f‖ ^ 2
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Local exterior density gives the Hardy estimate with a literal domain
L² norm error at the density radius. -/
theorem hardy_zeroExterior_of_local_density_l2_error
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D : Set (Space d)} {c r₀ : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hden : ExteriorMeasureDensity D c r₀)
    (u : HsZero d s D) :
    ∫ x : Space d in D,
        ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 /
          (boundaryDistance D x) ^ (2 * s) ≤
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) +
      r₀ ^ (-2 * s) * ‖HsZero.toL2Domain s D u‖ ^ 2 := by
  simpa only [HsZero.integral_sq_eq_norm_toL2Domain s D u] using
    hardy_zeroExterior_of_local_density hd hs hopen hne hden u

/-- Concrete ambient-distance form, retaining integrability of the weighted
square for time integration. -/
theorem hardy_zeroExterior_ambient_distance_concrete
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D Ω : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hΩne : Ωᶜ.Nonempty) (hDΩ : D ⊆ Ω)
    (hden : ExteriorMeasureDensityAllScales D c)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    IntegrableOn (fun x : Space d =>
        (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) D volume ∧
      (∫ x : Space d in D, (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ v).toReal /
          (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
            (volume : Measure (Space d)).real (ball 0 1)) := by
  have hh := hardy_zeroExterior_of_density_concrete hd hs hopen hne hden v hv hzero
  have hcomp : ∀ x ∈ D,
      (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s) ≤
      (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s) := by
    intro x hx
    have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
    have hδΩ := boundaryDistance_mono hDΩ hΩne x
    have hpow : (boundaryDistance D x) ^ (2 * s) ≤
        (boundaryDistance Ω x) ^ (2 * s) :=
      Real.rpow_le_rpow hδ.le hδΩ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hδ _) hpow
  have hleftnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict D]
      (fun x => (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hδ : 0 < boundaryDistance Ω x :=
      lt_of_lt_of_le (boundaryDistance_pos hopen hne hx)
        (boundaryDistance_mono hDΩ hΩne x)
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hδ.le _)
  have hle : (fun x => (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s))
      ≤ᵐ[(volume : Measure (Space d)).restrict D]
      (fun x => (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    exact hcomp x hx
  have hmeas : AEStronglyMeasurable
      (fun x : Space d => (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s))
      ((volume : Measure (Space d)).restrict D) := by
    have hdist : Measurable (boundaryDistance Ω : Space d → ℝ) :=
      (continuous_infDist_pt Ωᶜ).measurable
    exact (((hv.1.aemeasurable.pow_const 2).div
      (hdist.aemeasurable.pow_const (2 * s))).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hint : IntegrableOn (fun x : Space d =>
      (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) D volume := by
    apply Integrable.mono' hh.1 hmeas
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hn : 0 ≤ (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s) :=
      div_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (lt_of_lt_of_le (boundaryDistance_pos hopen hne hx)
          (boundaryDistance_mono hDΩ hΩne x)).le _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hcomp x hx
  exact ⟨hint, (integral_mono_of_nonneg hleftnonneg hh.1 hle).trans hh.2⟩

/-- A larger ambient domain has a larger boundary distance, so its Hardy
weight is controlled by that of the zero-exterior subdomain. -/
theorem hardy_zeroExterior_ambient_distance
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D Ω : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hΩne : Ωᶜ.Nonempty) (hDΩ : D ⊆ Ω)
    (hden : ExteriorMeasureDensityAllScales D c)
    (u : HsZero d s D) :
    ∫ x : Space d in D,
        ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 /
          (boundaryDistance Ω x) ^ (2 * s) ≤
      (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal /
        (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
          (volume : Measure (Space d)).real (ball 0 1)) := by
  let v : Space d → ℝ := Hs.toL2 s (u : Hs d s)
  have hh := hardy_zeroExterior_of_density_concrete hd hs hopen hne hden v
    (Hs.memHs_rep s (u : Hs d s)) (HsZero.exterior_ae_zero s D u)
  have hcomp : ∀ x ∈ D,
      (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s) ≤
      (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s) := by
    intro x hx
    have hδ : 0 < boundaryDistance D x := boundaryDistance_pos hopen hne hx
    have hδΩ : boundaryDistance D x ≤ boundaryDistance Ω x :=
      boundaryDistance_mono hDΩ hΩne x
    have hpow : (boundaryDistance D x) ^ (2 * s) ≤
        (boundaryDistance Ω x) ^ (2 * s) :=
      Real.rpow_le_rpow hδ.le hδΩ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hδ _) hpow
  have hleftnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict D]
      (fun x => (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hδ : 0 < boundaryDistance Ω x :=
      lt_of_lt_of_le (boundaryDistance_pos hopen hne hx)
        (boundaryDistance_mono hDΩ hΩne x)
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hδ.le _)
  have hle : (fun x => (v x) ^ 2 / (boundaryDistance Ω x) ^ (2 * s))
      ≤ᵐ[(volume : Measure (Space d)).restrict D]
      (fun x => (v x) ^ 2 / (boundaryDistance D x) ^ (2 * s)) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    exact hcomp x hx
  exact (integral_mono_of_nonneg hleftnonneg hh.1 hle).trans hh.2

/-- The physical boundary distance is controlled on the actual ball
intersection, including its corners and disconnected components. -/
theorem hardy_zeroExterior_ball_intersection
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hd : 0 < d) (hΩne : Ωᶜ.Nonempty)
    {s : ℝ} (hs : 0 < s) (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧
      ∀ u : HsZero d s (Ω ∩ ball x₀ R),
      (∫ x : Space d in Ω ∩ ball x₀ R,
        ((Hs.toL2 s (u : Hs d s) : Space d → ℝ) x) ^ 2 /
          (boundaryDistance Ω x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ
          (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal /
          (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
            (volume : Measure (Space d)).real (ball 0 1)) := by
  obtain ⟨c, hden⟩ :=
    IsC1AlphaDomain.ball_intersection_exteriorMeasureDensityAllScales
      hΩ hα hd x₀ R hR
  have hopen : IsOpen (Ω ∩ ball x₀ R) := hΩ.1.inter isOpen_ball
  have hne : (Ω ∩ ball x₀ R)ᶜ.Nonempty :=
    boundedDomain_compl_nonempty hd (isBounded_ball.subset inter_subset_right)
  exact ⟨c, hden.1, fun u =>
    hardy_zeroExterior_ambient_distance hd hs hopen hne hΩne
      inter_subset_left hden u⟩

/-- Time-integrated Hardy under the concrete product-L², integrated-energy,
and zero-exterior hypotheses. The same density constant works at every time. -/
theorem hardy_zeroExterior_time_lintegral
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D Ω : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hΩne : Ωᶜ.Nonempty) (hDΩ : D ⊆ Ω)
    (hden : ExteriorMeasureDensityAllScales D c)
    (I : Set ℝ) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ⊤)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ⊤)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    ENNReal.ofReal (c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
      (volume : Measure (Space d)).real (ball 0 1)) *
      (∫⁻ t : ℝ in I, ∫⁻ x : Space d in D,
        ENNReal.ofReal ((u (t, x)) ^ 2 /
          (boundaryDistance Ω x) ^ (2 * s))) ≤
      ∫⁻ t : ℝ in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) := by
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
    (volume : Measure (Space d)).real (ball 0 1)
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hden.1 _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (unit_ball_volume_real_pos hd)
  have hmem := ae_memHs_of_product_L2_and_energy s I u hu hL2 hE
  have hz : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict (I := I) (D := Dᶜ) hzero]
      with t ht
    exact ht
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ENNReal.ofReal K *
        (∫⁻ x : Space d in D,
          ENNReal.ofReal ((u (t, x)) ^ 2 /
            (boundaryDistance Ω x) ^ (2 * s))) ≤
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) := by
    filter_upwards [hmem, hz] with t ht hzt
    have hh := hardy_zeroExterior_ambient_distance_concrete hd hs hopen hne hΩne
      hDΩ hden (fun x => u (t, x)) ht hzt
    have hδ : 0 ≤ᵐ[(volume : Measure (Space d)).restrict D]
        (fun x => (u (t, x)) ^ 2 / (boundaryDistance Ω x) ^ (2 * s)) := by
      filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
      have hpos : 0 < boundaryDistance Ω x :=
        lt_of_lt_of_le (boundaryDistance_pos hopen hne hx)
          (boundaryDistance_mono hDΩ hΩne x)
      exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _)
    have hident := ofReal_integral_eq_lintegral_ofReal hh.1 hδ
    have hreal : K *
        (∫ x : Space d in D, (u (t, x)) ^ 2 /
          (boundaryDistance Ω x) ^ (2 * s)) ≤
        (fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal := by
      simpa only [mul_comm] using (le_div_iff₀ hK).1 hh.2
    rw [← hident, ← ENNReal.ofReal_mul hK.le]
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
      (ENNReal.ofReal_toReal ht.2.ne)
  have htime := lintegral_mono_ae hpoint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at htime
  simpa only [K] using htime

/-- Space-time Hölder turns integrated energy into a weighted L¹ estimate on
any finite-measure time-domain product. -/
theorem hardy_zeroExterior_time_l1
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {D Ω : Set (Space d)} {c : ℝ} (hopen : IsOpen D)
    (hne : Dᶜ.Nonempty) (hΩne : Ωᶜ.Nonempty) (hDΩ : D ⊆ Ω)
    (hden : ExteriorMeasureDensityAllScales D c)
    (I : Set ℝ) (hI : MeasurableSet I)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ⊤)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ⊤)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (hμfin : (volume : Measure (SpaceTime d)) (I ×ˢ D) < ⊤) :
    let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
      (volume : Measure (Space d)).real (ball 0 1)
    ∫ z : SpaceTime d in I ×ˢ D,
        |u z| / (boundaryDistance Ω z.2) ^ s ≤
      ((∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal / K) ^
        (1 / 2 : ℝ) *
      ((volume : Measure (SpaceTime d)).real (I ×ˢ D)) ^ (1 / 2 : ℝ) := by
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) *
    (volume : Measure (Space d)).real (ball 0 1)
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hden.1 _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (unit_ball_volume_real_pos hd)
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let q : SpaceTime d → ℝ :=
    fun z => |u z| / (boundaryDistance Ω z.2) ^ s
  have hdist : Measurable (fun z : SpaceTime d => boundaryDistance Ω z.2) :=
    (continuous_infDist_pt Ωᶜ).measurable.comp measurable_snd
  have hq : Measurable q := by
    dsimp [q]
    fun_prop
  have hqnonneg : ∀ z, 0 ≤ q z := by
    intro z
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hqsq (t : ℝ) (x : Space d) (hx : x ∈ D) :
      (q (t, x)) ^ 2 = (u (t, x)) ^ 2 /
        (boundaryDistance Ω x) ^ (2 * s) := by
    have hδ : 0 < boundaryDistance Ω x :=
      lt_of_lt_of_le (boundaryDistance_pos hopen hne hx)
        (boundaryDistance_mono hDΩ hΩne x)
    dsimp [q]
    rw [div_pow, sq_abs]
    congr 1
    calc
      ((boundaryDistance Ω x) ^ s) ^ 2 =
          ((boundaryDistance Ω x) ^ s) ^ (2 : ℝ) :=
            (Real.rpow_natCast _ 2).symm
      _ = (boundaryDistance Ω x) ^ (s * 2) := by
        rw [← Real.rpow_mul hδ.le]
      _ = (boundaryDistance Ω x) ^ (2 * s) := by ring_nf
  have hprod :
      (∫⁻ z : SpaceTime d, ENNReal.ofReal ((q z) ^ 2) ∂μ) =
        ∫⁻ t : ℝ in I, ∫⁻ x : Space d in D,
          ENNReal.ofReal ((u (t, x)) ^ 2 /
            (boundaryDistance Ω x) ^ (2 * s)) := by
    have hmeas : Measurable (fun z : SpaceTime d => ENNReal.ofReal ((q z) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hq.pow_const 2)
    dsimp only [μ]
    rw [spacetime_restrict_eq_prod]
    rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hI] with t ht
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    exact congrArg ENNReal.ofReal (hqsq t x hx)
  have htime := hardy_zeroExterior_time_lintegral hd hs hopen hne hΩne hDΩ
    hden I u hu hL2 hE hzero
  have hqfin : (∫⁻ z : SpaceTime d, ENNReal.ofReal ((q z) ^ 2) ∂μ) ≠ ⊤ := by
    intro htop
    have hKne : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
    rw [← hprod] at htime
    have hmulfin := lt_of_le_of_lt htime hE
    change ENNReal.ofReal K * _ < ⊤ at hmulfin
    simp [htop, hKne] at hmulfin
  have hqint : Integrable (fun z : SpaceTime d => (q z) ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hq.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sq_nonneg _)).1 hqfin
  have hqLp : MemLp q 2 μ :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).2 hqint
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hμfin.ne
  have hconst : MemLp (fun _ : SpaceTime d => (1 : ℝ)) 2 μ := memLp_const _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := q) (g := fun _ : SpaceTime d => (1 : ℝ))
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z => hqnonneg z)
    (Filter.Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa using hqLp) (by simpa using hconst)
  have hholder' : (∫ z : SpaceTime d, q z ∂μ) ≤
      (∫ z : SpaceTime d, (q z) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (μ.real Set.univ) ^ (1 / 2 : ℝ) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul] using hholder
  have hreal := ENNReal.toReal_mono hE.ne htime
  rw [← hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at hreal
  have hqreal := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => sq_nonneg (q z))
    (hq.pow_const 2).aestronglyMeasurable (μ := μ)
  rw [← hqreal] at hreal
  have hsquare : (∫ z : SpaceTime d, (q z) ^ 2 ∂μ) ≤
      (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal / K := by
    apply (le_div_iff₀ hK).2
    simpa only [mul_comm] using hreal
  have hsqrt : (∫ z : SpaceTime d, (q z) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      ((∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal / K) ^
        (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun z => sq_nonneg _) hsquare (by norm_num)
  have hfinal := hholder'.trans
    (mul_le_mul_of_nonneg_right hsqrt
      (Real.rpow_nonneg (ENNReal.toReal_nonneg) _))
  have hμreal : μ.real Set.univ =
      (volume : Measure (SpaceTime d)).real (I ×ˢ D) := by
    simp [μ, Measure.real_def]
  simpa only [q, μ, K, hμreal] using hfinal

/-- On a backward interval of length `R^(2s)`, the ball-intersection Hardy estimate gives a
weighted L¹ bound with factor `R^(d/2+s)`. -/
theorem hardy_zeroExterior_ball_intersection_time_l1
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hd : 0 < d) (hΩne : Ωᶜ.Nonempty)
    {s : ℝ} (hs : 0 < s) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (u : SpaceTime d → ℝ) (_hu : Measurable u),
      eLpNorm u 2
        ((volume : Measure (SpaceTime d)).restrict
          (backwardInterval s t₀ R ×ˢ Set.univ)) < ⊤ →
      (∫⁻ t in backwardInterval s t₀ R,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ⊤ →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R)ᶜ)] 0 →
      let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
      let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
      (∫ z : SpaceTime d in
          backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R),
          |u z| / (boundaryDistance Ω z.2) ^ s) ≤
        (V ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
          R ^ ((d : ℝ) / 2 + s) *
          (∫⁻ t in backwardInterval s t₀ R,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal ^
              (1 / 2 : ℝ) := by
  let I := backwardInterval s t₀ R
  let D := Ω ∩ ball x₀ R
  obtain ⟨c, hden⟩ :=
    IsC1AlphaDomain.ball_intersection_exteriorMeasureDensityAllScales
      hΩ hα hd x₀ R hR
  refine ⟨c, hden.1, ?_⟩
  intro u hu hL2 hE hzero
  have hDopen : IsOpen D := hΩ.1.inter isOpen_ball
  have hDne : Dᶜ.Nonempty :=
    boundedDomain_compl_nonempty hd (isBounded_ball.subset inter_subset_right)
  have hI : MeasurableSet I := measurableSet_Ioo
  have hIvol : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
    dsimp [I, backwardInterval]
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hball : (volume : Measure (Space d)) D ≤
      (volume : Measure (Space d)) (ball x₀ R) :=
    measure_mono inter_subset_right
  have hprod : (volume : Measure (SpaceTime d)) (I ×ˢ D) =
      (volume : Measure ℝ) I * (volume : Measure (Space d)) D := by
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
  have hμfin : (volume : Measure (SpaceTime d)) (I ×ˢ D) < ⊤ := by
    rw [hprod]
    apply ENNReal.mul_lt_top
    · rw [hIvol]
      exact ENNReal.ofReal_lt_top
    · exact lt_of_le_of_lt hball measure_ball_lt_top
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let K : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (pow_pos hden.1 _)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
      (unit_ball_volume_real_pos hd)
  have hIreal : (volume : Measure ℝ).real I = R ^ (2 * s) := by
    rw [Measure.real_def, hIvol,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hDreal : (volume : Measure (Space d)).real D ≤ R ^ d * V := by
    exact (ENNReal.toReal_mono measure_ball_lt_top.ne hball).trans_eq
      (ball_volume_real_eq_radius_pow hd x₀ hR)
  have hμreal : (volume : Measure (SpaceTime d)).real (I ×ˢ D) ≤
      R ^ (2 * s) * R ^ d * V := by
    rw [Measure.real_def, hprod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, hIreal]
    exact (mul_le_mul_of_nonneg_left hDreal
      (Real.rpow_nonneg hR.le _)).trans_eq (by ring)
  have hbase := hardy_zeroExterior_time_l1 hd hs hDopen hDne hΩne
    inter_subset_left hden I hI u hu hL2 hE hzero hμfin
  have hE0 : 0 ≤ (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal :=
    ENNReal.toReal_nonneg
  have hvolsqrt : ((volume : Measure (SpaceTime d)).real (I ×ˢ D)) ^
      (1 / 2 : ℝ) ≤ (R ^ (2 * s) * R ^ d * V) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hμreal (by norm_num)
  have hscale : (R ^ (2 * s) * R ^ d * V) ^ (1 / 2 : ℝ) =
      R ^ ((d : ℝ) / 2 + s) * V ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hR.le _)
      (pow_nonneg hR.le _)) (le_of_lt (unit_ball_volume_real_pos hd))]
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR,
      ← Real.rpow_mul hR.le]
    congr 1
    ring_nf
  have hquot : ((∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal / K) ^
      (1 / 2 : ℝ) *
      (R ^ ((d : ℝ) / 2 + s) * V ^ (1 / 2 : ℝ)) =
      (V ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
        R ^ ((d : ℝ) / 2 + s) *
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal ^
            (1 / 2 : ℝ) := by
    rw [Real.div_rpow hE0 hK.le]
    ring
  dsimp only [V, K] at hquot ⊢
  have hfirst := hbase.trans (mul_le_mul_of_nonneg_left hvolsqrt
    (Real.rpow_nonneg (div_nonneg hE0 hK.le) _))
  rw [hscale, hquot] at hfirst
  simpa only [I, D] using hfirst

end MathLeanDirichletHeatKernelBounds.Internal
