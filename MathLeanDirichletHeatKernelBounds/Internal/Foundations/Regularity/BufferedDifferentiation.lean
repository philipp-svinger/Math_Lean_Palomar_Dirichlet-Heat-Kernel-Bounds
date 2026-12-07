/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderDifferentiation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.CylinderDifferentiation

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- Compactly supported continuous L¹ approximants converge uniformly under
the actual positive-volume conditions used by domain-cylinder means. -/
theorem compact_approximant_uniform
    (s : ℝ) (hs : 0 < s) (D : Set (Space d)) (hD : MeasurableSet D)
    (g : SpaceTime d → ℝ) (hg : Integrable g volume)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z : SpaceTime d,
        (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r) ≠ 0 →
        (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r) ≠ ∞ →
        |cylinderAverage s D z.1 z.2 r g - g z| ≤ ε := by
  have huc : UniformContinuous g :=
    hgc.uniformContinuous_of_tendsto_cocompact hgs.is_zero_at_infty
  exact cylinderAverage_tendstoUniformly_of_uniformContinuous s hs D hD g hg huc

/-- Measurable integrable inputs are compared through the proved incidence
bound; the stability estimate uses the difference of their actual averages. -/
theorem local_L1_average_stability
    (hd : 0 < d) (s r : ℝ) (hr : 0 < r) (D : Set (Space d))
    (hD : MeasurableSet D) (K : Set (SpaceTime d)) (hK : MeasurableSet K)
    (L : ℝ≥0∞) (hL : L ≠ 0)
    (hden : ∀ z ∈ K, L ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s D z.1 z.2 r))
    (u v : SpaceTime d → ℝ)
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hmu : Measurable u) (hmv : Measurable v) :
    (∫⁻ z in K, ENNReal.ofReal
      |cylinderAverage s D z.1 z.2 r u -
        cylinderAverage s D z.1 z.2 r v| ∂volume) ≤
      L⁻¹ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) *
        ∫⁻ w : SpaceTime d, ENNReal.ofReal |u w - v w| ∂volume := by
  have hdiff := cylinderAverage_lintegral_abs_le hd s r hr D hD K hK L hL hden
    (fun w => u w - v w) (hu.sub hv) (hmu.sub hmv)
  convert hdiff using 1
  · apply lintegral_congr
    intro z
    congr 1
    have hsub := average_sub (hu.integrableOn (s := centeredCylinder s D z.1 z.2 r))
      (hv.integrableOn (s := centeredCylinder s D z.1 z.2 r))
    simpa [cylinderAverage] using congrArg (fun a : ℝ => |a|) hsub.symm

/-- On a concrete bounded center rectangle, local L¹ data have convergent
means and every locally uniform mean limit is their a.e. representative. -/
theorem rectangular_buffered_identification
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (θ : ℝ≥0∞) (hθpos : θ ≠ 0) (hθfin : θ ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z ∈ Icc a b ×ˢ (D ∩ closedBall X ρ),
      θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo A B ×ˢ (D ∩ ball X R)) volume)
    (g : SpaceTime d → ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ Icc a b ×ˢ (D ∩ closedBall X ρ),
        |cylinderAverage s D z.1 z.2 r u - g z| ≤ ε) :
    Tendsto (fun r : ℝ => ∫⁻ z in Icc a b ×ˢ (D ∩ closedBall X ρ),
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) ∧
    u =ᵐ[volume.restrict (Icc a b ×ˢ (D ∩ closedBall X ρ))] g := by
  let K : Set (SpaceTime d) := Icc a b ×ˢ (D ∩ closedBall X ρ)
  have hK : MeasurableSet K := measurableSet_Icc.prod (hD.inter measurableSet_closedBall)
  have hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞ := by
    have hsub : K ⊆ Icc a b ×ˢ closedBall X ρ := by
      rintro z ⟨ht, hxD, hxB⟩
      exact ⟨ht, hxB⟩
    exact ne_top_of_le_ne_top
      ((isCompact_Icc.prod (isCompact_closedBall X ρ)).measure_lt_top.ne)
      (measure_mono hsub)
  have ht₁ : ∀ z ∈ K, a ≤ z.1 := fun z hz => hz.1.1
  have ht₂ : ∀ z ∈ K, z.1 ≤ b := fun z hz => hz.1.2
  have hx : ∀ z ∈ K, dist z.2 X ≤ ρ := fun z hz => by
    simpa only [mem_closedBall] using hz.2.2
  have hdom : ∀ z ∈ K, z.2 ∈ D := fun z hz => hz.2.1
  constructor
  · exact cylinderAverage_tendsto_L1_loc hd s hs D hD
      A B a b ρ R r₀ X hr₀ htpast htfuture hspace K hK hKfin
      ht₁ ht₂ hx hdom θ hθpos hθfin hden u hmu hu
  · exact cylinderAverage_uniformLimit_ae_eq_buffered hd s hs D hD
      A B a b ρ R r₀ X hr₀ htpast htfuture hspace K hK hKfin
      ht₁ ht₂ hx hdom θ hθpos hθfin hden u hmu hu g huniform

/-- For a compactly contained spatial ball, the density input is derived
from exact full-cylinder volume instead of being assumed. -/
theorem interior_rectangular_identification
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (hinner : ball X R ⊆ D)
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo A B ×ˢ (D ∩ ball X R)) volume)
    (g : SpaceTime d → ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ Icc a b ×ˢ (D ∩ closedBall X ρ),
        |cylinderAverage s D z.1 z.2 r u - g z| ≤ ε) :
    Tendsto (fun r : ℝ => ∫⁻ z in Icc a b ×ˢ (D ∩ closedBall X ρ),
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) ∧
    u =ᵐ[volume.restrict (Icc a b ×ˢ (D ∩ closedBall X ρ))] g := by
  have hden : ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z ∈ Icc a b ×ˢ (D ∩ closedBall X ρ),
      (1 : ℝ≥0∞) * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r) := by
    intro r hr hrr z hz
    have hball : ball z.2 r ⊆ D := by
      intro y hy
      have hzy : dist y z.2 < r := hy
      have hzX : dist z.2 X ≤ ρ := hz.2.2
      have htri := dist_triangle y z.2 X
      apply hinner
      change dist y X < R
      linarith
    have hQ : centeredCylinder s D z.1 z.2 r =
        centeredCylinder s Set.univ z.1 z.2 r := by
      ext w
      constructor
      · intro hw
        exact ⟨hw.1, ⟨Set.mem_univ _, hw.2.2⟩⟩
      · intro hw
        exact ⟨hw.1, ⟨hball hw.2.2, hw.2.2⟩⟩
    rw [hQ, centeredCylinder_volume hd z.1 z.2 r s hr]
    simp
  exact rectangular_buffered_identification hd s hs D hD
    A B a b ρ R r₀ X hr₀ htpast htfuture hspace
    1 (by norm_num) (by norm_num) hden u hmu hu g huniform

/-- The local mixed-L² bound gives local L¹ integrability for differentiation on interior
cylinders. -/
theorem mixed_L2_interior_identification
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (A B a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : A + r₀ ^ (2 * s) < a) (htfuture : b < B)
    (hspace : ρ + r₀ < R)
    (hinner : ball X R ⊆ D)
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hN : mixedLpNorm 2 2 (Ioo A B) (D ∩ ball X R) u < ∞)
    (g : SpaceTime d → ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ Icc a b ×ˢ (D ∩ closedBall X ρ),
        |cylinderAverage s D z.1 z.2 r u - g z| ≤ ε) :
    Tendsto (fun r : ℝ => ∫⁻ z in Icc a b ×ˢ (D ∩ closedBall X ρ),
      ENNReal.ofReal |cylinderAverage s D z.1 z.2 r u - u z| ∂volume)
      (𝓝[>] 0) (𝓝 0) ∧
    u =ᵐ[volume.restrict (Icc a b ×ˢ (D ∩ closedBall X ρ))] g := by
  let U : Set (SpaceTime d) := Ioo A B ×ˢ (D ∩ ball X R)
  have hUfin : (volume : Measure (SpaceTime d)) U ≠ ∞ := by
    have hsub : U ⊆ Icc A B ×ˢ closedBall X R := by
      rintro z ⟨ht, hxD, hxB⟩
      exact ⟨⟨ht.1.le, ht.2.le⟩, ball_subset_closedBall hxB⟩
    exact ne_top_of_le_ne_top
      ((isCompact_Icc.prod (isCompact_closedBall X R)).measure_lt_top.ne)
      (measure_mono hsub)
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict U) :=
    isFiniteMeasure_restrict.mpr hUfin
  have hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict U) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    simpa only [U, mixedLpNorm_two_two_eq_prod (Ioo A B) (D ∩ ball X R) u hmu]
      using hN
  have hu : IntegrableOn u U volume :=
    memLp_one_iff_integrable.mp (hL2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact interior_rectangular_identification hd s hs D hD
    A B a b ρ R r₀ X hr₀ htpast htfuture hspace hinner u hmu hu g huniform

/-- Public C¹,α geometry supplies the homogeneous density coefficient at
moving centers, including centers approaching the physical boundary. -/
theorem public_domain_buffered_identification
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hne : Ωᶜ.Nonempty) (hd : 0 < d)
    (p : Space d) (T : ℝ) (hT : 0 < T) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ∞ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (s : ℝ) (_hs : 0 < s) (A B a b ρ R r₀ : ℝ),
        0 < r₀ → r₀ / 2 ≤ δ → ρ < T →
        A + r₀ ^ (2 * s) < a → b < B → ρ + r₀ < R →
        ∀ (u : SpaceTime d → ℝ), Measurable u →
          IntegrableOn u (Ioo A B ×ˢ (Ω ∩ ball p R)) volume →
        ∀ (g : SpaceTime d → ℝ),
          (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
            ∀ z ∈ Icc a b ×ˢ (Ω ∩ closedBall p ρ),
              |cylinderAverage s Ω z.1 z.2 r u - g z| ≤ ε) →
          Tendsto (fun r : ℝ => ∫⁻ z in Icc a b ×ˢ (Ω ∩ closedBall p ρ),
            ENNReal.ofReal |cylinderAverage s Ω z.1 z.2 r u - u z| ∂volume)
            (𝓝[>] 0) (𝓝 0) ∧
          u =ᵐ[volume.restrict (Icc a b ×ˢ (Ω ∩ closedBall p ρ))] g := by
  obtain ⟨θ, hθpos, hθfin, δ, hδ, hbound⟩ :=
    IsC1AlphaDomain.local_uniform_homogeneous_cylinder_density hΩ hα hne hd p T hT
  refine ⟨θ, hθpos, hθfin, δ, hδ, ?_⟩
  intro s hs A B a b ρ R r₀ hr₀ hrδ hρT htpast htfuture hspace
    u hmu hu g huniform
  have hD : MeasurableSet Ω := hΩ.1.measurableSet
  have hden : ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z ∈ Icc a b ×ˢ (Ω ∩ closedBall p ρ),
      θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s Ω z.1 z.2 r) := by
    intro r hr hrr z hz
    have hzcl : z.2 ∈ closure Ω := subset_closure hz.2.1
    have hzp : z.2 ∈ ball p T := by
      have hzρ : dist z.2 p ≤ ρ := hz.2.2
      exact lt_of_le_of_lt hzρ hρT
    exact hbound z.2 hzcl hzp s z.1 r hr (by linarith)
  exact rectangular_buffered_identification hd s hs Ω hD
    A B a b ρ R r₀ p hr₀ htpast htfuture hspace
    θ hθpos hθfin hden u hmu hu g huniform

end MathLeanDirichletHeatKernelBounds.Internal.CylinderDifferentiation
