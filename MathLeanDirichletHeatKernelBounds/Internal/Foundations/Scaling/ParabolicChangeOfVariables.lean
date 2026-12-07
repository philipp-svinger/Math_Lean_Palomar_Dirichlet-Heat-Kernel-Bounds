/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactBoundaryAtlas
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Spatial and parabolic affine changes of variables. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise

variable {d : ℕ}

/-- Translation, orthogonal change of coordinates, and positive dilation. -/
def spatialAffine (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) : Space d ≃ₜ Space d :=
  O.toHomeomorph |>.trans (Homeomorph.smulOfNeZero R hR.ne') |>.trans
    (Homeomorph.addLeft x₀)

@[simp] theorem spatialAffine_apply (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) :
    spatialAffine x₀ R hR O x = x₀ + R • O x := rfl

@[simp] theorem spatialAffine_symm_apply (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) :
    (spatialAffine x₀ R hR O).symm x = O.symm (R⁻¹ • (x - x₀)) := by
  apply (spatialAffine x₀ R hR O).injective
  simp [spatialAffine_apply, smul_smul, hR.ne']

/-- Time translation and dilation by the parabolic factor. -/
def timeAffine (t₀ R s : ℝ) (hR : 0 < R) : ℝ ≃ₜ ℝ :=
  (Homeomorph.smulOfNeZero (R ^ (2 * s)) ((Real.rpow_pos_of_pos hR _).ne')).trans
    (Homeomorph.addLeft t₀)

@[simp] theorem timeAffine_apply (t₀ R s : ℝ) (hR : 0 < R) (t : ℝ) :
    timeAffine t₀ R s hR t = t₀ + R ^ (2 * s) * t := by
  simp [timeAffine, smul_eq_mul]

@[simp] theorem timeAffine_symm_apply (t₀ R s : ℝ) (hR : 0 < R) (t : ℝ) :
    (timeAffine t₀ R s hR).symm t = (R ^ (2 * s))⁻¹ * (t - t₀) := by
  apply (timeAffine t₀ R s hR).injective
  simp [timeAffine_apply, (Real.rpow_pos_of_pos hR _).ne']

/-- Positive parabolic time dilation is an order isomorphism. -/
def timeAffineOrderIso (t₀ R s : ℝ) (hR : 0 < R) : ℝ ≃o ℝ :=
  { timeAffine t₀ R s hR with
    map_rel_iff' := by
      intro a b
      change (t₀ + R ^ (2 * s) * a ≤ t₀ + R ^ (2 * s) * b) ↔ a ≤ b
      rw [add_le_add_iff_left]
      constructor
      · intro h
        exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hR _)
      · intro h
        exact mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hR _).le }

def spacetimeAffine (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) : SpaceTime d ≃ₜ SpaceTime d :=
  Homeomorph.prodCongr (timeAffine t₀ R s hR) (spatialAffine x₀ R hR O)

def spatialPairAffine (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Space d × Space d ≃ₜ Space d × Space d :=
  Homeomorph.prodCongr (spatialAffine x₀ R hR O) (spatialAffine x₀ R hR O)

theorem spatialAffine_inverse (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) :
    spatialAffine x₀ R hR O ((spatialAffine x₀ R hR O).symm x) = x ∧
      (spatialAffine x₀ R hR O).symm (spatialAffine x₀ R hR O x) = x := by
  constructor
  · exact (spatialAffine x₀ R hR O).apply_symm_apply x
  · exact (spatialAffine x₀ R hR O).symm_apply_apply x

theorem timeAffine_inverse (t₀ R s : ℝ) (hR : 0 < R) (t : ℝ) :
    timeAffine t₀ R s hR ((timeAffine t₀ R s hR).symm t) = t ∧
      (timeAffine t₀ R s hR).symm (timeAffine t₀ R s hR t) = t := by
  constructor
  · exact (timeAffine t₀ R s hR).apply_symm_apply t
  · exact (timeAffine t₀ R s hR).symm_apply_apply t

/-- The later rescaling acts on the earlier center and orthogonal map. -/
theorem spatialAffine_comp (x₁ x₂ : Space d) (R₁ R₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (O₁ O₂ : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) :
    spatialAffine x₂ R₂ hR₂ O₂ (spatialAffine x₁ R₁ hR₁ O₁ x) =
      spatialAffine (spatialAffine x₂ R₂ hR₂ O₂ x₁)
        (R₂ * R₁) (mul_pos hR₂ hR₁) (O₁.trans O₂) x := by
  simp only [spatialAffine_apply, LinearIsometryEquiv.trans_apply, map_add, map_smul]
  simp [smul_add, smul_smul, add_assoc, mul_comm]

theorem timeAffine_comp (t₁ t₂ R₁ R₂ s : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (t : ℝ) :
    timeAffine t₂ R₂ s hR₂ (timeAffine t₁ R₁ s hR₁ t) =
      timeAffine (timeAffine t₂ R₂ s hR₂ t₁)
        (R₂ * R₁) s (mul_pos hR₂ hR₁) t := by
  simp only [timeAffine_apply]
  rw [Real.mul_rpow hR₂.le hR₁.le]
  ring

theorem spacetimeAffine_inverse (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (z : SpaceTime d) :
    spacetimeAffine t₀ x₀ R s hR O
      ((spacetimeAffine t₀ x₀ R s hR O).symm z) = z ∧
    (spacetimeAffine t₀ x₀ R s hR O).symm
      (spacetimeAffine t₀ x₀ R s hR O z) = z := by
  exact ⟨(spacetimeAffine t₀ x₀ R s hR O).apply_symm_apply z,
    (spacetimeAffine t₀ x₀ R s hR O).symm_apply_apply z⟩

theorem spatialPairAffine_inverse (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (p : Space d × Space d) :
    spatialPairAffine x₀ R hR O ((spatialPairAffine x₀ R hR O).symm p) = p ∧
    (spatialPairAffine x₀ R hR O).symm (spatialPairAffine x₀ R hR O p) = p := by
  exact ⟨(spatialPairAffine x₀ R hR O).apply_symm_apply p,
    (spatialPairAffine x₀ R hR O).symm_apply_apply p⟩

theorem spacetimeAffine_comp (t₁ t₂ : ℝ) (x₁ x₂ : Space d)
    (R₁ R₂ s : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (O₁ O₂ : Space d ≃ₗᵢ[ℝ] Space d) (z : SpaceTime d) :
    spacetimeAffine t₂ x₂ R₂ s hR₂ O₂
      (spacetimeAffine t₁ x₁ R₁ s hR₁ O₁ z) =
      spacetimeAffine (timeAffine t₂ R₂ s hR₂ t₁)
        (spatialAffine x₂ R₂ hR₂ O₂ x₁) (R₂ * R₁) s
        (mul_pos hR₂ hR₁) (O₁.trans O₂) z := by
  rcases z with ⟨t, x⟩
  apply Prod.ext
  · exact timeAffine_comp t₁ t₂ R₁ R₂ s hR₁ hR₂ t
  · exact spatialAffine_comp x₁ x₂ R₁ R₂ hR₁ hR₂ O₁ O₂ x

theorem spatialPairAffine_comp (x₁ x₂ : Space d) (R₁ R₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (O₁ O₂ : Space d ≃ₗᵢ[ℝ] Space d) (p : Space d × Space d) :
    spatialPairAffine x₂ R₂ hR₂ O₂ (spatialPairAffine x₁ R₁ hR₁ O₁ p) =
      spatialPairAffine (spatialAffine x₂ R₂ hR₂ O₂ x₁)
        (R₂ * R₁) (mul_pos hR₂ hR₁) (O₁.trans O₂) p := by
  rcases p with ⟨x, y⟩
  apply Prod.ext
  · exact spatialAffine_comp x₁ x₂ R₁ R₂ hR₁ hR₂ O₁ O₂ x
  · exact spatialAffine_comp x₁ x₂ R₁ R₂ hR₁ hR₂ O₁ O₂ y

@[simp] theorem spatialAffine_dist (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x y : Space d) :
    dist (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y) =
      R * dist x y := by
  simp [spatialAffine, dist_add_left, dist_smul₀, abs_of_pos hR]

theorem spatialAffine_image_ball (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) (r : ℝ) :
    spatialAffine x₀ R hR O '' ball x r = ball (spatialAffine x₀ R hR O x) (R * r) := by
  ext y
  obtain ⟨z, rfl⟩ := (spatialAffine x₀ R hR O).surjective y
  simp only [mem_image, (spatialAffine x₀ R hR O).injective.eq_iff, exists_eq_right,
    mem_ball, spatialAffine_dist]
  constructor
  · exact fun h => mul_lt_mul_of_pos_left h hR
  · exact fun h => lt_of_mul_lt_mul_left h hR.le

theorem spatialAffine_preimage_ball (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) (r : ℝ) :
    spatialAffine x₀ R hR O ⁻¹' ball (spatialAffine x₀ R hR O x) (R * r) =
      ball x r := by
  ext y
  simp only [mem_preimage, mem_ball, spatialAffine_dist]
  constructor
  · exact fun h => lt_of_mul_lt_mul_left h hR.le
  · exact fun h => mul_lt_mul_of_pos_left h hR

/-- Boundary distance scales exactly under the affine map, including for empty exterior. -/
theorem boundaryDistance_spatialAffine_image (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (Ω : Set (Space d)) (x : Space d) :
    boundaryDistance (spatialAffine x₀ R hR O '' Ω)
      (spatialAffine x₀ R hR O x) = R * boundaryDistance Ω x := by
  have hc : (spatialAffine x₀ R hR O '' Ω)ᶜ =
      (fun y => x₀ + y) '' (R • (O '' Ωᶜ)) := by
    calc
      _ = spatialAffine x₀ R hR O '' Ωᶜ :=
        ((spatialAffine x₀ R hR O).toEquiv.image_compl Ω).symm
      _ = _ := by
        rw [← Set.image_smul]
        simp only [Set.image_image]
        rfl
  unfold boundaryDistance
  rw [hc]
  change Metric.infDist (x₀ + R • O x)
    ((fun y => x₀ + y) '' (R • (O '' Ωᶜ))) = R * Metric.infDist x Ωᶜ
  rw [Metric.infDist_image (isometry_add_left x₀),
    infDist_smul₀ R (O '' Ωᶜ) (O x),
    Metric.infDist_image O.isometry, Real.norm_eq_abs, abs_of_pos hR]

theorem boundaryDistance_spatialAffine_preimage (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (Ω : Set (Space d)) (x : Space d) :
    boundaryDistance (spatialAffine x₀ R hR O ⁻¹' Ω) x =
      R⁻¹ * boundaryDistance Ω (spatialAffine x₀ R hR O x) := by
  have h := boundaryDistance_spatialAffine_image x₀ R hR O
    (spatialAffine x₀ R hR O ⁻¹' Ω) x
  rw [Set.image_preimage_eq Ω (spatialAffine x₀ R hR O).surjective] at h
  rw [h]
  field_simp

/-- Orthogonal coordinate changes send the whole tangent hyperplane to the
corresponding hyperplane, including the zero-dimensional tangent in `d = 1`. -/
theorem tangentPlane_map (O : Space d ≃ₗᵢ[ℝ] Space d) (ν : Space d) :
    (TangentPlane ν).map O.toLinearMap = TangentPlane (O ν) := by
  change (ℝ ∙ ν)ᗮ.map O.toLinearMap = (ℝ ∙ O ν)ᗮ
  rw [Submodule.map_orthogonal_equiv]
  congr 1
  change Submodule.map O.toLinearMap (Submodule.span ℝ {ν}) =
    Submodule.span ℝ {O ν}
  rw [Submodule.map_span]
  simp

/-- Orthogonal coordinates between the old and new tangent hyperplanes. -/
def tangentPlaneAffine (O : Space d ≃ₗᵢ[ℝ] Space d) (ν : Space d) :
    TangentPlane ν ≃ₗᵢ[ℝ] TangentPlane (O ν) :=
  (O.submoduleMap (TangentPlane ν)).trans
    (LinearIsometryEquiv.ofEq _ _ (tangentPlane_map O ν))

@[simp] theorem tangentPlaneAffine_coe (O : Space d ≃ₗᵢ[ℝ] Space d)
    (ν : Space d) (y : TangentPlane ν) :
    ((tangentPlaneAffine O ν y : TangentPlane (O ν)) : Space d) = O y := by
  rfl

theorem tangentNormalMap_affine (O : Space d ≃ₗᵢ[ℝ] Space d)
    (ν : Space d) (y : TangentPlane ν) (r : ℝ) :
    tangentNormalMap (O ν) (tangentPlaneAffine O ν y, r) =
      O (tangentNormalMap ν (y, r)) := by
  simp [tangentNormalMap_apply, map_add, map_smul]

/-- A graph chart's sign-side identity survives translation, rotation, and
dilation in its tangent-normal coordinates. The physical chart radius is
`R * c.radius`; the corresponding quantitative graph is obtained by scaling
both the tangent variable and height. -/
theorem C1AlphaGraphChart.affine_mem_iff {α : ℝ} {Ω : Set (Space d)}
    {z : Space d} (c : C1AlphaGraphChart α Ω z)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (hr : |r| < c.radius) :
    (spatialAffine x₀ R hR O z +
      tangentNormalMap (O c.normal) (R • tangentPlaneAffine O c.normal y, R * r)
        ∈ spatialAffine x₀ R hR O '' Ω ↔ c.graph y < r) := by
  have hcoord : spatialAffine x₀ R hR O
      (z + tangentNormalMap c.normal (y, r)) =
      spatialAffine x₀ R hR O z +
        tangentNormalMap (O c.normal)
          (R • tangentPlaneAffine O c.normal y, R * r) := by
    simp [spatialAffine_apply, tangentNormalMap_apply, map_add, map_smul,
      smul_add, smul_smul, add_assoc]
  rw [← hcoord]
  have hmem : spatialAffine x₀ R hR O
      (z + tangentNormalMap c.normal (y, r)) ∈
        spatialAffine x₀ R hR O '' Ω ↔
      z + tangentNormalMap c.normal (y, r) ∈ Ω := by
    constructor
    · rintro ⟨w, hw, heq⟩
      exact (spatialAffine x₀ R hR O).injective heq ▸ hw
    · intro hw
      exact ⟨_, hw, rfl⟩
  exact hmem.trans (c.mem_iff y hy r hr)

/-- The graph height in the physical tangent coordinates of an affine copy. -/
def C1AlphaGraphChart.affineGraph {α : ℝ} {Ω : Set (Space d)}
    {z : Space d} (c : C1AlphaGraphChart α Ω z)
    (R : ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (y : TangentPlane (O c.normal)) : ℝ :=
  R * c.graph (R⁻¹ • (tangentPlaneAffine O c.normal).symm y)

/-- The affine graph describes the entire transported chart box, with radius
`R * c.radius` and normal `O c.normal`. -/
theorem C1AlphaGraphChart.affineGraph_mem_iff {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (y : TangentPlane (O c.normal)) (hy : ‖y‖ < R * c.radius)
    (r : ℝ) (hr : |r| < R * c.radius) :
    (spatialAffine x₀ R hR O z + tangentNormalMap (O c.normal) (y, r) ∈
        spatialAffine x₀ R hR O '' Ω ↔ c.affineGraph R O y < r) := by
  let L := tangentPlaneAffine O c.normal
  let u : TangentPlane c.normal := R⁻¹ • L.symm y
  have hu : ‖u‖ < c.radius := by
    have h := mul_lt_mul_of_pos_left hy (inv_pos.mpr hR)
    have hcancel : R⁻¹ * (R * c.radius) = c.radius := by field_simp
    simpa [u, L, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, hcancel] using h
  have hv : |R⁻¹ * r| < c.radius := by
    have h := mul_lt_mul_of_pos_left hr (inv_pos.mpr hR)
    have hcancel : R⁻¹ * (R * c.radius) = c.radius := by field_simp
    simpa [abs_mul, abs_inv, abs_of_pos hR, hcancel] using h
  have hcoords : R • L u = y := by
    simp [u, L, smul_smul, hR.ne']
  have hheight : R * (R⁻¹ * r) = r := by field_simp
  have hmem := c.affine_mem_iff x₀ R hR O u hu (R⁻¹ * r) hv
  rw [hcoords, hheight] at hmem
  exact hmem.trans (by
    change (c.graph u < R⁻¹ * r) ↔ (R * c.graph u < r)
    constructor
    · intro h
      have h' := mul_lt_mul_of_pos_left h hR
      simpa [mul_assoc, hR.ne'] using h'
    · intro h
      have h' := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
      simpa [mul_assoc, hR.ne'] using h')

@[simp] theorem C1AlphaGraphChart.affineGraph_zero {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (R : ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    c.affineGraph R O 0 = 0 := by
  simp [affineGraph, c.graph_zero]

theorem C1AlphaGraphChart.affineGraph_fderiv_zero {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (R : ℝ) (_hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fderiv ℝ (c.affineGraph R O) 0 = 0 := by
  let P : TangentPlane (O c.normal) →L[ℝ] TangentPlane c.normal :=
    (tangentPlaneAffine O c.normal).symm
  have hzero : (0 : TangentPlane c.normal) ∈ ball 0 c.radius := by
    simpa using c.radius_pos
  have hgd : DifferentiableAt ℝ c.graph 0 :=
    ((c.graph_contDiffOn _ hzero).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hzero)
  have hinner : HasFDerivAt (fun v : TangentPlane (O c.normal) => R⁻¹ • P v)
      (R⁻¹ • P) 0 := (R⁻¹ • P).hasFDerivAt
  have hgd' : HasFDerivAt c.graph (fderiv ℝ c.graph 0) (R⁻¹ • P 0) := by
    simpa using hgd.hasFDerivAt
  have hcomp := (hgd'.comp 0 hinner).const_smul R
  change HasFDerivAt (c.affineGraph R O) _ 0 at hcomp
  rw [hcomp.fderiv]
  simp [c.graph_deriv_zero]

theorem C1AlphaGraphChart.affineGraph_contDiffOn {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ContDiffOn ℝ 1 (c.affineGraph R O)
      (ball (0 : TangentPlane (O c.normal)) (R * c.radius)) := by
  let P : TangentPlane (O c.normal) →L[ℝ] TangentPlane c.normal :=
    (tangentPlaneAffine O c.normal).symm
  have hmap : Set.MapsTo (fun y : TangentPlane (O c.normal) => R⁻¹ • P y)
      (ball 0 (R * c.radius)) (ball 0 c.radius) := by
    intro y hy
    have hn : ‖y‖ < R * c.radius := by simpa using hy
    have h := mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
    have hcancel : R⁻¹ * (R * c.radius) = c.radius := by field_simp
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hR, P, hcancel] using h
  have hinner : ContDiff ℝ 1 (fun y : TangentPlane (O c.normal) => R⁻¹ • P y) :=
    (R⁻¹ • P).contDiff
  have hcomp := c.graph_contDiffOn.comp hinner.contDiffOn hmap
  change ContDiffOn ℝ 1
    (fun y : TangentPlane (O c.normal) =>
      R * c.graph (R⁻¹ • P y)) (ball 0 (R * c.radius))
  simpa [smul_eq_mul] using hcomp.const_smul R

theorem C1AlphaGraphChart.affineGraph_lipschitz {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ K : ℝ≥0, LipschitzOnWith K (c.affineGraph R O)
      (ball (0 : TangentPlane (O c.normal)) (R * c.radius)) := by
  obtain ⟨K, hK⟩ := c.graph_lipschitz
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy y' hy'
  let P : TangentPlane (O c.normal) →L[ℝ] TangentPlane c.normal :=
    (tangentPlaneAffine O c.normal).symm
  have hmap (v : TangentPlane (O c.normal))
      (hv : v ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius)) :
      R⁻¹ • P v ∈ ball (0 : TangentPlane c.normal) c.radius := by
    have hn : ‖v‖ < R * c.radius := by simpa using hv
    have h := mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
    have hcancel : R⁻¹ * (R * c.radius) = c.radius := by field_simp
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hR, P, hcancel] using h
  have hdist : dist (R⁻¹ • P y) (R⁻¹ • P y') = R⁻¹ * dist y y' := by
    have hdistP : dist (P y) (P y') = dist y y' :=
      (tangentPlaneAffine O c.normal).symm.dist_map y y'
    simp [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR, hdistP]
  have hbound := hK.dist_le_mul (R⁻¹ • P y) (hmap y hy)
    (R⁻¹ • P y') (hmap y' hy')
  change dist (R * c.graph (R⁻¹ • P y)) (R * c.graph (R⁻¹ • P y')) ≤
    (K : ℝ) * dist y y'
  calc
    _ = R * dist (c.graph (R⁻¹ • P y)) (c.graph (R⁻¹ • P y')) := by
      simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hR]
    _ ≤ R * ((K : ℝ) * dist (R⁻¹ • P y) (R⁻¹ • P y')) :=
      mul_le_mul_of_nonneg_left hbound hR.le
    _ = (K : ℝ) * dist y y' := by
      rw [hdist]
      field_simp

theorem C1AlphaGraphChart.affineGraph_derivative_holder
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (_hα : 0 ≤ α)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (C : ℝ≥0)
    (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α) :
    ∀ y ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius),
      ∀ y' ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius),
        ‖fderiv ℝ (c.affineGraph R O) y - fderiv ℝ (c.affineGraph R O) y'‖ ≤
          (C : ℝ) * (R⁻¹)^α * dist y y' ^ α := by
  let P : TangentPlane (O c.normal) →L[ℝ] TangentPlane c.normal :=
    (tangentPlaneAffine O c.normal).symm
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num)
    intro y
    change ‖(tangentPlaneAffine O c.normal).symm y‖ ≤ 1 * ‖y‖
    simp
  have hmap (y : TangentPlane (O c.normal))
      (hy : y ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius)) :
      R⁻¹ • P y ∈ ball (0 : TangentPlane c.normal) c.radius := by
    have hn : ‖y‖ < R * c.radius := by simpa using hy
    have h := mul_lt_mul_of_pos_left hn (inv_pos.mpr hR)
    have hcancel : R⁻¹ * (R * c.radius) = c.radius := by field_simp
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hR, P, hcancel] using h
  have hd (y : TangentPlane (O c.normal))
      (hy : y ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius)) :
      fderiv ℝ (c.affineGraph R O) y =
        (fderiv ℝ c.graph (R⁻¹ • P y)).comp P := by
    have hgd : DifferentiableAt ℝ c.graph (R⁻¹ • P y) :=
      ((c.graph_contDiffOn _ (hmap y hy)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hmap y hy))
    have hinner : HasFDerivAt (fun v : TangentPlane (O c.normal) => R⁻¹ • P v)
        (R⁻¹ • P) y := (R⁻¹ • P).hasFDerivAt
    have hcomp := (hgd.hasFDerivAt.comp y hinner).const_smul R
    change HasFDerivAt (c.affineGraph R O) _ y at hcomp
    rw [hcomp.fderiv]
    ext v
    simp [ContinuousLinearMap.comp_apply, smul_smul, hR.ne', P]
  intro y hy y' hy'
  rw [hd y hy, hd y' hy']
  have heq : (fderiv ℝ c.graph (R⁻¹ • P y)).comp P -
      (fderiv ℝ c.graph (R⁻¹ • P y')).comp P =
      (fderiv ℝ c.graph (R⁻¹ • P y) -
        fderiv ℝ c.graph (R⁻¹ • P y')).comp P := by
    ext v
    simp
  rw [heq]
  have hdiff := hC _ (hmap y hy) _ (hmap y' hy')
  have hdist : dist (R⁻¹ • P y) (R⁻¹ • P y') = R⁻¹ * dist y y' := by
    have hdistP : dist (P y) (P y') = dist y y' :=
      (tangentPlaneAffine O c.normal).symm.dist_map y y'
    simp [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR, hdistP]
  calc
    _ ≤ ‖fderiv ℝ c.graph (R⁻¹ • P y) -
        fderiv ℝ c.graph (R⁻¹ • P y')‖ * ‖P‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((C : ℝ) * dist (R⁻¹ • P y) (R⁻¹ • P y') ^ α) * 1 := by
      gcongr
    _ = (C : ℝ) * (R⁻¹)^α * dist y y' ^ α := by
      rw [hdist, Real.mul_rpow (inv_pos.mpr hR).le (dist_nonneg)]
      ring

/-- The transported graph remains a quantitative `C¹,α` chart. Its radius is
multiplied by `R`, and its derivative-Hölder coefficient by `R⁻¹ ^ α`. -/
def C1AlphaGraphChart.affineTransport
    {α : ℝ} {Ω : Set (Space d)} {z : Space d}
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α) (_hα1 : α < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    C1AlphaGraphChart α (spatialAffine x₀ R hR O '' Ω)
      (spatialAffine x₀ R hR O z) := by
  let C : ℝ≥0 := Classical.choose c.graph_holder
  have hC := Classical.choose_spec c.graph_holder
  let C' : ℝ≥0 := ⟨(C : ℝ) * (R⁻¹)^α,
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg (inv_pos.mpr hR).le _)⟩
  have hC' : (C' : ℝ) = (C : ℝ) * (R⁻¹)^α := rfl
  have hH := c.affineGraph_derivative_holder hα.le R hR O C hC
  have h0 : (0 : TangentPlane (O c.normal)) ∈ ball 0 (R * c.radius) := by
    simpa using mul_pos hR c.radius_pos
  let M : ℝ := (C' : ℝ) * (R * c.radius)^α
  have hM : 0 ≤ M :=
    mul_nonneg C'.coe_nonneg (Real.rpow_nonneg (mul_pos hR c.radius_pos).le _)
  have hDbound : ∀ y ∈ ball (0 : TangentPlane (O c.normal)) (R * c.radius),
      ‖fderiv ℝ (c.affineGraph R O) y‖ ≤ M := by
    intro y hy
    have hh := hH y hy 0 h0
    rw [c.affineGraph_fderiv_zero R hR O, sub_zero] at hh
    have hybound : dist y 0 ≤ R * c.radius := by
      exact le_of_lt (by simpa using hy)
    have hpow : dist y 0 ^ α ≤ (R * c.radius)^α :=
      Real.rpow_le_rpow (dist_nonneg) hybound hα.le
    calc
      _ ≤ (C' : ℝ) * dist y 0 ^ α := by rw [hC']; exact hh
      _ ≤ M := mul_le_mul_of_nonneg_left hpow C'.coe_nonneg
  refine {
    normal := O c.normal
    normal_unit := by simpa using c.normal_unit
    radius := R * c.radius
    radius_pos := mul_pos hR c.radius_pos
    graph := c.affineGraph R O
    graph_zero := c.affineGraph_zero R O
    graph_deriv_zero := c.affineGraph_fderiv_zero R hR O
    graph_contDiffOn := c.affineGraph_contDiffOn R hR O
    graph_lipschitz := c.affineGraph_lipschitz R hR O
    graph_derivative_bound := ⟨M, hM, hDbound⟩
    mem_iff := by
      intro y hy r hr
      exact c.affineGraph_mem_iff x₀ R hR O y hy r hr
    graph_holder := ⟨C', by
      intro y hy y' hy'
      rw [hC']
      exact hH y hy y' hy'⟩
  }

/-- Exact spatial Jacobian, including the one-dimensional case. -/
theorem spatialAffine_volume_image (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) :
    (volume : Measure (Space d)) (spatialAffine x₀ R hR O '' A) =
      ENNReal.ofReal (R ^ d) * (volume : Measure (Space d)) A := by
  have hO : (volume : Measure (Space d)) (O '' A) = volume A := by
    have h := O.symm.measurePreserving.measure_preimage hA.nullMeasurableSet
    have heq : O.symm ⁻¹' A = O '' A := by
      ext x
      constructor
      · intro hx; exact ⟨O.symm x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq] at h
    exact h
  have heq : spatialAffine x₀ R hR O '' A =
      (fun y => x₀ + y) '' ((fun y => R • y) '' (O '' A)) := by
    simp only [Set.image_image]
    rfl
  rw [heq]
  rw [Set.image_add_left, measure_preimage_add, Set.image_smul,
    Measure.addHaar_smul_of_nonneg (volume : Measure (Space d)) hR.le,
    finrank_euclideanSpace, Fintype.card_fin, hO]

/-- The pushforward of spatial volume has the reciprocal Jacobian. -/
theorem spatialAffine_map_volume (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spatialAffine x₀ R hR O) (volume : Measure (Space d)) =
      ENNReal.ofReal ((R ^ d)⁻¹) • (volume : Measure (Space d)) := by
  have hmap : Measure.map (spatialAffine x₀ R hR O) (volume : Measure (Space d)) =
      Measure.map (fun y => x₀ + y)
        (Measure.map (fun y => R • y) (Measure.map O volume)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, O.measurePreserving.map_eq,
    Measure.map_addHaar_smul (volume : Measure (Space d)) hR.ne',
    Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left (volume : Measure (Space d)) x₀).map_eq]
  simp [finrank_euclideanSpace, abs_of_pos (pow_pos hR _)]

theorem spatialAffine_map_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) :
    Measure.map (spatialAffine x₀ R hR O)
      ((volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' A)) =
      ENNReal.ofReal ((R ^ d)⁻¹) • (volume : Measure (Space d)).restrict A := by
  rw [← Measure.restrict_map (spatialAffine x₀ R hR O).continuous.measurable hA,
    spatialAffine_map_volume, Measure.restrict_smul]

theorem spatialAffine_lintegral_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) (f : Space d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (spatialAffine x₀ R hR O x)
      ∂(volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ d)⁻¹) * ∫⁻ y, f y ∂(volume : Measure (Space d)).restrict A := by
  rw [← lintegral_map hf (spatialAffine x₀ R hR O).continuous.measurable,
    spatialAffine_map_restrict x₀ R hR O A hA,
    lintegral_smul_measure]
  rfl

theorem spatialAffine_integral_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) (f : Space d → ℝ) (hf : Measurable f) :
    ∫ x, f (spatialAffine x₀ R hR O x)
      ∂(volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' A) =
      (R ^ d)⁻¹ * ∫ y, f y ∂(volume : Measure (Space d)).restrict A := by
  have hmap := spatialAffine_map_restrict x₀ R hR O A hA
  have hfm : AEStronglyMeasurable f
      (Measure.map (spatialAffine x₀ R hR O)
        ((volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' A))) :=
    hf.aestronglyMeasurable
  rw [← integral_map (spatialAffine x₀ R hR O).continuous.measurable.aemeasurable hfm,
    hmap, integral_smul_measure]
  simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (pow_nonneg hR.le _)]

theorem spatialAffine_symm_map_volume (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spatialAffine x₀ R hR O).symm (volume : Measure (Space d)) =
      ENNReal.ofReal (R ^ d) • (volume : Measure (Space d)) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (spatialAffine x₀ R hR O).symm.continuous.measurable hA]
  have heq : (spatialAffine x₀ R hR O).symm ⁻¹' A =
      spatialAffine x₀ R hR O '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨(spatialAffine x₀ R hR O).symm x, hx,
        (spatialAffine_inverse x₀ R hR O x).1⟩
    · rintro ⟨y, hy, rfl⟩
      change (spatialAffine x₀ R hR O).symm
        (spatialAffine x₀ R hR O y) ∈ A
      rw [(spatialAffine_inverse x₀ R hR O y).2]
      exact hy
  rw [heq, spatialAffine_volume_image x₀ R hR O A hA]
  rfl

theorem spatialAffine_volume_preimage (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) :
    (volume : Measure (Space d)) (spatialAffine x₀ R hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ d)⁻¹) * (volume : Measure (Space d)) A := by
  rw [← Measure.map_apply (spatialAffine x₀ R hR O).continuous.measurable hA,
    spatialAffine_map_volume]
  rfl

/-- Pull a.e. assertions back from a measurable physical set. -/
theorem spatialAffine_ae_pull (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    {p : Space d → Prop}
    (h : ∀ᵐ y ∂(volume : Measure (Space d)).restrict A, p y) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (spatialAffine x₀ R hR O ⁻¹' A), p (spatialAffine x₀ R hR O x) := by
  have hq : QuasiMeasurePreserving (spatialAffine x₀ R hR O)
      (volume : Measure (Space d)) volume := by
    refine ⟨(spatialAffine x₀ R hR O).continuous.measurable.aemeasurable, ?_⟩
    rw [spatialAffine_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun x hx => hx)).ae h

/-- Push a.e. assertions back to physical coordinates. -/
theorem spatialAffine_ae_push (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    {p : Space d → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (spatialAffine x₀ R hR O ⁻¹' A), p x) :
    ∀ᵐ y ∂(volume : Measure (Space d)).restrict A,
      p ((spatialAffine x₀ R hR O).symm y) := by
  have hq : QuasiMeasurePreserving (spatialAffine x₀ R hR O).symm
      (volume : Measure (Space d)) volume := by
    refine ⟨(spatialAffine x₀ R hR O).symm.continuous.measurable.aemeasurable, ?_⟩
    rw [spatialAffine_symm_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun y hy => by
    change spatialAffine x₀ R hR O
      ((spatialAffine x₀ R hR O).symm y) ∈ A
    rw [(spatialAffine_inverse x₀ R hR O y).1]
    exact hy)).ae h

/-- Exact time Jacobian for the parabolic time scale. -/
theorem timeAffine_volume_image (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) :
    (volume : Measure ℝ) (timeAffine t₀ R s hR '' I) =
      ENNReal.ofReal (R ^ (2 * s)) * (volume : Measure ℝ) I := by
  have heq : timeAffine t₀ R s hR '' I =
      (fun y => t₀ + y) '' ((fun y => R ^ (2 * s) • y) '' I) := by
    simp only [Set.image_image]
    rfl
  rw [heq]
  rw [Set.image_add_left, measure_preimage_add, Set.image_smul,
    Measure.addHaar_smul_of_nonneg (volume : Measure ℝ)
      (Real.rpow_pos_of_pos hR _).le]
  norm_num

theorem timeAffine_map_volume (t₀ R s : ℝ) (hR : 0 < R) :
    Measure.map (timeAffine t₀ R s hR) (volume : Measure ℝ) =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) • (volume : Measure ℝ) := by
  have hmap : Measure.map (timeAffine t₀ R s hR) (volume : Measure ℝ) =
      Measure.map (fun y => t₀ + y)
        (Measure.map (fun y => R ^ (2 * s) • y) volume) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, Measure.map_addHaar_smul (volume : Measure ℝ)
    (Real.rpow_pos_of_pos hR _).ne',
    Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_left (volume : Measure ℝ) t₀).map_eq]
  simp [abs_of_pos (Real.rpow_pos_of_pos hR _)]

theorem timeAffine_symm_map_volume (t₀ R s : ℝ) (hR : 0 < R) :
    Measure.map (timeAffine t₀ R s hR).symm (volume : Measure ℝ) =
      ENNReal.ofReal (R ^ (2 * s)) • (volume : Measure ℝ) := by
  apply Measure.ext
  intro I hI
  rw [Measure.map_apply (timeAffine t₀ R s hR).symm.continuous.measurable hI]
  have heq : (timeAffine t₀ R s hR).symm ⁻¹' I =
      timeAffine t₀ R s hR '' I := by
    ext t
    constructor
    · intro ht
      exact ⟨(timeAffine t₀ R s hR).symm t, ht,
        (timeAffine_inverse t₀ R s hR t).1⟩
    · rintro ⟨u, hu, rfl⟩
      change (timeAffine t₀ R s hR).symm (timeAffine t₀ R s hR u) ∈ I
      rw [(timeAffine_inverse t₀ R s hR u).2]
      exact hu
  rw [heq, timeAffine_volume_image t₀ R s hR I]
  rfl

theorem timeAffine_volume_preimage (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) :
    (volume : Measure ℝ) (timeAffine t₀ R s hR ⁻¹' I) =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) * (volume : Measure ℝ) I := by
  rw [← Measure.map_apply (timeAffine t₀ R s hR).continuous.measurable hI,
    timeAffine_map_volume]
  rfl

theorem timeAffine_map_restrict (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) :
    Measure.map (timeAffine t₀ R s hR)
      ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I)) =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) •
        (volume : Measure ℝ).restrict I := by
  rw [← Measure.restrict_map (timeAffine t₀ R s hR).continuous.measurable hI,
    timeAffine_map_volume, Measure.restrict_smul]

theorem timeAffine_lintegral_restrict (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f (timeAffine t₀ R s hR t)
      ∂(volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I) =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) *
        ∫⁻ t, f t ∂(volume : Measure ℝ).restrict I := by
  rw [← lintegral_map hf (timeAffine t₀ R s hR).continuous.measurable,
    timeAffine_map_restrict t₀ R s hR I hI, lintegral_smul_measure]
  rfl

theorem timeAffine_integral_restrict (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ t, f (timeAffine t₀ R s hR t)
      ∂(volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I) =
      (R ^ (2 * s))⁻¹ * ∫ t, f t ∂(volume : Measure ℝ).restrict I := by
  have hfm : AEStronglyMeasurable f
      (Measure.map (timeAffine t₀ R s hR)
        ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I))) :=
    hf.aestronglyMeasurable
  rw [← integral_map (timeAffine t₀ R s hR).continuous.measurable.aemeasurable hfm,
    timeAffine_map_restrict t₀ R s hR I hI, integral_smul_measure]
  simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le]

theorem timeAffine_ae_pull (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, p t) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I),
      p (timeAffine t₀ R s hR t) := by
  have hq : QuasiMeasurePreserving (timeAffine t₀ R s hR)
      (volume : Measure ℝ) volume := by
    refine ⟨(timeAffine t₀ R s hR).continuous.measurable.aemeasurable, ?_⟩
    rw [timeAffine_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun t ht => ht)).ae h

theorem timeAffine_ae_push (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (timeAffine t₀ R s hR ⁻¹' I), p t) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      p ((timeAffine t₀ R s hR).symm t) := by
  have hq : QuasiMeasurePreserving (timeAffine t₀ R s hR).symm
      (volume : Measure ℝ) volume := by
    refine ⟨(timeAffine t₀ R s hR).symm.continuous.measurable.aemeasurable, ?_⟩
    rw [timeAffine_symm_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun t ht => by
    change timeAffine t₀ R s hR ((timeAffine t₀ R s hR).symm t) ∈ I
    rw [(timeAffine_inverse t₀ R s hR t).1]
    exact ht)).ae h

theorem spacetimeAffine_map_volume (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spacetimeAffine t₀ x₀ R s hR O)
      (volume : Measure (SpaceTime d)) =
      ENNReal.ofReal ((R ^ (d + 2 * s))⁻¹) •
        (volume : Measure (SpaceTime d)) := by
  rw [spacetime_volume_eq_prod]
  change Measure.map (Prod.map (timeAffine t₀ R s hR)
    (spatialAffine x₀ R hR O))
      ((volume : Measure ℝ).prod (volume : Measure (Space d))) = _
  rw [← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure (Space d))
    (timeAffine t₀ R s hR).continuous.measurable
    (spatialAffine x₀ R hR O).continuous.measurable,
    timeAffine_map_volume, spatialAffine_map_volume,
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hR.le _))]
  rw [← mul_inv_rev, ← Real.rpow_natCast, ← Real.rpow_add hR]
  congr 1; ring_nf

theorem spacetimeAffine_symm_map_volume (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spacetimeAffine t₀ x₀ R s hR O).symm
      (volume : Measure (SpaceTime d)) =
      ENNReal.ofReal (R ^ (d + 2 * s)) •
        (volume : Measure (SpaceTime d)) := by
  rw [spacetime_volume_eq_prod]
  change Measure.map (Prod.map (timeAffine t₀ R s hR).symm
    (spatialAffine x₀ R hR O).symm)
      ((volume : Measure ℝ).prod (volume : Measure (Space d))) = _
  rw [← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure (Space d))
    (timeAffine t₀ R s hR).symm.continuous.measurable
    (spatialAffine x₀ R hR O).symm.continuous.measurable,
    timeAffine_symm_map_volume, spatialAffine_symm_map_volume,
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  rw [← Real.rpow_natCast, ← Real.rpow_add hR]

theorem spacetimeAffine_volume_preimage (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A) :
    (volume : Measure (SpaceTime d))
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ (d + 2 * s))⁻¹) *
        (volume : Measure (SpaceTime d)) A := by
  rw [← Measure.map_apply (spacetimeAffine t₀ x₀ R s hR O).continuous.measurable hA,
    spacetimeAffine_map_volume]
  rfl

theorem spacetimeAffine_volume_image (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A) :
    (volume : Measure (SpaceTime d))
      (spacetimeAffine t₀ x₀ R s hR O '' A) =
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (SpaceTime d)) A := by
  have h : (Measure.map (spacetimeAffine t₀ x₀ R s hR O).symm
      (volume : Measure (SpaceTime d))) A =
      (volume : Measure (SpaceTime d))
        ((spacetimeAffine t₀ x₀ R s hR O).symm ⁻¹' A) :=
    Measure.map_apply (spacetimeAffine t₀ x₀ R s hR O).symm.continuous.measurable hA
  have heq : (spacetimeAffine t₀ x₀ R s hR O).symm ⁻¹' A =
      spacetimeAffine t₀ x₀ R s hR O '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨(spacetimeAffine t₀ x₀ R s hR O).symm z, hz,
        (spacetimeAffine_inverse t₀ x₀ R s hR O z).1⟩
    · rintro ⟨w, hw, rfl⟩
      change (spacetimeAffine t₀ x₀ R s hR O).symm
        (spacetimeAffine t₀ x₀ R s hR O w) ∈ A
      rw [(spacetimeAffine_inverse t₀ x₀ R s hR O w).2]
      exact hw
  rw [spacetimeAffine_symm_map_volume] at h
  rw [heq] at h
  exact h.symm

theorem spacetimeAffine_ae_pull (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict A, p z) :
    ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A),
      p (spacetimeAffine t₀ x₀ R s hR O z) := by
  have hq : QuasiMeasurePreserving (spacetimeAffine t₀ x₀ R s hR O)
      (volume : Measure (SpaceTime d)) volume := by
    refine ⟨(spacetimeAffine t₀ x₀ R s hR O).continuous.measurable.aemeasurable, ?_⟩
    rw [spacetimeAffine_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun z hz => hz)).ae h

theorem spacetimeAffine_ae_push (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A), p z) :
    ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict A,
      p ((spacetimeAffine t₀ x₀ R s hR O).symm z) := by
  have hq : QuasiMeasurePreserving (spacetimeAffine t₀ x₀ R s hR O).symm
      (volume : Measure (SpaceTime d)) volume := by
    refine ⟨(spacetimeAffine t₀ x₀ R s hR O).symm.continuous.measurable.aemeasurable, ?_⟩
    rw [spacetimeAffine_symm_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun z hz => by
    change spacetimeAffine t₀ x₀ R s hR O
      ((spacetimeAffine t₀ x₀ R s hR O).symm z) ∈ A
    rw [(spacetimeAffine t₀ x₀ R s hR O).apply_symm_apply]
    exact hz)).ae h

theorem spacetimeAffine_map_restrict (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A) :
    Measure.map (spacetimeAffine t₀ x₀ R s hR O)
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
      ENNReal.ofReal ((R ^ (d + 2 * s))⁻¹) •
        (volume : Measure (SpaceTime d)).restrict A := by
  rw [← Measure.restrict_map (spacetimeAffine t₀ x₀ R s hR O).continuous.measurable hA,
    spacetimeAffine_map_volume, Measure.restrict_smul]

theorem spacetimeAffine_lintegral_restrict (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (spacetimeAffine t₀ x₀ R s hR O z)
      ∂(volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ (d + 2 * s))⁻¹) *
        ∫⁻ z, f z ∂(volume : Measure (SpaceTime d)).restrict A := by
  rw [← lintegral_map hf (spacetimeAffine t₀ x₀ R s hR O).continuous.measurable,
    spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA,
    lintegral_smul_measure]
  rfl

theorem spacetimeAffine_integral_restrict (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ) (hf : Measurable f) :
    ∫ z, f (spacetimeAffine t₀ x₀ R s hR O z)
      ∂(volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A) =
      (R ^ (d + 2 * s))⁻¹ *
        ∫ z, f z ∂(volume : Measure (SpaceTime d)).restrict A := by
  have hmap := spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  have hfm : AEStronglyMeasurable f
      (Measure.map (spacetimeAffine t₀ x₀ R s hR O)
        ((volume : Measure (SpaceTime d)).restrict
          (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A))) :=
    hf.aestronglyMeasurable
  rw [← integral_map (spacetimeAffine t₀ x₀ R s hR O).continuous.measurable.aemeasurable hfm,
    hmap, integral_smul_measure]
  simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le]

theorem timeAffine_image_Ioo (t₀ R s : ℝ) (hR : 0 < R)
    (a b : ℝ) :
    timeAffine t₀ R s hR '' Ioo a b =
      Ioo (timeAffine t₀ R s hR a) (timeAffine t₀ R s hR b) := by
  exact (timeAffineOrderIso t₀ R s hR).image_Ioo a b

theorem timeAffine_image_Ioc (t₀ R s : ℝ) (hR : 0 < R)
    (a b : ℝ) :
    timeAffine t₀ R s hR '' Ioc a b =
      Ioc (timeAffine t₀ R s hR a) (timeAffine t₀ R s hR b) := by
  exact (timeAffineOrderIso t₀ R s hR).image_Ioc a b

theorem timeAffine_preimage_Ioc (t₀ R s : ℝ) (hR : 0 < R)
    (a b : ℝ) :
    timeAffine t₀ R s hR ⁻¹' Ioc a b =
      Ioc ((timeAffine t₀ R s hR).symm a)
        ((timeAffine t₀ R s hR).symm b) := by
  exact (timeAffineOrderIso t₀ R s hR).preimage_Ioc a b

theorem timeAffine_image_unitBackwardInterval (t₀ R s : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR '' Ioo (-1) 0 = backwardInterval s t₀ R := by
  rw [timeAffine_image_Ioo]
  simp [backwardInterval, timeAffine_apply, sub_eq_add_neg]

theorem timeAffine_preimage_backwardInterval (t₀ R s : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' backwardInterval s t₀ R = Ioo (-1) 0 := by
  rw [← timeAffine_image_unitBackwardInterval t₀ R s hR,
    Set.preimage_image_eq _ (timeAffine t₀ R s hR).injective]

theorem timeAffine_preimage_Ioo (t₀ R s : ℝ) (hR : 0 < R)
    (a b : ℝ) :
    timeAffine t₀ R s hR ⁻¹' Ioo a b =
      Ioo ((timeAffine t₀ R s hR).symm a)
        ((timeAffine t₀ R s hR).symm b) := by
  have h := timeAffine_image_Ioo t₀ R s hR
    ((timeAffine t₀ R s hR).symm a)
    ((timeAffine t₀ R s hR).symm b)
  rw [(timeAffine t₀ R s hR).apply_symm_apply,
    (timeAffine t₀ R s hR).apply_symm_apply] at h
  rw [← h, Set.preimage_image_eq _ (timeAffine t₀ R s hR).injective]

theorem spacetimeAffine_image_unitCylinder (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spacetimeAffine t₀ x₀ R s hR O ''
      (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1) =
      centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R := by
  have hprod : spacetimeAffine t₀ x₀ R s hR O ''
      (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1) =
      (timeAffine t₀ R s hR '' Ioo (-1) 0) ×ˢ
        (spatialAffine x₀ R hR O '' ball 0 1) := by
    exact Set.prod_image_image_eq.symm
  rw [hprod]
  rw [timeAffine_image_unitBackwardInterval,
    spatialAffine_image_ball]
  simp [centeredCylinder, spatialAffine_apply]

theorem spacetimeAffine_preimage_cylinder (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spacetimeAffine t₀ x₀ R s hR O ⁻¹'
      centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R =
      Ioo (-1) 0 ×ˢ ball (0 : Space d) 1 := by
  rw [← spacetimeAffine_image_unitCylinder t₀ x₀ R s hR O,
    Set.preimage_image_eq _ (spacetimeAffine t₀ x₀ R s hR O).injective]

/-- A domain-restricted physical cylinder pulls back to a unit cylinder over
the rescaled spatial domain. -/
theorem spacetimeAffine_preimage_centeredCylinder (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (D : Set (Space d)) :
    spacetimeAffine t₀ x₀ R s hR O ⁻¹'
      centeredCylinder s D t₀ x₀ R =
      Ioo (-1) 0 ×ˢ ((spatialAffine x₀ R hR O ⁻¹' D) ∩
        ball (0 : Space d) 1) := by
  have ht (t : ℝ) :
      timeAffine t₀ R s hR t ∈ backwardInterval s t₀ R ↔ t ∈ Ioo (-1) 0 := by
    change t ∈ timeAffine t₀ R s hR ⁻¹' backwardInterval s t₀ R ↔ _
    rw [timeAffine_preimage_backwardInterval]
  have hx (x : Space d) :
      spatialAffine x₀ R hR O x ∈ ball x₀ R ↔ x ∈ ball 0 1 := by
    have hball := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
    have hxmem := congrArg (fun A : Set (Space d) => x ∈ A) hball
    simpa [spatialAffine_apply] using hxmem
  ext ⟨t, x⟩
  change (timeAffine t₀ R s hR t ∈ backwardInterval s t₀ R ∧
      (spatialAffine x₀ R hR O x ∈ D ∧
        spatialAffine x₀ R hR O x ∈ ball x₀ R)) ↔
      (t ∈ Ioo (-1) 0 ∧
        (spatialAffine x₀ R hR O x ∈ D ∧ x ∈ ball 0 1))
  rw [ht t, hx x]

theorem spacetimeAffine_image_centeredCylinder (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (D : Set (Space d)) :
    spacetimeAffine t₀ x₀ R s hR O ''
      (Ioo (-1) 0 ×ˢ ((spatialAffine x₀ R hR O ⁻¹' D) ∩
        ball (0 : Space d) 1)) =
      centeredCylinder s D t₀ x₀ R := by
  rw [← spacetimeAffine_preimage_centeredCylinder t₀ x₀ R s hR O D,
    Set.image_preimage_eq _ (spacetimeAffine t₀ x₀ R s hR O).surjective]

/-- Exact space-time Jacobian on measurable rectangular restrictions. -/
theorem spacetimeAffine_volume_image_prod (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    (volume : Measure (SpaceTime d))
      (spacetimeAffine t₀ x₀ R s hR O '' (I ×ˢ D)) =
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (SpaceTime d)) (I ×ˢ D) := by
  have hprod : spacetimeAffine t₀ x₀ R s hR O '' (I ×ˢ D) =
      (timeAffine t₀ R s hR '' I) ×ˢ (spatialAffine x₀ R hR O '' D) := by
    exact Set.prod_image_image_eq.symm
  rw [hprod, spacetime_volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    timeAffine_volume_image, spatialAffine_volume_image x₀ R hR O D hD]
  calc
    _ = (ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal (R ^ d)) *
        (volume I * volume D) := by ac_rfl
    _ = _ := by
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 1; ring_nf

/-- Exact two-spatial-variable Jacobian on measurable rectangular restrictions. -/
theorem spatialPairAffine_volume_image_prod (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U) :
    (volume : Measure (Space d × Space d))
      (spatialPairAffine x₀ R hR O '' (D ×ˢ U)) =
      ENNReal.ofReal (R ^ (2 * d)) *
        (volume : Measure (Space d × Space d)) (D ×ˢ U) := by
  have hprod : spatialPairAffine x₀ R hR O '' (D ×ˢ U) =
      (spatialAffine x₀ R hR O '' D) ×ˢ (spatialAffine x₀ R hR O '' U) := by
    exact Set.prod_image_image_eq.symm
  rw [hprod, space_pair_volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    spatialAffine_volume_image x₀ R hR O D hD,
    spatialAffine_volume_image x₀ R hR O U hU]
  calc
    _ = (ENNReal.ofReal (R ^ d) * ENNReal.ofReal (R ^ d)) *
        (volume D * volume U) := by ac_rfl
    _ = _ := by
      congr 1
      rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
      congr 1
      rw [← pow_add]
      congr 1; omega

theorem spatialPairAffine_map_volume (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spatialPairAffine x₀ R hR O)
      (volume : Measure (Space d × Space d)) =
      ENNReal.ofReal ((R ^ (2 * d))⁻¹) •
        (volume : Measure (Space d × Space d)) := by
  rw [space_pair_volume_eq_prod]
  change Measure.map (Prod.map (spatialAffine x₀ R hR O)
    (spatialAffine x₀ R hR O))
      ((volume : Measure (Space d)).prod volume) = _
  rw [← Measure.map_prod_map (volume : Measure (Space d))
    (volume : Measure (Space d))
    (spatialAffine x₀ R hR O).continuous.measurable
    (spatialAffine x₀ R hR O).continuous.measurable,
    spatialAffine_map_volume, Measure.prod_smul_right,
    Measure.prod_smul_left, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hR.le _))]
  rw [← mul_inv_rev, ← pow_add]
  rw [show d + d = 2 * d by omega]

theorem spatialPairAffine_symm_map_volume (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spatialPairAffine x₀ R hR O).symm
      (volume : Measure (Space d × Space d)) =
      ENNReal.ofReal (R ^ (2 * d)) •
        (volume : Measure (Space d × Space d)) := by
  rw [space_pair_volume_eq_prod]
  change Measure.map (Prod.map (spatialAffine x₀ R hR O).symm
    (spatialAffine x₀ R hR O).symm)
      ((volume : Measure (Space d)).prod volume) = _
  rw [← Measure.map_prod_map (volume : Measure (Space d))
    (volume : Measure (Space d))
    (spatialAffine x₀ R hR O).symm.continuous.measurable
    (spatialAffine x₀ R hR O).symm.continuous.measurable,
    spatialAffine_symm_map_volume, Measure.prod_smul_right,
    Measure.prod_smul_left, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← pow_add,
    show d + d = 2 * d by omega]

theorem spatialPairAffine_volume_preimage (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    (hA : MeasurableSet A) :
    (volume : Measure (Space d × Space d))
      (spatialPairAffine x₀ R hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ (2 * d))⁻¹) *
        (volume : Measure (Space d × Space d)) A := by
  rw [← Measure.map_apply (spatialPairAffine x₀ R hR O).continuous.measurable hA,
    spatialPairAffine_map_volume]
  rfl

theorem spatialPairAffine_volume_image (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    (hA : MeasurableSet A) :
    (volume : Measure (Space d × Space d))
      (spatialPairAffine x₀ R hR O '' A) =
      ENNReal.ofReal (R ^ (2 * d)) *
        (volume : Measure (Space d × Space d)) A := by
  have h : (Measure.map (spatialPairAffine x₀ R hR O).symm
      (volume : Measure (Space d × Space d))) A =
      (volume : Measure (Space d × Space d))
        ((spatialPairAffine x₀ R hR O).symm ⁻¹' A) :=
    Measure.map_apply (spatialPairAffine x₀ R hR O).symm.continuous.measurable hA
  have heq : (spatialPairAffine x₀ R hR O).symm ⁻¹' A =
      spatialPairAffine x₀ R hR O '' A := by
    ext p
    constructor
    · intro hp
      exact ⟨(spatialPairAffine x₀ R hR O).symm p, hp,
        (spatialPairAffine_inverse x₀ R hR O p).1⟩
    · rintro ⟨q, hq, rfl⟩
      change (spatialPairAffine x₀ R hR O).symm
        (spatialPairAffine x₀ R hR O q) ∈ A
      rw [(spatialPairAffine_inverse x₀ R hR O q).2]
      exact hq
  rw [spatialPairAffine_symm_map_volume] at h
  rw [heq] at h
  exact h.symm

theorem spatialPairAffine_map_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    (hA : MeasurableSet A) :
    Measure.map (spatialPairAffine x₀ R hR O)
      ((volume : Measure (Space d × Space d)).restrict
        (spatialPairAffine x₀ R hR O ⁻¹' A)) =
      ENNReal.ofReal ((R ^ (2 * d))⁻¹) •
        (volume : Measure (Space d × Space d)).restrict A := by
  rw [← Measure.restrict_map (spatialPairAffine x₀ R hR O).continuous.measurable hA,
    spatialPairAffine_map_volume, Measure.restrict_smul]

theorem spatialPairAffine_lintegral_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    (hA : MeasurableSet A) (f : Space d × Space d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f (spatialPairAffine x₀ R hR O p)
      ∂(volume : Measure (Space d × Space d)).restrict
        (spatialPairAffine x₀ R hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ (2 * d))⁻¹) *
        ∫⁻ p, f p ∂(volume : Measure (Space d × Space d)).restrict A := by
  rw [← lintegral_map hf (spatialPairAffine x₀ R hR O).continuous.measurable,
    spatialPairAffine_map_restrict x₀ R hR O A hA,
    lintegral_smul_measure]
  rfl

theorem spatialPairAffine_integral_restrict (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    (hA : MeasurableSet A) (f : Space d × Space d → ℝ) (hf : Measurable f) :
    ∫ p, f (spatialPairAffine x₀ R hR O p)
      ∂(volume : Measure (Space d × Space d)).restrict
        (spatialPairAffine x₀ R hR O ⁻¹' A) =
      (R ^ (2 * d))⁻¹ *
        ∫ p, f p ∂(volume : Measure (Space d × Space d)).restrict A := by
  have hmap := spatialPairAffine_map_restrict x₀ R hR O A hA
  have hfm : AEStronglyMeasurable f
      (Measure.map (spatialPairAffine x₀ R hR O)
        ((volume : Measure (Space d × Space d)).restrict
          (spatialPairAffine x₀ R hR O ⁻¹' A))) :=
    hf.aestronglyMeasurable
  rw [← integral_map (spatialPairAffine x₀ R hR O).continuous.measurable.aemeasurable hfm,
    hmap, integral_smul_measure]
  simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (pow_nonneg hR.le _)]

theorem spatialPairAffine_ae_pull (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    {p : Space d × Space d → Prop}
    (h : ∀ᵐ q ∂(volume : Measure (Space d × Space d)).restrict A, p q) :
    ∀ᵐ q ∂(volume : Measure (Space d × Space d)).restrict
      (spatialPairAffine x₀ R hR O ⁻¹' A),
      p (spatialPairAffine x₀ R hR O q) := by
  have hq : QuasiMeasurePreserving (spatialPairAffine x₀ R hR O)
      (volume : Measure (Space d × Space d)) volume := by
    refine ⟨(spatialPairAffine x₀ R hR O).continuous.measurable.aemeasurable, ?_⟩
    rw [spatialPairAffine_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun q hq => hq)).ae h

theorem spatialPairAffine_ae_push (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d × Space d))
    {p : Space d × Space d → Prop}
    (h : ∀ᵐ q ∂(volume : Measure (Space d × Space d)).restrict
      (spatialPairAffine x₀ R hR O ⁻¹' A), p q) :
    ∀ᵐ q ∂(volume : Measure (Space d × Space d)).restrict A,
      p ((spatialPairAffine x₀ R hR O).symm q) := by
  have hq : QuasiMeasurePreserving (spatialPairAffine x₀ R hR O).symm
      (volume : Measure (Space d × Space d)) volume := by
    refine ⟨(spatialPairAffine x₀ R hR O).symm.continuous.measurable.aemeasurable, ?_⟩
    rw [spatialPairAffine_symm_map_volume]
    exact Measure.smul_absolutelyContinuous
  exact (hq.restrict (fun q hq => by
    change spatialPairAffine x₀ R hR O
      ((spatialPairAffine x₀ R hR O).symm q) ∈ A
    rw [(spatialPairAffine x₀ R hR O).apply_symm_apply]
    exact hq)).ae h

/-- An exterior null set remains null after an arbitrary positive spatial rescaling. -/
theorem spatialAffine_null_image (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (N : Set (Space d))
    (hN : MeasurableSet N) (hnull : (volume : Measure (Space d)) N = 0) :
    (volume : Measure (Space d)) (spatialAffine x₀ R hR O '' N) = 0 := by
  rw [spatialAffine_volume_image x₀ R hR O N hN, hnull, mul_zero]

/-- The open physical cylinder has homogeneous volume exponent `d + 2s`. -/
theorem centeredCylinder_volume (hd : 0 < d) (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) :
    (volume : Measure (SpaceTime d))
      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R) =
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1) := by
  rw [centeredCylinder, backwardInterval, spacetime_volume_eq_prod,
    Measure.prod_prod]
  simp only [Set.univ_inter, Real.volume_Ioo]
  rw [ball_volume_eq_radius_pow hd x₀ hR]
  have ht : t₀ - (t₀ - R ^ (2 * s)) = R ^ (2 * s) := by ring
  rw [ht]
  calc
    _ = (ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal (R ^ d)) *
        (volume : Measure (Space d)) (ball 0 1) := by ac_rfl
    _ = _ := by
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 1; ring_nf

/-- A domain-restricted cylinder has precisely the homogeneous Jacobian
relative to its unit-scale preimage. -/
theorem centeredCylinder_volume_rescaled (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (D : Set (Space d)) (hD : MeasurableSet D) :
    (volume : Measure (SpaceTime d)) (centeredCylinder s D t₀ x₀ R) =
      ENNReal.ofReal (R ^ (d + 2 * s)) *
        (volume : Measure (SpaceTime d))
          (Ioo (-1) 0 ×ˢ ((spatialAffine x₀ R hR O ⁻¹' D) ∩
            ball (0 : Space d) 1)) := by
  have hpre := spacetimeAffine_preimage_centeredCylinder t₀ x₀ R s hR O D
  have him : spacetimeAffine t₀ x₀ R s hR O ''
      (Ioo (-1) 0 ×ˢ ((spatialAffine x₀ R hR O ⁻¹' D) ∩
        ball (0 : Space d) 1)) = centeredCylinder s D t₀ x₀ R := by
    rw [← hpre, Set.image_preimage_eq _
      (spacetimeAffine t₀ x₀ R s hR O).surjective]
  rw [← him]
  exact spacetimeAffine_volume_image_prod t₀ x₀ R s hR O _ _
    ((hD.preimage (spatialAffine x₀ R hR O).continuous.measurable).inter
      measurableSet_ball)

end MathLeanDirichletHeatKernelBounds.Internal
