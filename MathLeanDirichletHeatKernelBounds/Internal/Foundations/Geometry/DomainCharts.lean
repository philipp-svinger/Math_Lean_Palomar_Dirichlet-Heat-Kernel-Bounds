/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Local analytic data for boundary graph charts. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped Topology NNReal

variable {d : ℕ} {α : ℝ} {Ω : Set (Space d)}

/-- A unit normal pointing toward the negative side of a regular defining function.
Its orthogonal hyperplane is exactly the kernel of the defining derivative. -/
theorem exists_oriented_normal (ρ : Space d → ℝ) (z : Space d)
    (hregular : fderiv ℝ ρ z ≠ 0) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧ (fderiv ℝ ρ z) ν < 0 ∧
      ∀ y : Space d, inner ℝ ν y = 0 ↔ (fderiv ℝ ρ z) y = 0 := by
  let v : Space d := (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ ρ z)
  have hv : v ≠ 0 := by
    intro h
    apply hregular
    have heq : (InnerProductSpace.toDual ℝ (Space d)) v = fderiv ℝ ρ z := by
      simp [v]
    rw [h] at heq
    simpa using heq.symm
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(-‖v‖⁻¹) • v, ?_, ?_, ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ hvpos.ne']
  · have hderiv : (fderiv ℝ ρ z) v = ‖v‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply]
      exact real_inner_self_eq_norm_sq v
    rw [map_smul, smul_eq_mul, hderiv]
    nlinarith [inv_pos.mpr hvpos, inv_mul_cancel₀ hvpos.ne']
  · intro y
    have hderiv : (fderiv ℝ ρ z) y = inner ℝ v y := by
      exact (InnerProductSpace.toDual_symm_apply (x := y) (y := fderiv ℝ ρ z)).symm
    rw [hderiv, real_inner_smul_left]
    constructor <;> intro h
    · exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (inv_ne_zero hvpos.ne'))
    · simp [h]

/-- The defining function supplied by the public domain predicate is genuinely C¹
in a neighborhood of each boundary point, with a strict derivative there. -/
theorem IsC1AlphaDomain.exists_local_defining_data
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ R : ℝ, 0 < R ∧ ∃ ρ : Space d → ℝ,
      ContDiffAt ℝ 1 ρ z ∧ ρ z = 0 ∧ fderiv ℝ ρ z ≠ 0 ∧
      (∀ x ∈ ball z R, x ∈ Ω ↔ ρ x < 0) ∧
      HasStrictFDerivAt ρ (fderiv ℝ ρ z) z := by
  obtain ⟨R, hR, ρ, hdiff, hzero, hregular, _, hside⟩ := hΩ.2.2 z hz
  have hzball : z ∈ ball z R := by simpa using hR
  have hlocal : ContDiffAt ℝ 1 ρ z := hdiff.contDiffAt (isOpen_ball.mem_nhds hzball)
  exact ⟨R, hR, ρ, hlocal, hzero, hregular, hside,
    hlocal.hasStrictFDerivAt_fderiv (by decide)⟩

/-- A C¹ boundary defining function has a well-defined inward unit normal,
also in dimension one, where its tangent hyperplane is zero dimensional. -/
theorem IsC1AlphaDomain.exists_local_oriented_normal
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ R : ℝ, 0 < R ∧ ∃ ρ : Space d → ℝ, ∃ ν : Space d,
      ContDiffAt ℝ 1 ρ z ∧ ρ z = 0 ∧ ‖ν‖ = 1 ∧
      (fderiv ℝ ρ z) ν < 0 ∧
      (∀ y : Space d, inner ℝ ν y = 0 ↔ (fderiv ℝ ρ z) y = 0) ∧
      (∀ x ∈ ball z R, x ∈ Ω ↔ ρ x < 0) := by
  obtain ⟨R, hR, ρ, hdiff, hzero, hregular, hside, _⟩ :=
    IsC1AlphaDomain.exists_local_defining_data hΩ z hz
  obtain ⟨ν, hunit, hnegative, hker⟩ := exists_oriented_normal ρ z hregular
  exact ⟨R, hR, ρ, ν, hdiff, hzero, hunit, hnegative, hker, hside⟩

/-- The tangent coordinates at a boundary point are the complete orthogonal
hyperplane. For `d = 1` this is the zero-dimensional subspace. -/
abbrev TangentPlane (ν : Space d) : Submodule ℝ (Space d) := (ℝ ∙ ν)ᗮ

/-- In one spatial dimension a unit normal has no nonzero tangent vectors. -/
theorem tangentPlane_one_eq_bot (ν : Space 1) (hunit : ‖ν‖ = 1) :
    TangentPlane ν = ⊥ := by
  have hν : ν ≠ 0 := by
    intro h
    simp [h] at hunit
  have hfin : Module.finrank ℝ (Space 1) = 1 := by
    simp [Space]
  have hspan : (ℝ ∙ ν) = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero ν hν).mp hfin
  simp [TangentPlane, hspan]

/-- The affine tangent-normal coordinate map, before adding the chart center. -/
def tangentNormalMap (ν : Space d) : TangentPlane ν × ℝ →L[ℝ] Space d :=
  ContinuousLinearMap.coprod (TangentPlane ν).subtypeL
    ((1 : ℝ →L[ℝ] ℝ).smulRight ν)

@[simp] theorem tangentNormalMap_apply (ν : Space d) (p : TangentPlane ν × ℝ) :
    tangentNormalMap ν p = (p.1 : Space d) + p.2 • ν := by
  simp [tangentNormalMap, ContinuousLinearMap.coprod_apply]

theorem definingFunction_chart_hasFDerivAt (ρ : Space d → ℝ) (z ν : Space d)
    (hρ : ContDiffAt ℝ 1 ρ z) :
    HasFDerivAt (fun p : TangentPlane ν × ℝ => ρ (z + tangentNormalMap ν p))
      ((fderiv ℝ ρ z).comp (tangentNormalMap ν)) (0, 0) := by
  have hmap : HasFDerivAt (fun p : TangentPlane ν × ℝ => z + tangentNormalMap ν p)
      (tangentNormalMap ν) (0, 0) := (tangentNormalMap ν).hasFDerivAt.const_add z
  have hρ' : HasFDerivAt ρ (fderiv ℝ ρ z) (z + tangentNormalMap ν (0, 0)) := by
    simpa using (hρ.differentiableAt (by decide)).hasFDerivAt
  simpa only [Function.comp_def] using hρ'.comp (0, 0) hmap

theorem definingFunction_chart_contDiffAt (ρ : Space d → ℝ) (z ν : Space d)
    (hρ : ContDiffAt ℝ 1 ρ z) :
    ContDiffAt ℝ 1 (fun p : TangentPlane ν × ℝ => ρ (z + tangentNormalMap ν p))
      (0, 0) := by
  have hmap : ContDiffAt ℝ 1 (fun p : TangentPlane ν × ℝ =>
      z + tangentNormalMap ν p) (0, 0) := by fun_prop
  have hρ' : ContDiffAt ℝ 1 ρ (z + tangentNormalMap ν (0, 0)) := by
    simpa using hρ
  simpa only [Function.comp_def] using hρ'.comp (0, 0) hmap

/-- The normal derivative of the defining equation in tangent-normal coordinates
is an invertible one-dimensional linear map. -/
theorem definingFunction_chart_normal_invertible (ρ : Space d → ℝ) (z ν : Space d)
    (hρ : ContDiffAt ℝ 1 ρ z) (hν : (fderiv ℝ ρ z) ν ≠ 0) :
    ((fderiv ℝ (fun p : TangentPlane ν × ℝ => ρ (z + tangentNormalMap ν p))
      (0, 0)).comp (.inr ℝ (TangentPlane ν) ℝ)).IsInvertible := by
  let a := (fderiv ℝ ρ z) ν
  have ha : a ≠ 0 := hν
  have hderiv : fderiv ℝ (fun p : TangentPlane ν × ℝ =>
      ρ (z + tangentNormalMap ν p)) (0, 0) =
      (fderiv ℝ ρ z).comp (tangentNormalMap ν) :=
    (definingFunction_chart_hasFDerivAt ρ z ν hρ).fderiv
  have hcomp : ((fderiv ℝ ρ z).comp (tangentNormalMap ν)).comp
      (.inr ℝ (TangentPlane ν) ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight a := by
    ext
    simp [a, tangentNormalMap, ContinuousLinearMap.coprod_apply]
  rw [hderiv, hcomp]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
      ((1 : ℝ →L[ℝ] ℝ).smulRight a)
      ((1 : ℝ →L[ℝ] ℝ).smulRight a⁻¹)
      (by ext; simp [smul_eq_mul, ha])
      (by ext; simp [smul_eq_mul, ha])
  exact ⟨e, rfl⟩

/-- The regular level set of a C¹ defining function is locally a tangent-normal
graph. The sign of the domain is handled separately. -/
theorem definingFunction_exists_implicit_zero_graph (ρ : Space d → ℝ)
    (z ν : Space d) (hρ : ContDiffAt ℝ 1 ρ z)
    (hzero : ρ z = 0) (hν : (fderiv ℝ ρ z) ν ≠ 0)
    (htangent : ∀ y : Space d, inner ℝ ν y = 0 ↔ (fderiv ℝ ρ z) y = 0) :
    ∃ g : TangentPlane ν → ℝ,
      ContDiffAt ℝ 1 g 0 ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      (∀ᶠ p : TangentPlane ν × ℝ in 𝓝 (0, 0),
        ρ (z + tangentNormalMap ν p) = 0 ↔ g p.1 = p.2) := by
  let F : TangentPlane ν × ℝ → ℝ := fun p => ρ (z + tangentNormalMap ν p)
  have hF : ContDiffAt ℝ 1 F (0, 0) :=
    definingFunction_chart_contDiffAt ρ z ν hρ
  have hInv : ((fderiv ℝ F (0, 0)).comp
      (.inr ℝ (TangentPlane ν) ℝ)).IsInvertible :=
    definingFunction_chart_normal_invertible ρ z ν hρ hν
  let g : TangentPlane ν → ℝ := hF.implicitFunction (by decide) hInv
  refine ⟨g, hF.contDiffAt_implicitFunction (by decide) hInv,
    ?_, ?_, ?_⟩
  · exact hF.implicitFunction_apply_self (by decide) hInv
  · have hFderiv : fderiv ℝ F (0, 0) =
        (fderiv ℝ ρ z).comp (tangentNormalMap ν) :=
      (definingFunction_chart_hasFDerivAt ρ z ν hρ).fderiv
    have hhorizontal : (fderiv ℝ F (0, 0)).comp
        (.inl ℝ (TangentPlane ν) ℝ) = 0 := by
      rw [hFderiv]
      ext y
      have hyinner : inner ℝ ν (y : Space d) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      have hy : (fderiv ℝ ρ z) (y : Space d) = 0 := (htangent _).mp hyinner
      simpa [tangentNormalMap, ContinuousLinearMap.coprod_apply] using hy
    have hstrict := hF.hasStrictFDerivAt_implicitFunction (by decide) hInv
    rw [hhorizontal, ContinuousLinearMap.comp_zero, neg_zero] at hstrict
    exact hstrict.hasFDerivAt.fderiv
  · have heventual := hF.eventually_apply_eq_iff_implicitFunction (by decide) hInv
    simpa [F, g, hzero] using heventual

/-- Strict differentiability gives a common neighborhood on which every normal
line is strictly decreasing in the inward coordinate. -/
theorem definingFunction_normal_decreasing (ρ : Space d → ℝ) (z ν : Space d)
    (hstrict : HasStrictFDerivAt ρ (fderiv ℝ ρ z) z)
    (hunit : ‖ν‖ = 1) (hnegative : (fderiv ℝ ρ z) ν < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x₁ x₂ : Space d,
      x₁ ∈ ball z ε → x₂ ∈ ball z ε →
      ∀ r : ℝ, 0 < r → x₂ - x₁ = r • ν → ρ x₂ < ρ x₁ := by
  let a := (fderiv ℝ ρ z) ν
  let c := -a / 2
  have hc : 0 < c := by dsimp [c, a]; linarith
  have hsmall : ∀ᶠ p : Space d × Space d in 𝓝 (z, z),
      ‖ρ p.1 - ρ p.2 - (fderiv ℝ ρ z) (p.1 - p.2)‖ ≤
        c * ‖p.1 - p.2‖ := hstrict.isLittleO.bound hc
  obtain ⟨U, hUopen, hzU, hUsquare⟩ := exists_nhds_square hsmall
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hzU)
  refine ⟨ε, hε, ?_⟩
  intro x₁ x₂ hx₁ hx₂ r hr hdiff
  have hbound := hUsquare (show (x₂, x₁) ∈ U ×ˢ U from
    ⟨hεU hx₂, hεU hx₁⟩)
  change ‖ρ x₂ - ρ x₁ - (fderiv ℝ ρ z) (x₂ - x₁)‖ ≤
    c * ‖x₂ - x₁‖ at hbound
  have hnorm : ‖x₂ - x₁‖ = r := by
    rw [hdiff, norm_smul, hunit, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hlinear : (fderiv ℝ ρ z) (x₂ - x₁) = r * a := by
    rw [hdiff, map_smul, smul_eq_mul]
  rw [hnorm, hlinear, Real.norm_eq_abs] at hbound
  have hle := (abs_le.mp hbound).2
  dsimp [c] at hle
  nlinarith

private theorem exists_box_of_eventually {ν : Space d}
    {P : TangentPlane ν × ℝ → Prop}
    (hP : ∀ᶠ p : TangentPlane ν × ℝ in 𝓝 (0, 0), P p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : TangentPlane ν, ∀ r : ℝ,
      ‖y‖ < δ → |r| < δ → P (y, r) := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨δy, hδy, hball_y⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δr, hδr, hball_r⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min δy δr, lt_min hδy hδr, ?_⟩
  intro y r hy hr
  apply hst
  constructor
  · apply hball_y
    simpa only [mem_ball, dist_zero_right] using lt_of_lt_of_le hy (min_le_left _ _)
  · apply hball_r
    simpa only [mem_ball, Real.dist_eq, sub_zero] using lt_of_lt_of_le hr (min_le_right _ _)

private theorem tangentNormalMap_ball (z ν : Space d) (hunit : ‖ν‖ = 1)
    (y : TangentPlane ν) (r η : ℝ) (hy : ‖y‖ < η) (hr : |r| < η) :
    z + tangentNormalMap ν (y, r) ∈ ball z (2 * η) := by
  have hnorm : ‖r • ν‖ = |r| := by
    rw [norm_smul, hunit, mul_one, Real.norm_eq_abs]
  have hbound : ‖(y : Space d) + r • ν‖ < 2 * η := by
    calc
      ‖(y : Space d) + r • ν‖ ≤ ‖(y : Space d)‖ + ‖r • ν‖ := norm_add_le _ _
      _ = ‖y‖ + |r| := by simp [hnorm]
      _ < 2 * η := by linarith
  simpa [mem_ball, dist_eq_norm, tangentNormalMap] using hbound

/-- Every boundary point of the public domain has a C¹ tangent-normal graph
whose upper side is exactly the domain on a genuine coordinate box. -/
theorem IsC1AlphaDomain.exists_graphChart_basic_with_definingData
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ g : TangentPlane ν → ℝ,
        ContDiffAt ℝ 1 g 0 ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
        (∀ y : TangentPlane ν, ‖y‖ < δ →
          ∀ r : ℝ, |r| < δ →
            (z + tangentNormalMap ν (y, r) ∈ Ω ↔ g y < r)) ∧
        (∃ R : ℝ, 0 < R ∧ ∃ ρ : Space d → ℝ,
          ContDiffOn ℝ 1 ρ (ball z R) ∧
          (∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ ρ) (ball z R)) ∧
          (fderiv ℝ ρ z) ν < 0 ∧
          (∀ y : TangentPlane ν, ‖y‖ < δ →
            z + tangentNormalMap ν (y, g y) ∈ ball z R) ∧
          (∀ y : TangentPlane ν, ‖y‖ < δ →
            ρ (z + tangentNormalMap ν (y, g y)) = 0)) := by
  obtain ⟨R, hR, ρ, hρOn, hzero, hregular, hHolder, hside⟩ := hΩ.2.2 z hz
  have hρ : ContDiffAt ℝ 1 ρ z :=
    hρOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨ν, hunit, hnegative, htangent⟩ := exists_oriented_normal ρ z hregular
  obtain ⟨g, hgC, hgzero, hgderiv, hzeroGraph⟩ :=
    definingFunction_exists_implicit_zero_graph ρ z ν hρ hzero hnegative.ne htangent
  obtain ⟨ε, hε, hdecreasing⟩ := definingFunction_normal_decreasing ρ z ν
    (hρ.hasStrictFDerivAt_fderiv (by decide)) hunit hnegative
  obtain ⟨η₀, hη₀, hzeroBox⟩ := exists_box_of_eventually hzeroGraph
  let η := min ε (min R η₀) / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have h2ε : 2 * η < ε := by
    dsimp [η]
    have hle := min_le_left ε (min R η₀)
    linarith
  have h2R : 2 * η < R := by
    dsimp [η]
    have hle₁ := min_le_right ε (min R η₀)
    have hle₂ := min_le_left R η₀
    linarith
  have hη₀' : η < η₀ := by
    dsimp [η]
    have hle₁ := min_le_right ε (min R η₀)
    have hle₂ := min_le_right R η₀
    linarith
  have hgnear : ∀ᶠ y : TangentPlane ν in 𝓝 0, |g y| < η := by
    have hball : ball (0 : ℝ) η ∈ 𝓝 (g 0) := by
      rw [hgzero]
      exact Metric.ball_mem_nhds 0 hη
    have h := hgC.continuousAt.tendsto.eventually hball
    filter_upwards [h] with y hy
    simpa [mem_ball, Real.dist_eq, hgzero] using hy
  obtain ⟨δ₀, hδ₀, hball_g⟩ := Metric.mem_nhds_iff.mp hgnear
  let δ := min η δ₀
  have hδ : 0 < δ := lt_min hη hδ₀
  refine ⟨ν, hunit, δ, hδ, g, hgC, hgzero, hgderiv, ?_, R, hR, ρ, hρOn,
    hHolder, hnegative, ?_, ?_⟩
  · intro y hy r hr
    have hyη : ‖y‖ < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hrη : |r| < η := lt_of_lt_of_le hr (min_le_left _ _)
    have hgη : |g y| < η := hball_g (by
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hy (min_le_right _ _))
    let x := z + tangentNormalMap ν (y, r)
    let xg := z + tangentNormalMap ν (y, g y)
    have hxε : x ∈ ball z ε :=
      (ball_subset_ball (le_of_lt h2ε))
        (tangentNormalMap_ball z ν hunit y r η hyη hrη)
    have hxgε : xg ∈ ball z ε :=
      (ball_subset_ball (le_of_lt h2ε))
        (tangentNormalMap_ball z ν hunit y (g y) η hyη hgη)
    have hxR : x ∈ ball z R := by
      have h := tangentNormalMap_ball z ν hunit y r η hyη hrη
      exact (ball_subset_ball (le_of_lt h2R)) h
    have hroot : ρ xg = 0 := by
      exact (hzeroBox y (g y) (lt_trans hyη hη₀') (lt_trans hgη hη₀')).2 rfl
    have hdiff (r₁ r₂ : ℝ) :
        (z + tangentNormalMap ν (y, r₂)) - (z + tangentNormalMap ν (y, r₁)) =
          (r₂ - r₁) • ν := by
      simp [tangentNormalMap, sub_smul]
    have hmono (r₁ r₂ : ℝ) (hr₁ : |r₁| < η) (hr₂ : |r₂| < η)
        (hlt : r₁ < r₂) :
        ρ (z + tangentNormalMap ν (y, r₂)) <
          ρ (z + tangentNormalMap ν (y, r₁)) := by
      apply hdecreasing _ _
        ((ball_subset_ball (le_of_lt h2ε))
          (tangentNormalMap_ball z ν hunit y r₁ η hyη hr₁))
        ((ball_subset_ball (le_of_lt h2ε))
          (tangentNormalMap_ball z ν hunit y r₂ η hyη hr₂))
        (r₂ - r₁) (sub_pos.mpr hlt) (hdiff r₁ r₂)
    constructor
    · intro hxΩ
      have hxneg : ρ x < 0 := (hside x hxR).mp hxΩ
      by_contra hnot
      have hle : r ≤ g y := le_of_not_gt hnot
      rcases eq_or_lt_of_le hle with heq | hlt
      · subst r
        rw [hroot] at hxneg
        exact (lt_irrefl _ hxneg)
      · have hpos := hmono r (g y) hrη hgη hlt
        change ρ xg < ρ x at hpos
        rw [hroot] at hpos
        linarith
    · intro hgr
      have hneg := hmono (g y) r hgη hrη hgr
      change ρ x < ρ xg at hneg
      rw [hroot] at hneg
      exact (hside x hxR).mpr hneg
  · intro y hy
    have hyη : ‖y‖ < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hgη : |g y| < η := hball_g (by
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hy (min_le_right _ _))
    exact (ball_subset_ball (le_of_lt h2R))
      (tangentNormalMap_ball z ν hunit y (g y) η hyη hgη)
  · intro y hy
    have hyη : ‖y‖ < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hgη : |g y| < η := hball_g (by
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hy (min_le_right _ _))
    exact (hzeroBox y (g y) (lt_trans hyη hη₀') (lt_trans hgη hη₀')).2 rfl

/-- The basic graph chart without its defining-function provenance. -/
theorem IsC1AlphaDomain.exists_graphChart_basic
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ ν : Space d, ‖ν‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ g : TangentPlane ν → ℝ,
        ContDiffAt ℝ 1 g 0 ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
        (∀ y : TangentPlane ν, ‖y‖ < δ →
          ∀ r : ℝ, |r| < δ →
            (z + tangentNormalMap ν (y, r) ∈ Ω ↔ g y < r)) := by
  obtain ⟨ν, hunit, δ, hδ, g, hgC, hgzero, hgderiv, hside, _⟩ :=
    IsC1AlphaDomain.exists_graphChart_basic_with_definingData hΩ z hz
  exact ⟨ν, hunit, δ, hδ, g, hgC, hgzero, hgderiv, hside⟩

/-- A local C¹ graph chart whose vertical upper side is precisely the domain.
The tangent plane is the orthogonal complement of the unit normal, including
the zero-dimensional case. -/
structure LipschitzGraphChart (Ω : Set (Space d)) (z : Space d) where
  normal : Space d
  normal_unit : ‖normal‖ = 1
  radius : ℝ
  radius_pos : 0 < radius
  graph : TangentPlane normal → ℝ
  graph_zero : graph 0 = 0
  graph_deriv_zero : fderiv ℝ graph 0 = 0
  graph_contDiffOn : ContDiffOn ℝ 1 graph (ball 0 radius)
  graph_lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K graph (ball 0 radius)
  graph_derivative_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ y ∈ ball (0 : TangentPlane normal) radius, ‖fderiv ℝ graph y‖ ≤ M
  mem_iff : ∀ y : TangentPlane normal, ‖y‖ < radius →
    ∀ r : ℝ, |r| < radius →
      (z + tangentNormalMap normal (y, r) ∈ Ω ↔ graph y < r)

/-- The quantitative Hölder bound for the graph derivative. -/
structure C1AlphaGraphChart (α : ℝ) (Ω : Set (Space d)) (z : Space d)
    extends LipschitzGraphChart Ω z where
  graph_holder : ∃ C : ℝ≥0,
    ∀ y ∈ ball (0 : TangentPlane normal) radius,
      ∀ y' ∈ ball (0 : TangentPlane normal) radius,
        ‖fderiv ℝ graph y - fderiv ℝ graph y'‖ ≤ (C : ℝ) * dist y y' ^ α

/-- The local graph chart retains the defining function and its Hölder datum. -/
theorem IsC1AlphaDomain.exists_graphChart_with_definingData
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ c : LipschitzGraphChart Ω z, ∃ R : ℝ, 0 < R ∧
      ∃ ρ : Space d → ℝ,
        ContDiffOn ℝ 1 ρ (ball z R) ∧
        (∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ ρ) (ball z R)) ∧
        (fderiv ℝ ρ z) c.normal < 0 ∧
        (∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
          z + tangentNormalMap c.normal (y, c.graph y) ∈ ball z R) ∧
        (∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
          ρ (z + tangentNormalMap c.normal (y, c.graph y)) = 0) := by
  obtain ⟨ν, hunit, δ₀, hδ₀, g, hgC, hgzero, hgderiv, hside,
    R, hR, ρ, hρOn, hHolder, hnegative, hmap, hroot⟩ :=
    IsC1AlphaDomain.exists_graphChart_basic_with_definingData hΩ z hz
  obtain ⟨K, s, hs, hLip⟩ := hgC.exists_lipschitzOnWith
  have hCnear : ∀ᶠ y : TangentPlane ν in 𝓝 0, ContDiffAt ℝ 1 g y :=
    hgC.eventually (by decide)
  have hDnear : ∀ᶠ y : TangentPlane ν in 𝓝 0, ‖fderiv ℝ g y‖ < 1 := by
    have hball : ball (0 : TangentPlane ν →L[ℝ] ℝ) (1 : ℝ) ∈ 𝓝 (fderiv ℝ g 0) := by
      rw [hgderiv]
      exact Metric.ball_mem_nhds (0 : TangentPlane ν →L[ℝ] ℝ)
        (show 0 < (1 : ℝ) by norm_num)
    have h := (hgC.continuousAt_fderiv (by decide)).tendsto.eventually hball
    filter_upwards [h] with y hy
    have hdist : dist (fderiv ℝ g y) (0 : TangentPlane ν →L[ℝ] ℝ) =
        ‖fderiv ℝ g y‖ := dist_zero_right (fderiv ℝ g y)
    simpa only [mem_ball, hdist] using hy
  obtain ⟨δ₁, hδ₁, hball_s⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ₂, hδ₂, hball_good⟩ := Metric.mem_nhds_iff.mp (hCnear.and hDnear)
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  refine ⟨{
    normal := ν
    normal_unit := hunit
    radius := δ
    radius_pos := hδ
    graph := g
    graph_zero := hgzero
    graph_deriv_zero := hgderiv
    graph_contDiffOn := ?_
    graph_lipschitz := ?_
    graph_derivative_bound := ?_
    mem_iff := ?_ }, R, hR, ρ, hρOn, hHolder, hnegative, ?_, ?_⟩
  · rw [isOpen_ball.contDiffOn_iff]
    intro y hy
    have hyn : ‖y‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy
    exact (hball_good (by
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hyn (le_trans (min_le_right _ _) (min_le_right _ _)))).1
  · refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro y hy y' hy'
    have hyn : ‖y‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy
    have hy'n : ‖y'‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy'
    apply hLip.dist_le_mul y ?_ y' ?_
    · apply hball_s
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hyn (le_trans (min_le_right _ _) (min_le_left _ _))
    · apply hball_s
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hy'n (le_trans (min_le_right _ _) (min_le_left _ _))
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    have hyn : ‖y‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy
    exact le_of_lt (hball_good (by
      simpa only [mem_ball, dist_zero_right] using
        lt_of_lt_of_le hyn (le_trans (min_le_right _ _) (min_le_right _ _)))).2
  · intro y hy r hr
    exact hside y (lt_of_lt_of_le hy (min_le_left _ _)) r
      (lt_of_lt_of_le hr (min_le_left _ _))
  · intro y hy
    have hyn : ‖y‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy
    exact hmap y (lt_of_lt_of_le hyn (min_le_left _ _))
  · intro y hy
    have hyn : ‖y‖ < δ := by simpa only [mem_ball, dist_zero_right] using hy
    exact hroot y (lt_of_lt_of_le hyn (min_le_left _ _))

/-- A chart on the public C¹,α domain, with finite derivative and Lipschitz
bounds on a smaller box. -/
theorem IsC1AlphaDomain.exists_graphChart
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    Nonempty (LipschitzGraphChart Ω z) := by
  obtain ⟨c, _⟩ := IsC1AlphaDomain.exists_graphChart_with_definingData hΩ z hz
  exact ⟨c⟩

end MathLeanDirichletHeatKernelBounds.Internal
