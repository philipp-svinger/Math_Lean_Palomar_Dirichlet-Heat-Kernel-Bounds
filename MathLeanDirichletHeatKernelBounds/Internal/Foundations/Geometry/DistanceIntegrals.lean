/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Buffered boundary strips and local integrals of negative distance powers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory
open scoped NNReal

variable {d : ℕ} {Ω : Set (Space d)}

/-- Fubini's formula for a strip of constant vertical thickness above a
measurable graph, with an arbitrary measurable horizontal base. -/
theorem volume_vertical_strip {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (g : E → ℝ) (hg : Measurable g)
    (A : Set E) (hA : MeasurableSet A) (H : ℝ) :
    (μ.prod volume) {p : E × ℝ | p.1 ∈ A ∧ g p.1 < p.2 ∧ p.2 < g p.1 + H} =
      μ A * ENNReal.ofReal H := by
  classical
  have hm : MeasurableSet {p : E × ℝ |
      p.1 ∈ A ∧ g p.1 < p.2 ∧ p.2 < g p.1 + H} :=
    (hA.preimage measurable_fst).inter
      ((measurableSet_lt (hg.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hg.comp measurable_fst).add_const H)))
  rw [Measure.prod_apply hm]
  have hf (y : E) :
      (volume : Measure ℝ) (Prod.mk y ⁻¹'
        {p : E × ℝ | p.1 ∈ A ∧ g p.1 < p.2 ∧ p.2 < g p.1 + H}) =
      A.indicator (fun _ => ENNReal.ofReal H) y := by
    by_cases hy : y ∈ A
    · have heq : Prod.mk y ⁻¹' {p : E × ℝ |
          p.1 ∈ A ∧ g p.1 < p.2 ∧ p.2 < g p.1 + H} = Ioo (g y) (g y + H) := by
        ext r
        simp [hy]
      rw [heq, Real.volume_Ioo]
      simp [hy]
    · simp [hy]
  simp_rw [hf]
  rw [lintegral_indicator hA, lintegral_const]
  simp [mul_comm]

/-- Affine orthogonal coordinates preserve Euclidean volume, identified
explicitly with tangent-plane volume times real volume. -/
theorem tangentNormalCoordinates_measurePreserving (z ν : Space d) (hν : ‖ν‖ = 1) :
    MeasurePreserving
      (fun q => WithLp.ofLp ((tangentNormalIsometry ν hν).symm (q - z)))
      volume ((volume : Measure (TangentPlane ν)).prod (volume : Measure ℝ)) := by
  have h := (WithLp.volume_preserving_ofLp (TangentPlane ν) ℝ).comp
    ((tangentNormalIsometry ν hν).symm.measurePreserving.comp
      (measurePreserving_add_left (volume : Measure (Space d)) (-z)))
  simpa only [Function.comp_def, sub_eq_neg_add, Measure.volume_eq_prod] using h

/-- The tangent dimension is `d - 1`, including dimension zero when `d = 1`. -/
theorem tangentPlane_finrank (ν : Space d) (hν : ‖ν‖ = 1) :
    Module.finrank ℝ (TangentPlane ν) = d - 1 := by
  have hne : ν ≠ 0 := by intro h; simp [h] at hν
  have h := (ℝ ∙ ν).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne] at h
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [hd] at h
  change Module.finrank ℝ (↥(ℝ ∙ ν)ᗮ) = d - 1
  omega

/-- Integrating a negative power of the graph height uses only vertical
translation and Fubini. The strict inequality `ε < 1` is precisely the
one-dimensional integrability condition at height zero. -/
theorem integral_vertical_neg_rpow {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (g : E → ℝ) (hg : Measurable g)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ⊤)
    (H ε : ℝ) (hH : 0 < H) (hε : ε < 1) :
    Integrable (fun p : E × ℝ => A.indicator (fun _ => (1 : ℝ)) p.1 *
      (Ioo 0 H).indicator (fun t : ℝ => t ^ (-ε)) (p.2 - g p.1)) (μ.prod volume) ∧
    (∫ p : E × ℝ, A.indicator (fun _ => (1 : ℝ)) p.1 *
      (Ioo 0 H).indicator (fun t : ℝ => t ^ (-ε)) (p.2 - g p.1) ∂(μ.prod volume)) =
      μ.real A * (H ^ (1 - ε) / (1 - ε)) := by
  let a : E → ℝ := A.indicator (fun _ => 1)
  let b : ℝ → ℝ := (Ioo 0 H).indicator (fun t => t ^ (-ε))
  have ha : Integrable a μ := (integrable_indicator_iff hA).2
    (integrableOn_const hAfin)
  have hb : Integrable b volume := (integrable_indicator_iff measurableSet_Ioo).2
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hH).2 (by linarith : -1 < -ε))
  have hab := ha.mul_prod hb
  have hp : MeasurePreserving (fun p : E × ℝ => (p.1, p.2 - g p.1))
      (μ.prod volume) (μ.prod volume) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun y r => r - g y)
      (measurable_snd.sub (hg.comp measurable_fst))
    exact Filter.Eventually.of_forall fun y => (measurePreserving_sub_right volume (g y)).map_eq
  refine ⟨hp.integrable_comp_of_integrable hab, ?_⟩
  have heq : (∫ p : E × ℝ, a p.1 * b (p.2 - g p.1) ∂(μ.prod volume)) =
      ∫ p : E × ℝ, a p.1 * b p.2 ∂(μ.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : E × ℝ => a p.1 * b p.2)
        (Measure.map (fun p : E × ℝ => (p.1, p.2 - g p.1)) (μ.prod volume)) := by
      rw [hp.map_eq]
      exact hab.aestronglyMeasurable
    simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable hm).symm
  change (∫ p : E × ℝ, a p.1 * b (p.2 - g p.1) ∂(μ.prod volume)) = _
  rw [heq, integral_prod_mul]
  have hai : ∫ y, a y ∂μ = μ.real A := by simp [a, integral_indicator hA]
  have hbi : ∫ t, b t = H ^ (1 - ε) / (1 - ε) := by
    rw [show b = (Ioo 0 H).indicator (fun t : ℝ => t ^ (-ε)) from rfl,
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hH.le,
      integral_rpow (Or.inl (by linarith : -1 < -ε))]
    rw [Real.zero_rpow (by linarith : -ε + 1 ≠ 0)]
    simp [sub_eq_add_neg, add_comm]
  rw [hai, hbi]

/-- On the buffered part of a graph patch, a point in a distance strip lies
in a vertical strip of controlled height above the graph. -/
theorem LipschitzGraphChart.boundary_strip_vertical_gap
    {z : Space d} (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal)
    (hy : ‖y‖ < c.radius / (4 * (1 + (K : ℝ))))
    (r h : ℝ) (hr : |r| < c.radius / 4)
    (hmem : z + tangentNormalMap c.normal (y, r) ∈ Ω)
    (hstrip : boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) < h) :
    0 < r - c.graph y ∧ r - c.graph y < (2 + (K : ℝ)) * h := by
  have hden : 0 < 4 * (1 + (K : ℝ)) := by positivity
  have hylarge : ‖y‖ < c.radius := by
    have hs := (lt_div_iff₀ hden).mp hy
    nlinarith [c.radius_pos, K.coe_nonneg, norm_nonneg y]
  have hrlarge : |r| < c.radius := by linarith [c.radius_pos]
  have hinside : c.graph y < r := (c.mem_iff y hylarge r hrlarge).mp hmem
  have hcomp := c.boundaryDistance_comparison_on_box K hK y hy r hr hinside
  refine ⟨sub_pos.mpr hinside, ?_⟩
  have hfactor : 0 < 2 + (K : ℝ) := by positivity
  simpa only [mul_comm] using
    (div_lt_iff₀ hfactor).mp (lt_of_le_of_lt hcomp.1 hstrip)

/-- Boundary-layer volume on a buffered graph patch. The coefficient is fixed
before the moving center, radius, and strip thickness. The stronger statement
allows every positive thickness (in particular `h ≤ R`). -/
theorem LipschitzGraphChart.boundary_strip_volume
    {z : Space d} (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (x : Space d) (R h : ℝ) (hR : 0 < R) (_hh : 0 < h)
    (hbuffer : dist x z + R ≤ c.radius / (4 * (1 + (K : ℝ)))) :
    (volume : Measure (Space d))
      {q | q ∈ Ω ∩ ball x R ∧ boundaryDistance Ω q < h} ≤
      ENNReal.ofReal ((2 + (K : ℝ)) * R ^ (d - 1) * h) *
        (volume : Measure (TangentPlane c.normal)) (ball 0 1) := by
  classical
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hf := tangentNormalCoordinates_measurePreserving z c.normal c.normal_unit
  have hcoord (q : Space d) : q = z + tangentNormalMap c.normal (f q) := by
    have ht := tangentNormalIsometry_apply c.normal c.normal_unit (f q)
    have he : e (WithLp.toLp 2 (f q)) = q - z := by simp [f]
    rw [he] at ht
    rw [← ht]
    abel
  let g : TangentPlane c.normal → ℝ :=
    (ball 0 c.radius).piecewise c.graph (fun _ => 0)
  have hg : Measurable g :=
    c.graph_contDiffOn.continuousOn.measurable_piecewise
      continuousOn_const isOpen_ball.measurableSet
  let T : Set (TangentPlane c.normal × ℝ) :=
    {p | p.1 ∈ ball (f x).1 R ∧ g p.1 < p.2 ∧ p.2 < g p.1 + (2 + (K : ℝ)) * h}
  have hT : MeasurableSet T :=
    (isOpen_ball.measurableSet.preimage measurable_fst).inter
      ((measurableSet_lt (hg.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((hg.comp measurable_fst).add_const ((2 + (K : ℝ)) * h))))
  have hsub : {q | q ∈ Ω ∩ ball x R ∧ boundaryDistance Ω q < h} ⊆ f ⁻¹' T := by
    intro q hq
    have hqx : dist q x < R := hq.1.2
    have hqz : dist q z < c.radius / (4 * (1 + (K : ℝ))) := by
      have ht := dist_triangle q x z
      linarith
    have hnorm := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
      (f q).1 0 (f q).2 0
    have hdist : dist (tangentNormalMap c.normal (f q))
        (tangentNormalMap c.normal (0, 0)) = dist q z := by
      conv_rhs => rw [hcoord q]
      simp [tangentNormalMap_apply]
    simp only [sub_zero] at hnorm
    rw [hdist] at hnorm
    have hy := lt_of_le_of_lt hnorm.1 hqz
    have hb : c.radius / (4 * (1 + (K : ℝ))) ≤ c.radius / 4 := by
      apply div_le_div_of_nonneg_left c.radius_pos.le (by norm_num)
      nlinarith [K.coe_nonneg]
    have hr : |(f q).2| < c.radius / 4 := (hnorm.2.trans_lt hqz).trans_le hb
    have hylarge : (f q).1 ∈ ball 0 c.radius := by
      simp only [mem_ball, dist_zero_right]
      exact hy.trans_le (hb.trans (by linarith [c.radius_pos]))
    have hgap := c.boundary_strip_vertical_gap K hK (f q).1 hy (f q).2 h hr
      (by rw [← hcoord]; exact hq.1.1) (by rw [← hcoord]; exact hq.2)
    have hproj := (tangentNormalMap_coordinate_bounds c.normal c.normal_unit
      (f q).1 (f x).1 (f q).2 (f x).2).1
    have hdistx : dist (tangentNormalMap c.normal (f q))
        (tangentNormalMap c.normal (f x)) = dist q x := by
      conv_rhs => rw [hcoord q, hcoord x]
      exact (dist_add_left _ _ _).symm
    rw [hdistx] at hproj
    change (f q).1 ∈ ball (f x).1 R ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mem_ball, dist_eq_norm] using hproj.trans_lt hqx
    · simpa only [g, piecewise_eq_of_mem _ _ _ hylarge] using sub_pos.mp hgap.1
    · dsimp [g]
      rw [piecewise_eq_of_mem _ _ _ hylarge]
      linarith [hgap.2]
  calc
    (volume : Measure (Space d))
        {q | q ∈ Ω ∩ ball x R ∧ boundaryDistance Ω q < h} ≤ volume (f ⁻¹' T) :=
      measure_mono hsub
    _ = ((volume : Measure (TangentPlane c.normal)).prod volume) T :=
      hf.measure_preimage hT.nullMeasurableSet
    _ = (volume : Measure (TangentPlane c.normal)) (ball (f x).1 R) *
        ENNReal.ofReal ((2 + (K : ℝ)) * h) :=
      volume_vertical_strip volume g hg _ isOpen_ball.measurableSet _
    _ = ENNReal.ofReal ((2 + (K : ℝ)) * R ^ (d - 1) * h) *
        (volume : Measure (TangentPlane c.normal)) (ball 0 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ hR, tangentPlane_finrank c.normal c.normal_unit]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 + (K : ℝ)) * R ^ (d - 1)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + (K : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + (K : ℝ))]
      ring

/-- If the center is at least two radii from the exterior, the negative distance
weight is integrable on the local domain and satisfies the expected local bound. -/
theorem integral_boundaryDistance_neg_rpow_interior
    (hd : 0 < d) (Ω : Set (Space d)) (hopen : IsOpen Ω) (x : Space d) (R ε : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hcenter : 2 * R ≤ boundaryDistance Ω x) :
    IntegrableOn (fun y => boundaryDistance Ω y ^ (-ε)) (Ω ∩ ball x R) volume ∧
    ∫ y in Ω ∩ ball x R, boundaryDistance Ω y ^ (-ε) ∂volume ≤
      (boundaryDistance Ω x / 2) ^ (-ε) * R ^ d *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1) := by
  let S := Ω ∩ ball x R
  let D := boundaryDistance Ω x
  have hD : 0 < D := by dsimp [D]; linarith
  have hhalf : 0 < D / 2 := by positivity
  have hlow : ∀ y ∈ S, D / 2 ≤ boundaryDistance Ω y := by
    intro y hy
    have hdist : dist x y < R := by simpa [dist_comm] using hy.2
    have h := boundaryDistance_le_add_dist Ω x y
    dsimp [D]
    linarith
  have hweight : ∀ y ∈ S, boundaryDistance Ω y ^ (-ε) ≤ (D / 2) ^ (-ε) := by
    intro y hy
    exact Real.rpow_le_rpow_of_nonpos hhalf (hlow y hy) (by linarith)
  have hSfin : (volume : Measure (Space d)) S < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top
  have hmeas : Measurable (fun y : Space d => boundaryDistance Ω y ^ (-ε)) := by
    have hm : Measurable (fun y : Space d => boundaryDistance Ω y) :=
      (continuous_infDist_pt Ωᶜ).measurable
    have heq : (fun y : Space d => boundaryDistance Ω y ^ (-ε)) =
        fun y => if boundaryDistance Ω y = 0 then 0 else
          Real.exp (Real.log (boundaryDistance Ω y) * (-ε)) := by
      funext y
      by_cases hy : boundaryDistance Ω y = 0
      · simp [hy, Real.zero_rpow (neg_ne_zero.mpr hε.ne')]
      · have hpos : 0 < boundaryDistance Ω y :=
          lt_of_le_of_ne (boundaryDistance_nonneg Ω y) (Ne.symm hy)
        simp only [hy, ↓reduceIte, Real.rpow_def_of_pos hpos]
    rw [heq]
    exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
      (Real.continuous_exp.measurable.comp (hm.log.mul measurable_const))
  have hint : IntegrableOn (fun y => boundaryDistance Ω y ^ (-ε)) S volume := by
    apply IntegrableOn.of_bound hSfin hmeas.aestronglyMeasurable.restrict ((D / 2) ^ (-ε))
    filter_upwards [ae_restrict_mem (hopen.measurableSet.inter isOpen_ball.measurableSet)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (boundaryDistance_nonneg Ω y) _)]
    exact hweight y hy
  have hconst : IntegrableOn (fun _ : Space d => (D / 2) ^ (-ε)) S volume :=
    integrableOn_const hSfin.ne
  have hbound : ∫ y in S, boundaryDistance Ω y ^ (-ε) ∂volume ≤
      (D / 2) ^ (-ε) * (volume : Measure (Space d)).real S := by
    calc
      ∫ y in S, boundaryDistance Ω y ^ (-ε) ∂volume ≤
          ∫ _y in S, (D / 2) ^ (-ε) ∂volume :=
        setIntegral_mono_on hint hconst
          (hopen.measurableSet.inter isOpen_ball.measurableSet) hweight
      _ = (D / 2) ^ (-ε) * (volume : Measure (Space d)).real S := by
        simp [mul_comm]
  refine ⟨hint, ?_⟩
  have hvol : (volume : Measure (Space d)).real S ≤
      R ^ d * (volume : Measure (Space d)).real (ball (0 : Space d) 1) := by
    exact (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono inter_subset_right)).trans_eq
      (ball_volume_real_eq_radius_pow hd x hR)
  have hnonneg : 0 ≤ (D / 2) ^ (-ε) := Real.rpow_nonneg hhalf.le _
  exact hbound.trans (by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hvol hnonneg])

/-- The interior case in the same maximum-distance form required by the local
distance-integral estimate. -/
theorem integral_boundaryDistance_neg_rpow_interior_max
    (hd : 0 < d) (Ω : Set (Space d)) (hopen : IsOpen Ω)
    (x : Space d) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hcenter : 2 * R ≤ boundaryDistance Ω x) :
    IntegrableOn (fun y => boundaryDistance Ω y ^ (-ε)) (Ω ∩ ball x R) volume ∧
    ∫ y in Ω ∩ ball x R, boundaryDistance Ω y ^ (-ε) ∂volume ≤
      ((2 : ℝ) ^ ε * (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
        R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
  obtain ⟨hint, hbound⟩ :=
    integral_boundaryDistance_neg_rpow_interior hd Ω hopen x R ε hR hε hcenter
  refine ⟨hint, ?_⟩
  have hD : 0 ≤ boundaryDistance Ω x := boundaryDistance_nonneg Ω x
  have hpow : (boundaryDistance Ω x / 2) ^ (-ε) =
      (2 : ℝ) ^ ε * boundaryDistance Ω x ^ (-ε) := by
    rw [Real.div_rpow hD (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    ring
  calc
    ∫ y in Ω ∩ ball x R, boundaryDistance Ω y ^ (-ε) ∂volume ≤
        (boundaryDistance Ω x / 2) ^ (-ε) * R ^ d *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1) := hbound
    _ = ((2 : ℝ) ^ ε * (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
        R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
      rw [hpow, max_eq_right (by linarith : R ≤ boundaryDistance Ω x)]
      ring

/-- Direct vertical integration of the boundary case in a buffered chart.
No distance-integral or potential-estimate theorem is an input. -/
theorem LipschitzGraphChart.integral_boundaryDistance_neg_rpow_near
    {z : Space d} (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius)) (hopen : IsOpen Ω)
    (x : Space d) (R ε : ℝ) (hR : 0 < R) (hε : ε ∈ Ioo 0 1)
    (hbuffer : dist x z + R ≤ c.radius / (4 * (1 + (K : ℝ))))
    (hnear : boundaryDistance Ω x ≤ 2 * R) :
    IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume ∧
    ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
      (2 + (K : ℝ)) ^ ε *
        ((R ^ (d - 1) * (volume : Measure (TangentPlane c.normal)).real (ball 0 1)) *
          ((3 * (2 + (K : ℝ)) * R) ^ (1 - ε) / (1 - ε))) := by
  classical
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hf := tangentNormalCoordinates_measurePreserving z c.normal c.normal_unit
  have hcoord (q : Space d) : q = z + tangentNormalMap c.normal (f q) := by
    have ht := tangentNormalIsometry_apply c.normal c.normal_unit (f q)
    have he : e (WithLp.toLp 2 (f q)) = q - z := by simp [f]
    rw [he] at ht
    rw [← ht]
    abel
  let g : TangentPlane c.normal → ℝ :=
    (ball 0 c.radius).piecewise c.graph (fun _ => 0)
  have hg : Measurable g :=
    c.graph_contDiffOn.continuousOn.measurable_piecewise
      continuousOn_const isOpen_ball.measurableSet
  let A := ball (f x).1 R
  let H := 3 * (2 + (K : ℝ)) * R
  let F : TangentPlane c.normal × ℝ → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) p.1 *
      (Ioo 0 H).indicator (fun t : ℝ => t ^ (-ε)) (p.2 - g p.1)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨hFi, hFval⟩ := integral_vertical_neg_rpow volume g hg A
    isOpen_ball.measurableSet measure_ball_lt_top.ne H ε hH hε.2
  have hFnonneg (p) : 0 ≤ F p := by
    dsimp [F]
    apply mul_nonneg
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact indicator_nonneg (s := Ioo 0 H) (fun t ht => Real.rpow_nonneg ht.1.le _) _
  have hpoint : ∀ q ∈ Ω ∩ ball x R,
      boundaryDistance Ω q ^ (-ε) ≤ (2 + (K : ℝ)) ^ ε * F (f q) := by
    intro q hq
    have hqx : dist q x < R := hq.2
    have hqz : dist q z < c.radius / (4 * (1 + (K : ℝ))) := by
      have ht := dist_triangle q x z
      linarith
    have hnorm := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
      (f q).1 0 (f q).2 0
    have hdist : dist (tangentNormalMap c.normal (f q))
        (tangentNormalMap c.normal (0, 0)) = dist q z := by
      conv_rhs => rw [hcoord q]
      simp [tangentNormalMap_apply]
    simp only [sub_zero] at hnorm
    rw [hdist] at hnorm
    have hy := lt_of_le_of_lt hnorm.1 hqz
    have hb : c.radius / (4 * (1 + (K : ℝ))) ≤ c.radius / 4 := by
      apply div_le_div_of_nonneg_left c.radius_pos.le (by norm_num)
      nlinarith [K.coe_nonneg]
    have hr : |(f q).2| < c.radius / 4 := (hnorm.2.trans_lt hqz).trans_le hb
    have hylarge : (f q).1 ∈ ball 0 c.radius := by
      simp only [mem_ball, dist_zero_right]
      exact hy.trans_le (hb.trans (by linarith [c.radius_pos]))
    have hdq : boundaryDistance Ω q < 3 * R := by
      have h := boundaryDistance_le_add_dist Ω q x
      linarith
    have hgap := c.boundary_strip_vertical_gap K hK (f q).1 hy (f q).2 (3 * R) hr
      (by rw [← hcoord]; exact hq.1) (by rw [← hcoord]; exact hdq)
    have hcmp := (c.boundaryDistance_comparison_on_box K hK (f q).1 hy (f q).2 hr
      (sub_pos.mp hgap.1)).1
    rw [← hcoord] at hcmp
    have hproj := (tangentNormalMap_coordinate_bounds c.normal c.normal_unit
      (f q).1 (f x).1 (f q).2 (f x).2).1
    have hdistx : dist (tangentNormalMap c.normal (f q))
        (tangentNormalMap c.normal (f x)) = dist q x := by
      conv_rhs => rw [hcoord q, hcoord x]
      exact (dist_add_left _ _ _).symm
    rw [hdistx] at hproj
    have hAq : (f q).1 ∈ A := by simpa [A, mem_ball, dist_eq_norm] using hproj.trans_lt hqx
    have hgq : g (f q).1 = c.graph (f q).1 := by simp [g, hylarge]
    have hIq : (f q).2 - g (f q).1 ∈ Ioo 0 H := by
      rw [hgq]
      exact ⟨hgap.1, by dsimp [H]; nlinarith [hgap.2]⟩
    have hpow := Real.rpow_le_rpow_of_nonpos
      (div_pos hgap.1 (by positivity : 0 < 2 + (K : ℝ))) hcmp (by linarith [hε.1] : -ε ≤ 0)
    rw [Real.div_rpow hgap.1.le (by positivity : 0 ≤ 2 + (K : ℝ)),
      Real.rpow_neg (by positivity : 0 ≤ 2 + (K : ℝ)), div_inv_eq_mul] at hpow
    dsimp only [F]
    rw [indicator_of_mem hAq, indicator_of_mem hIq, one_mul, hgq]
    simpa only [mul_comm] using hpow
  have hG : Integrable (fun q => (2 + (K : ℝ)) ^ ε * F (f q)) volume :=
    (hf.integrable_comp_of_integrable hFi).const_mul _
  have hmeas : AEStronglyMeasurable (fun q : Space d => boundaryDistance Ω q ^ (-ε))
      (volume.restrict (Ω ∩ ball x R)) :=
    ((continuous_infDist_pt Ωᶜ).measurable.pow_const (-ε)).aestronglyMeasurable
  have hS : MeasurableSet (Ω ∩ ball x R) := hopen.measurableSet.inter isOpen_ball.measurableSet
  have hi : IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume := by
    apply hG.integrableOn.mono' hmeas
    filter_upwards [ae_restrict_mem hS] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (boundaryDistance_nonneg Ω q) _)]
    exact hpoint q hq
  refine ⟨hi, ?_⟩
  calc
    ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
        ∫ q in Ω ∩ ball x R, (2 + (K : ℝ)) ^ ε * F (f q) ∂volume :=
      setIntegral_mono_on hi hG.integrableOn hS hpoint
    _ ≤ ∫ q, (2 + (K : ℝ)) ^ ε * F (f q) ∂volume :=
      setIntegral_le_integral hG (Filter.Eventually.of_forall fun q =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (hFnonneg (f q)))
    _ = (2 + (K : ℝ)) ^ ε * (volume.real A * (H ^ (1 - ε) / (1 - ε))) := by
      rw [integral_const_mul]
      congr 1
      have hm : AEStronglyMeasurable F (Measure.map f volume) := by
        rw [hf.map_eq]; exact hFi.aestronglyMeasurable
      have heq := (integral_map hf.measurable.aemeasurable hm).symm
      rw [hf.map_eq] at heq
      exact heq.trans hFval
    _ = _ := by
      rw [Measure.real_def, show (volume : Measure (TangentPlane c.normal)) A =
          ENNReal.ofReal (R ^ (d - 1)) * volume (ball (0 : TangentPlane c.normal) 1) by
        simpa only [tangentPlane_finrank c.normal c.normal_unit] using
          Measure.addHaar_ball_of_pos (volume : Measure (TangentPlane c.normal)) (f x).1 hR,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ R ^ (d - 1))]
      rfl

/-- The strengthened local estimate throughout a buffered graph patch, with
one positive constant chosen before the center and scale. -/
theorem LipschitzGraphChart.integral_boundaryDistance_neg_rpow
    (hd : 0 < d) {z : Space d} (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius)) (hopen : IsOpen Ω)
    (ε : ℝ) (hε : ε ∈ Ioo 0 1) :
    ∃ C > 0, ∀ (x : Space d) (R : ℝ), 0 < R →
      dist x z + R ≤ c.radius / (4 * (1 + (K : ℝ))) →
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
        C * R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
  let V := (volume : Measure (TangentPlane c.normal)).real (ball 0 1)
  let B := (2 + (K : ℝ)) ^ ε * V * (3 * (2 + (K : ℝ))) ^ (1 - ε) / (1 - ε)
  let I := (2 : ℝ) ^ ε * (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : TangentPlane c.normal) (by norm_num : (0 : ℝ) < 1)).ne'
    measure_ball_lt_top.ne
  have hεone : 0 < 1 - ε := sub_pos.mpr hε.2
  have hB : 0 < B := by dsimp [B]; positivity
  have hI : 0 < I := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unit_ball_volume_real_pos hd)
  refine ⟨I + (2 : ℝ) ^ ε * B, by positivity, ?_⟩
  intro x R hR hbuffer
  by_cases hcenter : 2 * R ≤ boundaryDistance Ω x
  · obtain ⟨hi, hb⟩ :=
      integral_boundaryDistance_neg_rpow_interior_max hd Ω hopen x R ε hR hε.1 hcenter
    refine ⟨hi, hb.trans ?_⟩
    change I * R ^ d * _ ≤ _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hnear : boundaryDistance Ω x ≤ 2 * R := le_of_not_ge hcenter
    obtain ⟨hi, hb⟩ :=
      c.integral_boundaryDistance_neg_rpow_near K hK hopen x R ε hR hε hbuffer hnear
    refine ⟨hi, hb.trans ?_⟩
    have hscale : R ^ (d - 1) * R ^ (1 - ε) = R ^ d * R ^ (-ε) := by
      rw [show 1 - ε = 1 + -ε by ring, Real.rpow_add hR, Real.rpow_one,
        ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    have halgebra : (2 + (K : ℝ)) ^ ε *
        ((R ^ (d - 1) * V) * ((3 * (2 + (K : ℝ)) * R) ^ (1 - ε) / (1 - ε))) =
        B * R ^ d * R ^ (-ε) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 3 * (2 + (K : ℝ))) hR.le]
      calc
        _ = B * (R ^ (d - 1) * R ^ (1 - ε)) := by dsimp [B]; ring
        _ = _ := by rw [hscale]; ring
    rw [halgebra]
    have hmax : 0 < max R (boundaryDistance Ω x) := lt_of_lt_of_le hR (le_max_left _ _)
    have hmaxle : max R (boundaryDistance Ω x) / 2 ≤ R := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact max_le (by linarith) (by linarith)
    have hp := Real.rpow_le_rpow_of_nonpos (half_pos hmax) hmaxle (neg_nonpos.mpr hε.1.le)
    rw [Real.div_rpow hmax.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hp
    calc
      B * R ^ d * R ^ (-ε) ≤ B * R ^ d *
          ((max R (boundaryDistance Ω x)) ^ (-ε) * (2 : ℝ) ^ ε) := by gcongr
      _ = ((2 : ℝ) ^ ε * B) * R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by ring
      _ ≤ (I + (2 : ℝ) ^ ε * B) * R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
        gcongr
        exact le_add_of_nonneg_left hI.le

/-- A common finite family of buffered charts gives constants uniform near
a specified compact portion of the physical boundary. -/
theorem IsC1AlphaDomain.compact_boundary_integral_boundaryDistance_neg_rpow
    (hd : 0 < d) {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {Kset : Set (Space d)} (hcompact : IsCompact Kset) (hfront : Kset ⊆ frontier Ω)
    (ε : ℝ) (hε : ε ∈ Ioo 0 1) :
    ∃ δ > 0, ∃ C > 0, ∀ (x : Space d) (R : ℝ), 0 < R → R ≤ δ →
      (∃ w ∈ Kset, dist x w ≤ 2 * R) →
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
        C * R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
  classical
  let F : ∀ z : frontier Ω, BoundaryChartData α Ω z.val := fun z =>
    Classical.choice (IsC1AlphaDomain.exists_boundaryChartData hΩ hα z.val z.property)
  let b : frontier Ω → ℝ := fun z =>
    (F z).chart.radius / (4 * (1 + ((F z).lipschitz : ℝ)))
  have hb (z) : 0 < b z := div_pos (F z).chart.radius_pos (by positivity)
  have hlocal (z : frontier Ω) :=
    (F z).chart.toLipschitzGraphChart.integral_boundaryDistance_neg_rpow
      hd (F z).lipschitz (F z).lipschitz_bound hΩ.1 ε hε
  choose D hDpos hD using hlocal
  have hcover : Kset ⊆ ⋃ z : frontier Ω, ball z.val (b z / 2) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hfront hw⟩, mem_ball_self (half_pos (hb _))⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun z : frontier Ω => ball z.val (b z / 2)) (fun _ => isOpen_ball) hcover
  have hfinite : ∀ t : Finset (frontier Ω), ∃ δ > 0, ∃ C > 0,
      ∀ z ∈ t, δ ≤ b z / 6 ∧ D z ≤ C := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, 1, by norm_num, by simp⟩
    | @insert z t hz ih =>
      obtain ⟨δ, hδ, C, hC, hbound⟩ := ih
      refine ⟨min δ (b z / 6), lt_min hδ (div_pos (hb z) (by norm_num)),
        max C (D z), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hbound u hu).1,
          (hbound u hu).2.trans (le_max_left _ _)⟩
  obtain ⟨δ, hδ, C, hC, hbound⟩ := hfinite t
  refine ⟨δ, hδ, C, hC, ?_⟩
  rintro x R hR hRδ ⟨w, hw, hxw⟩
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (ht hw)
  have hRz : R ≤ b z / 6 := hRδ.trans (hbound z hz).1
  have hbuf : dist x z.val + R ≤ b z := by
    have hwz' : dist w z.val < b z / 2 := hwz
    have ht := dist_triangle x w z.val
    linarith
  obtain ⟨hi, hest⟩ := hD z x R hR hbuf
  refine ⟨hi, hest.trans ?_⟩
  gcongr
  exact (hbound z hz).2

/-- Local distance integrability and its strengthened maximum-distance bound
under the public domain hypothesis. The positive radius and constant are
chosen before every center in the fixed localization ball and every smaller
scale; the compact boundary portion used in the proof is explicit. -/
theorem integral_boundaryDistance_neg_rpow
    (hd : 0 < d) {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1)
    (hne : Ωᶜ.Nonempty) (p : Space d) (L ε : ℝ) (hε : ε ∈ Ioo 0 1) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ ball p L, ∀ R : ℝ, 0 < R → R ≤ δ →
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
        C * R ^ d * (max R (boundaryDistance Ω x)) ^ (-ε) := by
  let Kset := frontier Ω ∩ closedBall p (L + 1)
  have hcompact : IsCompact Kset :=
    (isCompact_closedBall p (L + 1)).of_isClosed_subset
      (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨δ, hδ, C, hC, hlocal⟩ :=
    IsC1AlphaDomain.compact_boundary_integral_boundaryDistance_neg_rpow
      hd hΩ hα.1 hcompact (show Kset ⊆ frontier Ω from inter_subset_left) ε hε
  let I := (2 : ℝ) ^ ε * (volume : Measure (Space d)).real (ball 0 1)
  have hI : 0 < I := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unit_ball_volume_real_pos hd)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), C + I, by positivity, ?_⟩
  intro x hx R hR hRδ
  by_cases hcenter : 2 * R ≤ boundaryDistance Ω x
  · obtain ⟨hi, hb⟩ :=
      integral_boundaryDistance_neg_rpow_interior_max hd Ω hΩ.1 x R ε hR hε.1 hcenter
    refine ⟨hi, hb.trans ?_⟩
    change I * R ^ d * _ ≤ _
    gcongr
    exact le_add_of_nonneg_left hC.le
  · by_cases hempty : Ω ∩ ball x R = ∅
    · simp only [hempty, integrableOn_empty, setIntegral_empty, true_and]
      positivity
    have hwexists : ∃ w ∈ frontier Ω, dist x w ≤ 2 * R := by
      by_cases hxΩ : x ∈ Ω
      · obtain ⟨w, hwfront, hdist⟩ := exists_nearest_frontier hxΩ hne
        exact ⟨w, hwfront, by rw [← hdist]; exact le_of_not_ge hcenter⟩
      · obtain ⟨y, hyΩ, hyball⟩ := Set.ne_empty_iff_nonempty.mp hempty
        obtain ⟨w, hwfront, hdist⟩ := exists_nearest_frontier hyΩ hne
        have hdy : boundaryDistance Ω y < R :=
          boundaryDistance_near_compl (show x ∈ Ωᶜ from hxΩ) hR hyball
        have hxy : dist x y < R := by simpa [dist_comm] using hyball
        refine ⟨w, hwfront, ?_⟩
        have ht := dist_triangle x y w
        rw [← hdist] at ht
        linarith
    obtain ⟨w, hwfront, hxw⟩ := hwexists
    have hw : w ∈ Kset := by
      refine ⟨hwfront, ?_⟩
      have hxp : dist x p < L := hx
      have ht := dist_triangle w x p
      have hRhalf := hRδ.trans (min_le_right δ (1 / 2))
      rw [dist_comm w x] at ht
      change dist w p ≤ L + 1
      linarith
    obtain ⟨hi, hb⟩ := hlocal x R hR (hRδ.trans (min_le_left _ _)) ⟨w, hw, hxw⟩
    refine ⟨hi, hb.trans ?_⟩
    gcongr
    exact le_add_of_nonneg_right hI.le

end MathLeanDirichletHeatKernelBounds.Internal
