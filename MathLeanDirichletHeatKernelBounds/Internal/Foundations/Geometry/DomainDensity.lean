/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactBoundaryAtlas
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Elementary cone and corkscrew consequences of a Lipschitz boundary chart. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {d : ℕ} {Ω : Set (Space d)} {z : Space d}

private theorem LipschitzGraphChart.graph_abs_le (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius) :
    |c.graph y| ≤ (K : ℝ) * ‖y‖ := by
  have h0 : (0 : TangentPlane c.normal) ∈ ball 0 c.radius := by
    simpa using c.radius_pos
  have h := hK.dist_le_mul y (show y ∈ ball 0 c.radius by simpa using hy) 0 h0
  simpa [Real.dist_eq, c.graph_zero, dist_eq_norm] using h

/-- The upper cone of slope `K` in a chart box lies inside the domain. -/
theorem LipschitzGraphChart.interior_cone (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (hr : |r| < c.radius) (hcone : (K : ℝ) * ‖y‖ < r) :
    z + tangentNormalMap c.normal (y, r) ∈ Ω := by
  apply (c.mem_iff y hy r hr).2
  have hg := c.graph_abs_le K hK y hy
  exact lt_of_le_of_lt (le_trans (le_abs_self _) hg) hcone

/-- The lower cone of slope `K` in a chart box lies outside the domain. -/
theorem LipschitzGraphChart.exterior_cone (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (hr : |r| < c.radius) (hcone : r < -(K : ℝ) * ‖y‖) :
    z + tangentNormalMap c.normal (y, r) ∈ Ωᶜ := by
  have hg := c.graph_abs_le K hK y hy
  have hle : r < c.graph y := lt_of_lt_of_le hcone (by linarith [neg_abs_le (c.graph y)])
  exact fun hm => (not_lt_of_ge (le_of_lt hle)) ((c.mem_iff y hy r hr).1 hm)

/-- A positive-radius ball lies in the domain and within the original boundary ball.
The radius is a fixed multiple of `R`, depending only on the chart slope. -/
theorem LipschitzGraphChart.interior_corkscrew (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius) :
    0 < R / (16 * (2 + (K : ℝ))) ∧
      ball (z + (R / 8) • c.normal) (R / (16 * (2 + (K : ℝ)))) ⊆
        Ω ∩ ball z R := by
  have hden : 0 < 2 + (K : ℝ) := by positivity
  have hrad : 0 < R / (16 * (2 + (K : ℝ))) := by positivity
  have heq : R / 8 / (2 + (K : ℝ)) =
      2 * (R / (16 * (2 + (K : ℝ)))) := by
    field_simp
    ring
  have hr : |R / 8| < c.radius / 4 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hsmall : R / 8 - c.graph 0 ≤ c.radius / 2 := by
    rw [c.graph_zero]
    linarith
  have hgap : 0 < R / 8 - c.graph 0 := by
    simpa [c.graph_zero] using (div_pos hR (by norm_num : (0 : ℝ) < 8))
  let x : Space d := z + (R / 8) • c.normal
  have hx : x ∈ Ω := by
    simpa [x, tangentNormalMap_apply, c.graph_zero] using
      c.interior_cone K hK 0 (by simpa using c.radius_pos) (R / 8) (by
        rw [abs_of_pos (by positivity)]
        linarith) (by simp [hR])
  have hd : (R / 8) / (2 + (K : ℝ)) ≤ boundaryDistance Ω x := by
    have hd' := c.verticalHeight_le_boundaryDistance K hK 0
      (by simpa using (div_pos c.radius_pos (by norm_num : (0 : ℝ) < 4)))
      (R / 8) hr hgap hsmall
    rw [c.graph_zero, sub_zero] at hd'
    simpa [x, tangentNormalMap_apply] using hd'
  refine ⟨hrad, ?_⟩
  intro q hq
  have hqdist : dist q x < R / (16 * (2 + (K : ℝ))) := by
    simpa [dist_comm, x] using hq
  have hqΩ : q ∈ Ω := by
    have hin : q ∈ ball x (boundaryDistance Ω x) := by
      simp only [mem_ball]
      linarith
    exact (ball_infDist_compl_subset (x := x) (s := Ω)) hin
  have hzx : dist z x = R / 8 := by
    simp [x, dist_eq_norm, norm_smul, c.normal_unit, Real.norm_eq_abs, le_of_lt hR]
  have hqball : q ∈ ball z R := by
    simp only [mem_ball]
    rw [dist_comm]
    have ht := dist_triangle z x q
    rw [hzx, dist_comm x q] at ht
    have hcoef : R / (16 * (2 + (K : ℝ))) ≤ R / 16 := by
      apply div_le_div_of_nonneg_left (le_of_lt hR) (by positivity)
      have : (1 : ℝ) ≤ 2 + (K : ℝ) := by
        have := K.coe_nonneg
        linarith
      nlinarith
    linarith
  exact ⟨hqΩ, hqball⟩

/-- A matching exterior ball is contained in the boundary ball. -/
theorem LipschitzGraphChart.exterior_corkscrew (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius) :
    0 < R / (16 * (2 + (K : ℝ))) ∧
      ball (z + (-R / 8) • c.normal) (R / (16 * (2 + (K : ℝ)))) ⊆
        Ωᶜ ∩ ball z R := by
  let a : ℝ := R / (16 * (2 + (K : ℝ)))
  have hden : 0 < 2 + (K : ℝ) := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hafit : ((K : ℝ) + 1) * a ≤ R / 16 := by
    have hKnonneg := K.coe_nonneg
    have hstep : ((K : ℝ) + 1) * a ≤ ((K : ℝ) + 2) * a := by
      nlinarith
    calc
      _ ≤ ((K : ℝ) + 2) * a := hstep
      _ = R / 16 := by dsimp [a]; field_simp; ring
  have haR : a ≤ R / 16 := by
    have hKnonneg := K.coe_nonneg
    nlinarith
  refine ⟨ha, ?_⟩
  intro q hq
  let x : Space d := z + (-R / 8) • c.normal
  have hqx : dist q x < a := by simpa [x, a, dist_comm] using hq
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (q - z)
  rcases p with ⟨y, r⟩
  have hqcoord : q = z + tangentNormalMap c.normal (y, r) := by
    calc
      q = z + (q - z) := by abel
      _ = z + tangentNormalMap c.normal (y, r) := by rw [← hp]
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y 0 r (-R / 8)
  have hcenter : tangentNormalMap c.normal (0, -R / 8) = (-R / 8) • c.normal := by
    simp [tangentNormalMap_apply]
  have hdist : dist (tangentNormalMap c.normal (y, r))
      (tangentNormalMap c.normal (0, -R / 8)) = dist q x := by
    rw [hqcoord]
    simp [x, hcenter, dist_add_left]
  rw [hdist] at hb
  have hy : ‖y‖ < c.radius := by
    have : ‖y‖ < a := by simpa using lt_of_le_of_lt hb.1 hqx
    linarith
  have hrshift : |r + R / 8| < a := by
    simpa [sub_eq_add_neg, neg_div] using (lt_of_le_of_lt hb.2 hqx)
  have hr : |r| < c.radius := by
    have htri : |r| ≤ |r + R / 8| + R / 8 := by
      have h := abs_add_le (r + R / 8) (-R / 8)
      have hrid : r + R / 8 + -R / 8 = r := by ring
      rw [hrid] at h
      simpa [neg_div, abs_of_pos (div_pos hR (by norm_num : (0 : ℝ) < 8))] using h
    have hRsmall : R / 16 + R / 8 < c.radius := by linarith
    linarith
  have hcone : r < -(K : ℝ) * ‖y‖ := by
    have hy' : ‖y‖ < a := by simpa using lt_of_le_of_lt hb.1 hqx
    have hkn := K.coe_nonneg
    have hrr : r + R / 8 < a := (abs_lt.mp hrshift).2
    nlinarith
  have hqout : q ∈ Ωᶜ := by
    rw [hqcoord]
    exact c.exterior_cone K hK y hy r hr hcone
  have hzx : dist z x = R / 8 := by
    simp [x, dist_eq_norm, norm_smul, c.normal_unit, Real.norm_eq_abs, le_of_lt hR]
  have hqball : q ∈ ball z R := by
    simp only [mem_ball]
    rw [dist_comm]
    have ht := dist_triangle z x q
    rw [hzx, dist_comm x q] at ht
    linarith
  exact ⟨hqout, hqball⟩

/-- A boundary-centered domain ball contains a dimensional fraction of a ball.
The coefficient is independent of the boundary point and scale. -/
theorem LipschitzGraphChart.interior_volume_lower (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius) :
    ENNReal.ofReal ((R / (16 * (2 + (K : ℝ)))) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) ≤
      (volume : Measure (Space d)) (Ω ∩ ball z R) := by
  obtain ⟨hrad, hball⟩ := c.interior_corkscrew K hK R hR hRchart
  rw [← ball_volume_eq_radius_pow hd (z + (R / 8) • c.normal) hrad]
  exact measure_mono hball

/-- The exterior has the same boundary-centered volume lower bound. -/
theorem LipschitzGraphChart.exterior_volume_lower (c : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius) :
    ENNReal.ofReal ((R / (16 * (2 + (K : ℝ)))) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) ≤
      (volume : Measure (Space d)) (Ωᶜ ∩ ball z R) := by
  obtain ⟨hrad, hball⟩ := c.exterior_corkscrew K hK R hR hRchart
  rw [← ball_volume_eq_radius_pow hd (z + (-R / 8) • c.normal) hrad]
  exact measure_mono hball

/-- A boundary corkscrew remains inside a ball whose center is less than half
the radius from the chart center. The same proportional radius works for every
such moving center. -/
theorem LipschitzGraphChart.interior_corkscrew_near_center
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (x : Space d) (R : ℝ) (hR : 0 < R)
    (hRchart : R / 2 ≤ c.radius) (hx : dist x z < R / 2) :
    0 < R / (32 * (2 + (K : ℝ))) ∧
      ball (z + (R / 16) • c.normal) (R / (32 * (2 + (K : ℝ)))) ⊆
        Ω ∩ ball x R := by
  obtain ⟨hr, hb⟩ := c.interior_corkscrew K hK (R / 2)
    (half_pos hR) hRchart
  have hden : (2 + (K : ℝ)) ≠ 0 := by positivity
  have heq : R / 2 / (16 * (2 + (K : ℝ))) =
      R / (32 * (2 + (K : ℝ))) := by
    field_simp
    ring
  refine ⟨heq ▸ hr, ?_⟩
  intro q hq
  have hq' : q ∈ ball (z + (R / 2 / 8) • c.normal)
      (R / 2 / (16 * (2 + (K : ℝ)))) := by
    simpa only [show R / 2 / 8 = R / 16 by ring, heq] using hq
  obtain ⟨hqΩ, hqz⟩ := hb hq'
  refine ⟨hqΩ, ?_⟩
  have htri := dist_triangle x z q
  have hqz' : dist z q < R / 2 := by simpa only [mem_ball, dist_comm] using hqz
  exact (show dist q x < R by rw [dist_comm]; linarith)

/-- The moving-center ball also has the corresponding volume lower bound. -/
theorem LipschitzGraphChart.interior_volume_lower_near_center
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (x : Space d) (R : ℝ) (hR : 0 < R)
    (hRchart : R / 2 ≤ c.radius) (hx : dist x z < R / 2) :
    ENNReal.ofReal ((R / (32 * (2 + (K : ℝ)))) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) ≤
      (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨hr, hb⟩ := c.interior_corkscrew_near_center K hK x R hR hRchart hx
  rw [← ball_volume_eq_radius_pow hd (z + (R / 16) • c.normal) hr]
  exact measure_mono hb

/-- At an interior center whose exterior distance is at least half the test
radius, a fixed concentric ball gives the complementary density case. -/
theorem interior_corkscrew_far_from_boundary {x : Space d}
    (_hx : x ∈ Ω) (R : ℝ) (hR : 0 < R)
    (hfar : R / 2 ≤ boundaryDistance Ω x) :
    0 < R / 4 ∧ ball x (R / 4) ⊆ Ω ∩ ball x R := by
  refine ⟨by positivity, ?_⟩
  intro q hq
  have hdist : dist q x < R / 4 := hq
  have hin : q ∈ ball x (boundaryDistance Ω x) := by
    simpa only [mem_ball] using (show dist q x < boundaryDistance Ω x by linarith)
  exact ⟨(ball_infDist_compl_subset (x := x) (s := Ω)) hin,
    (show q ∈ ball x R by simpa only [mem_ball] using
      (show dist q x < R by linarith))⟩

/-- The far-from-boundary case has a dimensional lower volume bound. -/
theorem interior_volume_lower_far_from_boundary {x : Space d}
    (hx : x ∈ Ω) (hd : 0 < d) (R : ℝ) (hR : 0 < R)
    (hfar : R / 2 ≤ boundaryDistance Ω x) :
    ENNReal.ofReal ((R / 4) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) ≤
      (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨hr, hb⟩ := interior_corkscrew_far_from_boundary hx R hR hfar
  rw [← ball_volume_eq_radius_pow hd x hr]
  exact measure_mono hb

/-- A chart at a nearest frontier point gives the same lower density for
boundary and interior centers in the domain closure. -/
theorem LipschitzGraphChart.interior_volume_lower_closure_center
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d)
    (x : Space d) (hx : x ∈ closure Ω)
    (hnearest : boundaryDistance Ω x = dist x z)
    (R : ℝ) (hR : 0 < R) (hRchart : R / 2 ≤ c.radius) :
    ENNReal.ofReal ((R / (32 * (2 + (K : ℝ)))) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) ≤
      (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  by_cases hnear : boundaryDistance Ω x < R / 2
  · exact c.interior_volume_lower_near_center K hK hd x R hR hRchart
      (by rw [← hnearest]; exact hnear)
  · have hfar : R / 2 ≤ boundaryDistance Ω x := le_of_not_gt hnear
    have hxΩ : x ∈ Ω := by
      rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
      · exact hxΩ
      · have hz := boundaryDistance_zero_of_frontier hxfront
        linarith
    let a : ℝ := R / (32 * (2 + (K : ℝ)))
    have ha : 0 < a := by dsimp [a]; positivity
    have haR : a ≤ R / 4 := by
      dsimp [a]
      have hKnn := K.coe_nonneg
      have hden : 0 < 2 + (K : ℝ) := by positivity
      apply (div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) ?_).trans
        (le_refl _)
      nlinarith
    obtain ⟨_, hb⟩ := interior_corkscrew_far_from_boundary hxΩ R hR hfar
    have hb' : ball x a ⊆ Ω ∩ ball x R := by
      intro q hq
      apply hb
      exact lt_of_lt_of_le hq haR
    change ENNReal.ofReal (a ^ d) *
      (volume : Measure (Space d)) (ball 0 1) ≤
        (volume : Measure (Space d)) (Ω ∩ ball x R)
    rw [← ball_volume_eq_radius_pow hd x ha]
    exact measure_mono hb'

/-- For each closure center, the public regular-domain hypothesis supplies a
nearest frontier chart whose slope controls all admissible scales. -/
theorem IsC1AlphaDomain.interior_volume_lower_closure_center
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hne : Ωᶜ.Nonempty)
    (hd : 0 < d) (x : Space d) (hx : x ∈ closure Ω) :
    ∃ z ∈ frontier Ω, ∃ c : LipschitzGraphChart Ω z, ∃ K : ℝ≥0,
      ∀ R : ℝ, 0 < R → R / 2 ≤ c.radius →
        ENNReal.ofReal ((R / (32 * (2 + (K : ℝ)))) ^ d) *
            (volume : Measure (Space d)) (ball 0 1) ≤
          (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  have hnearest : ∃ z ∈ frontier Ω,
      boundaryDistance Ω x = dist x z := by
    rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
    · exact exists_nearest_frontier hxΩ hne
    · exact ⟨x, hxfront, by rw [boundaryDistance_zero_of_frontier hxfront, dist_self]⟩
  obtain ⟨z, hz, hdist⟩ := hnearest
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_graphChart hΩ z hz
  obtain ⟨K, hK⟩ := c.graph_lipschitz
  exact ⟨z, hz, c, K, fun R hR hRc =>
    c.interior_volume_lower_closure_center K hK hd x hx hdist R hR hRc⟩

/-- The boundary graph inside the chart's tangent-normal box is null for
product Lebesgue measure. This includes the zero-dimensional tangent plane. -/
theorem LipschitzGraphChart.chart_graph_product_null
    (c : LipschitzGraphChart Ω z) :
    ((volume : Measure (TangentPlane c.normal)).prod (volume : Measure ℝ))
      {p : TangentPlane c.normal × ℝ |
        p.1 ∈ ball 0 c.radius ∧ p.2 = c.graph p.1} = 0 := by
  classical
  let f : TangentPlane c.normal → ℝ :=
    (ball 0 c.radius).piecewise c.graph (fun _ => 0)
  have hf : Measurable f :=
    c.graph_contDiffOn.continuousOn.measurable_piecewise
      continuousOn_const isOpen_ball.measurableSet
  have hfull :
      ((volume : Measure (TangentPlane c.normal)).prod (volume : Measure ℝ))
        {p : TangentPlane c.normal × ℝ | p.2 = f p.1} = 0 := by
    apply (Measure.measure_prod_null (measurableSet_graph hf)).2
    filter_upwards [] with y
    have heq : (Prod.mk y ⁻¹' {p : TangentPlane c.normal × ℝ | p.2 = f p.1}) =
        {f y} := by ext r; simp
    simp [heq]
  apply measure_mono_null (t := {p : TangentPlane c.normal × ℝ | p.2 = f p.1})
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    simpa [f, hp.1] using hp.2
  · exact hfull

/-- Orthogonal tangent and normal coordinates, with their Euclidean product norm. -/
def tangentNormalIsometry (ν : Space d) (hν : ‖ν‖ = 1) :
    WithLp 2 (TangentPlane ν × ℝ) ≃ₗᵢ[ℝ] Space d :=
  ((LinearIsometryEquiv.withLpProdComm 2 ℝ (TangentPlane ν) ℝ).trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton ν hν)
      (LinearIsometryEquiv.refl ℝ (TangentPlane ν)))).trans
    ((ℝ ∙ ν).orthogonalDecomposition.symm)

theorem tangentNormalIsometry_apply (ν : Space d) (hν : ‖ν‖ = 1)
    (p : TangentPlane ν × ℝ) :
    tangentNormalIsometry ν hν (WithLp.toLp 2 p) = tangentNormalMap ν p := by
  rcases p with ⟨y, r⟩
  simp [tangentNormalIsometry, tangentNormalMap_apply, add_comm]

/-- The local graph image has zero ambient Lebesgue volume. -/
theorem LipschitzGraphChart.chart_graph_ambient_null
    (c : LipschitzGraphChart Ω z) :
    (volume : Measure (Space d))
      {q | ∃ y : TangentPlane c.normal, ‖y‖ < c.radius ∧
        q = z + tangentNormalMap c.normal (y, c.graph y)} = 0 := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hf₀ : MeasurePreserving f volume volume := by
    have h := (WithLp.volume_preserving_ofLp (TangentPlane c.normal) ℝ).comp
      (e.symm.measurePreserving.comp
        (measurePreserving_add_left (volume : Measure (Space d)) (-z)))
    have heq : f = WithLp.ofLp ∘ e.symm ∘ (fun q => -z + q) := by
      funext q
      change WithLp.ofLp (e.symm (q - z)) = WithLp.ofLp (e.symm (-z + q))
      rw [sub_eq_add_neg, add_comm]
    rw [heq]
    exact h
  have hf : MeasurePreserving f volume
      ((volume : Measure (TangentPlane c.normal)).prod volume) := by
    simpa only [Measure.volume_eq_prod] using hf₀
  have hnull := c.chart_graph_product_null
  have hpre : (volume : Measure (Space d))
      (f ⁻¹' {p : TangentPlane c.normal × ℝ |
        p.1 ∈ ball 0 c.radius ∧ p.2 = c.graph p.1}) = 0 := by
    rw [hf.measure_preimage (NullMeasurableSet.of_null hnull)]
    exact hnull
  apply measure_mono_null (t := f ⁻¹' {p : TangentPlane c.normal × ℝ |
    p.1 ∈ ball 0 c.radius ∧ p.2 = c.graph p.1})
  · rintro q ⟨y, hy, rfl⟩
    have he : e (WithLp.toLp 2 (y, c.graph y)) =
        tangentNormalMap c.normal (y, c.graph y) :=
      tangentNormalIsometry_apply c.normal c.normal_unit _
    have hfq : f (z + tangentNormalMap c.normal (y, c.graph y)) =
        (y, c.graph y) := by
      change WithLp.ofLp (e.symm (z + tangentNormalMap c.normal
        (y, c.graph y) - z)) = (y, c.graph y)
      rw [← he, add_sub_cancel_left, e.symm_apply_apply]
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hfq, mem_ball,
      dist_zero_right, eq_self_iff_true, and_true] using hy
  · exact hpre

/-- Within a chart box the topological frontier is contained in the graph;
the graph's ambient nullity therefore applies to the actual boundary. -/
theorem LipschitzGraphChart.frontier_box_null
    (c : LipschitzGraphChart Ω z) (hopen : IsOpen Ω) :
    (volume : Measure (Space d))
      {q | q ∈ frontier Ω ∧ ∃ p : TangentPlane c.normal × ℝ,
        ‖p.1‖ < c.radius ∧ |p.2| < c.radius ∧
        q = z + tangentNormalMap c.normal p} = 0 := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hcoord (q : Space d) : q = z + tangentNormalMap c.normal (f q) := by
    have h := tangentNormalIsometry_apply c.normal c.normal_unit (f q)
    have h' : e (WithLp.toLp 2 (f q)) = q - z := by
      change e (WithLp.toLp 2 (WithLp.ofLp (e.symm (q - z)))) = q - z
      simp
    rw [h'] at h
    rw [← h]
    abel
  let T : Set (TangentPlane c.normal × ℝ) :=
    {p | p.1 ∈ ball 0 c.radius}
  have hT : IsOpen T := isOpen_ball.preimage continuous_fst
  have hg : ContinuousOn (fun p : TangentPlane c.normal × ℝ => c.graph p.1) T := by
    exact c.graph_contDiffOn.continuousOn.comp continuous_fst.continuousOn
      (by intro p hp; exact hp)
  have hpair : ContinuousOn
      (fun p : TangentPlane c.normal × ℝ => (p.2, c.graph p.1)) T :=
    continuous_snd.continuousOn.prodMk hg
  have hlt : IsOpen {v : ℝ × ℝ | v.1 < v.2} :=
    isOpen_lt continuous_fst continuous_snd
  let B : Set (TangentPlane c.normal × ℝ) :=
    (T ∩ {p | p.2 < c.graph p.1}) ∩ {p | |p.2| < c.radius}
  have hB : IsOpen B := by
    exact (hpair.isOpen_inter_preimage hT hlt).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hBambient : IsOpen (f ⁻¹' B) := hB.preimage hfcont
  have hBcompl : f ⁻¹' B ⊆ Ωᶜ := by
    intro q hq hqΩ
    have hy : ‖(f q).1‖ < c.radius := by
      have hy' := hq.1.1
      change (f q).1 ∈ ball 0 c.radius at hy'
      simpa only [mem_ball, dist_zero_right] using hy'
    have hr : (f q).2 < c.graph (f q).1 := hq.1.2
    have hrbox : |(f q).2| < c.radius := hq.2
    have hmem := (c.mem_iff (f q).1 hy (f q).2 hrbox).1
      (hcoord q ▸ hqΩ)
    exact (not_lt_of_ge (le_of_lt hr)) hmem
  have hfront : frontier Ω ⊆ (f ⁻¹' B)ᶜ := by
    intro q hq hqB
    have hclosure : closure Ω ⊆ (f ⁻¹' B)ᶜ := by
      apply closure_minimal ?_ (isClosed_compl_iff.mpr hBambient)
      intro q hqΩ hqB
      exact hBcompl hqB hqΩ
    exact hclosure (frontier_subset_closure hq) hqB
  apply measure_mono_null (t :=
    {q | ∃ y : TangentPlane c.normal, ‖y‖ < c.radius ∧
      q = z + tangentNormalMap c.normal (y, c.graph y)})
  · rintro q ⟨hqfront, p, hp1, hp2, hpq⟩
    have hpq' : f q = p := by
      subst q
      dsimp [f]
      rw [add_sub_cancel_left, ← tangentNormalIsometry_apply c.normal c.normal_unit p,
        e.symm_apply_apply]
    have hle : c.graph p.1 ≤ p.2 := by
      by_contra hneg
      have hBq : f q ∈ B := by
        change ((f q).1 ∈ ball 0 c.radius ∧
          (f q).2 < c.graph (f q).1) ∧ |(f q).2| < c.radius
        rw [hpq']
        exact ⟨⟨by simpa only [mem_ball, dist_zero_right] using hp1,
          lt_of_not_ge hneg⟩, hp2⟩
      exact hfront hqfront hBq
    have hge : p.2 ≤ c.graph p.1 := by
      by_contra hneg
      have hΩ : q ∈ Ω := by
        rw [hpq]
        exact (c.mem_iff p.1 hp1 p.2 hp2).2 (lt_of_not_ge hneg)
      rw [hopen.frontier_eq] at hqfront
      exact hqfront.2 hΩ
    exact ⟨p.1, hp1, by rw [hpq, le_antisymm hle hge]⟩
  · exact c.chart_graph_ambient_null

/-- A metric ball around the chart center meets the frontier in a null set. -/
theorem LipschitzGraphChart.frontier_ball_null
    (c : LipschitzGraphChart Ω z) (hopen : IsOpen Ω) :
    (volume : Measure (Space d))
      (frontier Ω ∩ ball z (c.radius / 2)) = 0 := by
  apply measure_mono_null (t :=
    {q | q ∈ frontier Ω ∧ ∃ p : TangentPlane c.normal × ℝ,
      ‖p.1‖ < c.radius ∧ |p.2| < c.radius ∧
      q = z + tangentNormalMap c.normal p})
  · intro q hq
    obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (q - z)
    have hqcoord : q = z + tangentNormalMap c.normal p := by
      calc
        q = z + (q - z) := by abel
        _ = z + tangentNormalMap c.normal p := by rw [hp]
    have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
      p.1 0 p.2 0
    have hd : dist (tangentNormalMap c.normal (p.1, p.2))
        (tangentNormalMap c.normal (0, 0)) = dist q z := by
      calc
        _ = ‖tangentNormalMap c.normal p‖ := by
          simp [tangentNormalMap_apply]
        _ = ‖q - z‖ := by rw [hp]
        _ = dist q z := (dist_eq_norm q z).symm
    rw [hd] at hb
    have hqdist : dist q z < c.radius / 2 := by
      simpa only [mem_ball, dist_comm] using hq.2
    refine ⟨hq.1, p, ?_, ?_, hqcoord⟩
    · simpa only [sub_zero] using lt_of_le_of_lt hb.1 (by linarith [c.radius_pos])
    · simpa only [sub_zero] using lt_of_le_of_lt hb.2 (by linarith [c.radius_pos])
  · exact c.frontier_box_null hopen

/-- The existing finite atlas makes every compact chart-covered portion of
the frontier null in ambient space. -/
theorem CompactBoundaryAtlas.compact_frontier_null
    {α : ℝ} {K : Set (Space d)} (a : CompactBoundaryAtlas α Ω K)
    (hopen : IsOpen Ω) (hKfront : K ⊆ frontier Ω) :
    (volume : Measure (Space d)) K = 0 := by
  let c (w : frontier Ω) : LipschitzGraphChart Ω w.val :=
    (a.data w).chart.toLipschitzGraphChart
  let P (w : frontier Ω) : Set (Space d) :=
    frontier Ω ∩ ball w.val ((c w).radius / 2)
  have hP (w : frontier Ω) : (volume : Measure (Space d)) (P w) = 0 := by
    exact (c w).frontier_ball_null hopen
  have hcover : K ⊆ ⋃ w ∈ a.centers, P w := by
    intro q hq
    obtain ⟨w, hw, hball⟩ := a.covers q hq
    apply mem_biUnion hw
    refine ⟨hKfront hq, ?_⟩
    exact hball (mem_ball_self a.radius_pos)
  apply measure_mono_null hcover
  exact (measure_biUnion_null_iff a.centers.countable_toSet).2
    (fun w _ => hP w)

/-- The public C¹,α hypothesis yields ambient nullity on each compact
portion of its frontier. -/
theorem IsC1AlphaDomain.compact_frontier_null
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {K : Set (Space d)} (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    (volume : Measure (Space d)) K = 0 := by
  obtain ⟨a⟩ := compactBoundary_uniformCharts hΩ hα hK hKfront
  exact a.compact_frontier_null hΩ.1 hKfront

/-- A bounded public domain has null entire frontier, via its finite atlas. -/
theorem IsC1AlphaDomain.bounded_frontier_null
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω) :
    (volume : Measure (Space d)) (frontier Ω) = 0 := by
  obtain ⟨a⟩ := boundedDomain_uniformCharts hΩ hα hbounded
  exact a.compact_frontier_null hΩ.1 Subset.rfl

/-- The open backward cylinder has a domain-volume lower bound, regardless of
the connectedness of its spatial section. -/
theorem LipschitzGraphChart.interior_cylinder_volume_lower
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (s t₀ R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius) :
    (volume : Measure ℝ) (backwardInterval s t₀ R) *
        (ENNReal.ofReal ((R / (16 * (2 + (K : ℝ)))) ^ d) *
          (volume : Measure (Space d)) (ball 0 1)) ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ z R) := by
  have hvol := c.interior_volume_lower K hK hd R hR hRchart
  unfold centeredCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  gcongr

/-- The cylinder bound also holds at a closure center whose nearest
frontier chart is controlled, without a connectedness hypothesis. -/
theorem LipschitzGraphChart.interior_cylinder_volume_lower_closure_center
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (hd : 0 < d) (x : Space d) (hx : x ∈ closure Ω)
    (hnearest : boundaryDistance Ω x = dist x z)
    (s t₀ R : ℝ) (hR : 0 < R) (hRchart : R / 2 ≤ c.radius) :
    (volume : Measure ℝ) (backwardInterval s t₀ R) *
        (ENNReal.ofReal ((R / (32 * (2 + (K : ℝ)))) ^ d) *
          (volume : Measure (Space d)) (ball 0 1)) ≤
      (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ x R) := by
  have hvol := c.interior_volume_lower_closure_center K hK hd x hx
    hnearest R hR hRchart
  unfold centeredCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  gcongr

/-- A corkscrew based at any graph point in the buffered half of a chart.
The chart itself need not be centered at this point. -/
theorem LipschitzGraphChart.interior_corkscrew_at_graph_point
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius / 2)
    (hgy : |c.graph y| < c.radius / 2)
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius / 4) :
    let w := z + tangentNormalMap c.normal (y, c.graph y)
    0 < R / (32 * (2 + (K : ℝ))) ∧
      ball (w + (R / 8) • c.normal) (R / (32 * (2 + (K : ℝ)))) ⊆
        Ω ∩ ball w R := by
  dsimp
  let a : ℝ := R / (32 * (2 + (K : ℝ)))
  let w : Space d := z + tangentNormalMap c.normal (y, c.graph y)
  let x : Space d := w + (R / 8) • c.normal
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : a ≤ R / 32 := by
    dsimp [a]
    have hKnn := K.coe_nonneg
    have hden : 0 < 2 + (K : ℝ) := by positivity
    apply (div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) ?_).trans
      (le_refl _)
    nlinarith
  have hfit : ((K : ℝ) + 1) * a < R / 8 := by
    have hKnn := K.coe_nonneg
    have heq : ((K : ℝ) + 2) * a = R / 32 := by
      dsimp [a]
      field_simp
      ring
    nlinarith
  refine ⟨ha, ?_⟩
  intro q hq
  have hqx : dist q x < a := by simpa only [mem_ball, x, w, a] using hq
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (q - z)
  rcases p with ⟨y', r'⟩
  have hqcoord : q = z + tangentNormalMap c.normal (y', r') := by
    calc
      q = z + (q - z) := by abel
      _ = z + tangentNormalMap c.normal (y', r') := by rw [← hp]
  have hxcoord : x = z + tangentNormalMap c.normal (y, c.graph y + R / 8) := by
    simp [x, w, tangentNormalMap_apply, add_smul]
    abel
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
    y' y r' (c.graph y + R / 8)
  have hdist : dist (tangentNormalMap c.normal (y', r'))
      (tangentNormalMap c.normal (y, c.graph y + R / 8)) = dist q x := by
    rw [hqcoord, hxcoord]
    simp only [dist_add_left]
  rw [hdist] at hb
  have hdy : ‖y' - y‖ < a := lt_of_le_of_lt hb.1 hqx
  have hdr : |r' - (c.graph y + R / 8)| < a :=
    lt_of_le_of_lt hb.2 hqx
  have hy' : ‖y'‖ < c.radius := by
    have ht := norm_add_le (y' - y) y
    have heq : (y' - y) + y = y' := sub_add_cancel _ _
    rw [heq] at ht
    linarith
  have hr' : |r'| < c.radius := by
    have ht := abs_add_le (r' - (c.graph y + R / 8)) (c.graph y + R / 8)
    have ht' := abs_add_le (c.graph y) (R / 8)
    have heq : r' - (c.graph y + R / 8) + (c.graph y + R / 8) = r' := by ring
    rw [heq] at ht
    rw [abs_of_pos (div_pos hR (by norm_num))] at ht'
    linarith
  have hyball : y ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simpa only [mem_ball, dist_zero_right] using (show ‖y‖ < c.radius by linarith)
  have hy'ball : y' ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simpa only [mem_ball, dist_zero_right] using hy'
  have hg : |c.graph y' - c.graph y| ≤ (K : ℝ) * ‖y' - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      hK.dist_le_mul y' hy'ball y hyball
  have hside : c.graph y' < r' := by
    have hKnn := K.coe_nonneg
    have hgr : c.graph y' - c.graph y ≤ (K : ℝ) * a := by
      calc
        _ ≤ |c.graph y' - c.graph y| := le_abs_self _
        _ ≤ (K : ℝ) * ‖y' - y‖ := hg
        _ ≤ (K : ℝ) * a := mul_le_mul_of_nonneg_left (le_of_lt hdy) hKnn
    have hrlo := (abs_lt.mp hdr).1
    linarith
  have hqΩ : q ∈ Ω := by
    rw [hqcoord]
    exact (c.mem_iff y' hy' r' hr').2 hside
  have hxw : dist x w = R / 8 := by
    simp [x, dist_eq_norm, norm_smul, c.normal_unit, Real.norm_eq_abs,
      le_of_lt hR]
  have hqw : dist q w < R := by
    have ht := dist_triangle q x w
    rw [hxw] at ht
    linarith
  exact ⟨hqΩ, by simpa [w, a] using hqw⟩

/-- A frontier point in the interior of a chart box has graph height. -/
theorem LipschitzGraphChart.frontier_eq_graph_in_box
    (c : LipschitzGraphChart Ω z) (hopen : IsOpen Ω)
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (hr : |r| < c.radius)
    (hw : z + tangentNormalMap c.normal (y, r) ∈ frontier Ω) :
    r = c.graph y := by
  let e := tangentNormalIsometry c.normal c.normal_unit
  let f : Space d → TangentPlane c.normal × ℝ :=
    fun q => WithLp.ofLp (e.symm (q - z))
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hcoord (q : Space d) : q = z + tangentNormalMap c.normal (f q) := by
    have h := tangentNormalIsometry_apply c.normal c.normal_unit (f q)
    have h' : e (WithLp.toLp 2 (f q)) = q - z := by
      change e (WithLp.toLp 2 (WithLp.ofLp (e.symm (q - z)))) = q - z
      simp
    rw [h'] at h
    rw [← h]
    abel
  have hfw : f (z + tangentNormalMap c.normal (y, r)) = (y, r) := by
    dsimp [f]
    rw [add_sub_cancel_left, ← tangentNormalIsometry_apply c.normal c.normal_unit (y, r),
      e.symm_apply_apply]
  let T : Set (TangentPlane c.normal × ℝ) :=
    {p | p.1 ∈ ball 0 c.radius}
  have hT : IsOpen T := isOpen_ball.preimage continuous_fst
  have hg : ContinuousOn (fun p : TangentPlane c.normal × ℝ => c.graph p.1) T := by
    exact c.graph_contDiffOn.continuousOn.comp continuous_fst.continuousOn
      (by intro p hp; exact hp)
  have hpair : ContinuousOn
      (fun p : TangentPlane c.normal × ℝ => (p.2, c.graph p.1)) T :=
    continuous_snd.continuousOn.prodMk hg
  have hlt : IsOpen {v : ℝ × ℝ | v.1 < v.2} :=
    isOpen_lt continuous_fst continuous_snd
  let B : Set (TangentPlane c.normal × ℝ) :=
    (T ∩ {p | p.2 < c.graph p.1}) ∩ {p | |p.2| < c.radius}
  have hB : IsOpen B := by
    exact (hpair.isOpen_inter_preimage hT hlt).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hBambient : IsOpen (f ⁻¹' B) := hB.preimage hfcont
  have hBcompl : f ⁻¹' B ⊆ Ωᶜ := by
    intro q hq hqΩ
    have hyq : ‖(f q).1‖ < c.radius := by
      have hyq' := hq.1.1
      change (f q).1 ∈ ball 0 c.radius at hyq'
      simpa only [mem_ball, dist_zero_right] using hyq'
    have hrq : (f q).2 < c.graph (f q).1 := hq.1.2
    have hrbox : |(f q).2| < c.radius := hq.2
    have hmem := (c.mem_iff (f q).1 hyq (f q).2 hrbox).1
      (hcoord q ▸ hqΩ)
    exact (not_lt_of_ge (le_of_lt hrq)) hmem
  have hfront : frontier Ω ⊆ (f ⁻¹' B)ᶜ := by
    intro q hq hqB
    have hclosure : closure Ω ⊆ (f ⁻¹' B)ᶜ := by
      apply closure_minimal ?_ (isClosed_compl_iff.mpr hBambient)
      intro u huΩ huB
      exact hBcompl huB huΩ
    exact hclosure (frontier_subset_closure hq) hqB
  have hle : c.graph y ≤ r := by
    by_contra hneg
    have hBw : f (z + tangentNormalMap c.normal (y, r)) ∈ B := by
      change ((f (z + tangentNormalMap c.normal (y, r))).1 ∈ ball 0 c.radius ∧
        (f (z + tangentNormalMap c.normal (y, r))).2 <
          c.graph (f (z + tangentNormalMap c.normal (y, r))).1) ∧
        |(f (z + tangentNormalMap c.normal (y, r))).2| < c.radius
      rw [hfw]
      exact ⟨⟨by simpa only [mem_ball, dist_zero_right] using hy,
        lt_of_not_ge hneg⟩, hr⟩
    exact hfront hw hBw
  have hge : r ≤ c.graph y := by
    by_contra hneg
    have hΩ : z + tangentNormalMap c.normal (y, r) ∈ Ω :=
      (c.mem_iff y hy r hr).2 (lt_of_not_ge hneg)
    rw [hopen.frontier_eq] at hw
    exact hw.2 hΩ
  exact le_antisymm hge hle

/-- Recenter a buffered chart corkscrew at any frontier point in its half ball. -/
theorem LipschitzGraphChart.interior_corkscrew_at_frontier_in_half_ball
    (c : LipschitzGraphChart Ω z) (hopen : IsOpen Ω) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (w : Space d) (hw : w ∈ frontier Ω) (hnear : dist w z < c.radius / 2)
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius / 4) :
    0 < R / (32 * (2 + (K : ℝ))) ∧
      ball (w + (R / 8) • c.normal) (R / (32 * (2 + (K : ℝ)))) ⊆
        Ω ∩ ball w R := by
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (w - z)
  rcases p with ⟨y, r⟩
  have hwcoord : w = z + tangentNormalMap c.normal (y, r) := by
    calc
      w = z + (w - z) := by abel
      _ = z + tangentNormalMap c.normal (y, r) := by rw [← hp]
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y 0 r 0
  have hdist : dist (tangentNormalMap c.normal (y, r))
      (tangentNormalMap c.normal (0, 0)) = dist w z := by
    rw [hwcoord]
    simp [tangentNormalMap_apply]
  rw [hdist] at hb
  have hy : ‖y‖ < c.radius / 2 := by simpa using lt_of_le_of_lt hb.1 hnear
  have hr : |r| < c.radius / 2 := by simpa using lt_of_le_of_lt hb.2 hnear
  have heq : r = c.graph y := c.frontier_eq_graph_in_box hopen y
    (by linarith) r (by linarith) (hwcoord ▸ hw)
  rw [heq] at hwcoord hr
  simpa only [← hwcoord] using
    c.interior_corkscrew_at_graph_point K hK y hy hr R hR hRchart

/-- A finite atlas has a positive radius on which all of its selected charts
support the same slope bound and the same frontier corkscrew scale. -/
theorem CompactBoundaryAtlas.uniform_frontier_corkscrew
    {α : ℝ} {Kset : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω Kset) (hopen : IsOpen Ω)
    (hKfront : Kset ⊆ frontier Ω) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ Kset, ∀ R : ℝ, 0 < R → R ≤ δ →
        ∃ ν : Space d, ‖ν‖ = 1 ∧
          0 < R / (32 * (2 + (a.lipschitz : ℝ))) ∧
          ball (w + (R / 8) • ν) (R / (32 * (2 + (a.lipschitz : ℝ)))) ⊆
            Ω ∩ ball w R := by
  have hfinite : ∀ t : Finset (frontier Ω),
      ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ t, δ ≤ (a.data z).chart.radius / 4 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨a.radius, a.radius_pos, by simp⟩
    | @insert z t hz ih =>
        obtain ⟨δ, hδ, hδbound⟩ := ih
        refine ⟨min δ ((a.data z).chart.radius / 4),
          lt_min hδ (div_pos (a.data z).chart.radius_pos (by norm_num)), ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδbound u hu)
  obtain ⟨δ, hδ, hδbound⟩ := hfinite a.centers
  refine ⟨δ, hδ, ?_⟩
  intro w hw R hR hRδ
  obtain ⟨z, hz, hball⟩ := a.covers w hw
  have hwball : w ∈ ball w a.radius := mem_ball_self a.radius_pos
  have hnear : dist w z.val < (a.data z).chart.radius / 2 := hball hwball
  have hRchart : R ≤ (a.data z).chart.radius / 4 :=
    hRδ.trans (hδbound z hz)
  have hL : (a.data z).lipschitz ≤ a.lipschitz := a.lipschitz_le z hz
  have hLip : LipschitzOnWith a.lipschitz (a.data z).chart.graph
      (ball 0 (a.data z).chart.radius) :=
    (a.data z).lipschitz_bound.weaken hL
  obtain ⟨hr, hb⟩ :=
    (a.data z).chart.interior_corkscrew_at_frontier_in_half_ball
      hopen a.lipschitz hLip w (hKfront hw) hnear R hR hRchart
  exact ⟨(a.data z).chart.normal, (a.data z).chart.normal_unit, hr, hb⟩

/-- Closure centers whose nearest frontier point lies in the atlas portion
have a uniform corkscrew scale and slope. -/
theorem CompactBoundaryAtlas.uniform_closure_corkscrew
    {α : ℝ} {Kset : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω Kset) (hopen : IsOpen Ω)
    (hKfront : Kset ⊆ frontier Ω) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, ∀ w ∈ Kset,
        boundaryDistance Ω x = dist x w →
        ∀ R : ℝ, 0 < R → R / 2 ≤ δ →
          ∃ p : Space d,
            0 < R / (64 * (2 + (a.lipschitz : ℝ))) ∧
            ball p (R / (64 * (2 + (a.lipschitz : ℝ)))) ⊆
              Ω ∩ ball x R := by
  obtain ⟨δ, hδ, hcork⟩ := a.uniform_frontier_corkscrew hopen hKfront
  refine ⟨δ, hδ, ?_⟩
  intro x hx w hw hnearest R hR hRδ
  let b : ℝ := R / (64 * (2 + (a.lipschitz : ℝ)))
  have hb : 0 < b := by dsimp [b]; positivity
  by_cases hnear : boundaryDistance Ω x < R / 2
  · obtain ⟨ν, hν, hrad, hball⟩ :=
      hcork w hw (R / 2) (half_pos hR) hRδ
    have heq : R / 2 / (32 * (2 + (a.lipschitz : ℝ))) = b := by
      dsimp [b]
      have hden : (2 + (a.lipschitz : ℝ)) ≠ 0 := by positivity
      field_simp
      ring
    refine ⟨w + (R / 16) • ν, hb, ?_⟩
    intro q hq
    have hq' : q ∈ ball (w + (R / 2 / 8) • ν)
        (R / 2 / (32 * (2 + (a.lipschitz : ℝ)))) := by
      simpa only [show R / 2 / 8 = R / 16 by ring, heq, b] using hq
    obtain ⟨hqΩ, hqw⟩ := hball hq'
    have htri := dist_triangle x w q
    have hxw : dist x w < R / 2 := by rw [← hnearest]; exact hnear
    have hwq : dist w q < R / 2 := by simpa only [mem_ball, dist_comm] using hqw
    exact ⟨hqΩ, by simpa only [mem_ball, dist_comm] using
      (show dist x q < R by linarith)⟩
  · have hfar : R / 2 ≤ boundaryDistance Ω x := le_of_not_gt hnear
    have hxΩ : x ∈ Ω := by
      rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
      · exact hxΩ
      · have hz := boundaryDistance_zero_of_frontier hxfront
        linarith
    obtain ⟨_, hball⟩ := interior_corkscrew_far_from_boundary hxΩ R hR hfar
    have hbR : b ≤ R / 4 := by
      dsimp [b]
      have hL := a.lipschitz.coe_nonneg
      have hden : 0 < 2 + (a.lipschitz : ℝ) := by positivity
      apply (div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) ?_).trans
        (le_refl _)
      nlinarith
    exact ⟨x, hb, fun q hq => hball (lt_of_lt_of_le hq hbR)⟩

/-- Uniform lower volume density for closure centers with a nearest frontier
point in the specified atlas portion. -/
theorem CompactBoundaryAtlas.uniform_closure_volume_lower
    {α : ℝ} {Kset : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω Kset) (hopen : IsOpen Ω)
    (hKfront : Kset ⊆ frontier Ω) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, ∀ w ∈ Kset,
        boundaryDistance Ω x = dist x w →
        ∀ R : ℝ, 0 < R → R / 2 ≤ δ →
          ENNReal.ofReal ((R / (64 * (2 + (a.lipschitz : ℝ)))) ^ d) *
              (volume : Measure (Space d)) (ball 0 1) ≤
            (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨δ, hδ, hcork⟩ := a.uniform_closure_corkscrew hopen hKfront
  refine ⟨δ, hδ, ?_⟩
  intro x hx w hw hnearest R hR hRδ
  obtain ⟨p, hr, hp⟩ := hcork x hx w hw hnearest R hR hRδ
  rw [← ball_volume_eq_radius_pow hd p hr]
  exact measure_mono hp

/-- On a compact boundary portion, one slope and one radius work for all
closure centers whose nearest frontier point belongs to that portion. -/
theorem IsC1AlphaDomain.compact_uniform_closure_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {Kset : Set (Space d)} (hK : IsCompact Kset)
    (hKfront : Kset ⊆ frontier Ω) (hd : 0 < d) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, ∀ w ∈ Kset,
        boundaryDistance Ω x = dist x w →
        ∀ R : ℝ, 0 < R → R / 2 ≤ δ →
          ENNReal.ofReal ((R / (64 * (2 + (L : ℝ)))) ^ d) *
              (volume : Measure (Space d)) (ball 0 1) ≤
            (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨a⟩ := compactBoundary_uniformCharts hΩ hα hK hKfront
  obtain ⟨δ, hδ, hbound⟩ := a.uniform_closure_volume_lower hΩ.1 hKfront hd
  exact ⟨a.lipschitz, δ, hδ, hbound⟩

/-- For a bounded domain, compactness of the entire frontier gives one lower
density constant for every closure center. -/
theorem IsC1AlphaDomain.bounded_uniform_closure_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω) (hne : Ωᶜ.Nonempty)
    (hd : 0 < d) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, ∀ R : ℝ, 0 < R → R / 2 ≤ δ →
        ENNReal.ofReal ((R / (64 * (2 + (L : ℝ)))) ^ d) *
            (volume : Measure (Space d)) (ball 0 1) ≤
          (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨a⟩ := boundedDomain_uniformCharts hΩ hα hbounded
  obtain ⟨δ, hδ, hbound⟩ :=
    a.uniform_closure_volume_lower hΩ.1 (Kset := frontier Ω) Subset.rfl hd
  refine ⟨a.lipschitz, δ, hδ, ?_⟩
  intro x hx R hR hRδ
  have hnearest : ∃ w ∈ frontier Ω,
      boundaryDistance Ω x = dist x w := by
    rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
    · exact exists_nearest_frontier hxΩ hne
    · exact ⟨x, hxfront, by rw [boundaryDistance_zero_of_frontier hxfront, dist_self]⟩
  obtain ⟨w, hw, hdist⟩ := hnearest
  exact hbound x hx w hw hdist R hR hRδ

/-- The uniform spatial density bound yields the same uniform bound for
open backward domain cylinders, without any connectedness assumption. -/
theorem IsC1AlphaDomain.bounded_uniform_closure_cylinder_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω) (hne : Ωᶜ.Nonempty)
    (hd : 0 < d) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, ∀ s t₀ R : ℝ, 0 < R → R / 2 ≤ δ →
        (volume : Measure ℝ) (backwardInterval s t₀ R) *
          (ENNReal.ofReal ((R / (64 * (2 + (L : ℝ)))) ^ d) *
            (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ x R) := by
  obtain ⟨L, δ, hδ, hbound⟩ :=
    IsC1AlphaDomain.bounded_uniform_closure_volume_lower hΩ hα hbounded hne hd
  refine ⟨L, δ, hδ, ?_⟩
  intro x hx s t₀ R hR hRδ
  have hvol := hbound x hx R hR hRδ
  unfold centeredCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  gcongr

/-- A fixed compact boundary portion around a ball controls all closure
centers in the smaller ball, even when a nearest frontier point varies. -/
theorem IsC1AlphaDomain.local_uniform_closure_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hne : Ωᶜ.Nonempty) (hd : 0 < d)
    (p : Space d) (T : ℝ) (hT : 0 < T) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, x ∈ ball p T →
        ∀ R : ℝ, 0 < R → R / 2 ≤ δ →
          ENNReal.ofReal ((R / (64 * (2 + (L : ℝ)))) ^ d) *
              (volume : Measure (Space d)) (ball 0 1) ≤
            (volume : Measure (Space d)) (Ω ∩ ball x R) := by
  obtain ⟨a⟩ := compactBoundary_ball_uniformCharts hΩ hα p (2 * T)
  obtain ⟨δ, hδ, hbound⟩ :=
    a.uniform_closure_volume_lower hΩ.1 (Kset := frontier Ω ∩ closedBall p (2 * T))
      inter_subset_left hd
  refine ⟨a.lipschitz, min δ (T / 2), lt_min hδ (half_pos hT), ?_⟩
  intro x hx hxp R hR hRδ
  have hRδ' : R / 2 ≤ δ := hRδ.trans (min_le_left _ _)
  have hRT : R ≤ T := by
    have ht := hRδ.trans (min_le_right _ _)
    linarith
  by_cases hnear : boundaryDistance Ω x < R / 2
  · have hnearest : ∃ w ∈ frontier Ω,
        boundaryDistance Ω x = dist x w := by
      rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
      · exact exists_nearest_frontier hxΩ hne
      · exact ⟨x, hxfront, by rw [boundaryDistance_zero_of_frontier hxfront, dist_self]⟩
    obtain ⟨w, hw, hdist⟩ := hnearest
    have hwK : w ∈ frontier Ω ∩ closedBall p (2 * T) := by
      refine ⟨hw, ?_⟩
      have hpx : dist p x < T := by simpa only [mem_ball, dist_comm] using hxp
      have hxw : dist x w < R / 2 := by rw [← hdist]; exact hnear
      have htri := dist_triangle p x w
      have hpw : dist p w ≤ 2 * T := by linarith
      simpa only [mem_closedBall, dist_comm] using hpw
    exact hbound x hx w hwK hdist R hR hRδ'
  · have hfar : R / 2 ≤ boundaryDistance Ω x := le_of_not_gt hnear
    have hxΩ : x ∈ Ω := by
      rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
      · exact hxΩ
      · have hz := boundaryDistance_zero_of_frontier hxfront
        linarith
    let b : ℝ := R / (64 * (2 + (a.lipschitz : ℝ)))
    have hb : 0 < b := by dsimp [b]; positivity
    have hbR : b ≤ R / 4 := by
      dsimp [b]
      have hL := a.lipschitz.coe_nonneg
      have hden : 0 < 2 + (a.lipschitz : ℝ) := by positivity
      apply (div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) ?_).trans
        (le_refl _)
      nlinarith
    obtain ⟨_, hball⟩ := interior_corkscrew_far_from_boundary hxΩ R hR hfar
    have hball' : ball x b ⊆ Ω ∩ ball x R := by
      intro q hq
      exact hball (lt_of_lt_of_le hq hbR)
    change ENNReal.ofReal (b ^ d) *
      (volume : Measure (Space d)) (ball 0 1) ≤
        (volume : Measure (Space d)) (Ω ∩ ball x R)
    rw [← ball_volume_eq_radius_pow hd x hb]
    exact measure_mono hball'

/-- The local uniform density constant also controls domain cylinders centered
at every closure point in the smaller ball. -/
theorem IsC1AlphaDomain.local_uniform_closure_cylinder_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hne : Ωᶜ.Nonempty) (hd : 0 < d)
    (p : Space d) (T : ℝ) (hT : 0 < T) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure Ω, x ∈ ball p T →
        ∀ s t₀ R : ℝ, 0 < R → R / 2 ≤ δ →
          (volume : Measure ℝ) (backwardInterval s t₀ R) *
            (ENNReal.ofReal ((R / (64 * (2 + (L : ℝ)))) ^ d) *
              (volume : Measure (Space d)) (ball 0 1)) ≤
            (volume : Measure (SpaceTime d)) (centeredCylinder s Ω t₀ x R) := by
  obtain ⟨L, δ, hδ, hbound⟩ :=
    IsC1AlphaDomain.local_uniform_closure_volume_lower hΩ hα hne hd p T hT
  refine ⟨L, δ, hδ, ?_⟩
  intro x hx hxp s t₀ R hR hRδ
  have hvol := hbound x hx hxp R hR hRδ
  unfold centeredCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  gcongr

/-- An exterior corkscrew based at any buffered graph point of a chart. -/
theorem LipschitzGraphChart.exterior_corkscrew_at_graph_point
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius / 2)
    (hgy : |c.graph y| < c.radius / 2)
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius / 4) :
    let w := z + tangentNormalMap c.normal (y, c.graph y)
    0 < R / (32 * (2 + (K : ℝ))) ∧
      ball (w + (-R / 8) • c.normal) (R / (32 * (2 + (K : ℝ)))) ⊆
        Ωᶜ ∩ ball w R := by
  dsimp
  let a : ℝ := R / (32 * (2 + (K : ℝ)))
  let w : Space d := z + tangentNormalMap c.normal (y, c.graph y)
  let x : Space d := w + (-R / 8) • c.normal
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : a ≤ R / 32 := by
    dsimp [a]
    have hKnn := K.coe_nonneg
    have hden : 0 < 2 + (K : ℝ) := by positivity
    apply (div_le_div_of_nonneg_left (le_of_lt hR) (by positivity) ?_).trans
      (le_refl _)
    nlinarith
  have hfit : ((K : ℝ) + 1) * a < R / 8 := by
    have hKnn := K.coe_nonneg
    have heq : ((K : ℝ) + 2) * a = R / 32 := by
      dsimp [a]
      field_simp
      ring
    nlinarith
  refine ⟨ha, ?_⟩
  intro q hq
  have hqx : dist q x < a := by simpa only [mem_ball, x, w, a] using hq
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (q - z)
  rcases p with ⟨y', r'⟩
  have hqcoord : q = z + tangentNormalMap c.normal (y', r') := by
    calc
      q = z + (q - z) := by abel
      _ = z + tangentNormalMap c.normal (y', r') := by rw [← hp]
  have hxcoord : x = z + tangentNormalMap c.normal (y, c.graph y - R / 8) := by
    simp [x, w, tangentNormalMap_apply, sub_smul, neg_div, neg_smul]
    abel
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit
    y' y r' (c.graph y - R / 8)
  have hdist : dist (tangentNormalMap c.normal (y', r'))
      (tangentNormalMap c.normal (y, c.graph y - R / 8)) = dist q x := by
    rw [hqcoord, hxcoord]
    simp only [dist_add_left]
  rw [hdist] at hb
  have hdy : ‖y' - y‖ < a := lt_of_le_of_lt hb.1 hqx
  have hdr : |r' - (c.graph y - R / 8)| < a := lt_of_le_of_lt hb.2 hqx
  have hy' : ‖y'‖ < c.radius := by
    have ht := norm_add_le (y' - y) y
    have heq : (y' - y) + y = y' := sub_add_cancel _ _
    rw [heq] at ht
    linarith
  have hr' : |r'| < c.radius := by
    have ht := abs_add_le (r' - (c.graph y - R / 8)) (c.graph y - R / 8)
    have ht' := abs_sub (c.graph y) (R / 8)
    have heq : r' - (c.graph y - R / 8) + (c.graph y - R / 8) = r' := by ring
    rw [heq] at ht
    rw [abs_of_pos (div_pos hR (by norm_num))] at ht'
    linarith
  have hyball : y ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simpa only [mem_ball, dist_zero_right] using (show ‖y‖ < c.radius by linarith)
  have hy'ball : y' ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simpa only [mem_ball, dist_zero_right] using hy'
  have hg : |c.graph y' - c.graph y| ≤ (K : ℝ) * ‖y' - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      hK.dist_le_mul y' hy'ball y hyball
  have hside : r' < c.graph y' := by
    have hKnn := K.coe_nonneg
    have hgr : c.graph y - c.graph y' ≤ (K : ℝ) * a := by
      calc
        _ ≤ |c.graph y' - c.graph y| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ (K : ℝ) * ‖y' - y‖ := hg
        _ ≤ (K : ℝ) * a := mul_le_mul_of_nonneg_left (le_of_lt hdy) hKnn
    have hrhi := (abs_lt.mp hdr).2
    linarith
  have hqout : q ∈ Ωᶜ := by
    rw [hqcoord]
    intro hqΩ
    have hmem := (c.mem_iff y' hy' r' hr').1 hqΩ
    linarith
  have hxw : dist x w = R / 8 := by
    simp [x, dist_eq_norm, norm_smul, c.normal_unit, Real.norm_eq_abs,
      le_of_lt hR]
  have hqw : dist q w < R := by
    have ht := dist_triangle q x w
    rw [hxw] at ht
    linarith
  exact ⟨hqout, by simpa [w, a] using hqw⟩

/-- Recenter an exterior corkscrew at any frontier point in a chart half ball. -/
theorem LipschitzGraphChart.exterior_corkscrew_at_frontier_in_half_ball
    (c : LipschitzGraphChart Ω z) (hopen : IsOpen Ω) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (w : Space d) (hw : w ∈ frontier Ω) (hnear : dist w z < c.radius / 2)
    (R : ℝ) (hR : 0 < R) (hRchart : R ≤ c.radius / 4) :
    0 < R / (32 * (2 + (K : ℝ))) ∧
      ball (w + (-R / 8) • c.normal) (R / (32 * (2 + (K : ℝ)))) ⊆
        Ωᶜ ∩ ball w R := by
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (w - z)
  rcases p with ⟨y, r⟩
  have hwcoord : w = z + tangentNormalMap c.normal (y, r) := by
    calc
      w = z + (w - z) := by abel
      _ = z + tangentNormalMap c.normal (y, r) := by rw [← hp]
  have hb := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y 0 r 0
  have hdist : dist (tangentNormalMap c.normal (y, r))
      (tangentNormalMap c.normal (0, 0)) = dist w z := by
    rw [hwcoord]
    simp [tangentNormalMap_apply]
  rw [hdist] at hb
  have hy : ‖y‖ < c.radius / 2 := by simpa using lt_of_le_of_lt hb.1 hnear
  have hr : |r| < c.radius / 2 := by simpa using lt_of_le_of_lt hb.2 hnear
  have heq : r = c.graph y := c.frontier_eq_graph_in_box hopen y
    (by linarith) r (by linarith) (hwcoord ▸ hw)
  rw [heq] at hwcoord hr
  simpa only [← hwcoord] using
    c.exterior_corkscrew_at_graph_point K hK y hy hr R hR hRchart

/-- One exterior corkscrew radius and slope work on the whole atlas portion. -/
theorem CompactBoundaryAtlas.uniform_frontier_exterior_corkscrew
    {α : ℝ} {Kset : Set (Space d)}
    (a : CompactBoundaryAtlas α Ω Kset) (hopen : IsOpen Ω)
    (hKfront : Kset ⊆ frontier Ω) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ Kset, ∀ R : ℝ, 0 < R → R ≤ δ →
        ∃ ν : Space d, ‖ν‖ = 1 ∧
          0 < R / (32 * (2 + (a.lipschitz : ℝ))) ∧
          ball (w + (-R / 8) • ν) (R / (32 * (2 + (a.lipschitz : ℝ)))) ⊆
            Ωᶜ ∩ ball w R := by
  have hfinite : ∀ t : Finset (frontier Ω),
      ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ t, δ ≤ (a.data z).chart.radius / 4 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨a.radius, a.radius_pos, by simp⟩
    | @insert z t hz ih =>
        obtain ⟨δ, hδ, hδbound⟩ := ih
        refine ⟨min δ ((a.data z).chart.radius / 4),
          lt_min hδ (div_pos (a.data z).chart.radius_pos (by norm_num)), ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδbound u hu)
  obtain ⟨δ, hδ, hδbound⟩ := hfinite a.centers
  refine ⟨δ, hδ, ?_⟩
  intro w hw R hR hRδ
  obtain ⟨z, hz, hball⟩ := a.covers w hw
  have hwball : w ∈ ball w a.radius := mem_ball_self a.radius_pos
  have hnear : dist w z.val < (a.data z).chart.radius / 2 := hball hwball
  have hRchart : R ≤ (a.data z).chart.radius / 4 :=
    hRδ.trans (hδbound z hz)
  have hL : (a.data z).lipschitz ≤ a.lipschitz := a.lipschitz_le z hz
  have hLip : LipschitzOnWith a.lipschitz (a.data z).chart.graph
      (ball 0 (a.data z).chart.radius) :=
    (a.data z).lipschitz_bound.weaken hL
  obtain ⟨hr, hb⟩ :=
    (a.data z).chart.exterior_corkscrew_at_frontier_in_half_ball
      hopen a.lipschitz hLip w (hKfront hw) hnear R hR hRchart
  exact ⟨(a.data z).chart.normal, (a.data z).chart.normal_unit, hr, hb⟩

/-- On a compact boundary portion, both sides have the same dimensional
volume lower bound and uniform admissible radius. -/
theorem IsC1AlphaDomain.compact_uniform_two_sided_frontier_volume_lower
    {α : ℝ} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {Kset : Set (Space d)} (hK : IsCompact Kset)
    (hKfront : Kset ⊆ frontier Ω) (hd : 0 < d) :
    ∃ L : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ Kset, ∀ R : ℝ, 0 < R → R ≤ δ →
        ENNReal.ofReal ((R / (32 * (2 + (L : ℝ)))) ^ d) *
            (volume : Measure (Space d)) (ball 0 1) ≤
          (volume : Measure (Space d)) (Ω ∩ ball w R) ∧
        ENNReal.ofReal ((R / (32 * (2 + (L : ℝ)))) ^ d) *
            (volume : Measure (Space d)) (ball 0 1) ≤
          (volume : Measure (Space d)) (Ωᶜ ∩ ball w R) := by
  obtain ⟨a⟩ := compactBoundary_uniformCharts hΩ hα hK hKfront
  obtain ⟨δi, hδi, hi⟩ := a.uniform_frontier_corkscrew hΩ.1 hKfront
  obtain ⟨δe, hδe, he⟩ := a.uniform_frontier_exterior_corkscrew hΩ.1 hKfront
  refine ⟨a.lipschitz, min δi δe, lt_min hδi hδe, ?_⟩
  intro w hw R hR hRδ
  obtain ⟨νi, _, hri, hbi⟩ := hi w hw R hR (hRδ.trans (min_le_left _ _))
  obtain ⟨νe, _, hre, hbe⟩ := he w hw R hR (hRδ.trans (min_le_right _ _))
  constructor
  · rw [← ball_volume_eq_radius_pow hd (w + (R / 8) • νi) hri]
    exact measure_mono hbi
  · rw [← ball_volume_eq_radius_pow hd (w + (-R / 8) • νe) hre]
    exact measure_mono hbe

end MathLeanDirichletHeatKernelBounds.Internal
