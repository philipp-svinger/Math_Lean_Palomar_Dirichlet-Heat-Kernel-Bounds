/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative consequences of a Hölder derivative bound on a tangent graph. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped NNReal Topology

variable {d : ℕ} {α : ℝ} {Ω : Set (Space d)} {z : Space d}

/-- Restrict a graph chart to a smaller positive radius. -/
def LipschitzGraphChart.restrictRadius (c : LipschitzGraphChart Ω z)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ c.radius) : LipschitzGraphChart Ω z where
  normal := c.normal
  normal_unit := c.normal_unit
  radius := r
  radius_pos := hr
  graph := c.graph
  graph_zero := c.graph_zero
  graph_deriv_zero := c.graph_deriv_zero
  graph_contDiffOn := c.graph_contDiffOn.mono (ball_subset_ball hle)
  graph_lipschitz := by
    obtain ⟨K, hK⟩ := c.graph_lipschitz
    exact ⟨K, hK.mono (ball_subset_ball hle)⟩
  graph_derivative_bound := by
    obtain ⟨M, hM, hbound⟩ := c.graph_derivative_bound
    exact ⟨M, hM, fun y hy => hbound y ((ball_subset_ball hle) hy)⟩
  mem_iff := fun y hy s hs => c.mem_iff y (lt_of_lt_of_le hy hle) s
    (lt_of_lt_of_le hs hle)

/-- The vertical gap is an upper bound for distance to the exterior whenever
the graph point and the tested point both lie in the chart box. -/
theorem LipschitzGraphChart.boundaryDistance_le_verticalHeight
    (c : LipschitzGraphChart Ω z)
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (_hr : |r| < c.radius)
    (hg : |c.graph y| < c.radius) :
    boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) ≤
      |r - c.graph y| := by
  let xg := z + tangentNormalMap c.normal (y, c.graph y)
  have hxg : xg ∈ Ωᶜ := by
    change xg ∉ Ω
    intro hmem
    have hlt := (c.mem_iff y hy (c.graph y) hg).mp hmem
    exact (lt_irrefl _ hlt)
  have hdist := boundaryDistance_le_add_dist Ω
    (z + tangentNormalMap c.normal (y, r)) xg
  rw [boundaryDistance_zero_of_compl hxg, zero_add] at hdist
  have hdiff : (z + tangentNormalMap c.normal (y, r)) - xg =
      (r - c.graph y) • c.normal := by
    simp [xg, tangentNormalMap, sub_smul]
  calc
    boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) ≤
        dist (z + tangentNormalMap c.normal (y, r)) xg := hdist
    _ = |r - c.graph y| := by
      rw [dist_eq_norm, hdiff, norm_smul, c.normal_unit, mul_one, Real.norm_eq_abs]

/-- Tangent-normal coordinates cover the ambient space, including when the
tangent space has dimension zero. -/
theorem tangentNormalMap_surjective (ν : Space d) (_hν : ‖ν‖ = 1) :
    Function.Surjective (tangentNormalMap ν) := by
  intro x
  obtain ⟨u, hu, v, hv, hsum⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := ℝ ∙ ν) x
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨(⟨v, hv⟩, r), by simpa [tangentNormalMap, add_comm] using hsum.symm⟩

/-- Each coordinate displacement is bounded by the ambient displacement. -/
theorem tangentNormalMap_coordinate_bounds (ν : Space d) (hν : ‖ν‖ = 1)
    (y y' : TangentPlane ν) (r r' : ℝ) :
    ‖y - y'‖ ≤ dist (tangentNormalMap ν (y, r)) (tangentNormalMap ν (y', r')) ∧
    |r - r'| ≤ dist (tangentNormalMap ν (y, r)) (tangentNormalMap ν (y', r')) := by
  have hortho : inner ℝ ((y - y' : TangentPlane ν) : Space d) ((r - r') • ν) = 0 := by
    have hy : inner ℝ ν (((y - y' : TangentPlane ν) : Space d)) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (y - y').property
    have hy' : inner ℝ ν ((y : Space d) - (y' : Space d)) = 0 := by
      simpa only [Submodule.coe_sub] using hy
    rw [real_inner_smul_right, real_inner_comm]
    simp [hy']
  have hsq : (dist (tangentNormalMap ν (y, r)) (tangentNormalMap ν (y', r'))) ^ 2 =
      ‖y - y'‖ ^ 2 + |r - r'| ^ 2 := by
    rw [dist_eq_norm]
    have hsub : tangentNormalMap ν (y, r) - tangentNormalMap ν (y', r') =
        ((y - y' : TangentPlane ν) : Space d) + (r - r') • ν := by
      simp [tangentNormalMap, sub_smul, add_sub_add_comm]
    rw [hsub]
    calc
      ‖((y - y' : TangentPlane ν) : Space d) + (r - r') • ν‖ ^ 2 =
          ‖((y - y' : TangentPlane ν) : Space d)‖ ^ 2 + ‖(r - r') • ν‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hortho
      _ = _ := by simp [norm_smul, hν, Real.norm_eq_abs]
  constructor
  · nlinarith [sq_nonneg (|r - r'|), norm_nonneg (y - y'),
      (dist_nonneg : 0 ≤ dist (tangentNormalMap ν (y, r)) (tangentNormalMap ν (y', r')))]
  · nlinarith [sq_nonneg (‖y - y'‖), abs_nonneg (r - r'),
      (dist_nonneg : 0 ≤ dist (tangentNormalMap ν (y, r)) (tangentNormalMap ν (y', r')))]

/-- On a buffered graph box, exterior points cannot be closer than a fixed
fraction of the vertical height. -/
theorem LipschitzGraphChart.verticalHeight_le_boundaryDistance
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius / 4)
    (r : ℝ) (hr : |r| < c.radius / 4)
    (hgap : 0 < r - c.graph y) (hgapSmall : r - c.graph y ≤ c.radius / 2) :
    (r - c.graph y) / (2 + (K : ℝ)) ≤
      boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) := by
  let x := z + tangentNormalMap c.normal (y, r)
  let t := (r - c.graph y) / (2 + (K : ℝ))
  have hden : 0 < 2 + (K : ℝ) := by positivity
  have ht : 0 < t := div_pos hgap hden
  have htSmall : t ≤ c.radius / 4 := by
    apply (div_le_iff₀ hden).2
    dsimp [t] at *
    have hKnonneg : 0 ≤ (K : ℝ) := K.coe_nonneg
    nlinarith [c.radius_pos]
  have hzout : z ∈ Ωᶜ := by
    change z ∉ Ω
    intro hz
    have h := (c.mem_iff 0 (by simpa using c.radius_pos) 0
      (by simpa using c.radius_pos)).mp (by simpa [tangentNormalMap] using hz)
    simp [c.graph_zero] at h
  rw [boundaryDistance]
  apply (le_infDist ⟨z, hzout⟩).2
  intro q hq
  by_contra hnot
  have hdist : dist x q < t := lt_of_not_ge hnot
  obtain ⟨p, hp⟩ := tangentNormalMap_surjective c.normal c.normal_unit (q - z)
  rcases p with ⟨y', r'⟩
  have hqcoord : q = z + tangentNormalMap c.normal (y', r') := by
    calc
      q = z + (q - z) := by abel
      _ = z + tangentNormalMap c.normal (y', r') := by rw [← hp]
  have hcoord := tangentNormalMap_coordinate_bounds c.normal c.normal_unit y y' r r'
  have hdcoord : dist (tangentNormalMap c.normal (y, r))
      (tangentNormalMap c.normal (y', r')) = dist x q := by
    simp [x, hqcoord, dist_add_left]
  rw [hdcoord] at hcoord
  have hy' : ‖y'‖ < c.radius := by
    have htri : ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by
      calc
        ‖y'‖ = ‖(y' - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at htri
    have hnorm : ‖y - y'‖ < t := lt_of_le_of_lt hcoord.1 hdist
    linarith
  have hr' : |r'| < c.radius := by
    have htri : |r'| ≤ |r' - r| + |r| := by
      calc
        |r'| = |(r' - r) + r| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm] at htri
    have habs : |r - r'| < t := lt_of_le_of_lt hcoord.2 hdist
    linarith
  have hybig : y ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simp only [mem_ball, dist_zero_right]
    linarith
  have hy'big : y' ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simpa only [mem_ball, dist_zero_right] using hy'
  have houtside : r' ≤ c.graph y' := by
    by_contra hlt
    have hmem : z + tangentNormalMap c.normal (y', r') ∈ Ω :=
      (c.mem_iff y' hy' r' hr').2 (lt_of_not_ge hlt)
    exact hq (hqcoord ▸ hmem)
  have hgraph : |c.graph y - c.graph y'| ≤ (K : ℝ) * ‖y - y'‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      hK.dist_le_mul y hybig y' hy'big
  have hgapBound : r - c.graph y ≤ (1 + (K : ℝ)) * dist x q := by
    have habs₁ : r - r' ≤ |r - r'| := le_abs_self _
    have habs₂ : c.graph y' - c.graph y ≤ |c.graph y - c.graph y'| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h1 := hcoord.1
    have h2 := hcoord.2
    have hdistNonneg : 0 ≤ dist x q := dist_nonneg
    have hmul := mul_le_mul_of_nonneg_left h1 K.coe_nonneg
    nlinarith
  have hstrict : (1 + (K : ℝ)) * dist x q < (1 + (K : ℝ)) * t :=
    mul_lt_mul_of_pos_left hdist (by positivity)
  have hfactor : (1 + (K : ℝ)) * t < r - c.graph y := by
    have hlt : (1 + (K : ℝ)) * t < (2 + (K : ℝ)) * t := by
      apply mul_lt_mul_of_pos_right _ ht
      linarith
    have heq : (2 + (K : ℝ)) * t = r - c.graph y := by
      dsimp [t]
      field_simp
    simpa [heq] using hlt
  linarith

/-- A smaller coordinate box gives both distance bounds without imposing an
extra bound on the vertical gap: that bound follows from the graph slope. -/
theorem LipschitzGraphChart.boundaryDistance_comparison_on_box
    (c : LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : TangentPlane c.normal) (hy : ‖y‖ < c.radius / (4 * (1 + (K : ℝ))))
    (r : ℝ) (hr : |r| < c.radius / 4) (hinside : c.graph y < r) :
    (r - c.graph y) / (2 + (K : ℝ)) ≤
      boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) ∧
      boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) ≤ r - c.graph y := by
  have hden : 0 < 4 * (1 + (K : ℝ)) := by positivity
  have hyscale : ‖y‖ * (4 * (1 + (K : ℝ))) < c.radius :=
    (lt_div_iff₀ hden).mp hy
  have hKnorm : 0 ≤ (K : ℝ) * ‖y‖ := mul_nonneg K.coe_nonneg (norm_nonneg _)
  have hyquarter : ‖y‖ < c.radius / 4 := by nlinarith
  have hyball : y ∈ ball (0 : TangentPlane c.normal) c.radius := by
    simp only [mem_ball, dist_zero_right]
    linarith [c.radius_pos]
  have hg : |c.graph y| ≤ (K : ℝ) * ‖y‖ := by
    simpa only [c.graph_zero, dist_zero_right, Real.norm_eq_abs] using
      hK.dist_le_mul y hyball 0 (mem_ball_self c.radius_pos)
  have hgquarter : |c.graph y| < c.radius / 4 := by
    nlinarith [norm_nonneg y]
  have hgap : 0 < r - c.graph y := sub_pos.mpr hinside
  have hgapSmall : r - c.graph y ≤ c.radius / 2 := by
    have h := abs_sub r (c.graph y)
    linarith [le_abs_self (r - c.graph y)]
  refine ⟨c.verticalHeight_le_boundaryDistance K hK y hyquarter r hr hgap hgapSmall, ?_⟩
  have h := c.boundaryDistance_le_verticalHeight y (by linarith [c.radius_pos]) r
    (by linarith [c.radius_pos]) (by linarith [c.radius_pos])
  simpa only [abs_of_pos hgap] using h

/-- Every public domain chart supplies a uniform lower distance comparison on
its buffered box, with the chart and constant chosen before the test point. -/
theorem IsC1AlphaDomain.exists_graphChart_verticalHeight_lower
    (hΩ : IsC1AlphaDomain α Ω) (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ c : LipschitzGraphChart Ω z, ∃ K : ℝ≥0,
      ∀ y : TangentPlane c.normal, ‖y‖ < c.radius / 4 →
        ∀ r : ℝ, |r| < c.radius / 4 →
          0 < r - c.graph y → r - c.graph y ≤ c.radius / 2 →
            (r - c.graph y) / (2 + (K : ℝ)) ≤
              boundaryDistance Ω (z + tangentNormalMap c.normal (y, r)) := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_graphChart hΩ z hz
  obtain ⟨K, hK⟩ := c.graph_lipschitz
  exact ⟨c, K, fun y hy r hr hgap hsmall =>
    c.verticalHeight_le_boundaryDistance K hK y hy r hr hgap hsmall⟩

/-- Differentiating a defining function's zero set gives the implicit
derivative equation on the graph. -/
theorem LipschitzGraphChart.graph_definingFunction_derivative_identity
    (c : LipschitzGraphChart Ω z) (ρ : Space d → ℝ)
    (hρ : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      DifferentiableAt ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y)))
    (hroot : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ρ (z + tangentNormalMap c.normal (y, c.graph y)) = 0)
    (y : TangentPlane c.normal) (hy : y ∈ ball 0 c.radius)
    (v : TangentPlane c.normal) :
    (fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y))) (v : Space d) +
      (fderiv ℝ c.graph y) v *
        (fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y))) c.normal = 0 := by
  let F : TangentPlane c.normal → Space d := fun w =>
    z + tangentNormalMap c.normal (w, c.graph w)
  let L : TangentPlane c.normal →L[ℝ] Space d :=
    (TangentPlane c.normal).subtypeL + (fderiv ℝ c.graph y).smulRight c.normal
  have hg : HasFDerivAt c.graph (fderiv ℝ c.graph y) y := by
    have hd := c.graph_contDiffOn y hy
    exact (hd.differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hy) |>.hasFDerivAt
  have hF : HasFDerivAt F L y := by
    have hlin := ((TangentPlane c.normal).subtypeL).hasFDerivAt (x := y)
    have hsum := hlin.add (hg.smul_const c.normal)
    have hconst := hsum.const_add z
    simpa [F, L, tangentNormalMap_apply, add_apply] using hconst
  have hcomp : HasFDerivAt (fun w => ρ (F w))
      ((fderiv ℝ ρ (F y)).comp L) y := (hρ y hy).hasFDerivAt.comp y hF
  have hevent : (fun w => ρ (F w)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    exact hroot w hw
  have hzero : ((fderiv ℝ ρ (F y)).comp L) = 0 := by
    have hzeroDeriv : HasFDerivAt (fun _ : TangentPlane c.normal => (0 : ℝ))
        ((fderiv ℝ ρ (F y)).comp L) y :=
      hcomp.congr_of_eventuallyEq hevent.symm
    exact hzeroDeriv.fderiv.symm.trans (by simp)
  have hv := congrArg (fun A : TangentPlane c.normal →L[ℝ] ℝ => A v) hzero
  simpa [F, L, tangentNormalMap_apply, map_add, map_smul, mul_comm] using hv

/-- The difference of two implicit derivatives is controlled by the differences
of their tangential and normal coefficients. -/
private theorem implicit_derivative_difference_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G H A B : E →L[ℝ] ℝ) (a b m U V : ℝ)
    (hm : 0 < m) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : m ≤ |a|) (hb : m ≤ |b|)
    (hB : ‖B‖ ≤ U) (hAchange : ‖A - B‖ ≤ V)
    (hab : |a - b| ≤ V)
    (hGa : A + a • G = 0) (hHb : B + b • H = 0) :
    ‖G - H‖ ≤ (V + V * (U / m)) / m := by
  have hH : ‖H‖ ≤ U / m := by
    have heq : b • H = -B :=
      (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hHb)
    have hnorm : |b| * ‖H‖ = ‖B‖ := by
      calc
        |b| * ‖H‖ = ‖b • H‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ = ‖B‖ := by rw [heq, norm_neg]
    apply (le_div_iff₀ hm).2
    nlinarith [norm_nonneg H]
  have heq : a • (G - H) = -(A - B) - (a - b) • H := by
    have hGa' : a • G = -A :=
      (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hGa)
    have hHb' : b • H = -B :=
      (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hHb)
    calc
      a • (G - H) = a • G - a • H := by rw [smul_sub]
      _ = -(A - B) - (a - b) • H := by
        rw [hGa']
        have hB' : B = -(b • H) := (eq_neg_iff_add_eq_zero).2 hHb
        rw [hB']
        module
  have hnorm : |a| * ‖G - H‖ ≤ V + V * (U / m) := by
    calc
      |a| * ‖G - H‖ = ‖a • (G - H)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖-(A - B) - (a - b) • H‖ := by rw [heq]
      _ ≤ ‖A - B‖ + ‖(a - b) • H‖ := by
        simpa only [norm_neg] using norm_sub_le (-(A - B)) ((a - b) • H)
      _ = ‖A - B‖ + |a - b| * ‖H‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ V + V * (U / m) := by
        have hquot : 0 ≤ U / m := div_nonneg hU hm.le
        nlinarith [norm_nonneg H]
  apply (le_div_iff₀ hm).2
  nlinarith [norm_nonneg (G - H)]

/-- Quantitative implicit differentiation along the zero graph. Here the two
coefficient difference hypotheses are the tangential and normal components of
the defining function's Hölder derivative estimate. -/
theorem LipschitzGraphChart.graphChart_derivative_holder
    (c : LipschitzGraphChart Ω z) (ρ : Space d → ℝ)
    (hρ : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      DifferentiableAt ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y)))
    (hroot : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ρ (z + tangentNormalMap c.normal (y, c.graph y)) = 0)
    (m : ℝ) (hm : 0 < m)
    (hNormal : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      m ≤ |(fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y))) c.normal|)
    (U : ℝ≥0) (hUpper : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ‖fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y))‖ ≤ U)
    (H : ℝ≥0) (hα : 0 ≤ α)
    (hHolder : HolderOnWith H α.toNNReal
      (fun y : TangentPlane c.normal =>
        fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y)))
      (ball 0 c.radius))
    (y y' : TangentPlane c.normal)
    (hy : y ∈ ball 0 c.radius) (hy' : y' ∈ ball 0 c.radius) :
    ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
      ((H : ℝ) + (H : ℝ) * ((U : ℝ) / m)) / m * dist y y' ^ α := by
  let F : TangentPlane c.normal → Space d := fun w =>
    z + tangentNormalMap c.normal (w, c.graph w)
  let D : TangentPlane c.normal → (Space d →L[ℝ] ℝ) := fun w => fderiv ℝ ρ (F w)
  let A : TangentPlane c.normal → (TangentPlane c.normal →L[ℝ] ℝ) :=
    fun w => (D w).comp (TangentPlane c.normal).subtypeL
  let b : TangentPlane c.normal → ℝ := fun w => (D w) c.normal
  have hEq (w : TangentPlane c.normal) (hw : w ∈ ball 0 c.radius) :
      A w + b w • fderiv ℝ c.graph w = 0 := by
    ext v
    have hi := c.graph_definingFunction_derivative_identity ρ hρ hroot w hw v
    simpa [A, b, D, F, add_apply, smul_eq_mul,
      mul_comm] using hi
  have hD : ‖D y - D y'‖ ≤ (H : ℝ) * dist y y' ^ α := by
    have hh := hHolder.dist_le hy hy'
    have hα' : (α.toNNReal : ℝ) = α := Real.coe_toNNReal α hα
    simpa only [D, F, dist_eq_norm, hα'] using hh
  have hA : ‖A y - A y'‖ ≤ (H : ℝ) * dist y y' ^ α := by
    have heq : A y - A y' = (D y - D y').comp (TangentPlane c.normal).subtypeL := by
      ext v
      simp [A]
    rw [heq]
    exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => by
      simpa using (D y - D y').le_opNorm (v : Space d))).trans hD
  have hb : |b y - b y'| ≤ (H : ℝ) * dist y y' ^ α := by
    have heq : b y - b y' = (D y - D y') c.normal := by simp [b]
    rw [heq]
    calc
      |(D y - D y') c.normal| = ‖(D y - D y') c.normal‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D y - D y'‖ * ‖c.normal‖ := (D y - D y').le_opNorm _
      _ = ‖D y - D y'‖ := by rw [c.normal_unit, mul_one]
      _ ≤ _ := hD
  have hAy' : ‖A y'‖ ≤ (U : ℝ) := by
    have hle : ‖A y'‖ ≤ ‖D y'‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      change ‖D y' (v : Space d)‖ ≤ ‖D y'‖ * ‖v‖
      simpa using (D y').le_opNorm (v : Space d)
    exact hle.trans (hUpper y' hy')
  have hh := implicit_derivative_difference_bound
    (fderiv ℝ c.graph y) (fderiv ℝ c.graph y') (A y) (A y')
    (b y) (b y') m (U : ℝ) ((H : ℝ) * dist y y' ^ α)
    hm U.coe_nonneg (mul_nonneg H.coe_nonneg (Real.rpow_nonneg (dist_nonneg) _))
    (hNormal y hy) (hNormal y' hy') hAy' hA hb
    (hEq y hy) (hEq y' hy')
  calc
    ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
        (((H : ℝ) * dist y y' ^ α) +
          ((H : ℝ) * dist y y' ^ α) * ((U : ℝ) / m)) / m := hh
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- A Hölder bound for the defining derivative on the ambient neighborhood
restricts to the graph, with the graph's Lipschitz distortion retained. -/
theorem LipschitzGraphChart.defining_derivative_holder_on_graph
    (c : LipschitzGraphChart Ω z) (ρ : Space d → ℝ)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (T : Set (Space d))
    (hmap : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      z + tangentNormalMap c.normal (y, c.graph y) ∈ T)
    (H : ℝ≥0)
    (hHolder : HolderOnWith H α.toNNReal (fderiv ℝ ρ) T) :
    HolderOnWith (H * (1 + K) ^ (α.toNNReal : ℝ)) α.toNNReal
      (fun y : TangentPlane c.normal =>
        fderiv ℝ ρ (z + tangentNormalMap c.normal (y, c.graph y)))
      (ball 0 c.radius) := by
  let F : TangentPlane c.normal → Space d := fun y =>
    z + tangentNormalMap c.normal (y, c.graph y)
  have hF : LipschitzOnWith (1 + K) F (ball 0 c.radius) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy y' hy'
    have hg := hK.dist_le_mul y hy y' hy'
    have hdiff : F y - F y' =
        ((y - y' : TangentPlane c.normal) : Space d) +
          (c.graph y - c.graph y') • c.normal := by
      simp [F, tangentNormalMap, sub_smul, add_sub_add_comm]
    calc
      dist (F y) (F y') = ‖F y - F y'‖ := dist_eq_norm _ _
      _ = ‖((y - y' : TangentPlane c.normal) : Space d) +
          (c.graph y - c.graph y') • c.normal‖ := by rw [hdiff]
      _ ≤ ‖((y - y' : TangentPlane c.normal) : Space d)‖ +
          ‖(c.graph y - c.graph y') • c.normal‖ := norm_add_le _ _
      _ = dist y y' + dist (c.graph y) (c.graph y') := by
        simp [dist_eq_norm, norm_smul, c.normal_unit, Real.norm_eq_abs]
      _ ≤ dist y y' + (K : ℝ) * dist y y' := by
        simpa only [add_comm] using add_le_add_left hg (dist y y')
      _ = ((1 + K : ℝ≥0) : ℝ) * dist y y' := by
        change dist y y' + (K : ℝ) * dist y y' = (1 + (K : ℝ)) * dist y y'
        ring
  have hcomp := hHolder.comp hF.holderOnWith (fun y hy => hmap y hy)
  simpa only [Function.comp_def, mul_one] using hcomp

/-- The public defining function yields a smaller chart with a quantitative
pairwise derivative bound. -/
theorem IsC1AlphaDomain.exists_graphChart_derivative_bound
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ c : LipschitzGraphChart Ω z, ∃ C : ℝ≥0,
      ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
        ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
          ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
            (C : ℝ) * dist y y' ^ α := by
  obtain ⟨c, R, hR, ρ, hρOn, ⟨H, hH⟩, hneg, hmap, hroot⟩ :=
    IsC1AlphaDomain.exists_graphChart_with_definingData hΩ z hz
  let F : TangentPlane c.normal → Space d := fun y =>
    z + tangentNormalMap c.normal (y, c.graph y)
  have hF0 : F 0 = z := by simp [F, tangentNormalMap, c.graph_zero]
  have hzeroBall : (0 : TangentPlane c.normal) ∈ ball 0 c.radius :=
    mem_ball_self c.radius_pos
  have hgcont : ContinuousAt c.graph 0 :=
    (c.graph_contDiffOn.contDiffAt (isOpen_ball.mem_nhds hzeroBall)).continuousAt
  have hFcont : ContinuousAt F 0 := by
    unfold F tangentNormalMap
    fun_prop
  have hρcont : ContinuousAt (fderiv ℝ ρ) z :=
    (hρOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt_fderiv
      (by decide)
  have hDcont : ContinuousAt (fun y => fderiv ℝ ρ (F y)) 0 := by
    have hρcont' : ContinuousAt (fderiv ℝ ρ) (F 0) := by
      simpa only [hF0] using hρcont
    exact hρcont'.comp hFcont
  let m : ℝ := -((fderiv ℝ ρ z) c.normal) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  have hnear : ∀ᶠ y : TangentPlane c.normal in 𝓝 0,
      ‖fderiv ℝ ρ (F y) - fderiv ℝ ρ z‖ < m := by
    have hball : ball (fderiv ℝ ρ z) m ∈ 𝓝 (fderiv ℝ ρ z) :=
      Metric.ball_mem_nhds _ hm
    have hball' : ball (fderiv ℝ ρ (F 0)) m ∈ 𝓝 (fderiv ℝ ρ (F 0)) := by
      simpa only [hF0] using hball
    have hh := hDcont.tendsto.eventually hball'
    simpa only [hF0, mem_ball, dist_eq_norm] using hh
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min ε c.radius / 2
  have hr : 0 < r := by
    dsimp [r]
    have := lt_min hε c.radius_pos
    linarith
  have hrle : r ≤ c.radius := by
    dsimp [r]
    have := min_le_right ε c.radius
    linarith [c.radius_pos]
  have hrε : r < ε := by
    dsimp [r]
    have := min_le_left ε c.radius
    linarith
  let c' := c.restrictRadius r hr hrle
  have hsmall (y : TangentPlane c.normal) (hy : y ∈ ball 0 r) :
      ‖fderiv ℝ ρ (F y) - fderiv ℝ ρ z‖ < m := by
    apply hεball
    have hyn : ‖y‖ < r := by simpa only [mem_ball, dist_zero_right] using hy
    simpa only [mem_ball, dist_zero_right] using lt_trans hyn hrε
  have hNormal (y : TangentPlane c.normal) (hy : y ∈ ball 0 r) :
      m ≤ |(fderiv ℝ ρ (F y)) c.normal| := by
    have heval : |(fderiv ℝ ρ (F y)) c.normal -
        (fderiv ℝ ρ z) c.normal| ≤
        ‖fderiv ℝ ρ (F y) - fderiv ℝ ρ z‖ := by
      calc
        |(fderiv ℝ ρ (F y)) c.normal - (fderiv ℝ ρ z) c.normal| =
            ‖(fderiv ℝ ρ (F y) - fderiv ℝ ρ z) c.normal‖ := by
          simp [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ ρ (F y) - fderiv ℝ ρ z‖ * ‖c.normal‖ :=
          (fderiv ℝ ρ (F y) - fderiv ℝ ρ z).le_opNorm _
        _ = _ := by rw [c.normal_unit, mul_one]
    have habs : |(fderiv ℝ ρ z) c.normal| -
        |(fderiv ℝ ρ (F y)) c.normal| ≤
        |(fderiv ℝ ρ (F y)) c.normal - (fderiv ℝ ρ z) c.normal| := by
      simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub
        ((fderiv ℝ ρ z) c.normal) ((fderiv ℝ ρ (F y)) c.normal)
    have hbase : |(fderiv ℝ ρ z) c.normal| = 2 * m := by
      rw [abs_of_neg hneg]
      dsimp [m]
      ring
    nlinarith [hsmall y hy, abs_nonneg ((fderiv ℝ ρ (F y)) c.normal)]
  let U : ℝ≥0 := ⟨‖fderiv ℝ ρ z‖ + m, by positivity⟩
  have hUpper (y : TangentPlane c.normal) (hy : y ∈ ball 0 r) :
      ‖fderiv ℝ ρ (F y)‖ ≤ (U : ℝ) := by
    change ‖fderiv ℝ ρ (F y)‖ ≤ ‖fderiv ℝ ρ z‖ + m
    have htri := norm_add_le
      (fderiv ℝ ρ (F y) - fderiv ℝ ρ z) (fderiv ℝ ρ z)
    have heq : (fderiv ℝ ρ (F y) - fderiv ℝ ρ z) + fderiv ℝ ρ z =
        fderiv ℝ ρ (F y) := sub_add_cancel _ _
    rw [heq] at htri
    linarith [hsmall y hy]
  obtain ⟨K, hK⟩ := c'.graph_lipschitz
  let H' : ℝ≥0 := H * (1 + K) ^ (α.toNNReal : ℝ)
  have hGraphHolder : HolderOnWith H' α.toNNReal
      (fun y : TangentPlane c.normal => fderiv ℝ ρ (F y)) (ball 0 r) := by
    exact c'.defining_derivative_holder_on_graph ρ K hK (ball z R)
      (fun y hy => hmap y ((ball_subset_ball hrle) hy)) H hH
  let C : ℝ≥0 := ⟨((H' : ℝ) + (H' : ℝ) * ((U : ℝ) / m)) / m, by positivity⟩
  refine ⟨c', C, ?_⟩
  intro y hy y' hy'
  have hρdiff (w : TangentPlane c.normal) (hw : w ∈ ball 0 r) :
      DifferentiableAt ℝ ρ (F w) := by
    exact ((hρOn.contDiffAt (isOpen_ball.mem_nhds
      (hmap w ((ball_subset_ball hrle) hw)))).differentiableAt (by decide))
  exact c'.graphChart_derivative_holder ρ hρdiff
    (fun w hw => hroot w ((ball_subset_ball hrle) hw)) m hm hNormal U hUpper
    H' hα.le hGraphHolder y y' hy hy'

/-- A public C¹,α boundary point has a quantitative tangent-normal graph. -/
theorem IsC1AlphaDomain.exists_C1AlphaGraphChart
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (z : Space d) (hz : z ∈ frontier Ω) :
    Nonempty (C1AlphaGraphChart α Ω z) := by
  obtain ⟨c, C, hC⟩ :=
    IsC1AlphaDomain.exists_graphChart_derivative_bound hΩ hα z hz
  exact ⟨{ toLipschitzGraphChart := c, graph_holder := ⟨C, hC⟩ }⟩

/-- Tangent normalization and a Hölder derivative bound control the derivative
throughout a smaller ball. -/
theorem C1AlphaGraphChart.graph_derivative_small
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0) (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    {R : ℝ} (hRsmall : R ≤ c.radius)
    {y : TangentPlane c.normal} (hy : y ∈ ball (0 : TangentPlane c.normal) R) :
    ‖fderiv ℝ c.graph y‖ ≤ (C : ℝ) * R ^ α := by
  have hybig : y ∈ ball (0 : TangentPlane c.normal) c.radius :=
    ball_subset_ball hRsmall hy
  have hzero : (0 : TangentPlane c.normal) ∈ ball 0 c.radius :=
    mem_ball_self c.radius_pos
  have hdist := hC y hybig 0 hzero
  simp only [c.graph_deriv_zero, sub_zero, dist_zero_right] at hdist
  have hnorm : ‖y‖ ≤ R := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)
  exact hdist.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hnorm hα.le) C.coe_nonneg)

/-- The Lipschitz constant on a ball of radius `R` is bounded by `C R^α`. -/
theorem C1AlphaGraphChart.graph_smallSlope
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0) (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ c.radius) :
    LipschitzOnWith ⟨(C : ℝ) * R ^ α,
      mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR.le _)⟩
      c.graph (ball 0 R) := by
  apply (convex_ball (0 : TangentPlane c.normal) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (𝕜 := ℝ)
  · intro y hy
    have hybig : y ∈ ball (0 : TangentPlane c.normal) c.radius :=
      ball_subset_ball hRsmall hy
    exact ((c.graph_contDiffOn y hybig).differentiableWithinAt (by decide)).differentiableAt
      (isOpen_ball.mem_nhds hybig)
  · intro y hy
    exact_mod_cast c.graph_derivative_small hα C hC hRsmall hy

/-- Rescaling a tangent-normalized graph preserves the `C R^α` slope bound
on the unit tangent ball. -/
theorem C1AlphaGraphChart.graphChart_rescale_smallSlope
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0) (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ c.radius) :
    LipschitzOnWith ⟨(C : ℝ) * R ^ α,
      mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR.le _)⟩
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y))
      (ball 0 1) := by
  let K : ℝ≥0 := ⟨(C : ℝ) * R ^ α,
      mul_nonneg C.coe_nonneg (Real.rpow_nonneg hR.le _)⟩
  have hLip : LipschitzOnWith K c.graph (ball 0 R) :=
    c.graph_smallSlope hα C hC hR hRsmall
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy y' hy'
  have hmem (w : TangentPlane c.normal) (hw : w ∈ ball (0 : TangentPlane c.normal) 1) :
      R • w ∈ ball (0 : TangentPlane c.normal) R := by
    have hnorm : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    simpa [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR] using (mul_lt_mul_of_pos_left hnorm hR)
  have h := hLip.dist_le_mul (R • y) (hmem y hy) (R • y') (hmem y' hy')
  have hscale : dist (R • y) (R • y') = R * dist y y' := by
    simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hout : dist (R⁻¹ * c.graph (R • y)) (R⁻¹ * c.graph (R • y')) =
      R⁻¹ * dist (c.graph (R • y)) (c.graph (R • y')) := by
    simp [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  rw [hscale] at h
  rw [hout]
  calc
    R⁻¹ * dist (c.graph (R • y)) (c.graph (R • y')) ≤
        R⁻¹ * ((K : ℝ) * (R * dist y y')) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = (K : ℝ) * dist y y' := by field_simp

/-- A scale depending only on the initial radius, Hölder coefficient, exponent,
and requested slope. The added one also covers a zero Hölder coefficient. -/
def smallSlopeRadius (α : ℝ) (M : ℝ≥0) (ρ : ℝ) (δ : ℝ≥0) : ℝ :=
  min ρ (((δ : ℝ) / (1 + (M : ℝ))) ^ (α⁻¹))

/-- The explicit scale is positive and controls the slope at every smaller
positive scale, independently of the chart and its test points. -/
theorem smallSlopeRadius_spec (hα : 0 < α) (M : ℝ≥0)
    {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ≥0) (hδ : 0 < δ) :
    0 < smallSlopeRadius α M ρ δ ∧ smallSlopeRadius α M ρ δ ≤ ρ ∧
      ∀ R : ℝ, 0 < R → R ≤ smallSlopeRadius α M ρ δ →
        (M : ℝ) * R ^ α ≤ (δ : ℝ) := by
  have hden : 0 < 1 + (M : ℝ) := by positivity
  have hq : 0 < (δ : ℝ) / (1 + (M : ℝ)) := div_pos hδ hden
  refine ⟨lt_min hρ (Real.rpow_pos_of_pos hq _), min_le_left _ _, ?_⟩
  intro R hR hsmall
  have hcap : R ≤ ((δ : ℝ) / (1 + (M : ℝ))) ^ (α⁻¹) :=
    hsmall.trans (min_le_right _ _)
  have hpow : R ^ α ≤ (δ : ℝ) / (1 + (M : ℝ)) := by
    calc
      R ^ α ≤ (((δ : ℝ) / (1 + (M : ℝ))) ^ (α⁻¹)) ^ α :=
        Real.rpow_le_rpow hR.le hcap hα.le
      _ = (δ : ℝ) / (1 + (M : ℝ)) := by
        rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc
    (M : ℝ) * R ^ α ≤ (1 + (M : ℝ)) * R ^ α :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _)
    _ ≤ (1 + (M : ℝ)) * ((δ : ℝ) / (1 + (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow hden.le
    _ = (δ : ℝ) := mul_div_cancel₀ _ hden.ne'

/-- At all scales below the explicit radius the rescaled chart obeys the
requested slope. The cutoff depends only on `C`, `α`, and the initial radius. -/
theorem C1AlphaGraphChart.graphChart_rescale_smallSlope_explicit
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0) (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (δ : ℝ≥0) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hRsmall : R ≤ smallSlopeRadius α C c.radius δ) :
    LipschitzOnWith δ
      (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y))
      (ball 0 1) := by
  obtain ⟨_, hcap, hbound⟩ := smallSlopeRadius_spec hα C c.radius_pos δ hδ
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy y' hy'
  exact ((c.graphChart_rescale_smallSlope hα C hC hR (hRsmall.trans hcap)).dist_le_mul
    y hy y' hy').trans
      (mul_le_mul_of_nonneg_right (hbound R hR hRsmall) dist_nonneg)

/-- The radius is selected before the points in the rescaled chart. -/
theorem C1AlphaGraphChart.exists_rescale_smallSlope_radius
    (c : C1AlphaGraphChart α Ω z) (hα : 0 < α)
    (C : ℝ≥0) (hC : ∀ y ∈ ball (0 : TangentPlane c.normal) c.radius,
      ∀ y' ∈ ball (0 : TangentPlane c.normal) c.radius,
        ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
          (C : ℝ) * dist y y' ^ α)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ c.radius ∧
      LipschitzOnWith δ
        (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y))
        (ball 0 1) := by
  obtain ⟨hR, hRsmall, _⟩ := smallSlopeRadius_spec hα C c.radius_pos δ hδ
  exact ⟨smallSlopeRadius α C c.radius δ, hR, hRsmall,
    c.graphChart_rescale_smallSlope_explicit hα C hC δ hδ hR le_rfl⟩

/-- From the public domain hypothesis, choose a positive chart radius before
the test points so that the rescaled boundary slope is below the request. -/
theorem IsC1AlphaDomain.exists_rescale_smallSlope_radius
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (_hα1 : α < 1)
    (z : Space d) (hz : z ∈ frontier Ω)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ c : C1AlphaGraphChart α Ω z, ∃ R : ℝ, 0 < R ∧ R ≤ c.radius ∧
      LipschitzOnWith δ
        (fun y : TangentPlane c.normal => R⁻¹ * c.graph (R • y))
        (ball 0 1) := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_C1AlphaGraphChart hΩ hα z hz
  obtain ⟨C, hC⟩ := c.graph_holder
  obtain ⟨R, hR, hRsmall, hLip⟩ :=
    c.exists_rescale_smallSlope_radius hα C hC δ hδ
  exact ⟨c, R, hR, hRsmall, hLip⟩


end MathLeanDirichletHeatKernelBounds.Internal
