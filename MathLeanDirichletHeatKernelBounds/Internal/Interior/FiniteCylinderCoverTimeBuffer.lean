/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.TimeMargins
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! A finite family of physical cylinders covers any fixed smaller
unit spatial cylinder at any prescribed positive child ratio and positive time
buffer. This is geometry only; the radius and cover precede all solution data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set Metric

/-- At any prescribed positive ratio, a fixed inner unit cylinder has a finite
cover whose radius-`R` parents remain in the unit spatial ball and the larger
time window of radius τ.
The time margin is `τ ^ (2*s) - θ ^ (2*s)`, so the construction also covers
small fractional orders. -/
theorem finite_cylinder_cover_of_time_buffer_radius
    {d : ℕ} (s θ τ a : ℝ) (ha : 0 < a) (_hs : 0 < s) (_hθ : 0 < θ) (_hθ1 : θ < 1) (_hθτ : θ < τ)
    (R : ℝ) (hR : 0 < R) (hRspace : R < 1 - θ)
    (hRtime : R ^ (2 * s) < τ ^ (2 * s) - θ ^ (2 * s)) :
    ∃ C : Finset (ℝ × Space d),
      (∀ c ∈ C, backwardInterval s c.1 R ⊆ Ioo (-(τ ^ (2 * s))) 0) ∧
      (∀ c ∈ C, Metric.ball c.2 R ⊆ Metric.ball (0 : Space d) 1) ∧
      centeredCylinder s (Set.univ : Set (Space d)) 0 0 θ ⊆
        ⋃ c ∈ C, centeredCylinder s (Set.univ : Set (Space d)) c.1 c.2 (R * a) := by
  classical
  have hRspace' : R < 1 - θ := hRspace
  have hmargin : θ ^ (2 * s) + R ^ (2 * s) < τ ^ (2 * s) := by linarith
  let depth : ℝ := (R * a) ^ (2 * s)
  let shift : ℝ := depth / 2
  let timeRadius : ℝ := depth / 4
  let spaceRadius : ℝ := R * a / 2
  have hdepth : 0 < depth := by
    dsimp [depth]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hshift : 0 < shift := by positivity
  have htimeRadius : 0 < timeRadius := by positivity
  have hspaceRadius : 0 < spaceRadius := by positivity
  have htimeRadiusShift : timeRadius < shift := by
    dsimp [timeRadius, shift]
    linarith
  have hshiftRadius : shift + timeRadius < depth := by
    dsimp [timeRadius, shift]
    linarith
  have hspaceRadiusLe : spaceRadius ≤ R * a := by
    dsimp [spaceRadius]
    exact half_le_self (mul_pos hR ha).le
  let K : Set (SpaceTime d) :=
    Icc (-(θ ^ (2 * s))) 0 ×ˢ Metric.closedBall (0 : Space d) θ
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc.prod (isCompact_closedBall (0 : Space d) θ)
  let center : K → ℝ × Space d :=
    fun z => (min 0 (z.val.1 + shift), z.val.2)
  let U : K → Set (SpaceTime d) := fun z =>
    Ioo (z.val.1 - timeRadius) (z.val.1 + timeRadius) ×ˢ
      Metric.ball z.val.2 spaceRadius
  have hUopen : ∀ z : K, IsOpen (U z) := by
    intro z
    exact isOpen_Ioo.prod Metric.isOpen_ball
  have hcover : K ⊆ ⋃ z : K, U z := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change z.1 ∈ Ioo (z.1 - timeRadius) (z.1 + timeRadius) ∧
      z.2 ∈ Metric.ball z.2 spaceRadius
    exact ⟨⟨by linarith [htimeRadius], by linarith [htimeRadius]⟩,
      Metric.mem_ball_self hspaceRadius⟩
  obtain ⟨F, hF⟩ := hKcompact.elim_finite_subcover U hUopen hcover
  let C : Finset (ℝ × Space d) := F.image center
  have hcenterBounds (z : K) : z.val.1 ≤ (center z).1 ∧ (center z).1 ≤ 0 := by
    dsimp [center]
    exact ⟨le_min z.property.1.2 (by linarith [hshift]), min_le_left _ _⟩
  have houterTime (z : K) :
      backwardInterval s (center z).1 R ⊆ Ioo (-(τ ^ (2 * s))) 0 := by
    intro t ht
    have hcent := hcenterBounds z
    have hcentLower : -(θ ^ (2 * s)) ≤ (center z).1 :=
      z.property.1.1.trans hcent.1
    have hleft : -(τ ^ (2 * s)) < (center z).1 - R ^ (2 * s) := by linarith [hmargin]
    exact ⟨hleft.trans ht.1, ht.2.trans_le hcent.2⟩
  have houterSpace (z : K) :
      Metric.ball (center z).2 R ⊆ Metric.ball (0 : Space d) 1 := by
    intro y hy
    have hyz : dist y z.val.2 < R := Metric.mem_ball.mp hy
    have hzc : dist z.val.2 0 ≤ θ := Metric.mem_closedBall.mp z.property.2
    have htriangle := dist_triangle y z.val.2 (0 : Space d)
    have hsmall : dist y z.val.2 + dist z.val.2 0 < 1 := by linarith [hRspace']
    exact Metric.mem_ball.mpr (lt_of_le_of_lt htriangle hsmall)
  have hnearCylinder (i : K) {z : SpaceTime d}
      (hz : z ∈ U i) (hztime : z.1 < 0) :
      z ∈ centeredCylinder s (Set.univ : Set (Space d))
        (center i).1 (center i).2 (R * a) := by
    rcases hz with ⟨ht, hx⟩
    have htime : z.1 ∈ backwardInterval s (center i).1 (R * a) := by
      change (center i).1 - depth < z.1 ∧ z.1 < (center i).1
      by_cases htop : i.val.1 + shift ≤ 0
      · have hcenter : (center i).1 = i.val.1 + shift := by
          dsimp [center]
          rw [min_eq_right htop]
        rw [hcenter]
        constructor
        · have hleft : i.val.1 + shift - depth < i.val.1 - timeRadius := by
            linarith [hshiftRadius]
          exact hleft.trans ht.1
        · have hright : i.val.1 + timeRadius < i.val.1 + shift := by
            linarith [htimeRadiusShift]
          exact ht.2.trans hright
      · have htopPos : 0 < i.val.1 + shift := lt_of_not_ge htop
        have hcenter : (center i).1 = 0 := by
          dsimp [center]
          rw [min_eq_left htopPos.le]
        rw [hcenter]
        constructor
        · have hleft : -depth < i.val.1 - timeRadius := by
            linarith [hshiftRadius]
          simpa only [zero_sub] using hleft.trans ht.1
        · exact hztime
    have hspace : z.2 ∈ Metric.ball (center i).2 (R * a) := by
      change z.2 ∈ Metric.ball i.val.2 (R * a)
      exact Metric.ball_subset_ball hspaceRadiusLe hx
    exact ⟨htime, ⟨Set.mem_univ _, hspace⟩⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact houterTime z
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact houterSpace z
  · intro z hz
    change z.1 ∈ backwardInterval s 0 θ ∧
      z.2 ∈ Set.univ ∩ Metric.ball (0 : Space d) θ at hz
    rcases hz with ⟨ht, hx⟩
    have hzK : z ∈ K := by
      change z.1 ∈ Icc (-(θ ^ (2 * s))) 0 ∧
        z.2 ∈ Metric.closedBall (0 : Space d) θ
      exact ⟨⟨by simpa only [zero_sub] using ht.1.le, ht.2.le⟩,
        Metric.ball_subset_closedBall hx.2⟩
    rcases Set.mem_iUnion₂.mp (hF hzK) with ⟨i, hiF, hzi⟩
    have hziCylinder := hnearCylinder i hzi ht.2
    exact Set.mem_iUnion₂.mpr
      ⟨center i, Finset.mem_image.mpr ⟨i, hiF, rfl⟩, hziCylinder⟩

/-- Choose the geometry before the solution data, for any prescribed positive
child ratio and larger time window. -/
theorem finite_cylinder_cover_time_buffer
    {d : ℕ} (s θ τ a : ℝ) (ha : 0 < a) (hs : 0 < s) (hθ : 0 < θ) (hθ1 : θ < 1) (hθτ : θ < τ) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : Finset (ℝ × Space d),
      (∀ c ∈ C, backwardInterval s c.1 R ⊆ Ioo (-(τ ^ (2 * s))) 0) ∧
      (∀ c ∈ C, Metric.ball c.2 R ⊆ Metric.ball (0 : Space d) 1) ∧
      centeredCylinder s (Set.univ : Set (Space d)) 0 0 θ ⊆
        ⋃ c ∈ C, centeredCylinder s (Set.univ : Set (Space d)) c.1 c.2 (R * a) := by
  have hθpow : θ ^ (2 * s) < τ ^ (2 * s) :=
    Real.rpow_lt_rpow hθ.le hθτ (by positivity)
  have htimeMargin : 0 < τ ^ (2 * s) - θ ^ (2 * s) := by linarith
  have hspaceMargin : 0 < 1 - θ := by linarith
  obtain ⟨R, hR, hRspace, hRtime⟩ :=
    admissibleRadius_exists (2 * s) 1 (τ ^ (2 * s) - θ ^ (2 * s)) (1 - θ)
      (by positivity) (by norm_num) htimeMargin hspaceMargin
  refine ⟨R, hR, ?_⟩
  exact finite_cylinder_cover_of_time_buffer_radius s θ τ a ha hs hθ hθ1 hθτ
    R hR (by simpa only [one_mul] using hRspace)
    (by simpa only [one_mul] using hRtime)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
