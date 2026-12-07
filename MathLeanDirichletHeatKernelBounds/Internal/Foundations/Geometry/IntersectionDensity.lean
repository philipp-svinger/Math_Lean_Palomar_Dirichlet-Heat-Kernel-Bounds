/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity

/-! Exterior density for an intersection with a ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory

variable {d : ℕ}

/-- Exterior volume density at every boundary center, for radii at most `r₀`. -/
def ExteriorMeasureDensity (D : Set (Space d)) (c r₀ : ℝ) : Prop :=
  0 < c ∧ 0 < r₀ ∧
    ∀ w ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (volume : Measure (Space d)) (ball 0 (c * r)) ≤
        (volume : Measure (Space d)) (Dᶜ ∩ ball w r)

/-- Exterior volume density at every positive radius. -/
def ExteriorMeasureDensityAllScales (D : Set (Space d)) (c : ℝ) : Prop :=
  0 < c ∧
    ∀ w ∈ frontier D, ∀ r : ℝ, 0 < r →
      (volume : Measure (Space d)) (ball 0 (c * r)) ≤
        (volume : Measure (Space d)) (Dᶜ ∩ ball w r)

/-- An outward ball at a point on a sphere lies outside the original ball. -/
theorem sphere_exterior_ball (x₀ w : Space d) (R r : ℝ)
    (hR : 0 < R) (hw : w ∈ sphere x₀ R) (hr : 0 < r) :
    ∃ y : Space d, ball y (r / 4) ⊆ (ball x₀ R)ᶜ ∩ ball w r := by
  let u : Space d := R⁻¹ • (w - x₀)
  have hwu : w = x₀ + R • u := by
    simp [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hR)]
  have hu : ‖u‖ = 1 := by
    have hnorm : ‖w - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hw
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hnorm,
      inv_mul_cancel₀ (ne_of_gt hR)]
  let y := w + (r / 2) • u
  have hxy : dist x₀ y = R + r / 2 := by
    have hy : y = x₀ + (R + r / 2) • u := by
      simp only [y, hwu, add_smul]
      abel
    rw [hy, dist_eq_norm]
    simp [norm_smul, hu, abs_of_pos (by positivity : 0 < R + r / 2)]
  have hwy : dist w y = r / 2 := by
    rw [dist_comm, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by norm_num))]
  refine ⟨y, ?_⟩
  intro q hq
  have hqy : dist q y < r / 4 := by simpa [y] using hq
  constructor
  · intro hqb
    have ht := dist_triangle x₀ q y
    have hqball : dist x₀ q < R := by simpa [dist_comm x₀ q] using hqb
    rw [hxy] at ht
    linarith
  · change dist q w < r
    have ht := dist_triangle q y w
    rw [dist_comm y w, hwy] at ht
    linarith

/-- The pure ball has exterior density at every radius, including at its artificial boundary. -/
theorem ball_exteriorMeasureDensityAllScales (hd : 0 < d)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ExteriorMeasureDensityAllScales (ball x₀ R) (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  intro w hw r hr
  obtain ⟨y, hy⟩ := sphere_exterior_ball x₀ w R r hR
    (frontier_ball_subset_sphere hw) hr
  have hrad : 0 < r / 4 := by positivity
  calc
    (volume : Measure (Space d)) (ball 0 (1 / 4 * r)) =
        (volume : Measure (Space d)) (ball y (r / 4)) := by
          rw [ball_volume_eq_radius_pow hd 0 (by positivity : 0 < 1 / 4 * r),
            ball_volume_eq_radius_pow hd y hrad]
          congr 1
          ring_nf
    _ ≤ (volume : Measure (Space d)) ((ball x₀ R)ᶜ ∩ ball w r) :=
      measure_mono hy


private theorem volume_ball_center (hd : 0 < d) (x : Space d) (r : ℝ) (hr : 0 < r) :
    (volume : Measure (Space d)) (ball x r) =
      (volume : Measure (Space d)) (ball 0 r) := by
  rw [ball_volume_eq_radius_pow hd x hr, ball_volume_eq_radius_pow hd 0 hr]

/-- The local exterior density of the physical frontier passes to its
intersection with a ball; the other frontier component is the sphere. -/
theorem intersection_exteriorMeasureDensity
    (hd : 0 < d) {Ω : Set (Space d)} (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (c δ : ℝ) (hc : 0 < c) (hcsmall : c ≤ 1 / 4) (hδ : 0 < δ)
    (hphysical : ∀ w ∈ frontier Ω ∩ closedBall x₀ R,
      ∀ r : ℝ, 0 < r → r ≤ δ →
        (volume : Measure (Space d)) (ball 0 (c * r)) ≤
          (volume : Measure (Space d)) (Ωᶜ ∩ ball w r)) :
    ExteriorMeasureDensity (Ω ∩ ball x₀ R) c δ := by
  refine ⟨hc, hδ, ?_⟩
  intro w hw r hr hrδ
  rcases frontier_inter_subset Ω (ball x₀ R) hw with hwΩ | hwB
  · have hloc := hphysical w ⟨hwΩ.1, closure_ball_subset_closedBall hwΩ.2⟩ r hr hrδ
    exact hloc.trans (measure_mono (by
      intro q hq
      exact ⟨fun hD => hq.1 hD.1, hq.2⟩))
  · have hws : w ∈ sphere x₀ R := frontier_ball_subset_sphere hwB.2
    obtain ⟨y, hy⟩ := sphere_exterior_ball x₀ w R r hR hws hr
    have hrad : 0 < c * r := mul_pos hc hr
    have hquarter : c * r ≤ r / 4 := by nlinarith
    calc
      (volume : Measure (Space d)) (ball 0 (c * r)) ≤
          (volume : Measure (Space d)) (ball 0 (r / 4)) :=
        measure_mono (ball_subset_ball hquarter)
      _ = (volume : Measure (Space d)) (ball y (r / 4)) :=
        (volume_ball_center hd y (r / 4) (by positivity)).symm
      _ ≤ (volume : Measure (Space d)) ((Ω ∩ ball x₀ R)ᶜ ∩ ball w r) :=
        measure_mono (by
          intro q hq
          have hqball := hy hq
          exact ⟨fun hD => hqball.1 hD.2, hqball.2⟩)

/-- A compact physical boundary portion supplies the local hypothesis,
with the slope and scale fixed before the boundary center. -/
theorem IsC1AlphaDomain.ball_intersection_local_exteriorMeasureDensity
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hd : 0 < d) (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∃ c δ : ℝ, ExteriorMeasureDensity (Ω ∩ ball x₀ R) c δ := by
  let K : Set (Space d) := frontier Ω ∩ closedBall x₀ R
  have hK : IsCompact K := by
    exact (isCompact_closedBall x₀ R).inter_left isClosed_frontier
  have hKfront : K ⊆ frontier Ω := inter_subset_left
  obtain ⟨L, δ, hδ, hbound⟩ :=
    IsC1AlphaDomain.compact_uniform_two_sided_frontier_volume_lower
      hΩ hα hK hKfront hd
  let c : ℝ := 1 / (32 * (2 + (L : ℝ)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcsmall : c ≤ 1 / 4 := by
    dsimp [c]
    have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (2 + (L : ℝ)))
      (by norm_num : (0 : ℝ) < 4)).2
    nlinarith
  refine ⟨c, δ, intersection_exteriorMeasureDensity hd x₀ R hR c δ hc hcsmall hδ ?_⟩
  intro w hw r hr hrδ
  have h := (hbound w hw r hr hrδ).2
  have heq : r / (32 * (2 + (L : ℝ))) = c * r := by
    dsimp [c]
    ring
  rw [ball_volume_eq_radius_pow hd 0 (mul_pos hc hr), ← heq]
  exact h


/-- For scales at least four times the containing radius, a fixed-direction
ball lies outside the containing ball and inside the observation ball. -/
theorem bounded_set_large_scale_exterior_ball (hd : 0 < d)
    (x₀ w : Space d) (R r : ℝ) (hR : 0 < R)
    (hw : w ∈ closedBall x₀ R) (hr : 0 < r) (hlarge : 4 * R ≤ r) :
    ∃ y : Space d, ball y (r / 8) ⊆ (ball x₀ R)ᶜ ∩ ball w r := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := Space d)
    (x := 0) (r := 1)).2 (by norm_num)
  have hunorm : ‖u‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hu
  let y := x₀ + (r / 2) • u
  have hxy : dist x₀ y = r / 2 := by
    rw [dist_comm, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, hunorm, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by norm_num))]
  have hwy : dist w y ≤ R + r / 2 := by
    calc
      dist w y ≤ dist w x₀ + dist x₀ y := dist_triangle _ _ _
      _ ≤ R + r / 2 := by have := hw; simp only [mem_closedBall] at this; linarith
  refine ⟨y, ?_⟩
  intro q hq
  have hqy : dist q y < r / 8 := by simpa [y] using hq
  constructor
  · intro hqb
    have hqR : dist x₀ q < R := by simpa [dist_comm x₀ q] using hqb
    have ht := dist_triangle x₀ q y
    rw [hxy] at ht
    linarith
  · change dist q w < r
    have ht := dist_triangle q y w
    rw [dist_comm y w] at ht
    linarith

/-- A bounded set with local exterior density has density at every scale.
The large-scale constant records the ratio of the local radius to the
containing ball. -/
theorem ExteriorMeasureDensity.allScales_of_subset_ball
    (hd : 0 < d) {D : Set (Space d)} (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (hD : D ⊆ ball x₀ R)
    {c δ : ℝ} (hlocal : ExteriorMeasureDensity D c δ) :
    ExteriorMeasureDensityAllScales D
      (min (c * min δ R / (4 * R)) (1 / 8)) := by
  rcases hlocal with ⟨hc, hδ, hbound⟩
  let ρ := min δ R
  have hρ : 0 < ρ := lt_min hδ hR
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρR : ρ ≤ R := min_le_right _ _
  let c' := min (c * ρ / (4 * R)) (1 / 8)
  have hc' : 0 < c' := lt_min (by positivity) (by norm_num)
  have hc'c : c' ≤ c := by
    have h := min_le_left (c * ρ / (4 * R)) (1 / 8)
    dsimp [c']
    have hp : 0 ≤ c := le_of_lt hc
    have hR0 : 0 ≤ R := le_of_lt hR
    have hmul : c * ρ ≤ c * R := mul_le_mul_of_nonneg_left hρR hp
    have hdiv : c * ρ / (4 * R) ≤ c := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * R)).2
      nlinarith
    exact h.trans hdiv
  refine ⟨hc', ?_⟩
  intro w hw r hr
  have hwclosed : w ∈ closedBall x₀ R := by
    apply closure_ball_subset_closedBall
    exact closure_mono hD (frontier_subset_closure hw)
  by_cases hsmall : r ≤ ρ
  · have hcr : c' * r ≤ c * r := mul_le_mul_of_nonneg_right hc'c hr.le
    calc
      (volume : Measure (Space d)) (ball 0 (c' * r)) ≤
          (volume : Measure (Space d)) (ball 0 (c * r)) :=
        measure_mono (ball_subset_ball hcr)
      _ ≤ (volume : Measure (Space d)) (Dᶜ ∩ ball w r) :=
        hbound w hw r hr (hsmall.trans hρδ)
  · have hρr : ρ < r := lt_of_not_ge hsmall
    by_cases hmedium : r ≤ 4 * R
    · have hcr : c' * r ≤ c * ρ := by
        have h := min_le_left (c * ρ / (4 * R)) (1 / 8)
        have h1 : c' * r ≤ (c * ρ / (4 * R)) * r :=
          mul_le_mul_of_nonneg_right h hr.le
        have h2 : (c * ρ / (4 * R)) * r ≤ c * ρ := by
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (by positivity : 0 < 4 * R)).2
          exact mul_le_mul_of_nonneg_left hmedium (by positivity)
        exact h1.trans h2
      calc
        (volume : Measure (Space d)) (ball 0 (c' * r)) ≤
            (volume : Measure (Space d)) (ball 0 (c * ρ)) :=
          measure_mono (ball_subset_ball hcr)
        _ ≤ (volume : Measure (Space d)) (Dᶜ ∩ ball w ρ) :=
          hbound w hw ρ hρ hρδ
        _ ≤ (volume : Measure (Space d)) (Dᶜ ∩ ball w r) :=
          measure_mono (inter_subset_inter_right _ (ball_subset_ball hρr.le))
    · have hlarge : 4 * R ≤ r := le_of_not_ge hmedium
      obtain ⟨y, hy⟩ := bounded_set_large_scale_exterior_ball hd x₀ w R r hR
        hwclosed hr hlarge
      have hcr : c' * r ≤ r / 8 := by
        have h := min_le_right (c * ρ / (4 * R)) (1 / 8)
        have := mul_le_mul_of_nonneg_right h hr.le
        dsimp [c'] at this ⊢
        linarith
      calc
        (volume : Measure (Space d)) (ball 0 (c' * r)) ≤
            (volume : Measure (Space d)) (ball 0 (r / 8)) :=
          measure_mono (ball_subset_ball hcr)
        _ = (volume : Measure (Space d)) (ball y (r / 8)) :=
          (volume_ball_center hd y (r / 8) (by positivity)).symm
        _ ≤ (volume : Measure (Space d)) (Dᶜ ∩ ball w r) :=
          measure_mono (by
            intro q hq
            have hq' := hy hq
            exact ⟨fun hqD => hq'.1 (hD hqD), hq'.2⟩)


/-- Explicit chart coverage on the physical boundary of the replacement ball
is enough; no regularity or connectedness is imposed on the intersection. -/
theorem CompactBoundaryAtlas.ball_intersection_exteriorMeasureDensityAllScales
    {α : ℝ} {Ω : Set (Space d)} (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (a : CompactBoundaryAtlas α Ω (frontier Ω ∩ closedBall x₀ R))
    (hopen : IsOpen Ω) (hd : 0 < d) :
    ∃ c : ℝ, ExteriorMeasureDensityAllScales (Ω ∩ ball x₀ R) c := by
  obtain ⟨δ, hδ, hball⟩ :=
    a.uniform_frontier_exterior_corkscrew hopen inter_subset_left
  let c : ℝ := 1 / (32 * (2 + (a.lipschitz : ℝ)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcsmall : c ≤ 1 / 4 := by
    dsimp [c]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (2 + (a.lipschitz : ℝ)))
      (by norm_num : (0 : ℝ) < 4)).2
    have hL : 0 ≤ (a.lipschitz : ℝ) := a.lipschitz.coe_nonneg
    nlinarith
  have hlocal : ExteriorMeasureDensity (Ω ∩ ball x₀ R) c δ := by
    apply intersection_exteriorMeasureDensity hd x₀ R hR c δ hc hcsmall hδ
    intro w hw r hr hrδ
    obtain ⟨ν, _, hrad, hsub⟩ := hball w hw r hr hrδ
    have heq : r / (32 * (2 + (a.lipschitz : ℝ))) = c * r := by
      dsimp [c]
      ring
    calc
      (volume : Measure (Space d)) (ball 0 (c * r)) =
          (volume : Measure (Space d))
            (ball (w + (-r / 8) • ν) (r / (32 * (2 + (a.lipschitz : ℝ))))) := by
          rw [volume_ball_center hd _ _ hrad, heq]
      _ ≤ (volume : Measure (Space d)) (Ωᶜ ∩ ball w r) := measure_mono hsub
  exact ⟨_, ExteriorMeasureDensity.allScales_of_subset_ball hd x₀ R hR
    inter_subset_right hlocal⟩


/-- Charts covering the physical frontier in a ball enlarged by a factor of
two suffice for the exact replacement domain `Ω ∩ ball x₀ R`. -/
theorem CompactBoundaryAtlas.enlarged_ball_intersection_exteriorMeasureDensityAllScales
    {α : ℝ} {Ω : Set (Space d)} (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (a : CompactBoundaryAtlas α Ω (frontier Ω ∩ closedBall x₀ (2 * R)))
    (hopen : IsOpen Ω) (hd : 0 < d) :
    ∃ c : ℝ, ExteriorMeasureDensityAllScales (Ω ∩ ball x₀ R) c := by
  let a' : CompactBoundaryAtlas α Ω (frontier Ω ∩ closedBall x₀ R) :=
    { a with
      covers := by
        intro w hw
        apply a.covers w
        refine ⟨hw.1, ?_⟩
        exact (closedBall_subset_closedBall (show R ≤ 2 * R by linarith)) hw.2 }
  exact a'.ball_intersection_exteriorMeasureDensityAllScales x₀ R hR hopen hd

/-- The replacement domain has exterior density at all scales. The selected
constant depends on the compact chart portion and its margin relative to `R`. -/
theorem IsC1AlphaDomain.ball_intersection_exteriorMeasureDensityAllScales
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hd : 0 < d) (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, ExteriorMeasureDensityAllScales (Ω ∩ ball x₀ R) c := by
  obtain ⟨c, δ, hlocal⟩ :=
    IsC1AlphaDomain.ball_intersection_local_exteriorMeasureDensity
      hΩ hα hd x₀ R hR
  exact ⟨_, ExteriorMeasureDensity.allScales_of_subset_ball hd x₀ R hR
    inter_subset_right hlocal⟩

end MathLeanDirichletHeatKernelBounds.Internal
