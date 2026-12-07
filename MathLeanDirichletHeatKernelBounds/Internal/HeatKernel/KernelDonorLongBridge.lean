/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletNearDiagonalLower
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! A long-interval near-diagonal column lower bound controls the average of
the preceding row on a small interior ball, through the actual Chapman identity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- A ball at the long near-diagonal scale stays interior and every point in
it retains half the center's prescribed interior depth. -/
theorem long_bridge_ball_geometry
    {d : ℕ} (hd : 0 < d) {s depth κ ρ : ℝ}
    (hs : 0 < s) (hDepth : 0 < depth)
    (hρDepth : ρ ≤ depth / 4) (hρκ : ρ ≤ κ)
    {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (y : Ω)
    (hInterior : depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val) :
    depth * (m - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val ∧
      ball y.val (ρ * (m - a) ^ (1 / (2 * s))) ⊆ Ω ∧
      ∀ z ∈ ball y.val (ρ * (m - a) ^ (1 / (2 * s))),
        (depth / 2) * (m - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω z ∧
          dist y.val z ≤ κ * (m - a) ^ (1 / (2 * s)) := by
  let p : ℝ := 1 / (2 * s)
  let q : ℝ := m - a
  let T : ℝ := b - a
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; linarith
  have hT : 0 < T := by dsimp [T]; linarith
  have hqT : q ≤ T := by dsimp [q, T]; linarith
  have hqPow : 0 < q ^ p := Real.rpow_pos_of_pos hq _
  have hTPow : 0 < T ^ p := Real.rpow_pos_of_pos hT _
  have hPowLe : q ^ p ≤ T ^ p := Real.rpow_le_rpow hq.le hqT hp.le
  have hPowLeExplicit : (m - a) ^ (1 / (2 * s)) ≤ (b - a) ^ (1 / (2 * s)) := by
    simpa only [q, T, p] using hPowLe
  have hInteriorQ : depth * q ^ p ≤ boundaryDistance Ω y.val := by
    calc
      depth * q ^ p ≤ depth * (b - a) ^ (1 / (2 * s)) :=
        mul_le_mul_of_nonneg_left hPowLeExplicit hDepth.le
      _ ≤ boundaryDistance Ω y.val := hInterior
  have hRadiusDepth : ρ * q ^ p ≤ (depth / 4) * q ^ p :=
    mul_le_mul_of_nonneg_right hρDepth hqPow.le
  have hRadiusInterior : ρ * q ^ p ≤ boundaryDistance Ω y.val := by
    calc
      ρ * q ^ p ≤ (depth / 4) * q ^ p := hRadiusDepth
      _ ≤ depth * q ^ p := by nlinarith [hqPow.le, hDepth.le]
      _ ≤ boundaryDistance Ω y.val := hInteriorQ
  have hComplement := boundedDomain_compl_nonempty hd hBounded
  have hBall : ball y.val (ρ * q ^ p) ⊆ Ω :=
    (ball_subset_ball hRadiusInterior).trans
      (ball_boundaryDistance_subset y.property hΩ hComplement)
  refine ⟨hInteriorQ, ?_, ?_⟩
  · simpa only [q, p] using hBall
  · intro z hz
    have hDist : dist y.val z < ρ * q ^ p := by
      rw [dist_comm]
      exact mem_ball.mp hz
    have hBoundary := boundaryDistance_le_add_dist Ω y.val z
    have hDistDepth : dist y.val z ≤ (depth / 4) * q ^ p :=
      hDist.le.trans hRadiusDepth
    have hBoundaryZ : (depth / 2) * q ^ p ≤ boundaryDistance Ω z := by
      dsimp [q] at hInteriorQ hBoundary hDistDepth ⊢
      linarith
    have hDistκ : dist y.val z ≤ κ * q ^ p :=
      hDist.le.trans (mul_le_mul_of_nonneg_right hρκ hqPow.le)
    simpa only [q, p] using ⟨hBoundaryZ, hDistκ⟩

/-- An interior ball average is controlled by the endpoint density on a bounded open set. -/
theorem dirichlet_long_bridge_pointwise_to_average_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          ∫ z in ball y.val (ρ * (m - a) ^ (1 / (2 * s))), (k
              ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩).row x z ≤
            C * (m - a) ^ ((d : ℝ) / (2 * s)) *
              (k ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩).density (x, y) := by
  obtain ⟨κ, c, hκ, hc, hNear⟩ :=
    dirichlet_shifted_near_diagonal_lower_bounded_open_exists hd hs hs₁ hds hlower hupper
      (depth := depth / 2) (by positivity)
  let ρ : ℝ := min (depth / 4) (κ / 2)
  let C : ℝ := c⁻¹
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρDepth : ρ ≤ depth / 4 := min_le_left _ _
  have hρκ : ρ ≤ κ := (min_le_right _ _).trans (by linarith)
  refine ⟨C, ρ, inv_pos.mpr hc, hρ, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a m b ha ham hmb hb x y hInterior
  let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
  let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
  let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
  let L : ℝ := (m - a) ^ (1 / (2 * s))
  let B : Set (Space d) := ball y.val (ρ * L)
  have hL : 0 < L := by
    dsimp [L]
    exact Real.rpow_pos_of_pos (sub_pos.mpr ham) _
  obtain ⟨hInteriorLong, hBall, hBallPoint⟩ :=
    long_bridge_ball_geometry hd hs hDepth hρDepth hρκ ham hmb Ω hΩ
      hBounded y hInterior
  have hYHalf : (depth / 2) * L ≤ boundaryDistance Ω y.val := by
    have h := hInteriorLong
    change depth * L ≤ boundaryDistance Ω y.val at h
    dsimp [L] at h ⊢
    nlinarith [hDepth, Real.rpow_pos_of_pos (sub_pos.mpr ham) (1 / (2 * s))]
  have hColumnLower :
      ∀ z ∈ B, c / L ^ d ≤ (k am).column y z := by
    intro z hz
    have hzΩ : z ∈ Ω := hBall hz
    let z' : Ω := ⟨z, hzΩ⟩
    obtain ⟨hDepthZ, hDistZY⟩ := hBallPoint z hz
    have hDepthMin : (depth / 2) * L ≤
        min (boundaryDistance Ω z) (boundaryDistance Ω y.val) :=
      le_min hDepthZ hYHalf
    have hNearDist : dist z'.val y.val ≤ κ * (m - a) ^ (1 / (2 * s)) := by
      rw [dist_comm]
      exact hDistZY
    have hNearValue := hNear Ω hΩ hBounded K hK k hComp
      a m ha ham (hmb.le.trans hb) z' y hDepthMin hNearDist
    change c / L ^ d ≤ (k am).density (z', y) at hNearValue
    simpa only [ContinuousEndpointKernel.column, kernelSectionZero_of_mem _ hzΩ, L]
      using hNearValue
  let μ : Measure (Space d) := volume.restrict Ω
  let A : ℝ := c / L ^ d
  let f : Space d → ℝ := (k mb).row x
  let g : Space d → ℝ := (k am).column y
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hLpow : 0 < L ^ d := pow_pos hL _
  have hA : 0 < A := by dsimp [A]; exact div_pos hc hLpow
  have hfInt : Integrable f μ := by
    exact ((k mb).row_data x).1.integrable (by norm_num)
  have hLowerInt : Integrable (fun z => B.indicator (fun w => A * f w) z) μ :=
    (hfInt.const_mul A).indicator measurableSet_ball
  have hfNonneg (z : Space d) : 0 ≤ f z := by
    by_cases hz : z ∈ Ω
    · simpa only [f, ContinuousEndpointKernel.row, kernelSectionZero_of_mem _ hz]
        using (k mb).nonnegative (x, ⟨z, hz⟩)
    · simp [f, ContinuousEndpointKernel.row, kernelSectionZero, hz]
  have hgNonneg (z : Space d) : 0 ≤ g z := by
    by_cases hz : z ∈ Ω
    · simpa only [g, ContinuousEndpointKernel.column, kernelSectionZero_of_mem _ hz]
        using (k am).nonnegative (⟨z, hz⟩, y)
    · simp [g, ContinuousEndpointKernel.column, kernelSectionZero, hz]
  have hPointwise :
      ∀ᵐ z ∂μ, B.indicator (fun w => A * f w) z ≤ f z * g z := by
    filter_upwards [] with z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      have hCol := hColumnLower z hz
      have h := mul_le_mul_of_nonneg_left hCol (hfNonneg z)
      rw [mul_comm A]
      exact h
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (hfNonneg z) (hgNonneg z)
  have hfg : Integrable (fun z => f z * g z) μ :=
    ((k mb).row_data x).1.integrable_mul ((k am).column_data y).1
  have hIntegral := integral_mono_ae hLowerInt hfg
    hPointwise
  have hScaled :
      A * (∫ z in B, f z) ≤ (k ab).density (x, y) := by
    calc
      A * (∫ z in B, f z) =
          ∫ z, B.indicator (fun w => A * f w) z ∂μ := by
        rw [integral_indicator measurableSet_ball,
          Measure.restrict_restrict_of_subset hBall, integral_const_mul]
      _ ≤ ∫ z, f z * g z ∂μ := hIntegral
      _ = (k ab).density (x, y) := (hComp a m b ha ham hmb hb x y).symm
  have hAverage :
      (∫ z in B, f z) ≤ (k ab).density (x, y) / A :=
    (le_div_iff₀ hA).2 ((mul_comm _ A).le.trans hScaled)
  have hScalePower : (m - a) ^ ((d : ℝ) / (2 * s)) = L ^ d := by
    dsimp [L]
    rw [show (d : ℝ) / (2 * s) = (1 / (2 * s)) * (d : ℝ) by ring,
      Real.rpow_mul (sub_nonneg.mpr ham.le), Real.rpow_natCast]
  calc
    (∫ z in B, f z) ≤ (k ab).density (x, y) / A := hAverage
    _ = C * (m - a) ^ ((d : ℝ) / (2 * s)) * (k ab).density (x, y) := by
      dsimp [A, C]
      rw [hScalePower]
      field_simp [ne_of_gt hc, ne_of_gt hLpow]

/-- The earlier row has a controlled average on an interior ball whenever the
actual column on the long interval has the near-diagonal lower bound. The
constants and ball fraction are fixed before the points and times. -/
theorem dirichlet_long_bridge_pointwise_to_average_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          ∫ z in ball y.val (ρ * (m - a) ^ (1 / (2 * s))), (k
              ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩).row x z ≤
            C * (m - a) ^ ((d : ℝ) / (2 * s)) *
              (k ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩).density (x, y) := by
  obtain ⟨C, ρ, hC, hρ, h⟩ := dirichlet_long_bridge_pointwise_to_average_bounded_open_exists hd hs
    hs₁ hds hlower hupper hDepth
  refine ⟨C, ρ, hC, hρ, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_long_bridge_pointwise_to_average_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper depth : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω y.val →
          ∫ z in ball y.val (ρ * (m - a) ^ (1 / (2 * s))), (k
              ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩).row x z ≤
            C * (m - a) ^ ((d : ℝ) / (2 * s)) *
              (k ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩).density (x, y) := by
  obtain ⟨C, θ, hC, hθ, h⟩ := dirichlet_long_bridge_pointwise_to_average_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth
  exact ⟨C, θ, hC, hθ, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
