/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalRepresentation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBallPairingComparison
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Identification of the Dirichlet density using the manuscript's
compact-local initial trace on a single physical time interval. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

private theorem not_lt_of_ball_row_integrals_ae_eq
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) {a b : ℝ}
    {p q : ℝ → Space d → Space d → ℝ}
    (hpCont : ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
      (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hqCont : ContinuousOn (fun z : ℝ × Space d × Space d => q z.1 z.2.1 z.2.2)
      (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hloads : ∀ y : Space d, ∀ r : ℝ, 0 < r → closedBall y r ⊆ Ω →
      (fun z : SpaceTime d => ∫ w in ball y r, p z.1 z.2 w) =ᵐ[
        volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))]
        (fun z => ∫ w in ball y r, q z.1 z.2 w))
    {t : ℝ} (ht : t ∈ Ioo a b) {x y : Space d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ¬ p t x y < q t x y := by
  intro hlt
  let I := Ioo a b
  let gap := (I ×ˢ (Ω ×ˢ Ω)) ∩
    (fun z : ℝ × Space d × Space d => q z.1 z.2.1 z.2.2 - p z.1 z.2.1 z.2.2) ⁻¹' Ioi 0
  have hOpen : IsOpen gap :=
    (hqCont.sub hpCont).isOpen_inter_preimage (isOpen_Ioo.prod (hΩ.prod hΩ)) isOpen_Ioi
  let A := Homeomorph.prodAssoc ℝ (Space d) (Space d)
  have hCenter : A ((t, x), y) ∈ gap := ⟨⟨ht, hx, hy⟩, sub_pos.mpr hlt⟩
  obtain ⟨W, V, hW, hV, htx, hyV, hWV⟩ :=
    isOpen_prod_iff.mp (hOpen.preimage A.continuous) (t, x) y hCenter
  have hOn {z : SpaceTime d} {w : Space d} (hz : z ∈ W) (hw : w ∈ V) :
      (z.1, (z.2, w)) ∈ gap := hWV (show (z, w) ∈ W ×ˢ V from ⟨hz, hw⟩)
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV y hyV
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hCV : closedBall y r ⊆ V := (closedBall_subset_ball (half_lt_self hR)).trans hRV
  have hCΩ : closedBall y r ⊆ Ω := fun _ hw => (hOn htx (hCV hw)).1.2.2
  have hBV : ball y r ⊆ V := ball_subset_closedBall.trans hCV
  have hWsub : W ⊆ I ×ˢ (univ : Set (Space d)) :=
    fun z hz => ⟨(hOn hz hyV).1.1, mem_univ z.2⟩
  have hWpos : (volume : Measure (SpaceTime d)) W ≠ 0 := hW.measure_ne_zero volume ⟨_, htx⟩
  obtain ⟨z, hz, hzEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hWpos
    ((hloads y r hr hCΩ).filter_mono (ae_mono (Measure.restrict_mono_set _ hWsub)))
  have hSlice {k : ℝ → Space d → Space d → ℝ}
      (hk : ContinuousOn (fun v : ℝ × Space d × Space d => k v.1 v.2.1 v.2.2)
        (Ioo a b ×ˢ (Ω ×ˢ Ω))) :
      IntegrableOn (fun w => k z.1 z.2 w) (ball y r) volume := by
    have hC : ContinuousOn (fun w => k z.1 z.2 w) (closedBall y r) :=
      hk.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun w hw => (hOn hz (hCV hw)).1)
    exact (hC.integrableOn_compact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hle : (fun w => p z.1 z.2 w) ≤ᵐ[volume.restrict (ball y r)] fun w => q z.1 z.2 w := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := y) (ε := r))] with w hw
    exact (sub_pos.mp (hOn hz (hBV hw)).2).le
  have heq := (integral_eq_iff_of_ae_le (hSlice hpCont) (hSlice hqCont) hle).mp hzEq
  have hBpos : (volume : Measure (Space d)) (ball y r) ≠ 0 := (measure_ball_pos volume y hr).ne'
  obtain ⟨w, hw, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBpos heq
  exact (sub_pos.mp (hOn hz (hBV hw)).2).ne he

/-- A continuous kernel whose load integrals solve the weak equation with
zero exterior data and compact-local initial trace agrees on the open slab
with the canonical continuous Dirichlet kernel. Only the reference solution
supplies uniqueness. The proof tests against balls compactly contained in Ω. -/
theorem dirichlet_density_eq_on_slab_of_compact_trace
    {d : ℕ} {s : ℝ} {K : Kernel d} {Ω : Set (Space d)} (hΩ : IsOpen Ω) {a b : ℝ}
    {p q : ℝ → Space d → Space d → ℝ}
    (hpCont : ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
      (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hqCont : ContinuousOn (fun z : ℝ × Space d × Space d => q z.1 z.2.1 z.2.2)
      (Ioo a b ×ˢ (Ω ×ˢ Ω)))
    (hp : ∀ f : Lp ℝ 2 (volume.restrict Ω),
      let u := fun z : SpaceTime d => ∫ w in Ω, p z.1 z.2 w * f w
      IsWeakSolution s K (Ioo a b) Ω u 0 ∧
        u =ᵐ[volume.restrict (Ioo a b ×ˢ Ωᶜ)] 0 ∧
        ∀ D : Set (Space d), IsCompact D → D ⊆ Ω →
          Tendsto (fun t => eLpNorm (fun w => u (t,w) - f w) 2 (volume.restrict D))
            (𝓝[>] a) (𝓝 0))
    (hq : ∀ f : Lp ℝ 2 (volume.restrict Ω), dirichlet_evolution_solution s K Ω a b f
      (fun z => ∫ w in Ω, q z.1 z.2 w * f w)) :
    ∀ (t : ℝ), t ∈ Ioo a b → ∀ (x : Space d), x ∈ Ω → ∀ (y : Space d), y ∈ Ω →
      p t x y = q t x y := by
  have hloads (y : Space d) (r : ℝ) (hr : 0 < r) (hCΩ : closedBall y r ⊆ Ω) :
      (fun z : SpaceTime d => ∫ w in ball y r, p z.1 z.2 w) =ᵐ[
        volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))]
        (fun z => ∫ w in ball y r, q z.1 z.2 w) := by
    have hBΩ := ball_subset_closedBall.trans hCΩ
    let f := dirichletBallIndicatorLoading Ω y r hr
    obtain ⟨hw, hz, hi⟩ := hp f
    have he := (hq f).2.2.2.2 _ hw hz hi
    filter_upwards [he] with z hez
    simpa only [f, integral_mul_dirichletBallIndicatorLoading Ω y r hr hBΩ] using hez
  intro t ht x hx y hy
  exact le_antisymm
    (le_of_not_gt (not_lt_of_ball_row_integrals_ae_eq hΩ hqCont hpCont
      (fun y r hr hC => (hloads y r hr hC).symm) ht hx hy))
    (le_of_not_gt (not_lt_of_ball_row_integrals_ae_eq hΩ hpCont hqCont hloads ht hx hy))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
