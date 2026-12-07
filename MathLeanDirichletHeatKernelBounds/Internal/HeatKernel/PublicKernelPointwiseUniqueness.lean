/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Pointwise uniqueness of jointly continuous public Dirichlet heat kernels. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set

private theorem not_lt_of_isDirichletHeatKernel
    {d : ℕ} {s : ℝ} {K : Kernel d} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {p q : ℝ → Space d → Space d → ℝ}
    (hp : IsDirichletHeatKernel s K Ω p) (hq : IsDirichletHeatKernel s K Ω q)
    (hpCont : ContinuousOn (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
      (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)))
    (hqCont : ContinuousOn (fun z : ℝ × Space d × Space d ↦ q z.1 z.2.1 z.2.2)
      (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x y : Space d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ¬ p t x y < q t x y := by
  intro hlt
  let I := Ioo (0 : ℝ) 1
  let δ := (q t x y - p t x y) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  let gap : Set (ℝ × Space d × Space d) :=
    (I ×ˢ (Ω ×ˢ Ω)) ∩
      (fun z : ℝ × Space d × Space d ↦ q z.1 z.2.1 z.2.2 - p z.1 z.2.1 z.2.2) ⁻¹' Ioi δ
  have hGapOpen : IsOpen gap :=
    (hqCont.sub hpCont).isOpen_inter_preimage (isOpen_Ioo.prod (hΩ.prod hΩ)) isOpen_Ioi
  let A := Homeomorph.prodAssoc ℝ (Space d) (Space d)
  have hCenter : A ((t, x), y) ∈ gap :=
    ⟨⟨ht, hx, hy⟩, half_lt_self_iff.mpr (sub_pos.mpr hlt)⟩
  obtain ⟨W, V, hW, hV, htx, hyV, hWV⟩ :=
    isOpen_prod_iff.mp (hGapOpen.preimage A.continuous) (t, x) y hCenter
  have hOn {z : SpaceTime d} {w : Space d} (hz : z ∈ W) (hw : w ∈ V) :
      (z.1, (z.2, w)) ∈ gap :=
    hWV (show (z, w) ∈ W ×ˢ V from ⟨hz, hw⟩)
  obtain ⟨r, hr, hBV⟩ := Metric.isOpen_iff.mp hV y hyV
  let B := Metric.ball y r
  have hBΩ : B ⊆ Ω := fun _ hw ↦ (hOn htx (hBV hw)).1.2.2
  have hyB : y ∈ B := Metric.mem_ball_self hr
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let μ := (volume : Measure (Space d)).restrict Ω
  let g : Space d → ℝ := B.indicator (fun _ ↦ 1)
  have hμB : μ B = volume B := by
    change ((volume : Measure (Space d)).restrict Ω) B = volume B
    rw [Measure.restrict_apply hB, inter_eq_left.mpr hBΩ]
  have hg : MemLp g 2 μ := by
    refine memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
    rw [hμB]
    exact measure_ball_ne_top
  obtain ⟨_, _, _, hpLoad⟩ := hp
  obtain ⟨_, _, hqZero, hqLoad⟩ := hq
  let u (z : SpaceTime d) : ℝ := ∫ w in Ω, p z.1 z.2 w * g w
  let v (z : SpaceTime d) : ℝ := ∫ w in Ω, q z.1 z.2 w * g w
  obtain ⟨hpInt, _, _, hpUnique⟩ := hpLoad g hg
  obtain ⟨hqInt, hqWeak, hqTrace, _⟩ := hqLoad g hg
  have hvZero : v =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod hΩ.measurableSet.compl)]
      with z hz
    have hZeroRow (w : Space d) : q z.1 z.2 w = 0 :=
      hqZero z.1 hz.1 z.2 w (Or.inl hz.2)
    change (∫ w in Ω, q z.1 z.2 w * g w) = 0
    simp only [hZeroRow, zero_mul, integral_zero]
  have hEq : v =ᵐ[volume.restrict (I ×ˢ univ)] u := hpUnique v hqWeak hvZero hqTrace
  -- The spacetime neighborhood has positive volume, so it contains a point of equality.
  have hWsub : W ⊆ I ×ˢ (univ : Set (Space d)) :=
    fun _ hz ↦ ⟨(hOn hz hyV).1.1, mem_univ _⟩
  have hWPos : (volume : Measure (SpaceTime d)) W ≠ 0 :=
    hW.measure_ne_zero volume ⟨(t, x), htx⟩
  obtain ⟨z, hzW, hzEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hWPos
    (hEq.filter_mono (ae_mono (Measure.restrict_mono_set _ hWsub)))
  have hzt : z.1 ∈ I := (hWsub hzW).1
  have hStrict {w : Space d} (hw : w ∈ B) :
      p z.1 z.2 w * g w < q z.1 z.2 w * g w := by
    have hGap : δ < q z.1 z.2 w - p z.1 z.2 w := (hOn hzW (hBV hw)).2
    simpa only [g, indicator_of_mem hw, mul_one] using sub_pos.mp (hδ.trans hGap)
  have hLe : (fun w ↦ p z.1 z.2 w * g w) ≤ᵐ[μ] (fun w ↦ q z.1 z.2 w * g w) := by
    apply ae_of_all
    intro w
    by_cases hw : w ∈ B
    · exact (hStrict hw).le
    · simp only [g, indicator_of_notMem hw, mul_zero, le_refl]
  have hRowEq : (fun w ↦ p z.1 z.2 w * g w) =ᵐ[μ] (fun w ↦ q z.1 z.2 w * g w) :=
    (integral_eq_iff_of_ae_le (hpInt z.1 hzt z.2) (hqInt z.1 hzt z.2) hLe).mp hzEq.symm
  -- On the loading ball the weighted rows are strictly ordered.
  have hBPos : (volume : Measure (Space d)) B ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume ⟨y, hyB⟩
  obtain ⟨w, hw, hwEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBPos
    (hRowEq.filter_mono (ae_mono (Measure.restrict_mono_set _ hBΩ)))
  exact (hStrict hw).ne hwEq

/-- Any two jointly continuous witnesses of the public representation predicate for the
same operator and open domain agree at all spatial points throughout the time interval of
Theorem 1.3. Exterior points are covered by the public zero condition. -/
theorem public_dirichlet_heat_kernel_pointwise_unique
    {d : ℕ} {s : ℝ} {K : Kernel d} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {p q : ℝ → Space d → Space d → ℝ}
    (hp : IsDirichletHeatKernel s K Ω p) (hq : IsDirichletHeatKernel s K Ω q)
    (hpCont : ContinuousOn (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
      (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)))
    (hqCont : ContinuousOn (fun z : ℝ × Space d × Space d ↦ q z.1 z.2.1 z.2.2)
      (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω))) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, p t x y = q t x y := by
  intro t ht x y
  by_cases h : x ∈ Ω ∧ y ∈ Ω
  · exact le_antisymm
      (le_of_not_gt (not_lt_of_isDirichletHeatKernel hΩ hq hp hqCont hpCont ht h.1 h.2))
      (le_of_not_gt (not_lt_of_isDirichletHeatKernel hΩ hp hq hpCont hqCont ht h.1 h.2))
  · have hext : x ∉ Ω ∨ y ∉ Ω := not_and_or.mp h
    exact (hp.2.2.1 t ht x y hext).trans (hq.2.2.1 t ht x y hext).symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
