/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The actual exterior-indicator parabolic barrier used in the Hopf proof. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- The separated indicator datum produces a homogeneous Hopf barrier for
either the variable or frozen kernel. The exterior and initial values are
literal. The complete trace and interaction energy are retained, and the
chosen space-time representative takes values between zero and one. -/
theorem hopf_exterior_ball_barrier_on_interval_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (a b : ℝ) (hab : a < b) (x₀ y₀ : Space d)
    {R : ℝ} (hR : 0 < R) (hSep : 4 * R ≤ dist y₀ x₀)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let I := Ioo a b
    let D := Ω ∩ ball x₀ R
    let B := ball y₀ R
    let g := B.indicator (fun _ => (1 : ℝ))
    ∃ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K I D φ 0 ∧
      (∀ t x, x ∉ D → φ (t, x) = g x) ∧
      (∀ x, φ (a, x) = g x) ∧
      (∀ z : SpaceTime d, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t x, x ∈ ball x₀ (2 * R) \ D → φ (t, x) = 0) ∧
      ContinuousOn H (Icc a b) ∧ H a = 0 ∧
      (∀ t ∈ Icc a b, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
        fun x => φ (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
      eLpNorm φ ∞ (volume.restrict (I ×ˢ univ)) ≤ 1 ∧
      (∀ E : Set (Space d), E ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => φ (t, x)) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) := by
  classical
  intro I D B g
  have hD : IsOpen D := hΩ.inter isOpen_ball
  have hB : MeasurableSet B := measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hBb : Bornology.IsBounded B := isBounded_ball
  have hFar (x : Space d) (hx : x ∈ ball x₀ (2 * R)) : x ∉ B := by
    intro hxB
    have h := dist_triangle y₀ x x₀
    have hY : dist y₀ x < R := by rw [dist_comm]; exact mem_ball.mp hxB
    have hX := mem_ball.mp hx
    linarith only [h, hY, hX, hSep, hR]
  have hSep' (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ B) : R ≤ ‖x - y‖ := by
    have h := (dist_triangle y₀ y x₀).trans
      (add_le_add le_rfl (dist_triangle y x x₀))
    have hY : dist y₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have hX := mem_ball.mp hx.2
    rw [← dist_eq_norm, dist_comm x y]
    linarith only [h, hY, hX, hSep, hR]
  have hZero₀ : ∀ᵐ x ∂volume.restrict D, (0 : Lp ℝ 2 (volume.restrict D)) x = 0 :=
    Lp.coeFn_zero ℝ 2 (volume.restrict D)
  have h₀lo : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[volume.restrict D]
      ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) :=
    hZero₀.mono fun _ h => h.ge
  have h₀hi : (((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ)) ≤ᵐ[volume.restrict D]
      (fun _ => 1) :=
    hZero₀.mono fun _ h => h.trans_le zero_le_one
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict I) := memLp_const 1
  obtain ⟨u, H, hu, huExt, hH, hH₀, hSections, hEnergy, hTraceRange, hRange, hInit⟩ :=
    exteriorBall_parabolic_zero_one_exists hd hs hs₁ hab D B hD hB hDb hBb R hR hSep'
      K hK hlower hupper (fun _ => 1) hOne (fun _ _ => ⟨zero_le_one, le_rfl⟩) 0 h₀lo h₀hi
  have hExt (t : ℝ) (x : Space d) (hx : x ∉ D) : u (t, x) = g x := by
    simpa only [g, one_mul] using huExt t x hx
  have hgBounds (x : Space d) : 0 ≤ g x ∧ g x ≤ 1 := by
    by_cases hx : x ∈ B
    · simp only [g, indicator_of_mem hx, zero_le_one, le_rfl, and_self]
    · simp only [g, indicator_of_notMem hx, le_rfl, zero_le_one, and_self]
  let φ (z : SpaceTime d) := if z.1 = a then g z.2 else max 0 (min 1 (u z))
  have hClip {z : SpaceTime d} (hz : z.1 ≠ a) (h₀ : 0 ≤ u z) (h₁ : u z ≤ 1) : φ z = u z := by
    simp only [φ, ite_eq_right hz, min_eq_right h₁, max_eq_right h₀]
  have hφExt (t : ℝ) (x : Space d) (hx : x ∉ D) : φ (t, x) = g x := by
    by_cases ht : t = a
    · exact ite_eq_left ht
    · have he := hExt t x hx
      exact (hClip ht (he.symm ▸ (hgBounds x).1) (he.symm ▸ (hgBounds x).2)).trans he
  have hφInit (x : Space d) : φ (a, x) = g x := ite_eq_left rfl
  have hφRange (z : SpaceTime d) : 0 ≤ φ z ∧ φ z ≤ 1 := by
    by_cases hz : z.1 = a
    · simpa only [φ, ite_eq_left hz] using hgBounds z.2
    · rw [show φ z = max 0 (min 1 (u z)) from ite_eq_right hz]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφZero (t : ℝ) (x : Space d) (hx : x ∈ ball x₀ (2 * R) \ D) : φ (t, x) = 0 := by
    rw [hφExt t x hx.2]
    exact indicator_of_notMem (hFar x hx.1) _
  have hAll : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] φ := by
    have hUnion : (I ×ˢ D) ∪ (I ×ˢ Dᶜ) = I ×ˢ (univ : Set (Space d)) := by
      rw [← Set.prod_union, union_compl_self]
    rw [← hUnion]
    refine (ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩
    · filter_upwards [hRange.1, hRange.2,
        ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet)] with z hz₀ hz₁ hz
      exact (hClip (ne_of_gt hz.1.1) hz₀ hz₁).symm
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
      exact (hExt z.1 z.2 hz.2).trans (hφExt z.1 z.2 hz.2).symm
  have hWeak : IsWeakSolution s K I D φ 0 :=
    IsWeakSolution.congr_ae s K I D u φ 0 0 hu hAll EventuallyEq.rfl
  have hEu : (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) =
      ∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hAll] with t ht
    change (fun x => u (t, x)) =ᵐ[volume.restrict (univ : Set (Space d))]
      (fun x => φ (t, x)) at ht
    rw [Measure.restrict_univ] at ht
    exact fractionalEnergy_congr_ae s D univ ht
  have hOldTrace (t : ℝ) :
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x) := by
    obtain ⟨hm, hEq⟩ := hSections t
    exact hEq ▸ hm.coeFn_toLp
  have hSame (t : ℝ) (ht : t ∈ Icc a b) (hta : t ≠ a) :
      (fun x => φ (t, x)) =ᵐ[volume.restrict D] fun x => u (t, x) := by
    filter_upwards [hOldTrace t, (hTraceRange t ht).1, (hTraceRange t ht).2] with x he hlo hhi
    rw [he] at hlo hhi
    exact hClip hta hlo hhi
  have hTrace (t : ℝ) (ht : t ∈ Icc a b) :
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x) := by
    by_cases hta : t = a
    · subst t
      rw [hH₀]
      filter_upwards [hZero₀, ae_restrict_mem hD.measurableSet] with x hx hxD
      rw [hφInit, hx]
      exact (indicator_of_notMem (hFar x (ball_subset_ball (by linarith only [hR]) hxD.2)) _).symm
    · exact (hOldTrace t).trans (hSame t ht hta).symm
  have hNorm : eLpNorm φ ∞ (volume.restrict (I ×ˢ univ)) ≤ 1 := by
    rw [eLpNorm_exponent_top hWeak.2.2.2.1, ← ENNReal.ofReal_one]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφRange z).1]
      exact (hφRange z).2
  refine ⟨φ, H, hWeak, hφExt, hφInit, hφRange, hφZero, hH, hH₀, hTrace, hEu ▸ hEnergy, hNorm, ?_⟩
  intro E hED
  let hZero : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
  have hOld := hInit 0 hZero hZero.toLp_zero E hED
  have hEq : (fun t => eLpNorm (fun x => φ (t, x)) 2 (volume.restrict E)) =ᶠ[𝓝[>] a]
      (fun t => eLpNorm (fun x => u (t, x) - 0) 2 (volume.restrict E)) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    simp only [sub_zero]
    exact eLpNorm_congr_ae
      (ae_restrict_of_ae_restrict_of_subset hED (hSame t ⟨ht.1.le, ht.2.le⟩ (ne_of_gt ht.1)))
  exact hOld.congr' hEq.symm

/-- Existence of the exterior-ball indicator barrier on the backward time interval of length
`R^(2s)`. -/
theorem hopf_exterior_ball_barrier_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ y₀ : Space d)
    {R : ℝ} (hR : 0 < R) (hSep : 4 * R ≤ dist y₀ x₀)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let a := t₀ - R ^ (2 * s)
    let I := backwardInterval s t₀ R
    let D := Ω ∩ ball x₀ R
    let B := ball y₀ R
    let g := B.indicator (fun _ => (1 : ℝ))
    ∃ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K I D φ 0 ∧
      (∀ t x, x ∉ D → φ (t, x) = g x) ∧
      (∀ x, φ (a, x) = g x) ∧
      (∀ z : SpaceTime d, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t x, x ∈ ball x₀ (2 * R) \ D → φ (t, x) = 0) ∧
      ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
      (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
        fun x => φ (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
      eLpNorm φ ∞ (volume.restrict (I ×ˢ univ)) ≤ 1 ∧
      (∀ E : Set (Space d), E ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => φ (t, x)) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) := by
  exact hopf_exterior_ball_barrier_on_interval_exists hd hs hs₁ hlower hupper Ω hΩ
    (t₀ - R ^ (2 * s)) t₀ (sub_lt_self _ (Real.rpow_pos_of_pos hR _)) x₀ y₀ hR hSep K hK

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
