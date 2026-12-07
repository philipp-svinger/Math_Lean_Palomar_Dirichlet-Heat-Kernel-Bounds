/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exterior values pass through continuous limits on both sides of the tangent boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

private theorem continuous_zero_on_closed_halfspace_of_negative
    {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1)
    (v : Space d → ℝ) (hv : Continuous v)
    (hnegative : ∀ x, inner ℝ x ν < 0 → v x = 0) :
    ∀ x, inner ℝ x ν ≤ 0 → v x = 0 := by
  intro x hx
  have hnn : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hpath : Continuous (fun t : ℝ => v (x - t • ν)) :=
    hv.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hlimit : Tendsto (fun t : ℝ => v (x - t • ν)) (𝓝[>] 0) (𝓝 (v x)) := by
    simpa only [zero_smul, sub_zero] using (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzeroEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] 0] (fun t : ℝ => v (x - t • ν)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    symm
    apply hnegative
    rw [inner_sub_left, real_inner_smul_left, hnn, mul_one]
    exact sub_neg.mpr (lt_of_le_of_lt hx (show (0 : ℝ) < t from ht))
  exact tendsto_nhds_unique hlimit (tendsto_const_nhds.congr' hzeroEq)

/-- A continuous moving-domain limit vanishes on the closed exterior half-space.
The prelimit zero condition is the actual almost-everywhere condition on the
bounded caps, and the strict exterior compacts are eventually excluded. -/
theorem moving_halfspace_continuous_limit_zero_on_exterior
    {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1)
    (I : Set ℝ) (hI : IsOpen I) (R₀ : ℝ)
    (Ω : ℕ → Set (Space d)) (un : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (hContN : ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
      ContinuousOn (un n) (I ×ˢ ball (0 : Space d) R))
    (hZeroN : ∀ R : ℝ, R₀ ≤ R → ∀ᶠ n in atTop,
      un n =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (ball (0 : Space d) R \ Ω n))] 0)
    (hu : ContinuousOn u (I ×ˢ univ))
    (hConv : ∀ z : SpaceTime d, z.1 ∈ I → Tendsto (fun n => un n z) atTop (𝓝 (u z))) :
    ∀ t ∈ I, ∀ x : Space d, inner ℝ x ν ≤ 0 → u (t, x) = 0 := by
  intro t ht
  have hTailOpen : IsOpen {x : Space d | inner ℝ x ν < 0} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hSlice : Continuous (fun x : Space d => u (t, x)) := by
    apply continuousOn_univ.mp
    exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  apply continuous_zero_on_closed_halfspace_of_negative ν hν _ hSlice
  intro x hx
  obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.mp
    (hTailOpen.mem_nhds (show x ∈ {y : Space d | inner ℝ y ν < 0} from hx))
  let C := closedBall x (δ / 2)
  let U := ball x (δ / 2)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hStrict : C ⊆ {y : Space d | inner ℝ y ν < 0} :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hNear
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.subset_ball_lt R₀ (0 : Space d)
  have hIn : (t, x) ∈ I ×ˢ U := ⟨ht, mem_ball_self (by positivity)⟩
  have hZeroPoint : (fun n => un n (t, x)) =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [hExcl C hC hStrict, hContN R hR.le, hZeroN R hR.le]
      with n hn hnCont hnZero
    have hU : U ⊆ ball (0 : Space d) R \ Ω n :=
      fun y hy => ⟨hCR (ball_subset_closedBall hy), hn (ball_subset_closedBall hy)⟩
    have hRestrict := ae_restrict_of_ae_restrict_of_subset (prod_mono_right hU) hnZero
    have hOn := hnCont.mono (prod_mono_right (hU.trans sdiff_subset))
    exact Measure.eqOn_open_of_ae_eq hRestrict (hI.prod isOpen_ball) hOn continuousOn_const hIn
  exact tendsto_nhds_unique (hConv (t, x) ht)
    (tendsto_const_nhds.congr' hZeroPoint.symm)

/-- The exterior condition holds on the entire ancient interval in the
almost-everywhere class consumed by the parabolic Liouville theorem. -/
theorem ancient_moving_halfspace_exterior_ae_zero
    {d : ℕ} {s : ℝ} (hs : 0 < s) (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (un : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (hContN : ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ContinuousOn (un n) (Ioo (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R))
    (hZeroN : ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      un n =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo (-(R ^ (2 * s))) 0 ×ˢ (ball (0 : Space d) R \ Ω n))] 0)
    (hu : ContinuousOn u (Iio (0 : ℝ) ×ˢ univ))
    (hConv : ∀ z : SpaceTime d, z.1 < 0 → Tendsto (fun n => un n z) atTop (𝓝 (u z))) :
    u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0 := by
  have hClosed : IsClosed {x : Space d | inner ℝ x ν ≤ 0} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  apply ae_restrict_of_forall_mem (measurableSet_Iio.prod hClosed.measurableSet)
  intro z hz
  have hPositive : 0 < 2 * s := mul_pos (by norm_num) hs
  have hTime : ∀ᶠ R : ℝ in atTop, -z.1 < R ^ (2 * s) :=
    (tendsto_rpow_atTop hPositive).eventually (eventually_gt_atTop (-z.1))
  obtain ⟨R, hTR, hR⟩ := (hTime.and (eventually_ge_atTop (1 : ℝ))).exists
  let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  have hI : I ⊆ Iio (0 : ℝ) := Ioo_subset_Iio_self
  have hS (S : ℝ) (hRS : R ≤ S) : I ⊆ Ioo (-(S ^ (2 * s))) 0 :=
    Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_rpow
      (zero_le_one.trans hR) hRS hPositive.le))
  have hContI : ∀ S : ℝ, R ≤ S → ∀ᶠ n in atTop,
      ContinuousOn (un n) (I ×ˢ ball (0 : Space d) S) :=
    fun S hRS => (hContN S (hR.trans hRS)).mono fun _ hn => hn.mono (prod_mono_left (hS S hRS))
  have hZeroI : ∀ S : ℝ, R ≤ S → ∀ᶠ n in atTop,
      un n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 S \ Ω n))] 0 :=
    fun S hRS => (hZeroN S (hR.trans hRS)).mono fun _ hn =>
      ae_restrict_of_ae_restrict_of_subset (prod_mono_left (hS S hRS)) hn
  exact moving_halfspace_continuous_limit_zero_on_exterior ν hν I isOpen_Ioo R Ω un u
    hExcl hContI hZeroI (hu.mono (prod_mono_left hI))
    (fun z hz => hConv z (hI hz)) z.1
    ⟨by simpa only [neg_neg] using (neg_lt_neg hTR), hz.1⟩ z.2 hz.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
