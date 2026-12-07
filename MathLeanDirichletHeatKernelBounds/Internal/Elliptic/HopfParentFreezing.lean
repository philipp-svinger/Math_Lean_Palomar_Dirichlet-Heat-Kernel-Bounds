/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfFreezingBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfParentFreezingBudget
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfIndicatorEnergySpecialization
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenCorrectionEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

/-! The squared freezing estimate at the initial radius of the Hopf barriers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational Variational.Applications
open scoped ENNReal Interval

/-- At the parent radius the squared error between the variable and frozen indicator barriers is
bounded at order `R^(d + 2σ)`. The barriers have matching exterior data and zero interior initial
traces. -/
theorem hopf_exterior_ball_parent_freezing_le
    {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ), t₀ ∈ Ioo (-1 : ℝ) 0 →
      ∀ (x₀ y₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ 1 / 8 → 4 * R ≤ dist y₀ x₀ →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let B := ball y₀ R
      let K₀ := frozenKernel K t₀ x₀
      let g := B.indicator (fun _ => (1 : ℝ))
      ∀ (u v : SpaceTime d → ℝ) (H J : ℝ → Lp ℝ 2 (volume.restrict D)),
        IsWeakSolution s K I D u 0 →
        IsWeakSolution s K₀ I D v 0 →
        (∀ t x, x ∉ D → u (t, x) = g x) →
        (∀ t x, x ∉ D → v (t, x) = g x) →
        (∀ z, 0 ≤ u z ∧ u z ≤ 1) →
        (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ →
        (∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x))) < ∞ →
        ContinuousOn H (Icc a t₀) → H a = 0 →
        ContinuousOn J (Icc a t₀) → J a = 0 →
        (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) →
        (∀ᵐ t ∂volume.restrict I, (J t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => v (t, x)) →
          let w : SpaceTime d → ℝ := fun z => u z - v z
          let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
          E < ∞ ∧ (∀ t x, x ∉ D → w (t, x) = 0) ∧
          ∀ t ∈ Icc a t₀, ‖H t - J t‖ ^ 2 + E.toReal ≤ C * R ^ ((d : ℝ) + 2 * σ) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hσ₂ : σ < 2 * s := by linarith only [hs, hσs]
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (show 0 < 2 * s by positivity)
  obtain ⟨C₀, hC₀, hEnergy⟩ := hopf_exterior_ball_barrier_energy_of_solution hd hs hs₁ hlower hupper
  obtain ⟨C₁, hC₁, hTail⟩ := bounded_barrier_centered_modified_tail_sq_le hd hs hσ.le hσ₂
  obtain ⟨C₂, hC₂, hFreeze⟩ := frozenCorrection_energy_bound_of_endpoint_identity
    hd hs hs₁ hds hσ.le hσ₂ hlower hupper ∞ ∞ le_top le_top hGap
  let C := C₂ * (C₀ + C₁ + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ ht₀ x₀ y₀ hx₀ R hR hRsmall hSep K hK hHolder a I D B K₀ g
    u v H J hu hv huExt hvExt hU huE hvE hH hH₀ hJ hJ₀ hHu hJv w E
  have ha : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hD : IsOpen D := hΩ.inter isOpen_ball
  have hDB : D ⊆ ball x₀ R := inter_subset_right
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hDB
  have hB : MeasurableSet B := measurableSet_ball
  have hBb : Bornology.IsBounded B := isBounded_ball
  have hK₀ : IsEllipticKernel s lower upper K₀ := frozenKernel_isElliptic hK t₀ x₀
  have hSep' (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ B) : R ≤ ‖x - y‖ := by
    have h := (dist_triangle y₀ y x₀).trans (add_le_add le_rfl (dist_triangle y x x₀))
    have hY : dist y₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have hX := mem_ball.mp hx.2
    rw [← dist_eq_norm, dist_comm x y]
    linarith only [h, hY, hX, hSep, hR]
  obtain ⟨hLocal, hNear, _, _⟩ :=
    hEnergy Ω hΩ t₀ x₀ y₀ R hR hSep K hK u H hu huExt hU hH hH₀ hHu
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => H t - J t
  have hh : ContinuousOn h (Icc a t₀) := hH.sub hJ
  have hwZero (t : ℝ) (x : Space d) (hx : x ∉ D) : w (t, x) = 0 :=
    sub_eq_zero.mpr ((huExt t x hx).trans (hvExt t x hx).symm)
  obtain ⟨W, hW, hTrace, hPair, hBalance⟩ := hopf_indicator_freezing_endpoint_balance
    hd hs hs₁ ha D B hD hB hDb hBb hR hSep' K K₀ hK hK₀ hlower hupper
    u v hu hv huE hvE huExt hvExt H J hH hH₀ hJ hJ₀ hHu hJv
  have hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ 1 :=
    Eventually.of_forall fun z => (abs_of_nonneg (hU z).1).trans_le (hU z).2
  have hEFinite : E < ∞ := parabolicEnergy_fractionalEnergy_lintegral_lt_top W w hW
  have hNearFin : (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (fun x => u (t, x))) < ∞ := hNear.trans_lt ENNReal.ofReal_lt_top
  have hZeroNorm : mixedLpNorm ∞ ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) D (fun _ => 0) = 0 := by
    unfold mixedLpNorm
    simp only [eLpNorm_fun_zero]
  have hEndpoint (e : ℝ) (he : e ∈ Icc a t₀) :
      (1 / 2 : ℝ) * ‖h e‖ ^ 2 +
        (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
      (∫ z in Ioo a e ×ˢ D, (0 : ℝ) * w z) +
        (∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) := by
    simpa only [zero_mul, integral_zero, zero_add] using hBalance e he
  have hBig := hFreeze K hK hHolder t₀ x₀ R 1 ht₀ hx₀ hR hRsmall zero_le_one
    D hD hDB u (fun _ => 0) w W hu.2.2.2.1 hLocal hNearFin hBound
    aestronglyMeasurable_const (hZeroNorm.trans_lt (by simp)) hW hwZero
    h hh hTrace hPair hEndpoint
  have hNearReal : (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (fun x => u (t, x))).toReal ≤ C₀ * R ^ d :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hTailReal := hTail (ball (0 : Space d) 1) t₀ x₀ hR u hu.2.2.2.1 hBound
  have hScalar := parent_barrier_freezing_budget_le (d := d) hs hσs.le hR
    (hRsmall.trans (by norm_num)) hNearReal hTailReal
  have hWeighted : 2 * traceWeightedSup a t₀ (fun _ => 1) h + E.toReal ≤
      C * R ^ ((d : ℝ) + 2 * σ) := by
    have hNoSource := hBig
    rw [hZeroNorm, ENNReal.toReal_zero] at hNoSource
    simp only [one_pow, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero]
      at hNoSource
    exact hNoSource.trans ((mul_le_mul_of_nonneg_left hScalar hC₂.le).trans_eq (by
      dsimp only [C]
      ring))
  refine ⟨hEFinite, hwZero, fun t ht => ?_⟩
  have hTracePoint := (traceWeightedSup_spec ha.le (fun _ => 1) continuous_const h hh).2.1 t ht
  have hTraceNorm : ‖h t‖ ^ 2 ≤ 2 * traceWeightedSup a t₀ (fun _ => 1) h := by
    simp only [one_pow, one_mul] at hTracePoint
    linarith only [hTracePoint]
  exact (add_le_add hTraceNorm le_rfl).trans hWeighted

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
