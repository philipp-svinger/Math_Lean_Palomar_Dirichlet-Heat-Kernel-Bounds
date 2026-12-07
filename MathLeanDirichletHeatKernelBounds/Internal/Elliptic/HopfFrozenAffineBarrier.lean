/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExteriorBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineIndicatorBarrierResidual
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineIndicatorBarrierTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The frozen affine subsolution with a radius-independent slope coefficient. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

private theorem unit_indicator_mass_scaling {d : ℕ} (s lower : ℝ)
    (y : Space d) {R : ℝ} (hR : 0 < R) :
    exteriorIndicatorMass s lower (6 * R) (ball y R) =
      exteriorIndicatorMass s lower 6 (ball (0 : Space d) 1) * R ^ (- (2 * s)) := by
  have hVol : (volume (ball y R)).toReal =
      R ^ d * (volume (ball (0 : Space d) 1)).toReal := by
    rw [Measure.addHaar_ball_of_pos volume y hR, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  unfold exteriorIndicatorMass
  rw [hVol, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hR.le, Real.rpow_add hR,
    Real.rpow_natCast, Real.rpow_neg hR.le]
  field_simp [hR.ne', (Real.rpow_pos_of_pos hR (2 * s)).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) ((d : ℝ) + 2 * s)).ne']

/-- The stationary indicator solution yields an affine-in-time subsolution. Comparison bounds the
parabolic solution below by a fixed positive multiple of the stationary profile on the later
half-cylinder. -/
theorem hopf_frozen_affine_barrier_comparison_with_lift_exists
    {d : ℕ} (hd : 0 < d) {s lower : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ c₄ < 1 / 2 ∧
      ∀ {upper : ℝ} (_hupper : lower ≤ upper)
        (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ y₀ : Space d)
        {R : ℝ}, 0 < R → dist y₀ x₀ = 4 * R →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lower upper (fun _ => K₀)),
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let B := ball y₀ R
      let g := B.indicator (fun _ => (1 : ℝ))
      let κ := c₄ * R ^ (- (2 * s))
      ∃ (Ψ : InteractionLift d s D) (φ : SpaceTime d → ℝ)
          (H Hp : ℝ → Lp ℝ 2 (volume.restrict D)),
      let ψ : Space d → ℝ := Ψ
      let p : SpaceTime d → ℝ := fun z => κ * (z.1 - a) * ψ z.2 + 1 / 2 * g z.2
      let f : SpaceTime d → ℝ := fun z => κ * ψ z.2 - 1 / 2 * (∫ y in B, (K₀ z.2 y).toReal)
      ψ =ᵐ[volume.restrict Dᶜ] g ∧
      (0 : Space d → ℝ) ≤ᵐ[volume] ψ ∧ ψ ≤ᵐ[volume] (1 : Space d → ℝ) ∧
      (∀ v : HsZero d s D, energyForm (fun _ => K₀) 0 ψ (Hs.toL2 s (v : Hs d s)) = 0) ∧
      (∀ x ∈ D, 2 * c₄ * R ^ (- (2 * s)) ≤ ∫ y in B, (K₀ x y).toReal) ∧
      IsWeakSolution s (fun _ => K₀) I D φ 0 ∧
      (∀ t x, x ∉ D → φ (t, x) = g x) ∧ (∀ x, φ (a, x) = g x) ∧
      (∀ z : SpaceTime d, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t x, x ∈ ball x₀ (2 * R) \ D → φ (t, x) = 0) ∧
      ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
      (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
      IsWeakSolution s (fun _ => K₀) I D p f ∧ f ≤ᵐ[volume.restrict (I ×ˢ D)] 0 ∧
      ContinuousOn Hp (Icc a t₀) ∧ Hp a = 0 ∧
      (∀ t, (Hp t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => p (t, x)) ∧
      (∀ t ∈ Icc a t₀, (Hp t : Space d → ℝ) ≤ᵐ[volume.restrict D] (H t : Space d → ℝ)) ∧
      p ≤ᵐ[volume.restrict (I ×ˢ D)] φ ∧
      (fun z : SpaceTime d => c₄ * (1 - (1 / 2 : ℝ) ^ (2 * s)) * ψ z.2)
        ≤ᵐ[volume.restrict (backwardInterval s t₀ (R / 2) ×ˢ D)] φ := by
  classical
  let m := exteriorIndicatorMass s lower 6 (ball (0 : Space d) 1)
  have hm : 0 < m := exteriorIndicatorMass_pos hlower (by norm_num)
    isBounded_ball (measure_ball_pos volume _ zero_lt_one)
  let c₄ := min (1 / 4 : ℝ) (m / 2)
  have hc₄ : 0 < c₄ := lt_min (by norm_num) (half_pos hm)
  have hc₄m : c₄ ≤ m / 2 := min_le_right _ _
  have hc₄half : c₄ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨c₄, hc₄, hc₄half, ?_⟩
  intro upper hupper Ω hΩ t₀ x₀ y₀ R hR hSep K₀ hK a I D B g κ
  have hab : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hD : IsOpen D := hΩ.inter isOpen_ball
  have hB : MeasurableSet B := measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hBb : Bornology.IsBounded B := isBounded_ball
  have hBp : 0 < volume B := measure_ball_pos volume y₀ hR
  have hSep' (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ B) : R ≤ ‖x - y‖ := by
    have h := (dist_triangle y₀ y x₀).trans (add_le_add le_rfl (dist_triangle y x x₀))
    have hY : dist y₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have hX := mem_ball.mp hx.2
    rw [← dist_eq_norm, dist_comm x y]
    linarith only [h, hY, hX, hSep, hR]
  have hDist (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ B) : ‖x - y‖ ≤ 6 * R := by
    have h := (dist_triangle x x₀ y).trans (add_le_add le_rfl (dist_triangle x₀ y₀ y))
    have hY : dist y₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have hX := mem_ball.mp hx.2
    rw [dist_comm x₀ y₀, hSep] at h
    rw [← dist_eq_norm]
    linarith only [h, hY, hX]
  have hSix : 0 < 6 * R := mul_pos (by norm_num) hR
  have hκ : 0 < κ := mul_pos hc₄ (Real.rpow_pos_of_pos hR _)
  have hmass : 2 * κ ≤ exteriorIndicatorMass s lower (6 * R) B := by
    rw [unit_indicator_mass_scaling s lower y₀ hR]
    change 2 * (c₄ * R ^ (- (2 * s))) ≤ m * R ^ (- (2 * s))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc₄m]) (Real.rpow_nonneg hR.le _)
  have hκmass : κ ≤ exteriorIndicatorMass s lower (6 * R) B / 2 := by
    linarith only [hmass]
  have hκTime : κ * (t₀ - a) = c₄ := by
    change (c₄ * R ^ (- (2 * s))) * (t₀ - (t₀ - R ^ (2 * s))) = c₄
    rw [sub_sub_cancel, Real.rpow_neg hR.le, mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hR (2 * s)).ne', mul_one]
  let G := separatedIndicator_interactionLift hd ⟨hs, hs₁⟩ D B hD.measurableSet hB
    hDb hBb R hR hSep'
  let ψ := elliptic_exterior_solution hd hs hs₁ D hD hDb hK hlower hupper 0
    (0 : HsZero d s D →L[ℝ] ℝ) G
  have hG : (G : Space d → ℝ) = g :=
    separatedIndicator_interactionLift_apply hd ⟨hs, hs₁⟩ D B hD.measurableSet hB hDb hBb R hR hSep'
  have hψExt : ψ =ᵐ[volume.restrict Dᶜ] g := by
    rw [← hG]
    exact elliptic_exterior_solution_exterior_ae hd hs hs₁ D hD hDb hK hlower hupper 0 0 G
  have hψBounds : (0 : Space d → ℝ) ≤ᵐ[volume] ψ ∧ ψ ≤ᵐ[volume] (1 : Space d → ℝ) :=
    elliptic_exterior_indicator_zero_one_bound hd hs hs₁ D B hD hB hDb hBb R hR hSep'
      hK hlower hupper 0
  have hψEq (v : HsZero d s D) :
      energyForm (fun _ => K₀) 0 ψ (Hs.toL2 s (v : Hs d s)) = 0 :=
    elliptic_exterior_solution_equation hd hs hs₁ D hD hDb hK hlower hupper 0 0 G v
  have hKernelMass (x : Space d) (hx : x ∈ D) :
      2 * c₄ * R ^ (- (2 * s)) ≤ ∫ y in B, (K₀ x y).toReal := by
    rw [mul_assoc]
    exact hmass.trans (exteriorIndicator_kernel_mass_lower hd hs hB hBb hR hSep'
      hSix hDist hK hlower hupper 0 hx)
  obtain ⟨φ, H, hWeak, hExt, hInit, hRange, hZero, hH, hH₀, hSections, hEnergy, _, _⟩ :=
    hopf_exterior_ball_barrier_exists hd hs hs₁ hlower hupper Ω hΩ t₀ x₀ y₀ hR hSep.ge
      (fun _ => K₀) hK
  let p : SpaceTime d → ℝ := fun z => κ * (z.1 - a) * ψ z.2 + 1 / 2 * g z.2
  let f : SpaceTime d → ℝ := fun z => κ * ψ z.2 - 1 / 2 * (∫ y in B, (K₀ z.2 y).toReal)
  have hpWeak : IsWeakSolution s (fun _ => K₀) I D p f := by
    change IsWeakSolution s (fun _ => K₀) (Ioo a t₀) D p f
    simpa only [p, f, ψ, G, g, sub_eq_add_neg, mul_neg] using
      (elliptic_exterior_indicator_affine_barrier_isWeakSolution hd hs hs₁ hab
        D B hD hB hDb hBb R hR hSep' K₀ hK hlower hupper κ)
  have hf : f ≤ᵐ[volume.restrict (I ×ˢ D)] 0 := by
    change f ≤ᵐ[volume.restrict (Ioo a t₀ ×ˢ D)] 0
    simpa only [f, ψ, G, sub_eq_add_neg, mul_neg] using
      (elliptic_exterior_indicator_affine_barrier_residual_nonpos (a := a) (b := t₀) hd hs hs₁
        D B hD hB hDb hBb hBp hR hSep' hSix hDist K₀ hK hlower hupper κ hκ.le hκmass)
  obtain ⟨Hp, hpH, hpH₀, hpSections, hpExt⟩ :=
    elliptic_exterior_indicator_affine_barrier_trace_data hd hs hs₁ hab D B hD hB hDb hBb
      R hR hSep' K₀ hK hlower hupper hκ.le (hκTime.trans_le hc₄half.le)
  have hpTrace (t : ℝ) : (Hp t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => p (t, x) := by
    obtain ⟨h, he⟩ := hpSections t
    exact he ▸ h.coeFn_toLp
  have hTraceOpen : ∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => φ (t, x) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with t ht
    exact hSections t (Ioo_subset_Icc_self ht)
  have hpExtOpen : p ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] fun z => g z.2 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Ioo_subset_Icc_self Subset.rfl) hpExt
  have hExtOrder : p ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] φ := by
    filter_upwards [hpExtOpen, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz hzD
    simpa only [hExt z.1 z.2 hzD.2] using hz
  have hInitOrder : (Hp a : Space d → ℝ) ≤ᵐ[volume.restrict D] (H a : Space d → ℝ) := by
    rw [hpH₀, hH₀]
  obtain ⟨hClosed, hOpen⟩ := weakSubSup_buffered_comparison hd s a t₀ hs hs₁ hab D p φ f 0
    (weakSolution_isWeakSubsolution hpWeak) (weakSolution_isWeakSupersolution hWeak)
    hf hExtOrder Hp H hpH hH (Eventually.of_forall hpTrace) hTraceOpen hInitOrder
    (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
  let Ψ := elliptic_exterior_solution_lift hd hs hs₁ D hD hDb hK hlower hupper 0 0 G
  have hΨ : (Ψ : Space d → ℝ) = ψ :=
    elliptic_exterior_solution_lift_toFun hd hs hs₁ D hD hDb hK hlower hupper 0 0 G
  refine ⟨Ψ, φ, H, Hp, hψExt, hψBounds.1, hψBounds.2, hψEq, hKernelMass,
    hWeak, hExt, hInit, hRange, hZero, hH, hH₀, hSections, hEnergy, hpWeak, hf,
    hpH, hpH₀, hpTrace, hClosed, hOpen, ?_⟩
  let J := backwardInterval s t₀ (R / 2)
  have hRhalf : R / 2 ≤ R := by linarith only [hR]
  have hP : (R / 2) ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow (half_pos hR).le hRhalf (by positivity)
  have hJI : J ⊆ I := fun _ ht => ⟨(sub_le_sub_left hP _).trans_lt ht.1, ht.2⟩
  have hψNonneg : ∀ᵐ z : SpaceTime d ∂volume.restrict (J ×ˢ D), 0 ≤ ψ z.2 := by
    rw [spacetime_restrict_eq_prod J D]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hψBounds.1)
  have hFactor : κ * (R ^ (2 * s) - (R / 2) ^ (2 * s)) =
      c₄ * (1 - (1 / 2 : ℝ) ^ (2 * s)) := by
    change (c₄ * R ^ (- (2 * s))) * (R ^ (2 * s) - (R / 2) ^ (2 * s)) = _
    rw [div_eq_mul_one_div, Real.mul_rpow hR.le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.rpow_neg hR.le]
    field_simp [(Real.rpow_pos_of_pos hR (2 * s)).ne']
  filter_upwards [hψNonneg, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet),
    ae_restrict_of_ae_restrict_of_subset (prod_mono hJI Subset.rfl) hOpen]
    with z hzψ hz hzOrder
  have hA : R ^ (2 * s) - (R / 2) ^ (2 * s) ≤ z.1 - a := by
    have hzT : t₀ - (R / 2) ^ (2 * s) < z.1 := hz.1.1
    dsimp only [a]
    linarith only [hzT]
  have hg : 0 ≤ g z.2 := indicator_nonneg (fun _ _ => zero_le_one) _
  calc
    _ = (κ * (R ^ (2 * s) - (R / 2) ^ (2 * s))) * ψ z.2 := by rw [hFactor, congrFun hΨ z.2]
    _ ≤ (κ * (z.1 - a)) * ψ z.2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hκ.le) hzψ
    _ ≤ p z := le_add_of_nonneg_right (mul_nonneg (by norm_num) hg)
    _ ≤ φ z := hzOrder

/-- The affine-barrier comparison stated on the concrete spatial function. -/
theorem hopf_frozen_affine_barrier_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ c₄ < 1 / 2 ∧
      ∀ {upper : ℝ} (_hupper : lower ≤ upper)
        (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ y₀ : Space d)
        {R : ℝ}, 0 < R → dist y₀ x₀ = 4 * R →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lower upper (fun _ => K₀)),
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let B := ball y₀ R
      let g := B.indicator (fun _ => (1 : ℝ))
      let κ := c₄ * R ^ (- (2 * s))
      ∃ (ψ : Space d → ℝ) (φ : SpaceTime d → ℝ)
          (H Hp : ℝ → Lp ℝ 2 (volume.restrict D)),
      let p : SpaceTime d → ℝ := fun z => κ * (z.1 - a) * ψ z.2 + 1 / 2 * g z.2
      let f : SpaceTime d → ℝ := fun z => κ * ψ z.2 - 1 / 2 * (∫ y in B, (K₀ z.2 y).toReal)
      ψ =ᵐ[volume.restrict Dᶜ] g ∧
      (0 : Space d → ℝ) ≤ᵐ[volume] ψ ∧ ψ ≤ᵐ[volume] (1 : Space d → ℝ) ∧
      (∀ v : HsZero d s D, energyForm (fun _ => K₀) 0 ψ (Hs.toL2 s (v : Hs d s)) = 0) ∧
      (∀ x ∈ D, 2 * c₄ * R ^ (- (2 * s)) ≤ ∫ y in B, (K₀ x y).toReal) ∧
      IsWeakSolution s (fun _ => K₀) I D φ 0 ∧
      (∀ t x, x ∉ D → φ (t, x) = g x) ∧ (∀ x, φ (a, x) = g x) ∧
      (∀ z : SpaceTime d, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t x, x ∈ ball x₀ (2 * R) \ D → φ (t, x) = 0) ∧
      ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
      (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
      IsWeakSolution s (fun _ => K₀) I D p f ∧ f ≤ᵐ[volume.restrict (I ×ˢ D)] 0 ∧
      ContinuousOn Hp (Icc a t₀) ∧ Hp a = 0 ∧
      (∀ t, (Hp t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => p (t, x)) ∧
      (∀ t ∈ Icc a t₀, (Hp t : Space d → ℝ) ≤ᵐ[volume.restrict D] (H t : Space d → ℝ)) ∧
      p ≤ᵐ[volume.restrict (I ×ˢ D)] φ ∧
      (fun z : SpaceTime d => c₄ * (1 - (1 / 2 : ℝ) ^ (2 * s)) * ψ z.2)
        ≤ᵐ[volume.restrict (backwardInterval s t₀ (R / 2) ×ˢ D)] φ := by
  obtain ⟨c₄, hc₄, hc₄half, hCompare⟩ :=
    hopf_frozen_affine_barrier_comparison_with_lift_exists hd hs hs₁ hlower
  refine ⟨c₄, hc₄, hc₄half, ?_⟩
  intro upper hupper Ω hΩ t₀ x₀ y₀ R hR hSep K₀ hK
  obtain ⟨Ψ, φ, H, Hp, hData⟩ := hCompare hupper Ω hΩ t₀ x₀ y₀ hR hSep K₀ hK
  exact ⟨(Ψ : Space d → ℝ), φ, H, Hp, hData⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
