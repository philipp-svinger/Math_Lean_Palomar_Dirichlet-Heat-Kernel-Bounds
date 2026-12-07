/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicator

/-! Spatial operator estimates for separated exterior indicators. The constant is
chosen from geometry before the kernel, time or test. Only interaction energy,
rather than full-space Sobolev membership of the indicator, is used. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- The positive mass supplied by the lower ellipticity bound and upper distance. -/
def exteriorIndicatorMass (s «λ» R : ℝ) (B : Set (Space d)) : ℝ :=
  («λ» / R ^ ((d : ℝ) + 2 * s)) * (volume B).toReal

theorem exteriorIndicatorMass_pos {s «λ» R : ℝ} {B : Set (Space d)}
    (hlambda : 0 < «λ») (hR : 0 < R)
    (hBbounded : Bornology.IsBounded B) (hBpos : 0 < volume B) :
    0 < exteriorIndicatorMass s «λ» R B := by
  exact mul_pos (div_pos hlambda (Real.rpow_pos_of_pos hR _))
    (ENNReal.toReal_pos hBpos.ne' hBbounded.measure_lt_top.ne)

private theorem separatedIndicator_not_mem {D B : Set (Space d)}
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    {x : Space d} (hx : x ∈ D) : x ∉ B := by
  intro hxB
  have h : δ ≤ (0 : ℝ) := by simpa using hsep x hx x hxB
  exact (not_le_of_gt hδ) h

/-- The actual kernel section on `B` is integrable at every point of `D`. -/
theorem exteriorIndicator_kernel_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    {D B : Set (Space d)} (hBmeas : MeasurableSet B)
    (hBbounded : Bornology.IsBounded B) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (t : ℝ) {x : Space d} (hx : x ∈ D) :
    IntegrableOn (fun y => (K t x y).toReal) B volume := by
  have hp : 0 < (d : ℝ) + 2 * s :=
    add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hconst : IntegrableOn
      (fun _ : Space d => Λ / δ ^ ((d : ℝ) + 2 * s)) B volume :=
    integrableOn_const hBbounded.measure_lt_top.ne
  apply hconst.mono'
    (((kernel_toReal_measurable_fixedTime hK t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem hBmeas] with y hy
  have hxy : x ≠ y := by
    intro h
    subst y
    exact separatedIndicator_not_mem hδ hsep hx hy
  have hpow : δ ^ ((d : ℝ) + 2 * s) ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow hδ.le (hsep x hx y hy) hp.le
  change ‖(K t x y).toReal‖ ≤ Λ / δ ^ ((d : ℝ) + 2 * s)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (kernel_toReal_bounds hK hlambda hΛ t hxy).2.trans
    (div_le_div_of_nonneg_left (hlambda.le.trans hΛ)
      (Real.rpow_pos_of_pos hδ _) hpow)

/-- Both absolute integrability and the genuine signed pointwise operator identity. -/
theorem exteriorIndicator_operator_identity {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    {D B : Set (Space d)} (hBmeas : MeasurableSet B)
    (hBbounded : Bornology.IsBounded B) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (t : ℝ) {x : Space d} (hx : x ∈ D) :
    Integrable (fun y =>
      (B.indicator (fun _ => (1 : ℝ)) x - B.indicator (fun _ => (1 : ℝ)) y) *
        (K t x y).toReal) volume ∧
    (∫ y, (B.indicator (fun _ => (1 : ℝ)) x -
      B.indicator (fun _ => (1 : ℝ)) y) * (K t x y).toReal) =
        -(∫ y in B, (K t x y).toReal) := by
  classical
  have hxB := separatedIndicator_not_mem hδ hsep hx
  have heq : (fun y =>
      (B.indicator (fun _ => (1 : ℝ)) x - B.indicator (fun _ => (1 : ℝ)) y) *
        (K t x y).toReal) =
      (fun y => -(B.indicator (fun y => (K t x y).toReal) y)) := by
    funext y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hxB, hy]
  rw [heq]
  refine ⟨(exteriorIndicator_kernel_integrable hd hs hBmeas hBbounded hδ hsep
    hK hlambda hΛ t hx).integrable_indicator hBmeas |>.neg, ?_⟩
  rw [integral_neg, integral_indicator hBmeas]

/-- The kernel mass has a uniform lower bound from the upper distance bound. -/
theorem exteriorIndicator_kernel_mass_lower {s «λ» Λ R : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    {D B : Set (Space d)} (hBmeas : MeasurableSet B)
    (hBbounded : Bornology.IsBounded B) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (_hR : 0 < R) (hupper : ∀ x ∈ D, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (t : ℝ) {x : Space d} (hx : x ∈ D) :
    exteriorIndicatorMass s «λ» R B ≤ ∫ y in B, (K t x y).toReal := by
  have hp : 0 < (d : ℝ) + 2 * s :=
    add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hconst : IntegrableOn
      (fun _ : Space d => «λ» / R ^ ((d : ℝ) + 2 * s)) B volume :=
    integrableOn_const hBbounded.measure_lt_top.ne
  have h := integral_mono_ae hconst
    (exteriorIndicator_kernel_integrable hd hs hBmeas hBbounded hδ hsep
      hK hlambda hΛ t hx) (by
        filter_upwards [ae_restrict_mem hBmeas] with y hy
        have hxy : x ≠ y := by
          intro h
          subst y
          exact separatedIndicator_not_mem hδ hsep hx hy
        have hnorm : 0 < ‖x - y‖ := hδ.trans_le (hsep x hx y hy)
        have hpow : ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
            R ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_le_rpow hnorm.le (hupper x hx y hy) hp.le
        exact (div_le_div_of_nonneg_left hlambda.le
          (Real.rpow_pos_of_pos hnorm _) hpow).trans
            (kernel_toReal_bounds hK hlambda hΛ t hxy).1)
  simpa [exteriorIndicatorMass, setIntegral_const, Measure.real, mul_comm] using h

/-- The exact physical form action on every zero-exterior Sobolev test.
The full pair integral is split into its two cross orientations before Fubini. -/
theorem exteriorIndicator_energyForm_identity {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s ∧ s < 1)
    (D B : Set (Space d)) (hDmeas : MeasurableSet D)
    (hBmeas : MeasurableSet B) (hDbounded : Bornology.IsBounded D)
    (hBbounded : Bornology.IsBounded B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ)
    (v : HsZero d s D) :
    Integrable (energyIntegrand K t (B.indicator (fun _ => 1))
      (Hs.toL2 s (v : Hs d s))) volume ∧
    IntegrableOn (fun x => (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x *
      (∫ y in B, (K t x y).toReal)) D volume ∧
    energyForm K t (B.indicator (fun _ => 1)) (Hs.toL2 s (v : Hs d s)) =
      -(∫ x in D, (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x *
        (∫ y in B, (K t x y).toReal)) := by
  classical
  let g : Space d → ℝ := B.indicator (fun _ => 1)
  let w : Space d → ℝ := Hs.toL2 s (v : Hs d s)
  let f : Space d × Space d → ℝ := energyIntegrand K t g w
  have hg : ∀ x ∈ D, g x = 0 := by
    intro x hx
    simp [g, separatedIndicator_not_mem hδ hsep hx]
  have hBD : B ⊆ Dᶜ := by
    intro y hy hx
    exact separatedIndicator_not_mem hδ hsep hx hy
  have hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 :=
    HsZero.exterior_ae_zero s D v
  have hfull : Integrable f (volume : Measure (Space d × Space d)) := by
    exact interactionLift_pair_integrable hd hK hlambda hΛ t
      (separatedIndicator_interactionLift hd hs D B hDmeas hBmeas hDbounded
        hBbounded δ hδ hsep) v
  have hnear : (∫ z in D ×ˢ D, f z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (hDmeas.prod hDmeas)] with z hz
    simp [f, energyIntegrand, hg z.1 hz.1, hg z.2 hz.2]
  have hdecomp := localEnergy_full_integral_decomposition hK t D D hDmeas
    (Subset.refl D) g w hwzero hfull
  have hform : energyForm K t g w = ∫ z in D ×ˢ Dᶜ, f z := by
    unfold energyForm
    change (1 / 2 : ℝ) * (∫ x, ∫ y, f (x, y)) = _
    rw [← integral_space_pair_eq_iterated f hfull]
    rw [hdecomp, hnear]
    ring
  have hcross : Integrable f
      (((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict Dᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact hfull.integrableOn
  have hinner : ∀ x ∈ D, (∫ y in Dᶜ, f (x, y)) =
      -w x * (∫ y in B, (K t x y).toReal) := by
    intro x hx
    calc
      (∫ y in Dᶜ, f (x, y)) =
          ∫ y in Dᶜ, -w x * B.indicator (fun y => (K t x y).toReal) y := by
        apply integral_congr_ae
        filter_upwards [hwzero] with y hy
        dsimp only [f, energyIntegrand]
        rw [hg x hx, hy]
        by_cases hyB : y ∈ B
        · simp [g, Set.indicator, hyB]
        · simp [g, Set.indicator, hyB]
      _ = -w x * (∫ y in B, (K t x y).toReal) := by
        rw [integral_const_mul, setIntegral_indicator hBmeas,
          inter_eq_right.mpr hBD]
  have hinner_ae : (fun x => ∫ y in Dᶜ, f (x, y)) =ᵐ[
      (volume : Measure (Space d)).restrict D]
      (fun x => -(w x * (∫ y in B, (K t x y).toReal))) := by
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    rw [hinner x hx]
    ring
  have hmass : IntegrableOn (fun x => w x * (∫ y in B, (K t x y).toReal))
      D volume := by
    change Integrable (fun x => w x * (∫ y in B, (K t x y).toReal))
      (volume.restrict D)
    have hneg := hcross.integral_prod_left.congr hinner_ae
    have hpos : Integrable (fun x => -(-(w x * (∫ y in B, (K t x y).toReal))))
        (volume.restrict D) := hneg.neg
    simpa only [neg_neg] using hpos
  refine ⟨hfull, hmass, ?_⟩
  change energyForm K t g w = _
  rw [hform, space_pair_restrict_eq_prod, integral_prod f hcross,
    integral_congr_ae hinner_ae, integral_neg]

/-- Geometry-first uniform negativity for any bounded measurable positive-volume
exterior set, pointwise and against every nonnegative `HsZero` test. -/
theorem exteriorIndicator_operator_negative
    (hd : 0 < d) {s «λ» : ℝ} (hs : 0 < s ∧ s < 1)
    (hlambda : 0 < «λ») (D B : Set (Space d))
    (hDmeas : MeasurableSet D) (hBmeas : MeasurableSet B)
    (hDbounded : Bornology.IsBounded D) (hBbounded : Bornology.IsBounded B)
    (hBpos : 0 < volume B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (R : ℝ) (hR : 0 < R)
    (hupper : ∀ x ∈ D, ∀ y ∈ B, ‖x - y‖ ≤ R) :
    ∃ m : ℝ, 0 < m ∧ m = exteriorIndicatorMass s «λ» R B ∧
      ∀ (Λ : ℝ) (K : Kernel d), IsEllipticKernel s «λ» Λ K → «λ» ≤ Λ →
        ∀ t : ℝ,
          (∀ x ∈ D,
            Integrable (fun y => (B.indicator (fun _ => (1 : ℝ)) x -
              B.indicator (fun _ => (1 : ℝ)) y) * (K t x y).toReal) volume ∧
            (∫ y, (B.indicator (fun _ => (1 : ℝ)) x -
              B.indicator (fun _ => (1 : ℝ)) y) * (K t x y).toReal) =
                -(∫ y in B, (K t x y).toReal) ∧
            (∫ y, (B.indicator (fun _ => (1 : ℝ)) x -
              B.indicator (fun _ => (1 : ℝ)) y) * (K t x y).toReal) ≤ -m) ∧
          (∀ v : HsZero d s D,
            (∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
              0 ≤ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x) →
            energyForm K t (B.indicator (fun _ => 1)) (Hs.toL2 s (v : Hs d s)) ≤
              -m * (∫ x in D, (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x)) := by
  refine ⟨exteriorIndicatorMass s «λ» R B,
    exteriorIndicatorMass_pos hlambda hR hBbounded hBpos, rfl, ?_⟩
  intro Λ K hK hΛ t
  constructor
  · intro x hx
    obtain ⟨hint, heq⟩ := exteriorIndicator_operator_identity hd hs.1 hBmeas
      hBbounded hδ hsep hK hlambda hΛ t hx
    refine ⟨hint, heq, ?_⟩
    rw [heq]
    exact neg_le_neg (exteriorIndicator_kernel_mass_lower hd hs.1 hBmeas
      hBbounded hδ hsep hR hupper hK hlambda hΛ t hx)
  · intro v hv
    let w : Space d → ℝ := Hs.toL2 s (v : Hs d s)
    obtain ⟨_, hmass, heq⟩ := exteriorIndicator_energyForm_identity hd hs D B
      hDmeas hBmeas hDbounded hBbounded δ hδ hsep hK hlambda hΛ t v
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
      (isFiniteMeasure_restrict).2 hDbounded.measure_lt_top.ne
    have hw : IntegrableOn w D volume :=
      MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        ((Hs.memHs_rep s (v : Hs d s)).1.mono_measure Measure.restrict_le_self)
    have hle : exteriorIndicatorMass s «λ» R B * (∫ x in D, w x) ≤
        ∫ x in D, w x * (∫ y in B, (K t x y).toReal) := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hw.const_mul _) hmass
      filter_upwards [ae_restrict_mem hDmeas, hv] with x hx hxnonneg
      have hlower := exteriorIndicator_kernel_mass_lower hd hs.1 hBmeas
        hBbounded hδ hsep hR hupper hK hlambda hΛ t hx
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlower hxnonneg
    rw [heq]
    simpa only [neg_mul] using neg_le_neg hle

/-- Positive-radius balls supply the positive volume in the spatial estimate. -/
theorem exteriorBall_operator_negative
    (hd : 0 < d) {s «λ» : ℝ} (hs : 0 < s ∧ s < 1)
    (hlambda : 0 < «λ») (D : Set (Space d))
    (hDmeas : MeasurableSet D) (hDbounded : Bornology.IsBounded D)
    (center : Space d) (radius : ℝ) (hradius : 0 < radius)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ ball center radius, δ ≤ ‖x - y‖)
    (R : ℝ) (hR : 0 < R)
    (hupper : ∀ x ∈ D, ∀ y ∈ ball center radius, ‖x - y‖ ≤ R) :
    ∃ m : ℝ, 0 < m ∧ m = exteriorIndicatorMass s «λ» R (ball center radius) ∧
      ∀ (Λ : ℝ) (K : Kernel d), IsEllipticKernel s «λ» Λ K → «λ» ≤ Λ →
        ∀ t : ℝ,
          (∀ x ∈ D,
            Integrable (fun y => ((ball center radius).indicator (fun _ => (1 : ℝ)) x -
              (ball center radius).indicator (fun _ => (1 : ℝ)) y) *
                (K t x y).toReal) volume ∧
            (∫ y, ((ball center radius).indicator (fun _ => (1 : ℝ)) x -
              (ball center radius).indicator (fun _ => (1 : ℝ)) y) * (K t x y).toReal) =
                -(∫ y in ball center radius, (K t x y).toReal) ∧
            (∫ y, ((ball center radius).indicator (fun _ => (1 : ℝ)) x -
              (ball center radius).indicator (fun _ => (1 : ℝ)) y) *
                (K t x y).toReal) ≤ -m) ∧
          (∀ v : HsZero d s D,
            (∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
              0 ≤ (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x) →
            energyForm K t ((ball center radius).indicator (fun _ => 1))
              (Hs.toL2 s (v : Hs d s)) ≤
                -m * (∫ x in D, (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x)) := by
  exact exteriorIndicator_operator_negative hd hs hlambda D (ball center radius)
    hDmeas isOpen_ball.measurableSet hDbounded isBounded_ball
    (measure_ball_pos volume center hradius) δ hδ hsep R hR hupper

end MathLeanDirichletHeatKernelBounds.Internal.Variational
