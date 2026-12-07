/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoConstruction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools

/-! A closed smaller-patch representative from integrable data on a larger patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

-- The quantitative embedding is applied to the original domain cylinders.
/-- A local Campanato mass bound on the smaller origin patch gives a Hölder
representative through its closure. The only larger-carrier input is
integrability and the absolute mass on the larger origin patch. -/
theorem campanato_holder_on_closed_origin_patch_exists
    {d : ℕ} (hd : 0 < d) {s α β Rcap inner outer : ℝ}
    (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β < 1) (hβs : β < 2 * s)
    (hα : 0 < α) (hRcap : 0 < Rcap) (hInner : 0 < inner) (hIOuter : inner < outer)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      let A := cylinder s Ω inner
      let P := cylinder s Ω outer
      ∀ (u : SpaceTime d → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
        IntegrableOn u P volume → (∫ z in P, |u z|) ≤ N →
        (∀ z ∈ A, ∀ r : ℝ, 0 < r → r ≤ Rcap →
          (∫ w in centeredCylinder s Ω z.1 z.2 r,
            |u w - cylinderAverage s Ω z.1 z.2 r u|) ≤ M * r ^ ((d : ℝ) + 2 * s + β)) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
          ContinuousOn v (closure A) ∧ parabolicHolderNorm s β (closure A) v ≤
            ENNReal.ofReal (C * (M + N)) := by
  let p := (d : ℝ) + 2 * s
  let A := cylinder s Ω inner
  let P := cylinder s Ω outer
  let a := inner ^ (2 * s)
  let b := outer ^ (2 * s)
  have hOuter : 0 < outer := hInner.trans hIOuter
  have hs₂ : 0 < 2 * s := by positivity
  have hab : a < b := Real.rpow_lt_rpow hInner.le hIOuter hs₂
  let Rt := ((b - a) / 2) ^ (2 * s)⁻¹
  have hRt : 0 < Rt := Real.rpow_pos_of_pos (by linarith only [hab]) _
  have hRtPow : Rt ^ (2 * s) = (b - a) / 2 :=
    Real.rpow_inv_rpow (by linarith only [hab]) hs₂.ne'
  let R := min Rcap (min ((outer - inner) / 2) Rt)
  have hR : 0 < R := lt_min hRcap (lt_min (half_pos (sub_pos.mpr hIOuter)) hRt)
  have hRSpace : R ≤ (outer - inner) / 2 :=
    (min_le_right Rcap _).trans (min_le_left _ _)
  have hROuter : R ≤ outer := hRSpace.trans (by linarith only [hInner, hOuter])
  have hRRcap : R ≤ Rcap := min_le_left _ _
  have hRpow : R ^ (2 * s) ≤ (b - a) / 2 :=
    (Real.rpow_le_rpow hR.le
      ((min_le_right Rcap _).trans (min_le_right _ _)) hs₂.le).trans_eq hRtPow
  obtain ⟨c, hc, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 inner outer hInner hOuter
  have hFit (z : SpaceTime d) (hz : z ∈ A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      centeredCylinder s Ω z.1 z.2 r ⊆ P := by
    have ht : z.1 ∈ Ioo (-a) 0 := hz.1
    have hx : ‖z.2‖ < inner := by simpa only [mem_ball, dist_zero_right] using hz.2.2
    have hp := (Real.rpow_le_rpow hr.le hrR hs₂.le).trans hRpow
    have hTime : backwardInterval s z.1 r ⊆ Ioo (-b) 0 :=
      Ioo_subset_Ioo (by linarith only [ht.1, hab, hp]) ht.2.le
    have hBall : ball z.2 r ⊆ ball (0 : Space d) outer := by
      apply ball_subset_of_center_distance
      simp only [sub_zero]
      linarith only [hx, hrR, hRSpace, hIOuter]
    exact prod_mono hTime (inter_subset_inter_right Ω hBall)
  have hLower (z : SpaceTime d) (hz : z ∈ A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      c * r ^ p ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω z.1 z.2 r) :=
    hDensity z.2 (subset_closure hz.2.1) hz.2.2 z.1 r hr (hrR.trans hROuter)
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let θd := ENNReal.ofReal (c / V)
  have hθd : θd ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hc hV)).ne'
  have hθdFinite : θd ≠ ∞ := ENNReal.ofReal_ne_top
  have hExtended (r : ℝ) (hr : 0 < r) (hrR : r < R) (z : SpaceTime d) (hz : z ∈ A) :
      θd * (ENNReal.ofReal (r ^ p) * (volume : Measure (Space d)) (ball 0 1)) ≤
        (volume : Measure (SpaceTime d)) (centeredCylinder s Ω z.1 z.2 r) := by
    have hFin : θd * (ENNReal.ofReal (r ^ p) * (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ :=
      ENNReal.mul_ne_top hθdFinite (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    apply (ENNReal.toReal_le_toReal hFin (centeredCylinder_volume_ne_top hd s z.1 r z.2 hr Ω)).1
    have hθreal : θd.toReal = c / V := ENNReal.toReal_ofReal (div_nonneg hc.le hV.le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hθreal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
    have he : c / V * (r ^ p * V) = c * r ^ p := by field_simp [hV.ne']
    exact he.le.trans (hLower z hz r hr hrR.le)
  let θ : ℝ := 1 / 2
  let χ := cylinderEnlargementFactor s
  let C₀ := max 1 (((1 / (c * θ ^ p)) / (1 - θ ^ β) + 1 / (c * θ ^ p)) / θ ^ β)
  let C₁ := max 1 (2 * C₀ + 2 * χ ^ (p + β) / c)
  let η := min 1 ((R / χ) ^ β)
  have hχ : 0 < χ := (by norm_num : (0 : ℝ) < 2).trans_le (cylinderEnlargementFactor_bounds hs).1
  have hη : 0 < η := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hR hχ) _)
  have hOpen : IsOpen A := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hPMeas : MeasurableSet P :=
    measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
  have hAFin : (volume : Measure (SpaceTime d)) A ≠ ∞ := by
    change volume (cylinder s Ω inner) ≠ ∞
    rw [← centeredCylinder_zero_eq]
    exact centeredCylinder_volume_ne_top hd s 0 inner 0 hInner Ω
  have hAP : A ⊆ P := by
    change cylinder s Ω inner ⊆ cylinder s Ω outer
    rw [← centeredCylinder_zero_eq s Ω inner, ← centeredCylinder_zero_eq s Ω outer]
    exact centeredCylinder_mono hs hInner hIOuter.le
  obtain ⟨B, hB, hEmbed⟩ := ParabolicCampanato.quantitative_unique_representative
    hd s β hs hβ hβ₁ hβs Ω hΩ.1.measurableSet
    (-b) 1 (-a) 0 inner (outer + 1) R 0
    hR (by linarith only [hab, hRpow]) (by norm_num)
    (by linarith only [hIOuter, hRSpace])
    A A P hOpen hOpen.measurableSet hAFin
    (fun _ hz => hz.1.1.le) (fun _ hz => hz.1.2.le)
    (fun z hz => (show dist z.2 (0 : Space d) < inner from hz.2.2).le)
    (fun _ hz => hz.2.1) Subset.rfl θd hθd hθdFinite hExtended
    θ R c C₀ C₁ η (by norm_num [θ]) (by norm_num [θ]) hR hc
    (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (le_max_left _ _)) hη
    (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
    (fun z => hFit z.val z.property R hR le_rfl)
    (fun z w =>
      ⟨⟨lt_max_of_lt_left z.property.1.1, max_lt z.property.1.2 w.property.1.2⟩, z.property.2⟩)
  let C := B * (R ^ (-p) + R ^ β) * (1 + R ^ (-β))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A' P' u M N hM hN hu hMass hOsc
  let U := P.indicator (hu.aestronglyMeasurable.mk u)
  have hU : Measurable U := hu.aestronglyMeasurable.measurable_mk.indicator hPMeas
  have hEq : u =ᵐ[volume.restrict P] U := by
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem hPMeas] with z hz hzP
    simpa only [U, indicator_of_mem hzP] using hz
  have hUInt : Integrable U volume := (integrable_indicator_iff hPMeas).2
    (hu.congr hu.aestronglyMeasurable.ae_eq_mk)
  have hMassU : (∫ z in P, |U z|) ≤ N := by
    exact (integral_congr_ae (hEq.symm.mono fun _ h => congrArg abs h)).le.trans hMass
  have hOscU (z : A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      (∫ w in centeredCylinder s Ω z.val.1 z.val.2 r,
        |U w - cylinderAverage s Ω z.val.1 z.val.2 r U|) ≤ M * r ^ (p + β) := by
    have hEqQ : u =ᵐ[volume.restrict (centeredCylinder s Ω z.val.1 z.val.2 r)] U :=
      ae_restrict_of_ae_restrict_of_subset (hFit z.val z.property r hr hrR) hEq
    have hMean : cylinderAverage s Ω z.val.1 z.val.2 r u =
        cylinderAverage s Ω z.val.1 z.val.2 r U := average_congr hEqQ
    rw [← hMean]
    exact (integral_congr_ae
      (hEqQ.symm.mono fun _ h => congrArg (fun a => |a - _|) h)).le.trans
      (hOsc z.val z.property r hr (hrR.trans hRRcap))
  obtain ⟨v, hv, hvNorm, _, _⟩ :=
    hEmbed U hU hUInt.integrableOn hUInt.integrableOn M N hM hN
      (fun z r hr hrR => hLower z.val z.property r hr hrR) hOscU hMassU
  have hvNorm' : parabolicHolderNorm s β A v ≤ ENNReal.ofReal (C * (M + N)) := by
    refine hvNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hB₁ : R ^ (-p) * N ≤ R ^ (-p) * (M + N) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM) (Real.rpow_nonneg hR.le _)
    have hB₂ : M * R ^ β ≤ (M + N) * R ^ β :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (Real.rpow_nonneg hR.le _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hB₁ hB₂) hB.le) (by positivity)).trans_eq (by dsimp only [C]; ring)
  obtain ⟨w, hw, hwEq, _, _, hwNorm, _⟩ := parabolicHolder_extend_closure
    s β hs hβ A v (hvNorm'.trans_lt ENNReal.ofReal_lt_top).ne
  have hUA : u =ᵐ[volume.restrict A] U := ae_restrict_of_ae_restrict_of_subset hAP hEq
  have hOrig : u =ᵐ[volume.restrict A] v := hUA.trans hv.2
  have hOrig' : u =ᵐ[volume.restrict A] w := by
    filter_upwards [hOrig, ae_restrict_mem hOpen.measurableSet] with z hz hzA
    exact hz.trans (hwEq hzA).symm
  exact ⟨w, ⟨hw.mono subset_closure, hOrig'⟩, hw, hwNorm.trans hvNorm'⟩

/-- The eighth-patch representative from the original quarter-patch data. -/
theorem campanato_holder_on_closed_eighth_patch_exists
    {d : ℕ} (hd : 0 < d) {s α β Rcap : ℝ}
    (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β < 1) (hβs : β < 2 * s)
    (hα : 0 < α) (hRcap : 0 < Rcap)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      let A := cylinder s Ω (1 / 8)
      let P := cylinder s Ω (1 / 4)
      ∀ (u : SpaceTime d → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
        IntegrableOn u P volume → (∫ z in P, |u z|) ≤ N →
        (∀ z ∈ A, ∀ r : ℝ, 0 < r → r ≤ Rcap →
          (∫ w in centeredCylinder s Ω z.1 z.2 r,
            |u w - cylinderAverage s Ω z.1 z.2 r u|) ≤ M * r ^ ((d : ℝ) + 2 * s + β)) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
          ContinuousOn v (closure A) ∧ parabolicHolderNorm s β (closure A) v ≤
            ENNReal.ofReal (C * (M + N)) :=
  campanato_holder_on_closed_origin_patch_exists (inner := 1 / 8) (outer := 1 / 4)
    hd hs hβ hβ₁ hβs hα hRcap (by norm_num) (by norm_num) Ω hΩ hΩc

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
