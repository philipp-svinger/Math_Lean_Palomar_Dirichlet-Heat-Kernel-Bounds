/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialStrictUpper
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseOrderedMinimumComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Interior monotonicity of the initial-interval minimum, by comparing it with its translates on
their overlap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open Variational
open scoped ENNReal

private theorem initialMonotonicity_clip_zero {z : ℝ} (hz : z ≤ -1) :
    clip 0 1 (z + 1) = 0 := by
  change max (min (z + 1) 1) 0 = 0
  rw [min_eq_left (by linarith only [hz]), max_eq_right (by linarith only [hz])]

private theorem initialMonotonicity_clip_one {z : ℝ} (hz : 0 ≤ z) :
    clip 0 1 (z + 1) = 1 := by
  change max (min (z + 1) 1) 0 = 1
  rw [min_eq_right (by linarith only [hz]), max_eq_left (by norm_num)]

private theorem initialMonotonicity_translated_minimum
    {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y)
    (Ω E F : Set (Space 1)) (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hF : MeasurableSet F) (hFΩ : F ⊆ Ω)
    (b : Space 1) (hpre : (fun q : Space 1 => b + q) ⁻¹' F = E)
    (M : ℝ) (u : InteractionLift 1 s Ω)
    (hminimum : ∀ z : InteractionLift 1 s Ω,
      (z : Space 1 → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space 1 → ℝ) →
      (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u q) +
          M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 z z q) +
          M * (volume (Ω ∩ {x | 0 < z x})).toReal) :
    ∃ v : InteractionLift 1 s E,
      (∀ q, v q = u (b + q)) ∧
      ∀ z : InteractionLift 1 s E,
        (z : Space 1 → ℝ) =ᵐ[volume.restrict Eᶜ] (v : Space 1 → ℝ) →
        (∫ q in (Eᶜ ×ˢ Eᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v q) +
            M * (volume (E ∩ {x | 0 < v x})).toReal ≤
          (∫ q in (Eᶜ ×ˢ Eᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 z z q) +
            M * (volume (E ∩ {x | 0 < z x})).toReal := by
  have hS : ∀ q : Space 1,
      spatialAffine b 1 zero_lt_one (LinearIsometryEquiv.refl ℝ (Space 1)) q = b + q := by
    intro q
    simp only [spatialAffine_apply, one_smul]
    rfl
  have hpreS : spatialAffine b 1 zero_lt_one
      (LinearIsometryEquiv.refl ℝ (Space 1)) ⁻¹' F = E := by
    simpa only [preimage, hS] using hpre
  have hscaled : rescaleKernel (fun _ : ℝ => K0) s 0 b 1 zero_lt_one
      (LinearIsometryEquiv.refl ℝ (Space 1)) = (fun _ : ℝ => K0) := by
    funext t x y
    simp only [rescaleKernel, Real.one_rpow, ENNReal.ofReal_one, one_mul, hS]
    rw [add_comm b x, add_comm b y]
    exact htrans x y b
  have hout := exists_interactionLift_minimum_spatialAffine_on_subset
    (by norm_num : 0 < 1) hs (fun _ : ℝ => K0) hK hlower hupper
    Ω F hΩ hbΩ hF hFΩ M u 0 b 1 zero_lt_one
    (LinearIsometryEquiv.refl ℝ (Space 1)) 0 hminimum 1 zero_lt_one
  rw [hpreS] at hout
  obtain ⟨v, hv, hvmin⟩ := hout
  refine ⟨v, ?_, ?_⟩
  · intro q
    simpa only [hS, one_mul] using hv q
  · simpa only [hscaled, one_pow, Real.one_rpow, mul_one] using hvmin

/-- The continuous representative of an actual capped initial-interval
minimum is nondecreasing in its unique spatial coordinate. Static ellipticity
and translation invariance suffice; no radiality or homogeneity is assumed. -/
theorem onePhase_initial_interval_minimizer_monotone
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y)
    (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∀ u : InteractionLift 1 s D,
      (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
      ContinuousOn (u : Space 1 → ℝ) D →
      (u : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
        (fun q => clip 0 1 (q 0 + 1)) →
      (∀ v : InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u z) +
            M * (volume (D ∩ {q | 0 < u q})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v z) +
            M * (volume (D ∩ {q | 0 < v q})).toReal) →
      ∀ x ∈ D, ∀ y ∈ D, x 0 ≤ y 0 → u x ≤ u y := by
  classical
  dsimp only
  intro u huRange huCont huExt huMinimum
  let D : Set (Space 1) := {q : Space 1 | (-1 : ℝ) < q 0 ∧ q 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hbD : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have huLt : ∀ q ∈ D, u q < 1 :=
    onePhase_initial_interval_minimizer_lt_one hs0 hs1 hlower hupper K0 hK M hM
      u huRange huCont huExt huMinimum
  have huExtAll : ∀ᵐ q ∂(volume : Measure (Space 1)), q ∈ Dᶜ →
      u q = clip 0 1 (q 0 + 1) := (ae_restrict_iff' hD.measurableSet.compl).1 huExt
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have hcoord : Continuous (fun q : Space 1 => q 0) := by
    change Continuous (fun q => e q)
    exact e.continuous
  intro x hx y hy hxyOrder
  by_cases hxyEq : x 0 = y 0
  · have hxy : x = y := by
      ext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hxyEq
    simpa only [hxy] using (le_rfl : u y ≤ u y)
  have hxyLt : x 0 < y 0 := by
    rcases lt_or_eq_of_le hxyOrder with hlt | heq
    · exact hlt
    · exact (hxyEq heq).elim
  let h : ℝ := y 0 - x 0
  let a : Space 1 := y - x
  have hh0 : 0 < h := sub_pos.mpr hxyLt
  have hh1 : h < 1 := by
    dsimp only [h]
    linarith only [hx.1, hy.2]
  have ha0 : a 0 = h := rfl
  have hax : a + x = y := sub_add_cancel y x
  let E : Set (Space 1) := {q | (-1 : ℝ) < q 0 ∧ q 0 < -h}
  let F : Set (Space 1) := {q | (-1 : ℝ) + h < q 0 ∧ q 0 < 0}
  have hE : IsOpen E := (isOpen_lt continuous_const hcoord).inter
    (isOpen_lt hcoord continuous_const)
  have hF : IsOpen F := (isOpen_lt continuous_const hcoord).inter
    (isOpen_lt hcoord continuous_const)
  have hED : E ⊆ D := by
    intro q hq
    exact ⟨hq.1, by linarith only [hq.2, hh0]⟩
  have hFD : F ⊆ D := by
    intro q hq
    exact ⟨by linarith only [hq.1, hh0], hq.2⟩
  have hbE : Bornology.IsBounded E := hbD.subset hED
  have hpreZero : (fun q : Space 1 => (0 : Space 1) + q) ⁻¹' E = E := by
    ext q
    simp only [mem_preimage, zero_add]
  have hpreShift : (fun q : Space 1 => a + q) ⁻¹' F = E := by
    ext q
    change (((-1 : ℝ) + h < (a + q) 0 ∧ (a + q) 0 < 0) ↔
      ((-1 : ℝ) < q 0 ∧ q 0 < -h))
    rw [PiLp.add_apply, ha0]
    constructor
    · intro hq
      constructor <;> linarith only [hq.1, hq.2]
    · intro hq
      constructor <;> linarith only [hq.1, hq.2]
  have hshiftD : ∀ q ∈ E, a + q ∈ D := by
    intro q hq
    apply hFD
    have hqpre : q ∈ (fun q : Space 1 => a + q) ⁻¹' F := by
      rw [hpreShift]
      exact hq
    exact hqpre
  obtain ⟨lo, hloRaw, hloMinimum⟩ := initialMonotonicity_translated_minimum
    hs0 hlower hupper K0 hK htrans D E E hD hbD hE.measurableSet hED
    0 hpreZero M u huMinimum
  have hlo (q : Space 1) : lo q = u q := by simpa only [zero_add] using hloRaw q
  obtain ⟨hi, hhi, hhiMinimum⟩ := initialMonotonicity_translated_minimum
    hs0 hlower hupper K0 hK htrans D E F hD hbD hF.measurableSet hFD
    a hpreShift M u huMinimum
  have huShiftAll : ∀ᵐ q ∂(volume : Measure (Space 1)), a + q ∈ Dᶜ →
      u (a + q) = clip 0 1 ((a + q) 0 + 1) :=
    (measurePreserving_add_left (volume : Measure (Space 1)) a).quasiMeasurePreserving.ae huExtAll
  have hExterior : ∀ᵐ q ∂volume.restrict Eᶜ, lo q ≤ hi q := by
    filter_upwards [ae_restrict_of_ae huExtAll, ae_restrict_of_ae huShiftAll,
      ae_restrict_mem hE.measurableSet.compl] with q hqExt hqShift hqE
    rw [hlo q, hhi q]
    by_cases hleft : q 0 ≤ -1
    · have hqD : q ∈ Dᶜ := fun hq => (not_lt_of_ge hleft) hq.1
      rw [hqExt hqD, initialMonotonicity_clip_zero hleft]
      exact (huRange (a + q)).1
    · have hqleft : (-1 : ℝ) < q 0 := lt_of_not_ge hleft
      have hright : -h ≤ q 0 := by
        apply le_of_not_gt
        intro hqright
        exact hqE ⟨hqleft, hqright⟩
      have hshiftRight : 0 ≤ (a + q) 0 := by
        rw [PiLp.add_apply, ha0]
        linarith only [hright]
      have hshiftOut : a + q ∈ Dᶜ := fun hq => (not_lt_of_ge hshiftRight) hq.2
      rw [hqShift hshiftOut, initialMonotonicity_clip_one hshiftRight]
      exact (huRange q).2
  let c : Space 1 := e.symm (-h / 2)
  let H : Set (Space 1) := ball c (h / 4)
  have hc : c 0 = -h / 2 := by
    change e (e.symm (-h / 2)) = _
    exact e.apply_symm_apply _
  have hHcoords (q : Space 1) (hq : q ∈ H) : -3 * h / 4 < q 0 ∧ q 0 < -h / 4 := by
    have hcoordBound : |q (0 : Fin 1) - c 0| ≤ dist q c := by
      simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (q - c) (0 : Fin 1))
    have hdist : dist q c < h / 4 := hq
    rw [hc] at hcoordBound
    have habs : |q 0 - -h / 2| < h / 4 := hcoordBound.trans_lt hdist
    have hleft := (abs_lt.mp habs).1
    have hright := (abs_lt.mp habs).2
    constructor <;> linarith only [hleft, hright]
  have hStrict : 0 < (volume : Measure (Space 1)) (Eᶜ ∩ {q | lo q < hi q}) := by
    have hsubset : H ≤ᵐ[(volume : Measure (Space 1))] (Eᶜ ∩ {q | lo q < hi q}) := by
      filter_upwards [huShiftAll] with q hqShift hqH
      obtain ⟨hqlo, hqhi⟩ := hHcoords q hqH
      have hqD : q ∈ D := ⟨by linarith only [hqlo, hh0, hh1],
        by linarith only [hqhi, hh0]⟩
      have hqE : q ∈ Eᶜ := by
        intro hq
        linarith only [hq.2, hqlo, hh0]
      have hshiftRight : 0 ≤ (a + q) 0 := by
        rw [PiLp.add_apply, ha0]
        linarith only [hqlo, hh0]
      have hshiftOut : a + q ∈ Dᶜ := fun hq => (not_lt_of_ge hshiftRight) hq.2
      refine ⟨hqE, ?_⟩
      change lo q < hi q
      rw [hlo q, hhi q, hqShift hshiftOut, initialMonotonicity_clip_one hshiftRight]
      exact huLt q hqD
    have hHpos : 0 < (volume : Measure (Space 1)) H :=
      Metric.measure_ball_pos (volume : Measure (Space 1)) c (by linarith only [hh0])
    exact hHpos.trans_le (measure_mono_ae hsubset)
  have hOrder := onePhase_interactionLift_minimizers_ordered_of_strict_exterior
    (by norm_num : 0 < 1) hs0 hs1 hK hlower hupper 0 E hE hbE M hM lo hi
      hloMinimum hhiMinimum hExterior hStrict
  have hloFun : (lo : Space 1 → ℝ) = (u : Space 1 → ℝ) := funext hlo
  have hhiFun : (hi : Space 1 → ℝ) = (fun q => u (a + q)) := funext hhi
  have hloCont : ContinuousOn (lo : Space 1 → ℝ) E := by
    rw [hloFun]
    exact huCont.mono hED
  have hhiCont : ContinuousOn (hi : Space 1 → ℝ) E := by
    rw [hhiFun]
    exact huCont.comp (continuous_const.add continuous_id).continuousOn hshiftD
  have hmax : (fun q => max (lo q) (hi q)) =ᵐ[volume.restrict E] (hi : Space 1 → ℝ) := by
    filter_upwards [ae_restrict_of_ae hOrder] with q hq
    exact max_eq_right hq
  have hevery := Measure.eqOn_open_of_ae_eq hmax hE (hloCont.sup hhiCont) hhiCont
  have hxE : x ∈ E := ⟨hx.1, by dsimp only [h]; linarith only [hy.2]⟩
  have hpoint : lo x ≤ hi x := max_eq_right_iff.mp (hevery hxE)
  rw [hlo x, hhi x, hax] at hpoint
  exact hpoint

end MathLeanDirichletHeatKernelBounds.Internal
