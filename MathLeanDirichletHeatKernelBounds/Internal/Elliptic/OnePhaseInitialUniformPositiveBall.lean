/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialFamilyComparisonLimit
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBufferedStepCompetitor
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform positive ball for actual bounded continuous initial-interval minima. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- A structural radius works for every elliptic translation-invariant kernel and
every actual bounded continuous minimum with the prescribed clipped-ramp exterior data.
The proof extracts one common-kernel comparison limit from a hypothetical bad family,
then rules out a zero limit with a supported negative comparison against the right step. -/
theorem onePhase_initial_interval_uniform_positive_ball_exists
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
    ∃ r : ℝ, 0 < r ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
        ∀ u : InteractionLift 1 s D,
          (∀ z : InteractionLift 1 s D,
            (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ]
              (u : Space 1 → ℝ) →
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (u : Space 1 → ℝ) (u : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (z : Space 1 → ℝ) (z : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < z x})).toReal) →
          (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
          ContinuousOn (u : Space 1 → ℝ) D →
          (u : Space 1 → ℝ) =ᵐ[
            (volume : Measure (Space 1)).restrict Dᶜ] g0 →
          ∃ x : Space 1, ball x r ⊆ D ∩ {y | 0 < u y} := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let g0 : Space 1 → ℝ := fun x => clip 0 1 (x 0 + 1)
  by_contra hgoal
  have hcounter (r : ℝ) (hr : 0 < r) :
      ∃ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) ∧
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) ∧
        ∃ u : InteractionLift 1 s D,
          (∀ z : InteractionLift 1 s D,
            (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict Dᶜ]
              (u : Space 1 → ℝ) →
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (u : Space 1 → ℝ) (u : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (z : Space 1 → ℝ) (z : Space 1 → ℝ) q) +
                M * (volume (D ∩ {x | 0 < z x})).toReal) ∧
          (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
          ContinuousOn (u : Space 1 → ℝ) D ∧
          (u : Space 1 → ℝ) =ᵐ[
            (volume : Measure (Space 1)).restrict Dᶜ] g0 ∧
          ¬ ∃ x : Space 1, ball x r ⊆ D ∩ {y | 0 < u y} := by
    by_contra hno
    apply hgoal
    refine ⟨r, hr, ?_⟩
    intro K0 hK0 htrans u hminimum hrange hcontinuous huext
    by_contra hbad
    exact hno
      ⟨K0, ⟨hK0, ⟨htrans, ⟨u, ⟨hminimum, ⟨hrange,
        ⟨hcontinuous, ⟨huext, hbad⟩⟩⟩⟩⟩⟩⟩⟩
  let ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hρpos (n : ℕ) : 0 < ρ n := by
    dsimp only [ρ]
    positivity
  have hρzero : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hbadSeq (n : ℕ) := hcounter (ρ n) (hρpos n)
  let Kseq : ℕ → Space 1 → Space 1 → ℝ≥0∞ := fun n =>
    Classical.choose (hbadSeq n)
  have hselected (n : ℕ) := Classical.choose_spec (hbadSeq n)
  let useq : ℕ → InteractionLift 1 s D := fun n =>
    Classical.choose (hselected n).2.2
  have huSelected (n : ℕ) := Classical.choose_spec ((hselected n).2.2)
  have hbad (n : ℕ) :
      ¬ ∃ x : Space 1, ball x (ρ n) ⊆ D ∩ {y | 0 < useq n y} :=
    (huSelected n).2.2.2.2
  have hfamily := onePhase_initial_interval_family_relative_minimum_limit
    hs0 hs1 hlower hupper M hM Kseq
    (fun n => (hselected n).1)
    (fun n => (hselected n).2.1)
    useq
    (fun n => (huSelected n).1)
    (fun n => (huSelected n).2.1)
    (fun n => (huSelected n).2.2.1)
    (fun n => (huSelected n).2.2.2.1)
  rcases hfamily with
    ⟨σ, Kinf, v, hσ, hKinf, _htransInf, _hvmeas, hvcontinuous, hvrange,
      hvexterior, hlocal, _hvTail, _hweighted, hcomparisons⟩
  have hDopen : IsOpen D := onePhase_initialInterval_geometry.1
  have hDbounded : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  obtain ⟨g, hprofile, _, hgleft, hgright⟩ :=
    exists_one_phase_initial_profile hs0 hs1 D hDmeas hDbounded
  have hprofileEq (x : Space 1) : g x = g0 x := by
    change g x = clip 0 1 (x 0 + 1)
    exact hprofile x
  have hstepExterior (x : Space 1) (hx : x ∉ D) :
      g0 x = if 0 ≤ x 0 then 1 else 0 := by
    by_cases hxright : 0 ≤ x 0
    · rw [ite_eq_left hxright, ← hprofileEq x]
      exact hgright x hxright
    · rw [ite_eq_right hxright]
      have hxleft : x 0 ≤ -1 := by
        by_contra hxleft
        exact hx ⟨lt_of_not_ge hxleft, lt_of_not_ge hxright⟩
      rw [← hprofileEq x]
      exact hgleft x hxleft
  have hvstep_of_ae_zero
      (hvzero : v =ᵐ[(volume : Measure (Space 1)).restrict D]
        (fun _ : Space 1 => (0 : ℝ))) :
      (v : Space 1 → ℝ) =ᵐ[volume]
        (fun x => if 0 ≤ x 0 then 1 else 0) := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [hvzero, ae_restrict_mem hDmeas] with x hxzero hxD
      rw [hxzero]
      simp only [ite_eq_right (not_le.mpr hxD.2)]
    · filter_upwards [ae_restrict_mem hDmeas.compl] with x hxD
      calc
        v x = g0 x := hvexterior x hxD
        _ = if 0 ≤ x 0 then 1 else 0 := hstepExterior x hxD
  obtain ⟨x₀, r, w, hr, hbuffer, hwmem, hwsupp, hnegative⟩ :=
    exists_onePhase_buffered_step_negative_relative_competitor
      hs0 hs1 hlower hupper M hM
  have hwzero : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict (ball x₀ r)ᶜ,
      w x = 0 := by
    apply ae_restrict_of_forall_mem measurableSet_ball.compl
    intro x hx
    exact Function.notMem_support.mp (fun hn => hx (hwsupp hn))
  have hnotzero :
      ¬ (v =ᵐ[(volume : Measure (Space 1)).restrict D]
        (fun _ : Space 1 => (0 : ℝ))) := by
    intro hvzero
    have hvstep := hvstep_of_ae_zero hvzero
    have hlimitComparison := hcomparisons x₀ r hr hbuffer
    have hcomparison := hlimitComparison.2 w hwmem hwzero (1 : ℝ)
    have hnonnegative := hcomparison.2.2
    have hstepComparison := hnegative
      (fun _ : ℝ => Kinf) hKinf (0 : ℝ) v hvstep
    have hstrict := hstepComparison.2.2
    simp only [one_mul] at hnonnegative
    exact (not_lt_of_ge hnonnegative) hstrict
  have hpositivePoint : ∃ y : Space 1, y ∈ D ∧ 0 < v y := by
    by_contra! hnone
    exact hnotzero (ae_restrict_of_forall_mem hDmeas fun x hxD =>
      le_antisymm (hnone x hxD) (hvrange x).1)
  obtain ⟨y, hyD, hyv⟩ := hpositivePoint
  let m : ℝ := v y / 2
  have hm : 0 < m := by
    dsimp only [m]
    linarith only [hyv]
  have hmy : m < v y := by
    dsimp only [m]
    linarith only [hyv]
  have hvAt : ContinuousAt v y :=
    hvcontinuous.continuousAt (hDopen.mem_nhds hyD)
  have hposN : {z : Space 1 | m < v z} ∈ 𝓝 y := by
    change v ⁻¹' Ioi m ∈ 𝓝 y
    exact hvAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hmy)
  obtain ⟨T, hT, huniform⟩ :=
    (tendstoLocallyUniformlyOn_iff.mp hlocal) m hm y hyD
  have hDnhds : D ∈ 𝓝 y := hDopen.mem_nhds hyD
  have hTnhds : T ∈ 𝓝 y := by
    rw [nhdsWithin_eq_nhds.2 hDnhds] at hT
    exact hT
  have hneighborhood : T ∩ ({z : Space 1 | m < v z} ∩ D) ∈ 𝓝 y :=
    inter_mem hTnhds (inter_mem hposN (hDopen.mem_nhds hyD))
  obtain ⟨δ, hδ, hδsubset⟩ := Metric.mem_nhds_iff.mp hneighborhood
  let R : ℝ := δ / 2
  have hR : 0 < R := half_pos hδ
  have hRδ : R < δ := by
    dsimp only [R]
    linarith only [hδ]
  have hclosedFacts : ∀ z ∈ closedBall y R,
      z ∈ T ∧ m < v z ∧ z ∈ D := by
    intro z hz
    exact hδsubset (closedBall_subset_ball hRδ hz)
  have hpositiveEventually : ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ closedBall y R, 0 < useq (σ n) z := by
    filter_upwards [huniform] with n hn z hz
    have hzT : z ∈ T := (hclosedFacts z hz).1
    have hmz : m < v z := (hclosedFacts z hz).2.1
    have habs : |v z - useq (σ n) z| < m := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hn z hzT
    linarith only [hmz, (abs_lt.mp habs).2]
  have hρσ : Tendsto (fun n : ℕ => ρ (σ n)) atTop (𝓝 0) :=
    hρzero.comp hσ.tendsto_atTop
  have hρeventually : ∀ᶠ n : ℕ in atTop, ρ (σ n) < R :=
    hρσ.eventually (Iio_mem_nhds hR)
  obtain ⟨n, hn⟩ := (hpositiveEventually.and hρeventually).exists
  rcases hn with ⟨hnpositive, hnsmall⟩
  have hbadBall : ball y (ρ (σ n)) ⊆ D ∩ {z | 0 < useq (σ n) z} := by
    intro z hz
    have hzclosed : z ∈ closedBall y R :=
      ((ball_subset_ball (le_of_lt hnsmall)).trans ball_subset_closedBall) hz
    exact ⟨(hclosedFacts z hzclosed).2.2, hnpositive z hzclosed⟩
  exact hbad (σ n) ⟨y, hbadBall⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
