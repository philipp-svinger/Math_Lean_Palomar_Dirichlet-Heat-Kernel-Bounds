/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-! One-dimensional geometry of a monotone nonnegative profile at a free boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Monotonicity and a zero point in the closure of the positive phase determine the
positive interval exactly, including its volume and every contained-ball width. -/
theorem onePhase_monotone_interval_freeBoundary_geometry
    (u : Space 1 → ℝ) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    (∀ x ∈ D, 0 ≤ u x) →
    (∀ x ∈ D, ∀ y ∈ D, x 0 ≤ y 0 → u x ≤ u y) →
    ∀ a : Space 1, a ∈ D → u a = 0 →
      a ∈ closure (D ∩ {x | 0 < u x}) →
      (∀ x ∈ D, x 0 ≤ a 0 → u x = 0) ∧
      (∀ x ∈ D, a 0 < x 0 → 0 < u x) ∧
      D ∩ {x | 0 < u x} = {x | a 0 < x 0 ∧ x 0 < 0} ∧
      (volume (D ∩ {x | 0 < u x})).toReal = -a 0 ∧
      ∀ r : ℝ, 0 < r →
        (∃ x : Space 1, ball x r ⊆ D ∩ {y | 0 < u y}) → 2 * r ≤ -a 0 := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  intro hnonnegative hmonotone a ha hau hclosure
  let P : Set (Space 1) := D ∩ {x | 0 < u x}
  have hleft : ∀ x ∈ D, x 0 ≤ a 0 → u x = 0 := by
    intro x hx hxle
    have hux : u x ≤ 0 := by
      calc
        u x ≤ u a := hmonotone x hx a ha hxle
        _ = 0 := hau
    exact le_antisymm hux (hnonnegative x hx)
  have hright : ∀ x ∈ D, a 0 < x 0 → 0 < u x := by
    intro x hx hxright
    let δ : ℝ := (x 0 - a 0) / 2
    have hδ : 0 < δ := by
      dsimp only [δ]
      linarith only [hxright]
    obtain ⟨z, hzP, hza⟩ := Metric.mem_closure_iff.mp hclosure δ hδ
    have hza' : dist z a < δ := by
      simpa only [dist_comm] using hza
    have hcoord : |z 0 - a 0| ≤ dist z a := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (z - a) (0 : Fin 1))
    have hcoord' : |z 0 - a 0| < δ := hcoord.trans_lt hza'
    have hzright : z 0 < x 0 := by
      have hupper := (abs_lt.mp hcoord').2
      dsimp only [δ] at hupper
      linarith only [hupper, hxright]
    exact lt_of_lt_of_le hzP.2
      (hmonotone z hzP.1 x hx (le_of_lt hzright))
  have hset : P = {x : Space 1 | a 0 < x 0 ∧ x 0 < 0} := by
    ext x
    constructor
    · rintro ⟨hxD, hxpos⟩
      have hnotle : ¬ x 0 ≤ a 0 := by
        intro hxle
        change 0 < u x at hxpos
        rw [hleft x hxD hxle] at hxpos
        exact (lt_irrefl 0) hxpos
      exact ⟨lt_of_not_ge hnotle, hxD.2⟩
    · rintro ⟨hax, hx0⟩
      have hxD : x ∈ D := ⟨lt_trans ha.1 hax, hx0⟩
      exact ⟨hxD, hright x hxD hax⟩
  let eC : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let f : Space 1 →ₗ[ℝ] ℝ := eC.toLinearMap
  have hsingle (x : Space 1) :
      x = PiLp.single 2 (0 : Fin 1) (x 0) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  have hnorm (x : Space 1) : ‖f x‖ = ‖x‖ := by
    calc
      ‖f x‖ = |x 0| := by
        change ‖x 0‖ = |x 0|
        exact Real.norm_eq_abs _
      _ = ‖(PiLp.single 2 (0 : Fin 1) (x 0) : Space 1)‖ := by
        rw [PiLp.norm_single, Real.norm_eq_abs]
      _ = ‖x‖ := by rw [← hsingle x]
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    calc
      dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
      _ = ‖f (x - y)‖ := by rw [← map_sub]
      _ = ‖x - y‖ := hnorm _
      _ = dist x y := (dist_eq_norm _ _).symm
  let fI : Space 1 →ₗᵢ[ℝ] ℝ := f.toLinearIsometry hf
  have hfSurjective : Function.Surjective fI := by
    intro t
    refine ⟨eC.symm t, ?_⟩
    change eC (eC.symm t) = t
    exact eC.apply_symm_apply t
  let eIso : Space 1 ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.ofSurjective fI hfSurjective
  have hecoord (x : Space 1) : eIso x = x 0 := by
    calc
      eIso x = fI x := by
        dsimp only [eIso]
        rw [LinearIsometryEquiv.coe_ofSurjective]
      _ = eC x := rfl
      _ = x 0 := rfl
  have hpreserving : MeasurePreserving eIso := eIso.measurePreserving
  have hpreimage : P = eIso ⁻¹' Ioo (a 0) 0 := by
    rw [hset]
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, hecoord]
  have hmeasure : (volume : Measure (Space 1)) P =
      (volume : Measure ℝ) (Ioo (a 0) 0) := by
    calc
      (volume : Measure (Space 1)) P =
          (volume : Measure (Space 1)) (eIso ⁻¹' Ioo (a 0) 0) := by
            rw [hpreimage]
      _ = (volume : Measure ℝ) (Ioo (a 0) 0) :=
        hpreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet
  have hPfinite : (volume : Measure (Space 1)) P < ⊤ := by
    rw [hmeasure, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hPtoReal : ((volume : Measure (Space 1)) P).toReal = -a 0 := by
    rw [hmeasure, Real.volume_Ioo]
    have hlen : 0 ≤ (0 : ℝ) - a 0 := by linarith only [ha.2]
    rw [ENNReal.toReal_ofReal hlen]
    ring
  refine ⟨hleft, hright, ?_, hPtoReal, ?_⟩
  · change P = {x : Space 1 | a 0 < x 0 ∧ x 0 < 0}
    exact hset
  · intro r hr hballExists
    obtain ⟨x, hballSubset⟩ := hballExists
    have hpreimageBall : eIso ⁻¹' ball (eIso x) r = ball x r := by
      ext y
      simp only [mem_preimage, mem_ball]
      rw [eIso.isometry.dist_eq]
    have hrealBallSubset : ball (eIso x) r ⊆ Ioo (a 0) 0 := by
      intro t ht
      have hback : eIso.symm t ∈ ball x r := by
        have hpre : eIso.symm t ∈ eIso ⁻¹' ball (eIso x) r := by
          change eIso (eIso.symm t) ∈ ball (eIso x) r
          simpa only [eIso.apply_symm_apply] using ht
        simpa only [hpreimageBall] using hpre
      have hP : eIso.symm t ∈ P := hballSubset hback
      have hcoord : eIso.symm t ∈ eIso ⁻¹' Ioo (a 0) 0 := by
        rw [← hpreimage]
        exact hP
      simpa only [mem_preimage, eIso.apply_symm_apply] using hcoord
    have hIooFinite : (volume : Measure ℝ) (Ioo (a 0) 0) < ⊤ := by
      rw [← hmeasure]
      exact hPfinite
    have hrealBallToRealLe :
        ((volume : Measure ℝ) (ball (eIso x) r)).toReal ≤
          ((volume : Measure ℝ) (Ioo (a 0) 0)).toReal :=
      ENNReal.toReal_mono hIooFinite.ne (measure_mono hrealBallSubset)
    have hrealBallToRealEq :
        ((volume : Measure ℝ) (ball (eIso x) r)).toReal = 2 * r := by
      rw [Real.volume_ball, ENNReal.toReal_ofReal (by linarith only [hr])]
    have hIooToReal : ((volume : Measure ℝ) (Ioo (a 0) 0)).toReal = -a 0 := by
      rw [Real.volume_Ioo]
      have hlen : 0 ≤ (0 : ℝ) - a 0 := by linarith only [ha.2]
      rw [ENNReal.toReal_ofReal hlen]
      ring
    rw [hrealBallToRealEq, hIooToReal] at hrealBallToRealLe
    exact hrealBallToRealLe

end MathLeanDirichletHeatKernelBounds.Internal

end
