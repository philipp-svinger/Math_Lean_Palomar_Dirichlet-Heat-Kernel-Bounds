/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! A continuous local representative multiplied by a strictly interior cutoff. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open scoped Topology

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- Multiplying a continuous function on an open ball by a cutoff supported
strictly inside that ball gives a continuous function on the whole carrier. -/
theorem continuous_ballCutoff_subtype_extension
    {rho r : ℝ} (hrho : 0 < rho) (hrho_r : rho < r)
    (f : {x : Space d // x ∈ Metric.ball (0 : Space d) r} → ℝ)
    (hf : Continuous f) :
    Continuous (fun x : Space d =>
      if hx : x ∈ Metric.ball (0 : Space d) r then
        ballCutoff (0 : Space d) rho hrho x * f ⟨x, hx⟩
      else 0) := by
  let B : Set (Space d) := Metric.ball (0 : Space d) r
  let chi : Space d → ℝ := ballCutoff (0 : Space d) rho hrho
  let F : Space d → ℝ := fun x =>
    if hx : x ∈ B then chi x * f ⟨x, hx⟩ else 0
  change Continuous F
  have hBopen : IsOpen B := by
    simp [B]
  have hchi : Continuous chi := by
    dsimp [chi]
    exact (ballCutoff_contDiff (0 : Space d) rho hrho).continuous
  have hFdom : Continuous (B.domRestrict F) := by
    rw [show B.domRestrict F = (fun y : B => chi y * f y) by
      funext y
      simp [F]]
    exact (hchi.comp continuous_subtypeVal).mul hf
  have hFon : ContinuousOn F B :=
    continuousOn_iff_continuous_domRestrict.mpr hFdom
  have hthree : 3 * rho / 4 < rho := by
    nlinarith [hrho]
  have hchi_zero {y : Space d} (hy : rho < dist y (0 : Space d)) : chi y = 0 := by
    by_contra hne
    have hsupp : y ∈ Function.support chi := hne
    change y ∈ Function.support (ballCutoff (0 : Space d) rho hrho) at hsupp
    rw [ballCutoff_support] at hsupp
    change dist y (0 : Space d) < 3 * rho / 4 at hsupp
    linarith
  have houtside_dist (x : Space d) (hx : x ∉ B) : r ≤ dist x (0 : Space d) := by
    change ¬ dist x (0 : Space d) < r at hx
    exact le_of_not_gt hx
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ B
  · exact hFon.continuousAt (hBopen.mem_nhds hx)
  · let delta : ℝ := (r - rho) / 2
    have hdelta : 0 < delta := by
      dsimp [delta]
      linarith
    have houter := houtside_dist x hx
    have hFzero : F =ᶠ[𝓝 x] (fun _ : Space d => (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds x hdelta] with y hy
      change dist y x < delta at hy
      have htriangle : dist x (0 : Space d) ≤ dist y x + dist y (0 : Space d) := by
        calc
          dist x (0 : Space d) ≤ dist x y + dist y (0 : Space d) := dist_triangle x y 0
          _ = dist y x + dist y (0 : Space d) := by rw [dist_comm x y]
      have hyfar : rho < dist y (0 : Space d) := by
        dsimp [delta] at hy
        linarith
      have hzero := hchi_zero hyfar
      change F y = 0
      simp [F, hzero]
    have hconst : ContinuousAt (fun _ : Space d => (0 : ℝ)) x := continuousAt_const
    exact hconst.congr_of_eventuallyEq hFzero

/-- The extension is pointwise the cutoff times every ambient extension of the
subtype function; values outside the subtype cannot affect the product. -/
theorem ballCutoff_subtype_extension_eq_mul
    {rho r : ℝ} (hrho : 0 < rho) (hrho_r : rho < r)
    (f : {x : Space d // x ∈ Metric.ball (0 : Space d) r} → ℝ)
    (g : Space d → ℝ)
    (hagree : ∀ x (hx : x ∈ Metric.ball (0 : Space d) r),
      g x = f ⟨x, hx⟩)
    (x : Space d) :
    (if hx : x ∈ Metric.ball (0 : Space d) r then
      ballCutoff (0 : Space d) rho hrho x * f ⟨x, hx⟩
     else 0) = ballCutoff (0 : Space d) rho hrho x * g x := by
  by_cases hx : x ∈ Metric.ball (0 : Space d) r
  · simp only [dite_eq_left hx]
    rw [← hagree x hx]
  · have houter : r ≤ dist x (0 : Space d) := by
      change ¬ dist x (0 : Space d) < r at hx
      exact le_of_not_gt hx
    have hzero : ballCutoff (0 : Space d) rho hrho x = 0 := by
      by_contra hne
      have hsupp : x ∈ Function.support (ballCutoff (0 : Space d) rho hrho) := hne
      rw [ballCutoff_support] at hsupp
      change dist x (0 : Space d) < 3 * rho / 4 at hsupp
      have hthree : 3 * rho / 4 < rho := by
        nlinarith [hrho]
      linarith
    simp [hx, hzero]

end MathLeanDirichletHeatKernelBounds.Internal
